(* Tuna_interp.Flat: the pure-step core (the RUNTIME PURITY THESIS).

   Spec statement lives in tuna.borg's docstring: "tunacore admits no
   scheduler ... the evaluation core's end state is a PURE STEP — a
   value->value state transition, no monad parameter, no scheduler
   coupling, no Lwt/async types anywhere under common/, interpreter/,
   compiler/."  This module is the pure core; `Flat_drive` (a separate
   module) is the host adapter that sequences it in a monad, and the
   server Run/Replay boundaries drive the core through it — so the
   monad lives at the rim, not here.

   SHAPE.  An explicit-stack (CEK-style) abstract machine whose STATE IS
   A VALUE: [machine] is a record of control, continuation frames,
   budget, and optional v1 memo state.  [step] performs exactly one
   elementary reduction (one wrapper application, one triage firing, or
   one prim answer) and returns the successor state; [run] drives it.
   The module is plain OCaml — no Lwt, no monad parameter, no scheduler.
   Because the state is a value, suspension/resumption/inspection are
   just states the host can hold: [run] is sugar over [step].

   PRIM BOUNDARY.  The host answers prims through a plain function
   [host : site:int -> name:string -> args:t -> [`Done of t | `Error of
   string]].  The core never names Lwt; a scheduling host (server Run /
   Replay) drives [step] and may do whatever it likes around each answer.

   STEP-COUNT IDENTITY (the corpus-refereed invariant).  This is an
   INDEPENDENT implementation — it re-implements the counting law rather
   than calling the recursive engine — and tests/flat_tests.ml requires
   it to reproduce the recursive [Prim_eval] step counts bit-for-bit
   across the whole differential corpus under BOTH laws.  The order is
   the verbatim one (AGENTS.md rule 4):

     - wrapper applications (apply Leaf b, apply (Stem a) b) are
       application, not steps; they consume no fuel;
     - every triage firing costs one step and one fuel;
     - fork(stem a1,a2) evaluates a1 c, THEN a2 c, THEN the outer
       apply — the [KStemFirst]/[KStemSecond] frames encode exactly this;
     - fork(fork,a3) dispatches on the argument shape, free;
     - prim calls are fuel-free and step-free; the host answer becomes
       the application's value.

   v1 (Sharing) mirrors borg/sharing.borg exactly: the memo gate runs at
   the same firing point, the dirty rule (a prim answered inside a
   firing means it never memoizes) uses the same monotonic host tick,
   and in-flight re-entry answers Loop.

   DEADLINE.  Deliberately no clock: pure evaluation is untimed
   (AGENTS.md rule 5).  The run boundary enforces its wall-clock cap by
   stepping and checking its own clock between steps — operator policy
   stays at the host, where it belongs. *)

open Tuna.Tree

type frame =
  | KGo of t
      (* fold: after the current value v, reduce apply v arg *)
  | KStemFirst of t * t
      (* fork(stem a1,a2) on c: after a1 c = l, remember (a2,c), eval a2 c *)
  | KStemSecond of t
      (* after a2 c = r, reduce apply l r (l stored) *)
  | KForkAfterFirst of t
      (* fork(fork a1 a2,_) on Fork(u,v): after a3 u = l, reduce apply l v *)
  | KFinish of t * t * int
      (* close a gated firing (f, c, tick0) exactly once its whole
         dispatch subtree has produced an answer *)
  | KAccelPartial of Accel.entry * t list
      (* fast1 (borg/eval-modes.borg E2): the value about to be
         delivered is a registered function applied to these args;
         remember it so its next application can run natively *)
  | KEach of t * t list * t list * t list * Accel.finish
      (* fast2 plan: fn, xs still to apply it to, results so far
         (reversed), all xs, what to do with the results *)
  | KFoldBack of t list
      (* fast2 list-fold: partials still to apply, innermost first;
         the delivered value is the accumulator *)
  | KThen of (t -> Accel.answer)
      (* fast3 continuation plan (borg/eval-modes.borg E3): the
         delivered value is the scheduled application's; continue *)

type mode = Prim_eval.mode = Canonical | Sharing

type sharing = {
  node_digests : string Prim_eval.Phys_map.t
      (* physical node -> raw content digest, once per object *)
; answers : (string * string, t) Hashtbl.t
      (* firing pair -> completed answer (THIS run's clean firings) *)
; inflight : (string * string, int) Hashtbl.t
      (* firing pair -> host tick at entry (loop + purity bookkeeping) *)
; mutable host_tick : int  (* monotonic count of host answers *)
; mutable garden : (string * string, t) Hashtbl.t
      (* demand-memo (borg/sharing.borg): preloaded CLEAN firings from
         the caller's garden, keyed by raw content digests.  Empty =
         the feature is off.  Purely a host fact: the core reads it but
         never does I/O; the driver preloads and persists it. *)
; mutable garden_hits : int  (* firings answered from the garden *)
}

type machine = {
  mutable f : t option
      (* Some f = control is "eval apply f x"; None = halted *)
; mutable x : t
; mutable k : frame list
; mutable value : t
; mutable done_ : Prim_eval.result option
; mutable pending_ : (int * string * t) option
      (* a prim call awaiting its host answer (suspension = a state value) *)
; mutable fuel : int
; mutable steps : int
; size_cap : int
; mutable sharing : sharing option
; trace : Prim_eval.trace option
; accel : Accel.state option
      (* fast1 accelerators; None under v0/v1 (no change to either law) *)
}

(* -- physical-node digest cache (same content law as the memo keys) --- *)

let rec digest_of s (t : t) =
  match Prim_eval.Phys_map.find_opt s.node_digests t with
  | Some d -> d
  | None ->
      let d =
        match t with
        | Leaf ->
            Digestif.SHA256.digest_string "\x00" |> Digestif.SHA256.to_raw_string
        | Stem a ->
            Digestif.SHA256.digest_string ("\x01" ^ digest_of s a)
            |> Digestif.SHA256.to_raw_string
        | Fork (a, c) ->
            Digestif.SHA256.digest_string ("\x02" ^ digest_of s a ^ digest_of s c)
            |> Digestif.SHA256.to_raw_string
      in
      Prim_eval.Phys_map.replace s.node_digests t d;
      d

(* -- start ------------------------------------------------------------- *)

(* the machine constructor; [start] (end of file) is the public entry
   that prepares accelerator state first *)
let start_core ?(mode = Canonical) ?trace ?(garden = []) ?accel ~fuel ~size_cap
    ~program ~args () =
  let sharing =
    match mode with
    | Canonical -> None
    | Sharing ->
        (* garden rows arrive as (fun_hex, arg_hex, result_ternary); the
           memo keys are RAW digest strings, so convert here.  An
           unparseable result is skipped, never inserted. *)
        let g = Hashtbl.create 4096 in
        List.iter
          (fun (fh, ah, rt) ->
            match Tuna.Canon.of_string rt with
            | Ok t ->
                Hashtbl.replace g
                  ( Digestif.SHA256.to_raw_string (Digestif.SHA256.of_hex fh)
                  , Digestif.SHA256.to_raw_string (Digestif.SHA256.of_hex ah) )
                  t
            | Error _ -> ())
          garden;
        Some
          { node_digests = Prim_eval.Phys_map.create 4096
          ; answers = Hashtbl.create 4096
          ; inflight = Hashtbl.create 64
          ; host_tick = 0
          ; garden = g
          ; garden_hits = 0 }
  in
  let m =
    { f = None
    ; x = program
    ; k = []
    ; value = program
    ; done_ = None
    ; pending_ = None
    ; fuel
    ; steps = 0
    ; size_cap
    ; sharing
    ; trace
    ; accel
    }
  in
  if size program > size_cap || List.exists (fun a -> size a > size_cap) args
  then m.done_ <- Some (Prim_eval.Size_exhausted 0)
  else (
    match args with
    | [] ->
        m.value <- program;
        m.f <- None;
        m.done_ <- Some (Prim_eval.Normal (program, 0))
    | a0 :: rest ->
        m.f <- Some program;
        m.x <- a0;
        m.k <- List.map (fun a -> KGo a) rest);
  m

let steps m = m.steps
let value m = m.value
let result m = m.done_

(* demand-memo interface for the HOST DRIVER (borg/sharing.borg): how
   many firings were answered from the garden, and the run's clean
   firings rendered as (fun_hex, arg_hex, result_ternary) for
   persistence.  The core computes; the driver persists.  Both are
   no-ops / empty under Canonical mode. *)
(* fast1 bookkeeping: accelerated calls answered natively, and calls a
   native declined (rewritten as v0 instead) *)
let accel_calls m = match m.accel with Some st -> st.Accel.calls | None -> 0
let accel_declines m = match m.accel with Some st -> st.Accel.declines | None -> 0

let garden_hits m =
  match m.sharing with Some s -> s.garden_hits | None -> 0

let clean_firings m : (string * string * string) list =
  match m.sharing with
  | None -> []
  | Some s ->
      let hex raw =
        Digestif.SHA256.to_hex (Digestif.SHA256.of_raw_string raw)
      in
      Hashtbl.fold
        (fun (fh, ah) t acc ->
          (hex fh, hex ah, Tuna.Canon.encode t) :: acc)
        s.answers []

(* boundary abort: finalize the machine as a non-normal result (used by
   the host driver for a wall-clock deadline — operator policy, not a
   calculus fact).  Pure state transition, like every other mutation. *)
let abort m r =
  m.f <- None;
  m.pending_ <- None;
  m.done_ <- Some r

(* a suspended prim call: (site, name, args); None when running/halted.
   Suspension is a VALUE the host can inspect, hold, or answer
   asynchronously — no monad, no scheduler in the core. *)
let pending m = m.pending_

(* -- the sharing gate / finish (verbatim v1 law, no exceptions) ------- *)

(* Note one trace event if under the cap; an emit NEVER precedes the
   counting law for the same firing.  Observation only — it touches no
   fuel, step, or evaluation-order state. *)
let emit m kind rule fd ad note =
  match m.trace with
  | None -> ()
  | Some tr ->
      if tr.Prim_eval.tr_next < tr.Prim_eval.tr_cap then begin
        Queue.add
          { Prim_eval.e_seq = tr.Prim_eval.tr_next
          ; e_kind = kind
          ; e_rule = rule
          ; e_fun = (match fd with Some d -> Prim_eval.hex16 d | None -> "")
          ; e_arg = (match ad with Some d -> Prim_eval.hex16 d | None -> "")
          ; e_note = note }
          tr.Prim_eval.tr_events;
        tr.Prim_eval.tr_next <- tr.Prim_eval.tr_next + 1
      end
      else tr.Prim_eval.tr_truncated <- true

let fire m =
  if m.fuel = 0 then `Fuel
  else begin
    m.fuel <- m.fuel - 1;
    m.steps <- m.steps + 1;
    `Fresh
  end

(* [`Fresh tick0] = counted and in flight; [`Hit answer] = memo replay;
   [`Fuel] = no distinct-work budget left; [`Loop] = in-flight re-entry. *)
let share_gate m a c =
  (match m.trace with
   | Some tr -> tr.Prim_eval.tr_raw <- tr.Prim_eval.tr_raw + 1
   | None -> ());
  match m.sharing with
  | None -> (
      match fire m with
      | `Fuel -> `Fuel
      | `Fresh ->
          (* v0 display digests: small trees only, so a trace never
             turns a cheap run into an unbounded digest job *)
          (match m.trace with
           | Some tr ->
               let digest_small t =
                 if size t <= 4096 then Some (Prim_eval.trace_digest tr t)
                 else None
               in
               let note =
                 if size a <= 4096 && size c <= 4096 then ""
                 else "tree too large to digest (display omitted)"
               in
               emit m Prim_eval.Kfire (Prim_eval.triage_name a c)
                 (digest_small a) (digest_small c) note
           | None -> ());
          `Fresh 0)
  | Some s -> (
      let key = (digest_of s a, digest_of s c) in
      match Hashtbl.find_opt s.answers key with
      | Some answer ->
          (match m.trace with
           | Some tr -> tr.Prim_eval.tr_hits <- tr.Prim_eval.tr_hits + 1
           | None -> ());
          `Hit answer
      | None -> (
          (* demand-memo (borg/sharing.borg): a clean firing recorded by
             an earlier run in the caller's garden.  Free, exactly like a
             per-run hit; recorded into the per-run table so repeats in
             this run are also free.  The tag distinguishes a garden hit
             for the run-row bookkeeping and the replay story. *)
          match Hashtbl.find_opt s.garden key with
          | Some answer ->
              s.garden_hits <- s.garden_hits + 1;
              Hashtbl.replace s.answers key answer;
              (match m.trace with
               | Some tr -> tr.Prim_eval.tr_hits <- tr.Prim_eval.tr_hits + 1
               | None -> ());
              `Hit answer
          | None -> (
              match Hashtbl.find_opt s.inflight key with
              | Some _ ->
                  (match m.trace with
                   | Some tr ->
                       tr.Prim_eval.tr_loop <- true;
                       emit m Prim_eval.Kloop "" (Some (fst key)) (Some (snd key))
                         "in-flight re-entry"
                   | None -> ());
                  `Loop
              | None -> (
                  match fire m with
                  | `Fuel -> `Fuel
                  | `Fresh ->
                      Hashtbl.replace s.inflight key s.host_tick;
                      emit m Prim_eval.Kcharge (Prim_eval.triage_name a c)
                        (Some (fst key)) (Some (snd key)) "";
                      `Fresh s.host_tick))))

let share_finish m a c ~tick0 r =
  match m.sharing with
  | None -> ()
  | Some s ->
      let key = (digest_of s a, digest_of s c) in
      Hashtbl.remove s.inflight key;
      if s.host_tick = tick0 then Hashtbl.replace s.answers key r
      else
        (match m.trace with
         | Some tr ->
             tr.Prim_eval.tr_dirty <- tr.Prim_eval.tr_dirty + 1;
             emit m Prim_eval.Kdirty "" (Some (fst key)) (Some (snd key))
               "prim answered inside; re-executes"
         | None -> ())

(* Sizes of large subtrees, cached per physical node.  [size] is a pure
   function of the tree, so the cache changes no answer, step count or
   cap decision - only the cost of the cap check, which was O(|value|)
   on every Stem/Fork build (FINDINGS F16 aside: 100-130us/step on
   Jay's 145k-node checker).

   Direct-mapped: one slot per (structural hash land mask), each an
   ephemeron holding one node weakly with its size.  A lookup is one
   physical-equality test; a miss (empty slot, other node, or collected
   key) recomputes exactly from the children, which are usually cached.
   A chained table was tried first and lost: Jay's checker builds
   thousands of physically distinct copies of EQUAL trees, which always
   share a hash, so buckets reached 6k entries.  Here they only evict
   each other.  Subtrees under [size_cache_floor] nodes are walked, not
   cached. *)
let size_slots = 1 lsl 18
let size_cache_floor = 64

let size_cache : (t, int) Ephemeron.K1.t option array = Array.make size_slots None

let rec cached_size t =
  match t with
  | Leaf -> 1
  | Stem a -> lookup_or t (fun () -> 1 + cached_size a)
  | Fork (a, b) -> lookup_or t (fun () -> 1 + cached_size a + cached_size b)

and lookup_or t compute =
  let slot = Hashtbl.hash t land (size_slots - 1) in
  match
    match Array.unsafe_get size_cache slot with
    | Some e -> Ephemeron.K1.query e t
    | None -> None
  with
  | Some n -> n
  | None ->
      let n = compute () in
      if n >= size_cache_floor then
        Array.unsafe_set size_cache slot (Some (Ephemeron.K1.make t n));
      n

(* -- deliver a completed value to the frame stack --------------------- *)

(* [deliver] is where the machine's continuation is popped.  It may halt
   (empty stack), schedule the next reduction, or run a KFinish. *)
let rec deliver m r =
  match m.k with
  | [] ->
      m.value <- r;
      m.f <- None;
      m.done_ <- Some (Prim_eval.Normal (r, m.steps))
  | frame :: rest ->
      m.k <- rest;
      (match frame with
       | KGo arg -> set_eval m r arg
       | KStemFirst (a2, xx) ->
           m.k <- KStemSecond r :: rest;
           set_eval m a2 xx
       | KStemSecond l -> set_eval m l r
       | KForkAfterFirst v -> set_eval m r v
       | KFinish (ff, cc, tick0) ->
           share_finish m ff cc ~tick0 r;
           deliver m r
       | KAccelPartial (e, args) ->
           (match m.accel with
            | Some st -> Accel.remember st r (e, args)
            | None -> ());
           deliver m r
       | KEach (fn, todo, acc, xs, fin) -> (
           let acc = r :: acc in
           match todo with
           | x :: todo ->
               m.k <- KEach (fn, todo, acc, xs, fin) :: rest;
               set_eval m fn x
           | [] -> finish_plan m xs (List.rev acc) fin)
       | KFoldBack gs -> (
           match gs with
           | [] -> deliver m r
           | g :: gs ->
               m.k <- KFoldBack gs :: rest;
               set_eval m g r)
       | KThen k ->
           (* each continuation is charged one step *)
           if m.fuel < 1 then begin
             m.f <- None;
             m.done_ <- Some (Prim_eval.Fuel_exhausted m.steps)
           end
           else begin
             m.fuel <- m.fuel - 1;
             m.steps <- m.steps + 1;
             run_answer m (k r)
           end)

(* a native's answer, or a continuation's *)
and run_answer m = function
  | Accel.Value v -> deliver_checked m v
  | Accel.Plan p -> start_plan m p
  | Accel.Seq (a, k) ->
      m.k <- KThen k :: m.k;
      run_answer m a
  | Accel.Then (f, args, k) -> (
      match args with
      | [] -> invalid_arg "Flat: a continuation plan applies to at least one argument"
      | a :: more ->
          m.k <- KThen k :: m.k;
          List.iter (fun x -> m.k <- KGo x :: m.k) (List.rev more);
          set_eval m f a)

(* a plan's results are in: build the value, or fold the partials back *)
and finish_plan m xs results = function
  | Accel.Build b -> deliver_checked m (b xs results)
  | Accel.Fold_back z ->
      m.k <- KFoldBack (List.rev results) :: m.k;
      deliver m z

(* start a plan: the first application, or (no xs) its finish *)
and start_plan m (p : Accel.plan) =
  match p.Accel.xs with
  | [] -> finish_plan m [] [] p.Accel.finish
  | x :: todo ->
      m.k <- KEach (p.Accel.fn, todo, [], p.Accel.xs, p.Accel.finish) :: m.k;
      set_eval m p.Accel.fn x

and set_eval m f x =
  m.f <- Some f;
  m.x <- x

(* size-guarded deliver: if the new value blows the cap, halt instead.
   Every value a native or a plan builds goes through here, never bare
   [deliver] - the cap is part of the answer (eval-modes EM2/EM5; review
   finding 2026-11-25: a list-map plan and a fast3 tp continuation both
   answered Normal where v0 hit the cap). *)
and deliver_checked m r =
  if cached_size r > m.size_cap then begin
    m.value <- r;
    m.f <- None;
    m.done_ <- Some (Prim_eval.Size_exhausted m.steps)
  end
  else deliver m r


(* -- accelerators (fast1) ---------------------------------------------- *)

(* Before a triage firing of [f] on [m.x]: if [f] is a registered tree
   or a remembered partial of one, either answer natively (args
   complete, native accepts: [cost] steps, one value), or note the
   partial (args incomplete: a frame below the firing remembers its
   value), or fall through (declined / not registered) to the v0
   rewrite.  Returns true when the application is fully handled. *)
let accel_step m f =
  match m.accel with
  | None -> false
  | Some st -> (
      match Accel.lookup st f with
      | None -> false
      | Some (e, args) ->
          let args = args @ [ m.x ] in
          if List.length args < e.Accel.arity then
            match match e.Accel.partial with Some pf -> pf args | None -> None with
            | Some v when m.fuel >= e.Accel.cost ->
                (* fast3: a proved closed form of the partial value *)
                m.fuel <- m.fuel - e.Accel.cost;
                m.steps <- m.steps + e.Accel.cost;
                st.Accel.calls <- st.Accel.calls + 1;
                Accel.remember st v (e, args);
                deliver_checked m v;
                true
            | _ ->
                m.k <- KAccelPartial (e, args) :: m.k;
                false
          else (
            match e.Accel.impl args with
            | None ->
                st.Accel.declines <- st.Accel.declines + 1;
                false
            | Some r ->
                if m.fuel < e.Accel.cost then begin
                  m.f <- None;
                  m.done_ <- Some (Prim_eval.Fuel_exhausted m.steps)
                end
                else begin
                  m.fuel <- m.fuel - e.Accel.cost;
                  m.steps <- m.steps + e.Accel.cost;
                  st.Accel.calls <- st.Accel.calls + 1;
                  emit m Prim_eval.Kfire "accel" None None e.Accel.name;
                  match r with
                  | Accel.Value v -> deliver_checked m v
                  | Accel.Plan p -> start_plan m p
                  | Accel.Then _ | Accel.Seq _ -> run_answer m r
                end;
                true))

(* -- one elementary step ---------------------------------------------- *)

(* [step] performs exactly ONE elementary reduction: a wrapper
   application, a triage firing, or the SUSPENSION of the machine on a
   prim call.  It returns None when halted or already suspended.  There
   is no host parameter and no scheduling: a prim call parks the machine
   in [pending_], and the driver injects the answer with [answer].  This
   is what makes the state a value. *)
let step m =
  if m.done_ <> None || m.pending_ <> None then None
  else
    match m.f with
    | None -> None  (* halted *)
    | Some f -> (
        match Tuna.Cprim.shape f with
        | Some (name, site) ->
            (* prim call: suspend; the host answers via [answer] *)
            m.pending_ <- Some (site, name, m.x);
            Some m
        | None -> (
            match f with
            | (Leaf | Stem _)
              when (match m.accel with Some st -> st.Accel.wrappers | None -> false)
                   && accel_step m f ->
                Some m
            | Leaf ->
                (* wrapper: application, not a step *)
                deliver_checked m (Stem m.x);
                Some m
            | Stem a1 ->
                deliver_checked m (Fork (a1, m.x));
                Some m
            | Fork _ when accel_step m f -> Some m
            | Fork _ -> (
                match share_gate m f m.x with
                | `Fuel ->
                    m.f <- None;
                    m.done_ <- Some (Prim_eval.Fuel_exhausted m.steps);
                    Some m
                | `Loop ->
                    m.f <- None;
                    m.done_ <- Some (Prim_eval.Loop m.steps);
                    Some m
                | `Hit answer ->
                    deliver m answer;
                    Some m
                | `Fresh tick0 -> (
                    (* push the finish frame BELOW the dispatch frames so
                       it runs only after the whole firing completes *)
                    m.k <- KFinish (f, m.x, tick0) :: m.k;
                    match f with
                    | Fork (Leaf, a1) ->
                        (* dispatch returns a1; finish frame does the rest *)
                        deliver m a1;
                        Some m
                    | Fork (Stem a1, a2) ->
                        m.k <- KStemFirst (a2, m.x) :: m.k;
                        set_eval m a1 m.x;
                        Some m
                    | Fork (Fork (a1, a2), a3) -> (
                        match m.x with
                        | Leaf -> deliver m a1; Some m
                        | Stem u ->
                            set_eval m a2 u;
                            Some m
                        | Fork (u, v) ->
                            m.k <- KForkAfterFirst v :: m.k;
                            set_eval m a3 u;
                            Some m)
                    | _ -> assert false))))

(* [answer] injects the host's answer for a suspended prim and resumes.
   `Done r becomes the application's value; `Error msg becomes the
   canonical error tree (Stem (Cstr.encode msg)) so the calculus keeps
   computing deterministically.  The host-tick bump is what makes any
   enclosing firing dirty under v1. *)
let answer m (r : [ `Done of t | `Error of string ]) =
  match m.pending_ with
  | None -> invalid_arg "Flat.answer: no pending prim"
  | Some _ ->
      m.pending_ <- None;
      (match m.sharing with
       | Some s -> s.host_tick <- s.host_tick + 1
       | None -> ());
      (match r with
       | `Done v -> deliver_checked m v
       | `Error msg -> deliver_checked m (Stem (Tuna.Cstr.encode msg)))

(* -- run --------------------------------------------------------------- *)

(* synchronous driver: run to the next suspension or halt.  Returns the
   machine; if [pending] is set the caller must [answer] and continue. *)
let advance m =
  let rec go () =
    if m.done_ <> None || m.pending_ <> None then ()
    else match step m with None -> () | Some _ -> go ()
  in
  go ();
  m

(* convenience: drive to completion with a synchronous host (the same
   shape the recursive engine exposes). *)
let run ~(host : site:int -> name:string -> args:t -> [ `Done of t | `Error of string ])
    m =
  let rec go () =
    ignore (advance m);
    match m.pending_ with
    | None -> ()
    | Some (site, name, args) -> answer m (host ~site ~name ~args); go ()
  in
  go ();
  Option.value m.done_ ~default:(Prim_eval.Normal (m.value, m.steps))

(* -- the public constructor ------------------------------------------- *)

(* The REFERENCE reducer the accelerator walk confirms compile-time
   partials with: v0, no accelerators, no prim host (a prim aborts the
   confirmation), bounded. *)
exception No_prims

let reference_reduce f args =
  let m = start_core ~fuel:1_000_000 ~size_cap:10_000_000 ~program:f ~args () in
  match run ~host:(fun ~site:_ ~name:_ ~args:_ -> raise No_prims) m with
  | Prim_eval.Normal (t, _) -> Some t
  | _ -> None
  | exception No_prims -> None

(* fast1/fast2 are the v0 counting law plus a pinned accelerator
   registry; they never combine with the distinct-work law *)
let start ?(mode = Canonical) ?trace ?(garden = []) ?(accel : Accel.registry option)
    ~fuel ~size_cap ~program ~args () =
  match (accel, mode) with
  | None, _ -> start_core ~mode ?trace ~garden ~fuel ~size_cap ~program ~args ()
  | Some _, Sharing -> invalid_arg "Flat.start: accelerators run under v0 counting only"
  | Some r, Canonical ->
      let reduce = reference_reduce in
      let st = Accel.start ~reduce r in
      let program = Accel.prepare ~reduce st program in
      let args = List.map (Accel.prepare ~reduce st) args in
      start_core ~mode ?trace ~garden ~accel:st ~fuel ~size_cap ~program ~args ()
