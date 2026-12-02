(* overnight W3: a deterministic DIFFERENTIAL FUZZER over the eval modes.

   borg/eval-modes.borg states one law per tier: an accelerator (fast1),
   a plan / compile-time partial (fast2), or a Jay checker native
   (fast3) may answer FASTER, but wherever the v0 reference finishes it
   must answer the SAME TREE.  Each tier already has its own tests; none
   of them diff v0 against ALL THREE modes on the same 1000+ adversarial
   inputs.  This file does exactly that, and nothing else:

   - generators are seeded (Random.State.make [|..|]) and every failure
     prints the case's program/args as canonical ternary plus fuel and
     size_cap, so it reproduces from the message alone;
   - a case counts only when v0 finishes NORMALLY within fuel (the
     narrowed law: fast3 may answer where v0 diverges, so a v0
     non-normal result is a skip, not a failure - but its STATUS is
     compared too, and a v0 size-cap / fast normal mismatch is counted
     separately: the reference's intermediate accumulation is work a
     plan never does, so the cap is a place the tiers could honestly
     disagree);
   - the ANSWER compared is the normal-form hash (sha256 of the canonical
     ternary), never the step count: each mode counts its own steps by
     its own law.  Steps are SUMMED per mode as a speedup statistic.
   - a prim host that logs (and whose answers depend on the call count)
     is used for the prim programs: same answer AND same journal, or the
     case fails.  E3 law (d) allows a native to skip a prim call in work
     the reference discards - so for fast3 a journal mismatch is
     RECORDED separately from an answer mismatch, and the case still
     fails if the answers differ.

   Scale: TUNA_MODEDIFF_N scales the generated case counts (default is
   the committed smoke scale; TUNA_MODEDIFF_N=4 is the overnight sweep).
   No PG, no HTTP, no clock inside evaluation. *)

open Tuna
module T = Tree
module C = Canon
module B = Tuna_compiler.Bracket
module F = Tuna_interp.Flat
module A = Tuna_interp.Accel
module PE = Tuna_interp.Prim_eval

let read_all path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

(* the frozen stdlib dictionary: names resolve as the REPL/server resolve them *)
let dictionary =
  lazy
    (read_all "../stdlib/v1/core.defs"
    |> String.split_on_char '\n'
    |> List.filter_map (fun line ->
           match String.index_opt line ' ' with
           | Some 3 when String.sub line 0 4 = "def " ->
               let rest = String.sub line 4 (String.length line - 4) in
               let sp = String.index rest ' ' in
               Some
                 ( String.sub rest 0 sp,
                   String.sub rest (sp + 1) (String.length rest - sp - 1) )
           | _ -> None)
    |> List.fold_left
         (fun dict (name, src) ->
           (name, (B.compile_source ~dictionary:dict src).B.tree) :: dict)
         [])

let def name =
  match List.assoc_opt name (Lazy.force dictionary) with
  | Some t -> t
  | None -> invalid_arg ("mode_diff: no stdlib def " ^ name)

let compile src = (B.compile_source ~dictionary:(Lazy.force dictionary) src).B.tree

let try_compile src = try Some (compile src) with B.Compile_failed _ -> None

(* -- the modes ---------------------------------------------------------- *)

type mode = V0 | F1 | F2 | F3

let mode_name = function V0 -> "v0" | F1 -> "fast1" | F2 -> "fast2" | F3 -> "fast3"

let modes = [ V0; F1; F2; F3 ]

let accel_of = function
  | V0 -> None
  | F1 -> Some A.fast1
  | F2 -> Some A.fast2
  | F3 -> Some (Option.get (A.registry_of_semantics "fast3"))

(* host families: none (a prim is an error, so a case that needs one
   diverges consistently), and a counting logger *)
type hostspec = No_host | Counting

let no_host ~site:_ ~name:_ ~args:_ = `Error "mode_diff: no prim host"

let host_of = function
  | No_host -> (no_host, fun () -> [])
  | Counting ->
      let log = ref [] in
      let host ~site:_ ~name ~args =
        log := (name ^ ":" ^ C.encode args) :: !log;
        `Done (Cstr.unary (List.length !log mod 3))
      in
      (host, fun () -> List.rev !log)

let status = function
  | PE.Normal _ -> "normal"
  | PE.Loop _ -> "loop"
  | PE.Fuel_exhausted _ -> "fuel"
  | PE.Size_exhausted _ -> "size"
  | PE.Deadline_exceeded _ -> "deadline"

let steps_of = function
  | PE.Normal (_, s) | PE.Loop s | PE.Fuel_exhausted s | PE.Size_exhausted s
  | PE.Deadline_exceeded s ->
      s

(* one run: result, native calls answered, prim journal *)
let run_mode mode ~fuel ~size_cap ~hostspec program args =
  let host, journal = host_of hostspec in
  let m = F.start ?accel:(accel_of mode) ~fuel ~size_cap ~program ~args () in
  let r = F.run ~host m in
  (r, F.accel_calls m, journal ())

(* -- the sweep bookkeeping --------------------------------------------- *)

type sweep = {
  mutable total : int;
  mutable normal : int;  (* cases where v0 finished normally: compared *)
  mutable v0_fuel : int;
  mutable v0_size : int;
  mutable v0_other : int;
  mutable cap_ok : int;  (* v0 size cap, every fast mode capped too *)
  mutable cap_bad : int;  (* v0 size cap, a fast mode answered a wrong STATUS *)
  mutable cap_under : int;
      (* v0 size cap, a fast mode answered Normal within the cap (honest:
         the reference's intermediate accumulator blew the cap, a plan
         never builds it) *)
  mutable natives : int;  (* native answers summed over the fast modes *)
  mutable journal_skips : int;  (* fast3 journal differs, answer same *)
  mutable failures : string list;
  steps : (mode, int * int) Hashtbl.t;  (* mode -> (sum steps, count) *)
}

let sweep () =
  { total = 0;
    normal = 0;
    v0_fuel = 0;
    v0_size = 0;
    v0_other = 0;
    cap_ok = 0;
    cap_bad = 0;
    cap_under = 0;
    natives = 0;
    journal_skips = 0;
    failures = [];
    steps = Hashtbl.create 8 }

let note_steps s mode st =
  let sum, n = try Hashtbl.find s.steps mode with Not_found -> (0, 0) in
  Hashtbl.replace s.steps mode (sum + st, n + 1)

let mean_steps s mode =
  match Hashtbl.find_opt s.steps mode with
  | Some (sum, n) when n > 0 -> float_of_int sum /. float_of_int n
  | _ -> 0.

let fail s msg = s.failures <- msg :: s.failures

let repro ~program ~args ~fuel ~size_cap =
  Printf.sprintf "program=%s args=[%s] fuel=%d size_cap=%d"
    (C.encode program)
    (String.concat " " (List.map C.encode args))
    fuel size_cap

(* compare one case across modes.  [journal] = false for programs with no
   prim (the journal is empty everywhere, so it costs nothing). *)
let check ?(journal = true) s ~label ~fuel ~size_cap ~hostspec program args =
  s.total <- s.total + 1;
  let v0, _, j0 = run_mode V0 ~fuel ~size_cap ~hostspec program args in
  let repro = repro ~program ~args ~fuel ~size_cap in
  match v0 with
  | PE.Normal (t0, st0) ->
      s.normal <- s.normal + 1;
      note_steps s V0 st0;
      let h0 = Hash.hex_of_tree t0 in
      List.iter
        (fun mode ->
          let r, calls, j = run_mode mode ~fuel ~size_cap ~hostspec program args in
          s.natives <- s.natives + calls;
          match r with
          | PE.Normal (t, st) ->
              note_steps s mode st;
              if Hash.hex_of_tree t <> h0 then
                fail s
                  (Printf.sprintf
                     "%s: %s answered a DIFFERENT tree (v0 %s / %s %s); %s"
                     label (mode_name mode) h0 (mode_name mode)
                     (Hash.hex_of_tree t) repro)
              else if journal && j <> j0 then
                if mode = F3 then s.journal_skips <- s.journal_skips + 1
                else
                  fail s
                    (Printf.sprintf
                       "%s: %s answered the same tree but its prim journal differs \
                        (%d vs %d calls); %s"
                       label (mode_name mode) (List.length j) (List.length j0) repro)
          | r ->
              fail s
                (Printf.sprintf "%s: v0 finished, %s answered %s (%d steps); %s"
                   label (mode_name mode) (status r) (steps_of r) repro))
        [ F1; F2; F3 ]
  | PE.Size_exhausted _ ->
      s.v0_size <- s.v0_size + 1;
      List.iter
        (fun mode ->
          let r', _, _ = run_mode mode ~fuel ~size_cap ~hostspec program args in
          match r' with
          | PE.Size_exhausted _ -> s.cap_ok <- s.cap_ok + 1
          | PE.Normal (t, st) ->
              (* the fast tier answered where v0 hit its cap.  EM2/EM5 say
                 the cap is part of the ANSWER, so this is only honest if
                 the tree the native delivered is itself within the cap:
                 a plan never builds the reference's intermediate
                 accumulator.  A delivered tree OVER the cap is a bug in
                 the size-guarded delivery, and fails. *)
              if T.size t > size_cap then begin
                s.cap_bad <- s.cap_bad + 1;
                fail s
                  (Printf.sprintf
                     "%s: v0 hit the size cap %d but %s answered Normal with a \
                      %d-node tree (over the cap, %d steps); %s"
                     label size_cap (mode_name mode) (T.size t) st repro)
              end
              else begin
                s.cap_under <- s.cap_under + 1;
                note_steps s mode st
              end
          | _ -> s.cap_bad <- s.cap_bad + 1)
        [ F1; F2; F3 ]
  | PE.Fuel_exhausted _ ->
      s.v0_fuel <- s.v0_fuel + 1
  | _ -> s.v0_other <- s.v0_other + 1

let report s name =
  Printf.printf
    "%s: %d cases (%d compared on v0 Normal; v0 fuel %d, size %d, other %d); \
     cap: agree %d, fast under cap %d, WRONG status %d; natives fired %d; \
     fast3 journal skips %d\n%!"
    name s.total s.normal s.v0_fuel s.v0_size s.v0_other s.cap_ok s.cap_under
    s.cap_bad s.natives s.journal_skips;
  List.iter (fun m ->
      if mean_steps s m > 0. then
        Printf.printf "  mean steps %-6s %10.1f\n%!" (mode_name m) (mean_steps s m))
    modes;
  if s.failures <> [] then
    Alcotest.failf "%d divergences, first: %s" (List.length s.failures)
      (List.hd (List.rev s.failures))

(* -- generators --------------------------------------------------------- *)

let rng = Random.State.make [| 0x5eed_4d1; 2026 |]
let ri n = Random.State.int rng n
let pick l = List.nth l (ri (List.length l))

let scale = match Sys.getenv_opt "TUNA_MODEDIFF_N" with
  | Some s -> (try max 1 (int_of_string s) with _ -> 1)
  | None -> 1

let rec junk d =
  if d = 0 then T.Leaf
  else
    match ri 4 with
    | 0 -> T.Leaf
    | 1 -> T.Stem (junk (d - 1))
    | 2 -> T.Fork (junk (d - 1), T.Leaf)
    | _ -> T.Fork (junk (d - 1), junk (d - 1))

let list_of xs e = List.fold_right (fun h t -> T.Fork (h, t)) xs e

let alphabet =
  [ "a"; "<"; ">"; "&"; "\""; "'"; " "; "z"; "{"; "}"; "0"; "\xc3\xa9"; "lt" ]

let rand_string () = String.concat "" (List.init (ri 8) (fun _ -> pick alphabet))

let str_tree ?(malformed = false) () =
  let s = Cstr.encode (rand_string ()) in
  if malformed && ri 3 = 0 then T.Fork (junk 2, s) else s

let canonical_int ?(bound = 48) () =
  let n = ri ((2 * bound) + 1) - bound in
  if n < 0 then Int_enc.negative_of_decimal (string_of_int (-n))
  else Int_enc.positive_of_decimal (string_of_int n)

let rec mag_append_false = function
  | T.Leaf -> T.Fork (T.Leaf, T.Leaf)
  | T.Fork (h, tl) -> T.Fork (h, mag_append_false tl)
  | t -> t

let noncanonical_int () =
  match Int_enc.positive_of_decimal (string_of_int (ri 32)) with
  | T.Fork (s, m) -> T.Fork (s, mag_append_false m)
  | t -> t

let int_tree () =
  match ri 6 with
  | 0 -> T.Fork (T.Stem T.Leaf, T.Leaf) (* negative zero *)
  | 1 -> noncanonical_int ()
  | 2 -> junk 3
  | _ -> canonical_int ()

let records () =
  let entry () =
    if ri 5 = 0 then junk 3
    else
      T.Fork
        ( pick [ T.Stem T.Leaf; T.Fork (T.Stem (T.Stem T.Leaf), T.Leaf); junk 2 ],
          T.Fork (junk 2, T.Leaf) )
  in
  list_of (List.init (ri 5) (fun _ -> entry ())) (pick [ T.Leaf; T.Stem T.Leaf ])

let lists ?(elem = fun () -> junk 3) () =
  list_of (List.init (ri 6) (fun _ -> elem ()))
    (pick [ T.Leaf; T.Stem T.Leaf; T.Stem (junk 2); T.Fork (T.Leaf, T.Leaf) ])

let jay_values =
  lazy
    [ A.ji; A.jk; A.jfst; A.jsnd; A.jki; A.jis_leaf;
      A.jlabel T.Leaf; A.jlabel (T.Stem T.Leaf); A.jlabel (T.Stem (T.Stem T.Leaf));
      A.jtri A.jk A.ji A.jk; A.jbt true; A.jbt false ]

let arg_pool () =
  match ri 13 with
  | 0 -> junk (1 + ri 5)
  | 1 -> lists ()
  | 2 -> lists ~elem:(fun () -> junk 2) ()
  | 3 -> str_tree ()
  | 4 -> str_tree ~malformed:true ()
  | 5 -> int_tree ()
  | 6 -> records ()
  | 7 -> pick (Lazy.force jay_values)
  | 8 -> T.Leaf
  | 9 -> T.Fork (T.Leaf, T.Leaf)
  | 10 -> lists ~elem:(fun () -> int_tree ()) ()
  | 11 -> lists ~elem:(fun () -> str_tree ()) ()
  | _ -> lists ~elem:(fun () -> pick (Lazy.force jay_values)) ()

(* a function tree to hand a higher-order native *)
let fns =
  lazy
    [ def "not"; def "is-stem"; def "is-leaf"; def "first"; def "second";
      def "list-reverse"; def "is-zero";
      compile "(lambda (x) (pair x x))";
      compile "(lambda (x) (tree-eq x #1))";
      compile "(lambda (x) x)";
      compile "(lambda (x) (pair %0 x))";
      junk 2; junk 3 ]

(* -- generator A: stdlib trees applied to adversarial arguments -------- *)

(* name, arity, which argument slots carry a FUNCTION *)
let jets =
  [ ("list-append", 2, []); ("list-length", 1, []); ("list-reverse", 1, []);
    ("tree-eq", 2, []); ("html-escape", 1, []); ("int-add", 2, []);
    ("int-sub", 2, []); ("int-mul", 2, []); ("int-cmp", 2, []);
    ("rec-get", 2, []); ("rec-val", 2, []); ("rec-has", 2, []);
    ("list-map", 2, [ 0 ]); ("list-filter", 2, [ 0 ]); ("list-fold", 3, [ 0 ]);
    ("first", 1, []); ("second", 1, []); ("is-stem", 1, []); ("is-leaf", 1, []);
    ("list-eq", 2, []); ("list-ref", 2, []); ("list-index", 2, []);
    ("nat-pred", 1, []); ("bool-and", 2, []); ("bool-or", 2, []); ("bool-xor", 2, []);
    ("if", 3, []); ("todo-item", 4, []); ("tmpl-compile", 1, []);
    ("tmpl-each", 2, [ 0 ]); ("comb-s", 3, []); ("list-tail", 1, []) ]

let jet_case () =
  let name, arity, fn_slots = pick jets in
  let args =
    List.init arity (fun i -> if List.mem i fn_slots then pick (Lazy.force fns) else arg_pool ())
  in
  (name, def name, args)

let sweep_jets n =
  let s = sweep () in
  for _ = 1 to n do
    let name, program, args = jet_case () in
    let fuel = if ri 6 = 0 then 20_000 else 1_000_000 in
    let size_cap = if ri 8 = 0 then 200 + ri 400 else 1_000_000 in
    check ~journal:false s ~label:("jet:" ^ name) ~fuel ~size_cap ~hostspec:No_host
      program args
  done;
  report s "jets"

(* -- generator B: nested stdlib programs, compiled from source --------- *)

let src_ops =
  [ ("list-append", 2, []); ("list-length", 1, []); ("list-reverse", 1, []);
    ("tree-eq", 2, []); ("html-escape", 1, []); ("int-add", 2, []); ("int-sub", 2, []);
    ("int-cmp", 2, []); ("rec-get", 2, []); ("rec-val", 2, []); ("rec-has", 2, []);
    ("first", 1, []); ("second", 1, []); ("is-stem", 1, []); ("is-zero", 1, []);
    ("nat-pred", 1, []); ("bool-and", 2, []); ("bool-or", 2, []); ("bool-xor", 2, []);
    ("list-map", 2, [ 0 ]); ("list-filter", 2, [ 0 ]); ("list-fold", 3, [ 0 ]) ]

let fn_srcs =
  [ "(lambda (x) x)"; "(lambda (x) (pair x x))"; "(lambda (x) (tree-eq x %0))";
    "not"; "is-stem"; "(lambda (x) (pair %0 x))"; "(lambda (x) (list-length x))" ]

let atoms = [ "%0"; "%10"; "#1"; "#2"; "\"ab\""; "[]"; "(%0 %10)"; "[[#1 %0] [#2 %10]]" ]

let rec expr vars depth =
  if depth <= 0 then pick (vars @ atoms)
  else
    match ri 10 with
    | 0 | 1 -> pick (vars @ atoms)
    | 2 -> Printf.sprintf "(%s %s)" (expr vars (depth - 1)) (expr vars (depth - 1))
    | _ ->
        let name, arity, fn_slots = pick src_ops in
        let args =
          List.init arity (fun i ->
              if List.mem i fn_slots then pick fn_srcs else expr vars (depth - 1))
        in
        Printf.sprintf "(%s %s)" name (String.concat " " args)

let nested_program () =
  let k = 1 + ri 2 in
  let vars = List.init k (fun i -> Printf.sprintf "v%d" i) in
  let body = expr vars (1 + ri 2) in
  let src =
    List.fold_right (fun v acc -> Printf.sprintf "(lambda (%s) %s)" v acc) vars body
  in
  match try_compile src with
  | None -> None
  | Some program -> Some (src, program, List.init k (fun _ -> arg_pool ()))

(* a compile-time partial: (op closed-arg) reduced by the compiler, applied
   at run time - the fast2 static-partial path *)
let partial_program () =
  let candidates =
    [ "(list-filter %s)"; "(list-map %s)"; "(list-append %s)"; "(tree-eq %s)";
      "(rec-val %s)"; "(rec-has %s)"; "(list-fold %s)"; "(tmpl-each %s)";
      "(tmpl-compile %s)"; "(int-add %s)"; "(html-escape %s)" ]
  in
  let template = pick candidates in
  let arg = pick (fn_srcs @ [ "%0"; "%10"; "#1"; "[]" ]) in
  let src = Printf.sprintf (Scanf.format_from_string template "%s") arg in
  match try_compile src with
  | None -> None
  | Some program -> Some (src, program, List.init (1 + ri 2) (fun _ -> arg_pool ()))

let sweep_programs n =
  let s = sweep () in
  let tries = ref 0 in
  while s.total < n && !tries < n * 6 do
    incr tries;
    let gen = if ri 4 = 0 then partial_program else nested_program in
    match gen () with
    | None -> ()
    | Some (src, program, args) ->
        let fuel = if ri 7 = 0 then 50_000 else 1_000_000 in
        let size_cap = if ri 10 = 0 then 500 + ri 1500 else 1_000_000 in
        check ~journal:false s ~label:("src:" ^ src) ~fuel ~size_cap
          ~hostspec:No_host program args
  done;
  report s "programs"

(* -- generator C: prim-carrying programs (journal + answer) ------------- *)

let prim_templates =
  [ 1, "(lambda (a) (list-append (prim \"log\" a) %0))";
    2, "(lambda (a) (lambda (b) (list-append (prim \"log\" a) b)))";
    1, "(lambda (a) (list-map (lambda (h) (prim \"log\" h)) a))";
    1, "(lambda (a) (list-filter (lambda (h) (prim \"log\" h)) a))";
    1, "(lambda (a) (list-fold (lambda (h) (lambda (z) (pair (prim \"log\" h) z))) %0 a))";
    2, "(lambda (a) (lambda (b) (tree-eq (prim \"log\" a) b)))";
    2, "(lambda (a) (lambda (b) (tree-eq a (prim \"log\" b))))";
    1, "(lambda (a) (list-reverse (list-append (prim \"log\" a) (prim \"acc\" a))))";
    2, "(lambda (a) (lambda (b) (int-add (prim \"log\" a) b)))";
    1, "(lambda (a) (list-length (prim \"log\" a)))";
    2, "(lambda (a) (lambda (b) (rec-get (prim \"log\" a) b)))";
    1, "(lambda (a) (list-map (lambda (h) (pair (prim \"log\" h) (prim \"acc\" h))) a))";
    2, "(lambda (a) (lambda (b) (list-append (list-map (lambda (h) (prim \"log\" h)) a) b)))";
    1, "(lambda (a) (tmpl-each (tmpl-compile (prim \"log\" a)) %0))" ]

let prim_programs =
  lazy
    (List.filter_map
       (fun (arity, src) ->
         match try_compile src with
         | None -> None
         | Some program -> Some (src, program, arity))
       prim_templates)

let sweep_prims n =
  let s = sweep () in
  let cases = Lazy.force prim_programs in
  for i = 1 to n do
    let src, program, arity = List.nth cases (i mod List.length cases) in
    let args = List.init arity (fun _ -> arg_pool ()) in
    check ~journal:true s ~label:("prim:" ^ src) ~fuel:400_000 ~size_cap:200_000
      ~hostspec:Counting program args
  done;
  report s "prims"

(* -- generator D: Barry Jay's vectors, every mode ----------------------- *)

let jay_dir = "../reference/jay-typing-rules"

let lines file =
  let ic = open_in_bin (Filename.concat jay_dir file) in
  let rec go acc =
    match input_line ic with l -> go (l :: acc) | exception End_of_file -> close_in ic; List.rev acc
  in
  List.filter (fun l -> l <> "") (go [])

let jay_vectors =
  lazy
    (let trees = Hashtbl.create 64 in
     List.iter
       (fun l ->
         let i = String.index l ' ' in
         Hashtbl.replace trees (String.sub l 0 i)
           (C.parse (String.sub l (i + 1) (String.length l - i - 1))))
       (lines "trees");
     List.filter_map
       (fun l ->
         match String.split_on_char ' ' l with
         | [ s; lab; p; a; _ ] ->
             let t k = Hashtbl.find trees k in
             Some
               ( Printf.sprintf "%s_%s" s lab,
                 t p,
                 (if a = "-" then [] else List.map t (String.split_on_char ',' a)) )
         | _ -> None)
       (lines "vectors"))

let sweep_jay n =
  let s = sweep () in
  let vs = Array.of_list (Lazy.force jay_vectors) in
  let total = Array.length vs in
  let start = ri total in
  for i = 0 to n - 1 do
    let name, program, args = vs.((start + (i * 17)) mod total) in
    check ~journal:false s ~label:("jay:" ^ name) ~fuel:3_000_000
      ~size_cap:2_000_000 ~hostspec:No_host program args
  done;
  report s "jay"

(* -- the suite --------------------------------------------------------- *)

let cases =
  [ Alcotest.test_case "jets: stdlib trees on adversarial arguments" `Quick (fun () ->
        sweep_jets (300 * scale));
    Alcotest.test_case "programs: nested and partial stdlib sources" `Quick (fun () ->
        sweep_programs (300 * scale));
    Alcotest.test_case "prims: same answer and same journal" `Quick (fun () ->
        sweep_prims (60 * scale));
    Alcotest.test_case "jay: his vectors under every mode" `Quick (fun () ->
        sweep_jay (min 40 (12 * scale))) ]

let () =
  Alcotest.run "tuna eval modes: differential fuzzer" [ ("fuzz", cases) ]
