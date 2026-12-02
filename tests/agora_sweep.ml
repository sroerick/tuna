(* Agora-style exhaustive sweep (Wave3 H5 / Overnight W2).

   The agora claim u.agora.claim.2026-10-27.*.theorem15-exhaustive
   quantifies over "all 10,879 tree-calculus trees of <= 7 nodes".  This
   program settles what that number counts and then runs Jay's own
   is_concrete over every one of them.

   SIZE METRIC (measured, not assumed).  Two metrics exist and they are
   not the same class:

   - tuna's Tree.size counts every node, Leaf = 1: 1,1,2,4,9,21,51 for
     sizes 1..7 (89 trees in all).
   - 10,879 is the cumulant of the large Schroeder numbers
     a(0..7) = 1,2,6,22,90,394,1806,8558 -- i.e. plane trees with at most
     7 INTERNAL nodes (each internal node of arity 1 or 2, so the chain
     Sm^n Lf has ONE internal node and any number of leaves).

   So the sweep enumerates both: by internal-node count n = 0..7 (the
   10,879 of the claim) and by all-node size, and reports both censuses.

   WHAT IT CHECKS, over the whole class (no sampling of the census):

   1. CENSUS   -- per internal-node class and per all-node size: total,
      concrete, non-concrete under Jay's own is_concrete program on the
      v0 engine.  K = Stem Leaf, KI = Fork (Leaf, Stem Leaf); ANY other
      answer is an anomaly and fails the run.
   2. INDEPENDENT PREDICATE -- concreteb (a local re-implementation of
      tree.v's concreteb, the one fast3's native uses) must agree with
      his program on EVERY tree.
   3. FORGED LABELS -- non-concreteness is exactly "contains a subterm
      Fork (Stem (Stem Leaf), Fork (Leaf, n))" = his label[n] = S2[K, K1 n].
      The sweep counts, for every n, how many trees contain that label,
      and checks #{non-concrete} = #(trees containing >= 1 forged label).
   4. SMALLEST WITNESSES -- least size of a non-concrete tree and every
      non-concrete tree at that size, as ternaries.
   5. FAST3 DIFFERENTIAL -- the same program under run semantics fast3
      (his checker's native) must give the same K/KI on every tree, and
      the native must actually have fired (a silent v0 fallback would
      agree trivially).
   6. PAIR DIFFERENTIAL -- 500 deterministic pseudo-random pairs (t,u)
      from the class: his `equal` (@t u) and his tp[O] are run under v0
      and fast3 and must agree wherever v0 finishes.
   7. CLOSURE (exhaustive, not a probe) -- is the concrete class closed
      under application?  Triage has a 0-step wrapper case
      apply (Stem u) b = Fork (u, b); with u = 'K and b = 'K1 n that
      forges label[n] in ZERO firings.  The sweep runs EVERY pair from
      all classes with <= 4 internal nodes (121 * 121 = 14,641 pairs),
      counts concrete@concrete -> non-concrete counterexamples, and
      prints the least one.

   Exit 0 only if every law holds.  Prints the exact census tables. *)

module F = Tuna_interp.Flat
module A = Tuna_interp.Accel
module T = Tuna.Tree

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

(* -- enumeration ------------------------------------------------------ *)

(* plane trees with exactly n internal nodes; a leaf is the only tree
   with 0 internal nodes.  Each class is built from smaller classes, so
   the whole family costs the class size, not a search. *)
let classes : T.t array array =
  let c = Array.make 8 [||] in
  c.(0) <- [| T.Leaf |];
  for n = 1 to 7 do
    let acc = ref [] in
    Array.iter (fun t -> acc := T.Stem t :: !acc) c.(n - 1);
    for i = 0 to n - 1 do
      Array.iter
        (fun a -> Array.iter (fun b -> acc := T.Fork (a, b) :: !acc) c.(n - 1 - i))
        c.(i)
    done;
    c.(n) <- Array.of_list !acc
  done;
  c

let all : T.t list =
  let l = ref [] in
  for n = 0 to 7 do
    Array.iter (fun t -> l := t :: !l) classes.(n)
  done;
  List.rev !l

(* -- Jay's is_concrete, as a program on the v0 engine ---------------- *)

let is_concrete_prog = A.jay_tree "is_concrete"
let fast3 = Option.get (A.registry_of_semantics "fast3")
let fuel = 2_000_000_000
let size_cap = 500_000_000

(* K = 'K = Stem Leaf (10).  KI = 'KI = 'K1 'I = Fork (Leaf, 'I) with
   'I = Fork (Stem (Stem Leaf), Stem Leaf)  (accel.ml: jki = Fork (Leaf, ji),
   ji = Fork (Stem (Stem Leaf), Stem Leaf)).  Ternary 20211010.
   NOTE: 2010 is NOT 'KI -- 2010 = Fork (Leaf, Stem Leaf) = 'K1 'K. *)
let jki_shape = T.Fork (T.Leaf, T.Fork (T.Stem (T.Stem T.Leaf), T.Stem T.Leaf))

let verdict_of t =
  if t = T.Stem T.Leaf then `K else if t = jki_shape then `KI else `Other (Tuna.Canon.to_string t)

let run ?accel ?(fuel = fuel) p args =
  let m = F.start ?accel ~fuel ~size_cap ~program:p ~args () in
  let r = F.run ~host m in
  (r, F.accel_calls m)

let jay_verdict t =
  match run is_concrete_prog [ t ] with
  | Tuna_interp.Prim_eval.Normal (v, steps), _ -> (verdict_of v, steps)
  | _ -> (`Exhausted, -1)

(* -- the independent predicate (tree.v concreteb) --------------------- *)

let rec concreteb = function
  | T.Leaf -> true
  | T.Stem u -> concreteb u
  | T.Fork (T.Stem (T.Stem T.Leaf), T.Fork (T.Leaf, _)) -> false
  | T.Fork (u, v) -> concreteb u && concreteb v

(* every forged label payload appearing anywhere in t *)
let rec forged = function
  | T.Leaf -> []
  | T.Stem u -> forged u
  | T.Fork (T.Stem (T.Stem T.Leaf), T.Fork (T.Leaf, n)) -> n :: forged n
  | T.Fork (u, v) -> forged u @ forged v

(* -- report ----------------------------------------------------------- *)

let failures = ref 0

let fail fmt = Printf.ksprintf (fun s -> incr failures; print_endline ("  FAIL " ^ s)) fmt

let () =
  let total = List.length all in
  Printf.printf
    "=== Agora exhaustive sweep: plane trees with <= 7 internal nodes ===\n\
     enumerated %d trees (large Schroeder a(0..7) = 1,2,6,22,90,394,1806,8558;\n\
     cumulant 10,879 including the bare leaf, 10,878 without it)\n\n" total;
  if total <> 10_879 then fail "enumeration produced %d trees, expected 10,879" total;

  (* exhaustiveness: the enumeration is injective (distinct trees) and
     every class size matches the closed form *)
  let seen = Hashtbl.create (2 * total) in
  let distinct = ref 0 in
  List.iter
    (fun t ->
      let h = Tuna.Hash.hex_of_tree t in
      if not (Hashtbl.mem seen h) then (Hashtbl.replace seen h (); incr distinct))
    all;
  if !distinct <> total then fail "enumeration has %d duplicates (%d distinct)" (total - !distinct) total;
  let schroeder = [| 1; 2; 6; 22; 90; 394; 1806; 8558 |] in
  for n = 0 to 7 do
    if Array.length classes.(n) <> schroeder.(n) then
      fail "internal-node class %d has %d trees, closed form says %d" n
        (Array.length classes.(n)) schroeder.(n)
  done;

  (* 1+2+5: per internal-node class *)
  Printf.printf "%-6s %7s %7s %7s %7s %10s %8s\n" "intn" "total" "concrete" "nonconc"
    "size<=7" "v0steps" "native";
  let grand_total = ref 0 and grand_conc = ref 0 and grand_steps = ref 0 in
  for n = 0 to 7 do
    let ts = classes.(n) in
    let conc = ref 0 and bad = ref 0 and steps = ref 0 and small = ref 0 and nat = ref 0 in
    Array.iter
      (fun t ->
        let v, s = jay_verdict t in
        if s > 0 then steps := !steps + s;
        (match v with
         | `K -> incr conc
         | `KI -> ()
         | `Other o ->
             incr bad;
             fail "ANOMALY: his program answered %s (not K or KI) on %s" o
               (Tuna.Canon.to_string t)
         | `Exhausted ->
             incr bad;
             fail "ANOMALY: his program ran out of budget on %s" (Tuna.Canon.to_string t));
        if T.size t <= 7 then incr small;
        (* independent predicate must agree, every tree *)
        if (v = `K) <> concreteb t then
          fail "internal-class %d: his program says %s, concreteb says %b on %s" n
            (match v with `K -> "K" | `KI -> "KI" | `Other s -> "other " ^ s | `Exhausted -> "exhausted")
            (concreteb t) (Tuna.Canon.to_string t);
        (* 5. fast3 must answer the same, with the native firing *)
        let f3, calls = run ~accel:fast3 is_concrete_prog [ t ] in
        if calls > 0 then incr nat;
        match (f3, v) with
        | Tuna_interp.Prim_eval.Normal (v3, _), _ when verdict_of v3 = v ->
            if calls = 0 then fail "fast3 did not fire the native on %s" (Tuna.Canon.to_string t)
        | _ -> fail "fast3 disagrees with v0 on %s" (Tuna.Canon.to_string t))
      ts;
    Printf.printf "%-6d %7d %7d %7d %7d %10d %8d\n" n (Array.length ts) !conc
      (Array.length ts - !conc) !small !steps !nat;
    grand_total := !grand_total + Array.length ts;
    grand_conc := !grand_conc + !conc;
    grand_steps := !grand_steps + !steps
  done;
  Printf.printf "%-6s %7d %7d %7d %7s %10d\n\n" "tot" !grand_total !grand_conc
    (!grand_total - !grand_conc) "-" !grand_steps;

  (* census by tuna's own size metric, same class *)
  Printf.printf "%-6s %7s %7s %7s\n" "size" "total" "concrete" "nonconc";
  let sz_total = Array.make 16 0 and sz_non = Array.make 16 0 in
  List.iter
    (fun t ->
      let s = T.size t in
      if s < 16 then begin
        sz_total.(s) <- sz_total.(s) + 1;
        if not (concreteb t) then sz_non.(s) <- sz_non.(s) + 1
      end)
    all;
  for s = 1 to 15 do
    if sz_total.(s) > 0 then
      Printf.printf "%-6d %7d %7d %7d\n" s sz_total.(s) (sz_total.(s) - sz_non.(s)) sz_non.(s)
  done;
  let s7 = ref 0 in
  for s = 1 to 7 do s7 := !s7 + sz_total.(s) done;
  Printf.printf "%-6s %7d\n\n" "<=7" !s7;

  (* THE CARD ASKS LITERALLY FOR SIZES 1..7.  Pin the measured census so a
     drift in Tree.size, concreteb or the enumeration fails loudly.  By
     all-node size <= 7 there are 89 trees and exactly ONE non-concrete
     tree, the size-7 minimal forgery 2110200. *)
  List.iter
    (fun (s, tot, conc) ->
      if sz_total.(s) <> tot || sz_total.(s) - sz_non.(s) <> conc then
        fail "size %d census drift: got %d total/%d concrete, pinned %d/%d" s sz_total.(s)
          (sz_total.(s) - sz_non.(s)) tot conc)
    [ (1, 1, 1); (2, 1, 1); (3, 2, 2); (4, 4, 4); (5, 9, 9); (6, 21, 21); (7, 51, 50) ];
  if !s7 <> 89 then fail "size<=7 total %d, pinned 89 (1,1,2,4,9,21,51)" !s7;
  if !grand_total <> 10_879 || !grand_conc <> 10_719 then
    fail "internal-node census drift: %d total / %d concrete, pinned 10,879 / 10,719"
      !grand_total !grand_conc;
  if !grand_total - !grand_conc <> 160 then
    fail "non-concrete total %d, pinned 160" (!grand_total - !grand_conc);
  if sz_non.(14) <> 0 || sz_non.(15) <> 0 then
    fail "sizes 14/15 must be fully concrete, got %d/%d non-concrete" sz_non.(14) sz_non.(15);
  Printf.printf
    "Pinned: 10,879 trees = cumulant of their internal-node counts; but only 89 have \
     all-node size <= 7,\nand exactly 1 of those (2110200, size 7) is non-concrete.  \
     Non-concreteness under the\nall-node metric peaks at size 12 (60 of 2,772) and is \
     ZERO at sizes 14 and 15: the fullest\ntrees cannot contain a forged label shape.\n\n";

  (* 3: forged labels *)
  let label_hits = Array.make 8 0 in
  let containing = ref 0 in
  let nonconc = ref 0 in
  List.iter
    (fun t ->
      if not (concreteb t) then begin
        incr nonconc;
        let ls = List.sort_uniq compare (forged t) in
        if ls <> [] then incr containing;
        List.iter
          (fun n ->
            let s = T.size n in
            if s < 8 then label_hits.(s) <- label_hits.(s) + 1)
          ls
      end)
    all;
  Printf.printf "non-concrete %d = trees containing >= 1 forged label %d (payload sizes: "
    !nonconc !containing;
  for s = 0 to 7 do
    if label_hits.(s) > 0 then Printf.printf "size%d:%d " s label_hits.(s)
  done;
  print_string ")\n";
  if !nonconc <> !containing then
    fail "non-concrete count %d differs from trees containing a forged label %d" !nonconc
      !containing;

  (* 4: smallest witnesses *)
  let smallest =
    List.fold_left (fun acc t -> if concreteb t then acc else min acc (T.size t)) max_int all
  in
  Printf.printf "smallest non-concrete tree (all-node size): %d\n" smallest;
  List.iter
    (fun t ->
      if T.size t = smallest && not (concreteb t) then
        Printf.printf "  %s\n" (Tuna.Canon.to_string t))
    all;
  let smallest_intn =
    let rec go n =
      if n > 7 then max_int
      else if Array.exists (fun t -> not (concreteb t)) classes.(n) then n
      else go (n + 1)
    in
    go 0
  in
  Printf.printf "smallest non-concrete tree (internal-node count): %d internal node(s); \
                witnesses in that class:\n" smallest_intn;
  List.iter
    (fun t ->
      if not (concreteb t) then
        Printf.printf "  %s  (size %d)\n" (Tuna.Canon.to_string t) (T.size t))
    (Array.to_list classes.(smallest_intn));
  print_newline ();

  (* 6: deterministic pair differential.  A pair sample from the class
     (not from a wider universe): his `equal` and his tp[O] over the pair. *)
  let rng = Random.State.make [| 0xa9_0a; 0x10879 |] in
  let arr = Array.of_list all in
  let pick () = arr.(Random.State.int rng (Array.length arr)) in
  let equal = A.jay_tree "equal" in
  let compared = ref 0 and pairs = 500 in
  for _ = 1 to pairs do
    let p = pick () and q = pick () in
    match run equal [ p; q ] with
    | Tuna_interp.Prim_eval.Normal (want, _), _ -> (
        let got, calls = run ~accel:fast3 equal [ p; q ] in
        match got with
        | Tuna_interp.Prim_eval.Normal (g, _) ->
            if g <> want then fail "equal pair disagrees (fast3 vs v0)";
            if calls = 0 then fail "equal pair: fast3 native did not fire";
            incr compared
        | _ -> fail "equal pair: v0 finished, fast3 did not")
    | _ -> ()
  done;
  Printf.printf "pair differential (equal): %d of %d pairs compared, fast3 = v0 on all\n"
    !compared pairs;
  if !compared <> pairs then
    fail "only %d of %d equal-pairs reached the comparison" !compared pairs;

  let ontologies =
    (* his tp/infer ontologies, from the vendored vectors: any program the
       tp skeleton fits with one parameter.  dune exec runs us from
       _build/default/tests, so walk up to the source root first. *)
    let rec upward d n =
      if Sys.file_exists (Filename.concat d "reference/jay-typing-rules/trees") then d
      else if n = 0 then failwith "agora_sweep: cannot locate reference/jay-typing-rules/trees"
      else upward (Filename.concat d "..") (n - 1)
    in
    let dir = Filename.concat (upward "." 6) "reference/jay-typing-rules" in
    let read_file p =
      let ic = open_in_bin (Filename.concat dir p) in
      let s = really_input_string ic (in_channel_length ic) in
      close_in ic;
      s
    in
    let tbl = Hashtbl.create 128 in
    String.split_on_char '\n' (read_file "trees")
    |> List.iter (fun l ->
           match String.split_on_char ' ' l with
           | [ id; tern ] -> Hashtbl.replace tbl id (Tuna.Canon.parse tern)
           | _ -> ());
    let tp_skel = Option.get (A.family_skel (List.find (fun f -> f.A.fname = "tp") fast3.A.families)) in
    let acc = ref [] in
    String.split_on_char '\n' (read_file "vectors")
    |> List.iter (fun l ->
           match String.split_on_char ' ' l with
           | [ _; _; p; _; _ ] -> (
               match Hashtbl.find_opt tbl p with
               | None -> fail "vectors cite unknown tree id %s" p
               | Some t -> (
                   match A.fit tp_skel t 1 with
                   | Some [ o ] -> if not (List.mem o !acc) then acc := o :: !acc
                   | _ -> ()))
           | _ -> ());
    List.rev !acc
  in
  let tp_skel = Option.get (A.family_skel (List.find (fun f -> f.A.fname = "tp") fast3.A.families)) in
  (match ontologies with
   | [] -> fail "no tp ontology found in the vendored vectors"
   | o :: _ ->
       let tp = A.instantiate tp_skel [| o |] in
       let cmp = ref 0 and finished = ref 0 in
       for _ = 1 to 200 do
         let x = pick () and y = pick () in
         incr finished;
         match run ~fuel:20_000_000 tp [ x; y ] with
         | Tuna_interp.Prim_eval.Normal (want, _), _ -> (
             let got, calls = run ~accel:fast3 ~fuel:20_000_000 tp [ x; y ] in
             match got with
             | Tuna_interp.Prim_eval.Normal (g, _) ->
                 if g <> want then
                   fail "tp[O] pair disagrees: %s @ (%s) (%s)" (Tuna.Canon.to_string tp)
                     (Tuna.Canon.to_string x) (Tuna.Canon.to_string y);
                 if calls = 0 then fail "tp[O] pair: fast3 native did not fire";
                 incr cmp
             | _ -> fail "tp[O] pair: v0 finished, fast3 did not")
         | _ -> ()
       done;
       Printf.printf "pair differential (tp[O]): %d of %d pairs compared (v0 finished)\n" !cmp
         !finished);

  (* 7. CLOSURE, the question TY1's acceptance quietly assumes: is the set
     of concrete trees closed under application?  NO.  Triage has a wrapper
     case apply (Stem u) b = Fork (u, b) that fires no step at all, and it
     can put a concrete u next to a concrete b in exactly the shape Jay's
     own check calls a forged label:

       u = Stem (Stem Leaf)   ( = 'K, 3 nodes, concrete)
       b = Fork (Leaf, n)     ( = 'K1 n, 5 nodes, concrete)
       apply (Stem u) b = Fork (Stem (Stem Leaf), Fork (Leaf, n))
                        = label[n], NON-concrete, in ZERO firings.

     This is the sharpest form of TY-F4: the five non-concrete v1 rows are
     not unlucky, they are instances of a general failure of closure under
     application.  Concreteness is a whole-term property, and it is NOT
     preserved by step or by application; any stdlib v2 must check it at
     the boundary, not assume it of every intermediate.

     Exhaustive here, not four hand probes: every pair from the classes
     with <= 4 internal nodes (121 trees, 14,641 ordered pairs).

     THE F17 LINK.  FINDINGS F17 records mag-cmp-fn's offending data
     constant as exactly label['K] = Fork(Stem(Stem Leaf),
     Fork(Leaf, Stem Leaf)) = ternary 21102010 (payload n = Stem Leaf).
     That tree is itself a 0-step application of two CONCRETE trees:
       1110 (Stem^3 Lf, concrete)  @  2010 (K1 K, concrete)
         wrapper apply (Stem u) b = Fork(u, b) with u = Stem(Stem Leaf)
       ->  Fork(Stem(Stem Leaf), Fork(Leaf, Stem Leaf)) = 21102010, 0 steps.
     So the five non-concrete v1 rows are not a fluke of constant folding;
     they are the canonical instance of a general failure of closure.  The
     block below asserts this exact equality, tying TY-F4 to the sweep. *)
  let is_label = function
    | T.Fork (T.Stem (T.Stem T.Leaf), T.Fork (T.Leaf, _)) -> true
    | _ -> false
  in
  let closure_pool =
    let l = ref [] in
    for n = 0 to 4 do
      Array.iter (fun t -> l := t :: !l) classes.(n)
    done;
    Array.of_list !l
  in
  let n_pool = Array.length closure_pool in
  let cex = ref 0 and cex_zero = ref 0 and cex_label = ref 0 in
  let least = ref None and finished_pairs = ref 0 and exhausted_pairs = ref 0 in
  Array.iter
    (fun p ->
      Array.iter
        (fun a ->
          match run ~fuel:1_000_000 p [ a ] with
          | Tuna_interp.Prim_eval.Normal (r, steps), _ ->
              incr finished_pairs;
              if concreteb p && concreteb a && not (concreteb r) then begin
                incr cex;
                if steps = 0 then incr cex_zero;
                if is_label r then incr cex_label;
                let sz = T.size p + T.size a in
                (match !least with
                 | Some (bsz, _, _, _, _, _) when bsz <= sz -> ()
                 | _ -> least := Some (sz, p, a, r, steps, Tuna.Canon.to_string r))
              end
          | _ -> incr exhausted_pairs)
        closure_pool)
    closure_pool;
  Printf.printf
    "closure sweep (exhaustive, %d * %d = %d ordered pairs, all classes <= 4 internal nodes):\n"
    n_pool n_pool (n_pool * n_pool);
  Printf.printf "  finished %d, budget-exhausted %d\n" !finished_pairs !exhausted_pairs;
  Printf.printf
    "  concrete @ concrete -> non-concrete: %d counterexamples (%d in 0 firings, %d a \
     forged label shape)\n"
    !cex !cex_zero !cex_label;
  (match !least with
   | Some (sz, p, a, r, steps, rs) ->
       Printf.printf "  least counterexample (size p + size a = %d): (%s) @ (%s) -> %s in %d \
                      step(s)\n"
         sz (Tuna.Canon.to_string p) (Tuna.Canon.to_string a) rs steps;
       if not (is_label r) then fail "least closure counterexample is not a label shape"
   | None -> fail "closure sweep found no counterexample - the closure claim needs re-checking");

  (* F17 tie-in, asserted: 1110 @ 2010 -> 21102010 in 0 steps, and that
     result is exactly FINDINGS F17's mag-cmp-fn offending subtree. *)
  let f17 =
    (* mag-cmp-fn's offending constant, byte-for-byte from FINDINGS F17:
       Fork(Stem(Stem Leaf), Fork(Leaf, Stem Leaf)) *)
    T.Fork (T.Stem (T.Stem T.Leaf), T.Fork (T.Leaf, T.Stem T.Leaf))
  in
  (match run ~fuel:1_000_000 (T.Stem (T.Stem (T.Stem T.Leaf))) [ T.Fork (T.Leaf, T.Stem T.Leaf) ] with
   | Tuna_interp.Prim_eval.Normal (r, steps), _ ->
       Printf.printf "  F17 forgery reproduced: (1110) @ (2010) -> %s in %d step(s); equals the \
                      recorded mag-cmp-fn constant: %b; concrete: %b\n"
         (Tuna.Canon.to_string r) steps (r = f17) (concreteb r);
       if r <> f17 then fail "F17 reproduction mismatch: got %s, F17 constant is %s"
                        (Tuna.Canon.to_string r) (Tuna.Canon.to_string f17);
       if steps <> 0 then fail "F17 reproduction took %d steps, expected 0" steps;
       if concreteb r then fail "F17 reproduction is concrete, expected non-concrete"
   | _ -> fail "F17 reproduction did not finish");
  if !cex = 0 then fail "expected at least one concrete@concrete -> non-concrete counterexample"
  else if !cex_zero = 0 then fail "expected at least one 0-firing forgery"
  else
    Printf.printf
      "  VERDICT: concreteness is NOT closed under application - %d of %d finished \
       concrete@concrete pairs\n           produced a non-concrete result, %d of them in 0 \
       firings.\n"
      !cex !finished_pairs !cex_zero;

  print_newline ();
  if !failures = 0 then print_endline "SWEEP OK: every law held on the whole class"
  else Printf.printf "SWEEP FAILED: %d failure(s)\n" !failures;
  exit (if !failures = 0 then 0 else 1)
