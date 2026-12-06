(* Jay's Futamura probe (fut_mix.v, fut_projections.v) on tuna's v0 engine.

   reference/jay-typing-rules/fut-trees holds trees exported by
   export/ExportFutamura.v (transcription only: it imports [tree] and
   [typing], so no paper_ontology .vo is needed).  Provenance: that file,
   derived from Barry Jay's v3.0 development @ ddbab88b.

   WHAT THIS SUITE PROVES.  Every equality below is one Jay proves by
   [vm_compute] / [runp_sound] in fut_mix.v / fut_projections.v; here
   tuna's v0 engine computes it live and the exact v0 step count is
   pinned, so a change in the counting law or in a tree shows up as a
   number, not a diff.

     fur_mix  mix_redex   mix @ S2[K1 K, K1 K] ==> K1 (K1 K)
              mix_wait    mix @ wait[K, K]       ==> K1 K
     fur_proj interp_source_tru  interp @ source @ tru ==> fls
              interp_source_s_fls interp @ source_s @ fls ==> fls
     fur_proj target_s_expr  mix @ (interp @ source_s) ==> target_s_shape
              target_s_tru    target_s @ tru ==> tru
              target_s_fls    target_s @ fls ==> fls
       fur_mix  mix_fixed    mix @ mix ==> mix   (the self-compiling C)

   The THREE FUTAMURA PROJECTIONS are reproduced end to end:

     1st: target_s = mix @ (interp @ source_s) = Jay's 42-node target_s_shape
          target   = mix @ (interp @ source)   (differs from interp @ source;
                     answers fls on tru and fls)
     2nd: compiler = mix @ (mix 'C interp)     (= mix 'C interp;
                     compiler @ source_s = target_s,
                     compiler @ source   = target)
     3rd: cogen    = mix @ (mix 'C c_gen)      (= mix 'C c_gen;
                     cogen @ interp = compiler,
                     (cogen @ interp) @ source_s = target_s,
                     (cogen @ interp) @ source   = target)

   where [f 'C g = S2[K1 f, g] = Fork (Stem (Fork (Leaf, f)), g)]. *)

module F = Tuna_interp.Flat
module T = Tuna.Tree

let lines_path path =
  let ic = open_in_bin path in
  let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> close_in ic; List.rev acc in
  List.filter (fun l -> l <> "" && l.[0] <> '#') (go [])

let fut =
  lazy
    (let h = Hashtbl.create 64 in
     List.iter
       (fun l ->
         let name, rest =
           match String.index_opt l ' ' with
           | Some i -> (String.sub l 0 i, String.sub l (i + 1) (String.length l - i - 1))
           | None -> (l, "")
         in
         if rest <> "" then Hashtbl.replace h name (Tuna.Canon.parse rest))
       (lines_path "../reference/jay-typing-rules/fut-trees");
     h)

let tree id = match Hashtbl.find_opt (Lazy.force fut) id with Some t -> t | None -> failwith ("no tree " ^ id)
let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let failures = ref 0

let run prog args =
  let m = F.start ~fuel:200_000_000_000 ~size_cap:500_000_000 ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n -> (None, n)
  | Tuna_interp.Prim_eval.Fuel_exhausted n -> (None, n)
  | Tuna_interp.Prim_eval.Size_exhausted n -> (None, n)
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

(* one pinned vector: program applied to args must normalise to [want]
   in exactly [steps] v0 steps *)
let vector name prog_id args_id want_id steps =
  let got = run (tree prog_id) (List.map tree args_id) in
  match got with
  | Some v, s ->
      let ok = v = tree want_id && s = steps in
      if not ok then incr failures;
      Printf.printf "  [%s] %-34s steps=%-8d want=%-8d size=%-4d %s\n%!"
        (if ok then "OK" else "FAIL") name s steps (T.size v)
        (if v = tree want_id then "" else "RESULT MISMATCH");
      if not ok then Printf.printf "        got %s\n%!" (Tuna.Canon.encode v)
  | None, s ->
      incr failures;
      Printf.printf "  [FAIL] %-34s NO NORMAL FORM at %d steps\n%!" name s

let () =
  Printf.printf "fut-trees: %d entries\n%!" (Hashtbl.length (Lazy.force fut));
  (* fut_mix.v examples *)
  vector "mix_redex" "mix" [ "ex_redex" ] "ex_redex_out" 1491;
  vector "mix_wait" "mix" [ "ex_wait" ] "ex_wait_out" 3829;
  (* mix is its own fixed point.  With check-total @ mix == true
     (tests/total_compile_tests.ml) this is the ultimate C: a total program
     that compiles by self-application. *)
  vector "mix @ mix = mix" "mix" [ "mix" ] "mix" 146003;
  (* fut_projections.v: the interpreter *)
  vector "interp_source_tru" "interp" [ "source"; "tru" ] "fls" 1722;
  vector "interp_source_fls" "interp" [ "source"; "fls" ] "fls" 1722;
  vector "interp_source_s_fls" "interp" [ "source_s"; "fls" ] "fls" 391;
  (* the FIRST projection, by Jay's definition:
       target_s = mix @ (interp @ source_s)   (mix applied to the VALUE) *)
  let interp_source_s = match fst (run (tree "interp") [ tree "source_s" ]) with
    | Some v -> v | None -> failwith "interp @ source_s: no normal form" in
  let target_s_opt, s = run (tree "mix") [ interp_source_s ] in
  let target_s = match target_s_opt with
    | Some v -> v | None -> failwith "mix @ (interp @ source_s): no normal form" in
  let same_shape = target_s = tree "target_s_shape" in
  if not same_shape then incr failures;
  Printf.printf "  [%s] %-34s steps=%-8d size=%-4d %s\n%!"
    (if same_shape then "OK" else "FAIL") "target_s = Jay's target_s_shape" s (T.size target_s)
    (Tuna.Canon.encode target_s);
  if s <> 246221 then begin
    incr failures;
    Printf.printf "  [FAIL] target_s step count drifted: %d (was 246221)\n%!" s
  end;
  (* the residual applies: 14 v0 steps per call, both inputs *)
  (match run target_s [ tree "tru" ] with
   | Some v, st when v = tree "tru" ->
       Printf.printf "  [%s] target_s @ tru steps=%d\n%!" (if st = 14 then "OK" else "FAIL") st;
       if st <> 14 then incr failures
   | Some v, st ->
       incr failures;
       Printf.printf "  [FAIL] target_s @ tru: steps=%d got %s\n%!" st (Tuna.Canon.encode v)
   | None, st ->
       incr failures;
       Printf.printf "  [FAIL] target_s @ tru: no normal form at %d\n%!" st);
  (match run target_s [ tree "fls" ] with
   | Some v, st when v = tree "fls" ->
       Printf.printf "  [%s] target_s @ fls steps=%d\n%!" (if st = 14 then "OK" else "FAIL") st;
       if st <> 14 then incr failures
   | Some v, st ->
       incr failures;
       Printf.printf "  [FAIL] target_s @ fls: steps=%d got %s\n%!" st (Tuna.Canon.encode v)
   | None, st ->
       incr failures;
       Printf.printf "  [FAIL] target_s @ fls: no normal form at %d\n%!" st);
  (* Helper for checking equality + exact v0 step count *)
  let check_eq name prog args want want_steps =
    match run prog args with
    | Some v, st ->
        let ok = v = want && (want_steps < 0 || st = want_steps) in
        if not ok then incr failures;
        Printf.printf "  [%s] %-34s steps=%-8d want=%-8d size=%-4d %s\n%!"
          (if ok then "OK" else "FAIL") name st want_steps (T.size v)
          (if v = want then "" else "RESULT MISMATCH");
        v
    | None, st ->
        incr failures;
        Printf.printf "  [FAIL] %-34s NO NORMAL FORM at %d steps\n%!" name st;
        T.Leaf
  in

  (* First projection on full [source]: target = mix @ (interp @ source) *)
  let interp_source = match fst (run (tree "interp") [ tree "source" ]) with
    | Some v -> v | None -> failwith "interp @ source: no normal form" in
  let target, target_steps =
    match run (tree "mix") [ interp_source ] with
    | Some v, st -> (v, st)
    | None, _ -> failwith "mix @ (interp @ source): no normal form"
  in
  let target_differs = target <> interp_source in
  let target_ok = target_differs && target_steps = 1563842 in
  if not target_ok then incr failures;
  Printf.printf "  [%s] %-34s steps=%-8d want=%-8d size=%-4d (differs=%b)\n%!"
    (if target_ok then "OK" else "FAIL") "target = mix @ (interp @ source)"
    target_steps 1563842 (T.size target) target_differs;
  ignore (check_eq "target @ tru" target [ tree "tru" ] (tree "fls") 55);
  ignore (check_eq "target @ fls" target [ tree "fls" ] (tree "fls") 55);

  (* Jay's composition combinator: f 'C g = S2[K1 f, g] = Fork (Stem (Fork (Leaf, f)), g) *)
  let compose f g = T.Fork (T.Stem (T.Fork (T.Leaf, f)), g) in

  (* Second projection: compiler = mix @ (mix 'C interp) *)
  let mix_c_interp = compose (tree "mix") (tree "interp") in
  let compiler = check_eq "compiler = mix @ (mix 'C interp)" (tree "mix") [ mix_c_interp ] mix_c_interp 229252 in
  ignore (check_eq "compiler @ source_s = target_s" compiler [ tree "source_s" ] target_s 246326);
  ignore (check_eq "compiler @ source = target" compiler [ tree "source" ] target 1563971);

  (* Third projection: cogen = mix @ (mix 'C c_gen) *)
  let mix_c_cgen = compose (tree "mix") (tree "c_gen") in
  let cogen = check_eq "cogen = mix @ (mix 'C c_gen)" (tree "mix") [ mix_c_cgen ] mix_c_cgen 290552 in
  let compiler_from_cogen = check_eq "cogen @ interp = compiler" cogen [ tree "interp" ] compiler 229254 in
  ignore (check_eq "(cogen @ interp) @ source_s" compiler_from_cogen [ tree "source_s" ] target_s 246326);
  ignore (check_eq "(cogen @ interp) @ source" compiler_from_cogen [ tree "source" ] target 1563971);

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all Futamura projections (1st, 2nd, 3rd) agree with Jay's stated results\n%!"
