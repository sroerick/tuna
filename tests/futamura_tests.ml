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

   The FIRST PROJECTION is the one reproduced end to end: mix @
   (interp @ source_s) is a 42-node residual that must be EXACTLY Jay's
   [target_s_shape] (his Example, 'S2['S2['KI '* 'K, 'K1 'KI], 'K1 'K]).

   NOT asserted here (measured, not yet reproduced): the 2nd/3rd
   projections (compiler = mix @ (mix 'C interp), cogen) normalise on v0
   (188,935 and 146,572 steps) and are extensionally stable, but the
   residual of `compiler @ source_s` did not equal target_s, so the 'C
   composition encoding needs checking before those are pinned.  See the
   spike receipt for the measurement. *)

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
  (* fut_projections.v: the interpreter *)
  vector "interp_source_tru" "interp" [ "source"; "tru" ] "fls" 1722;
  vector "interp_source_fls" "interp" [ "source"; "fls" ] "fls" 1722;
  vector "interp_source_s_fls" "interp" [ "source_s"; "fls" ] "fls" 391;
  (* the FIRST projection, by Jay's definition:
       target_s = mix @ (interp @ source_s)   (mix applied to the VALUE) *)
  let interp_source_s = match fst (run (tree "interp") [ tree "source_s" ]) with
    | Some v -> v | None -> failwith "interp @ source_s: no normal form" in
  let target_s = match fst (run (tree "mix") [ interp_source_s ]) with
    | Some v -> v | None -> failwith "mix @ (interp @ source_s): no normal form" in
  let s = snd (run (tree "mix") [ interp_source_s ]) in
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
  (* measured, not asserted: the 2nd/3rd projection normalise and their
     residuals stay stable. *)
  let compose f g = T.Fork (T.Fork (T.Leaf, f), g) in
  (match fst (run (tree "mix") [ compose (tree "mix") (tree "interp") ]) with
   | Some compiler ->
       Printf.printf "  (info) compiler = mix @ (mix 'C interp): size=%d\n%!" (T.size compiler)
   | None -> ());
  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all Futamura vectors agree with Jay's stated results\n%!"
