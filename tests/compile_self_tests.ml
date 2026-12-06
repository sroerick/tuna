(* compile_self_tests.ml — tests for scripts/dialect/compile-opt.sabra:
   pure, structurally-recursive tree-to-tree optimizing compiler in Sabra
   with wait / rec-fix and curried-composition Stem(Stem(K f)) unpacking.

   Verifies:
   1. Algebraic S-rules + wait[f, b] folding (incl. Jay's wait[K, K] -> K1 K).
   2. Soundness on data-carrying triages (leaf branch data like label[K]
      preserved untouched; function arms optimized).
   3. Recursive rec-fix loop optimization: unpacks rec-fix (wait[sa-k, b]) and
      curried composition Stem(Stem(K f)), shrinking a recursive parity loop
      from 94 -> 76 nodes and saving 8 v0 steps on EVERY loop iteration.
   4. Deep self-application: compile @ compile == compile traverses inside its
      own 6,529-node rec-fix body (6,763,254 v0 steps) and hits an exact fixed
      point. *)

module F = Tuna_interp.Flat
module T = Tuna.Tree

let read_file path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

let load_stdlib () =
  let acc = ref [] in
  let ic = open_in_bin "../stdlib/v1/trees" in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then
         match String.split_on_char ' ' line with
         | name :: _hash :: tern :: _ ->
             acc := (name, Tuna.Canon.parse tern) :: !acc
         | _ -> ()
     done
   with End_of_file -> close_in ic);
  !acc

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let run ?(fuel = 10_000_000) ?(cap = 2_000_000) prog args =
  let m = F.start ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-40s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let dictionary = load_stdlib () in
  let src = read_file "../scripts/dialect/compile-opt.sabra" in
  let art = Tuna_compiler.Bracket.compile_source ~dictionary src in
  let c0 = art.Tuna_compiler.Bracket.tree in
  Printf.printf "compile-opt.sabra compiled: size=%d hash=%s\n%!"
    (T.size c0) art.Tuna_compiler.Bracket.hash_hex;
  check "compile size = 6537" (T.size c0 = 6537) (Printf.sprintf "size=%d" (T.size c0));

  let parse = Tuna.Canon.parse in
  let enc = Tuna.Canon.encode in

  (* 1. Algebraic S-rules + wait[f, b] folding *)
  let unit_cases =
    [
      ("S(K 10) I -> 10", "21201021100", "10");
      ("S(K I) 10 -> 10", "21202110010", "10");
      ("S(K 0)(K 10) -> K(S 10)", "212002010", "20110");
      ("S(K(S 0))(K 10) -> K(F(0,10))", "2120102010", "202010");
      ("S(K(K 10))(K 110) -> K 10", "2120201020110", "2010");
      ("S(K(K 10)) 0 -> K 10", "212020100", "2010");
      ("S(K(K 10)) 10 -> K 10", "2120201010", "2010");
      ("S(S 0)(K 110) -> I", "211020110", "21100");
      ("nested pipeline -> K 10", "2120211002120212020102011021100", "2010");
      ("triage label[K] preserved", "2211020100", "2211020100");
      ("wait[K, K] -> K1 K (Jay ex_wait)", "2121201110102010", "2010");
      ("wait[I, not] -> not", "2121201121100102022102000", "22102000");
      ("wait[0, 10] -> 110", "212120110102010", "110");
      ("wait[K 10, 110] -> 10", "2121201120101020110", "10");
      ("Stem(Stem(K I)) -> I", "112021100", "21100");
    ]
  in
  List.iter
    (fun (label, inp, want) ->
      match run c0 [ parse inp ] with
      | Some v, st ->
          check label (enc v = want)
            (Printf.sprintf "steps=%d %d->%d nodes" st (String.length inp) (T.size v))
      | None, st -> check label false (Printf.sprintf "no normal form at %d" st))
    unit_cases;

  (* 2. Pipeline speedup + extensional equivalence *)
  let p = parse "21202110021202210200021202110021202210200021100" in
  let p_opt =
    match run c0 [ p ] with
    | Some v, st ->
        check "pipeline shrinks 47 -> 20 nodes" (T.size v = 20)
          (Printf.sprintf "steps=%d size=%d" st (T.size v));
        v
    | None, st -> failwith (Printf.sprintf "pipeline failed at %d" st)
  in
  List.iter
    (fun inp_s ->
      let inp = parse inp_s in
      match (run p [ inp ], run p_opt [ inp ]) with
      | (Some v1, s1), (Some v2, s2) ->
          check ("pipeline equiv on %" ^ inp_s) (v1 = v2 && s1 = 17 && s2 = 5)
            (Printf.sprintf "steps %d -> %d" s1 s2)
      | _ -> check ("pipeline equiv on %" ^ inp_s) false "no normal form")
    [ "0"; "10" ];

  (* 3. Triage soundness: leaf data untouched, arms optimized *)
  let tri = parse "22110212021100212022102000211002120201020110" in
  let tri_opt =
    match run c0 [ tri ] with
    | Some v, st ->
        check "triage shrinks 44 -> 17 nodes" (T.size v = 17)
          (Printf.sprintf "steps=%d size=%d" st (T.size v));
        v
    | None, st -> failwith (Printf.sprintf "triage failed at %d" st)
  in
  List.iter
    (fun (inp_s, s_old, s_new) ->
      let inp = parse inp_s in
      match (run tri [ inp ], run tri_opt [ inp ]) with
      | (Some v1, s1), (Some v2, s2) ->
          check ("triage equiv on %" ^ inp_s) (v1 = v2 && s1 = s_old && s2 = s_new)
            (Printf.sprintf "steps %d -> %d" s1 s2)
      | _ -> check ("triage equiv on %" ^ inp_s) false "no normal form")
    [ ("0", 1, 1); ("10", 10, 2); ("200", 5, 2) ];

  (* 4. Recursive rec-fix loop optimization: unpacks rec-fix & speeds up loop *)
  let parity_src =
    "(rec-fix (lambda (self) (lambda (n)\n\
    \  ((tree-case %0\n\
    \     (lambda (m) (%21202110021202210200021100 (self m)))\n\
    \     (lambda (l) (lambda (r) %0))) n))))"
  in
  let par = (Tuna_compiler.Bracket.compile_source ~dictionary parity_src).Tuna_compiler.Bracket.tree in
  let par_opt =
    match run c0 [ par ] with
    | Some v, st ->
        check "rec-fix parity shrinks 94 -> 76 nodes" (T.size par = 94 && T.size v = 76 && st = 109442)
          (Printf.sprintf "steps=%d %d->%d nodes" st (T.size par) (T.size v));
        v
    | None, st -> failwith (Printf.sprintf "parity_rec failed at %d" st)
  in
  List.iter
    (fun (label, inp_s, s_old, s_new) ->
      let inp = parse inp_s in
      match (run par [ inp ], run par_opt [ inp ]) with
      | (Some v1, s1), (Some v2, s2) ->
          check ("rec-fix parity equiv on " ^ label) (v1 = v2 && s1 = s_old && s2 = s_new)
            (Printf.sprintf "steps %d -> %d" s1 s2)
      | _ -> check ("rec-fix parity equiv on " ^ label) false "no normal form")
    [ ("n=10", "11111111110", 313, 233); ("n=11", "111111111110", 342, 254) ];

  (* 5. Deep self-application: compile @ compile traverses its OWN rec-fix body *)
  (match run ~fuel:10_000_000 c0 [ c0 ] with
   | Some c1, st ->
       check "deep compile @ compile == compile"
         (c1 = c0 && st = 6698098)
         (Printf.sprintf "steps=%d size=%d" st (T.size c1))
   | None, st -> check "deep compile @ compile == compile" false (Printf.sprintf "failed at %d" st));

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all compile @ compile (deep rec-fix) checks passed\n%!"
