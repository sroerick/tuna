(* total_compile_tests.ml — tests for the pure tree-para total subset:
     scripts/dialect/para-run.sabra       (sanctioned paramorphism combinator)
     scripts/dialect/eq-para.sabra        (total structural equality)
     scripts/dialect/check-total.sabra    (self-certifying totality checker)
     scripts/dialect/compile-total.sabra  (total tree-to-tree optimizing compiler)

   Verifies:
   1. check-total rejects raw sa-k (rec-fix), raw self_apply (S I I), and
      raw rec-fix stdlib functions (nat-sum).
   2. check-total accepts para-run, eq-para, ITSELF (check-total @ check-total
      ==> true), AND compile-total (check-total @ compile-total ==> true).
   3. compile-total preserves triage data, folds wait[K, K] -> K1 K, optimizes
      inside a live rec-fix loop (parity_rec 94 -> 76 nodes, saving 8 v0 steps
      per loop iteration), and hits an exact self-application fixed point
      (compile-total @ compile-total == compile-total). *)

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

let load_fut_trees () =
  let acc = ref [] in
  let ic = open_in_bin "../reference/jay-typing-rules/fut-trees" in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then
         match String.split_on_char ' ' line with
         | name :: tern :: _ -> acc := (name, Tuna.Canon.parse tern) :: !acc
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
  Printf.printf "  [%s] %-42s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let compile dict path =
    let src = read_file path in
    Tuna_compiler.Bracket.compile_source ~dictionary:dict src
  in

  let pr_art = compile stdlib "../scripts/dialect/para-run.sabra" in
  let pr = pr_art.tree in
  let dict1 = ("para-run", pr) :: stdlib in
  let eq_art = compile dict1 "../scripts/dialect/eq-para.sabra" in
  let eq = eq_art.tree in
  let dict2 = ("eq-para", eq) :: dict1 in
  let chk_art = compile dict2 "../scripts/dialect/check-total.sabra" in
  let chk = chk_art.tree in
  let cmp_art = compile dict1 "../scripts/dialect/compile-total.sabra" in
  let cmp = cmp_art.tree in

  Printf.printf "para-run=%dn (%s)\neq-para=%dn (%s)\ncheck-total=%dn (%s)\ncompile-total=%dn (%s)\n%!"
    (T.size pr) pr_art.hash_hex (T.size eq) eq_art.hash_hex
    (T.size chk) chk_art.hash_hex (T.size cmp) cmp_art.hash_hex;

  let parse = Tuna.Canon.parse in
  let enc = Tuna.Canon.encode in
  let tru = parse "10" in
  let fls = parse "0" in

  (* 1. Totality checker tests *)
  let nat_sum = List.assoc "nat-sum" stdlib in
  let chk_cases =
    [
      ("check-total @ Leaf == true", parse "0", tru, 180);
      ("check-total @ sa-k == false", parse "212110010", fls, 1034);
      ("check-total @ self_apply == false", parse "212110021100", fls, 1065);
      ("check-total @ nat-sum (rec-fix) == false", nat_sum, fls, 4006);
      ("check-total @ para-run == true", pr, tru, 68614);
      ("check-total @ eq-para == true", eq, tru, 231521);
      ("check-total @ check-total == true", chk, tru, 1103318);
      ("check-total @ compile-total == true", cmp, tru, 2418360);
    ]
  in
  List.iter
    (fun (label, inp, want, want_steps) ->
      match run ~fuel:5_000_000 chk [ inp ] with
      | Some v, st ->
          check label (v = want && st = want_steps)
            (Printf.sprintf "steps=%d want=%d res=%s" st want_steps (enc v))
      | None, st -> check label false (Printf.sprintf "no normal form at %d" st))
    chk_cases;

  (* 1b. Jay's Futamura programs are Z-defined, but their trees carry neither
     sa-k nor self_apply, so check-total accepts them.  Step counts pinned
     from the measured run, not assumed. *)
  let fut = load_fut_trees () in
  let get_fut name = List.assoc name fut in
  List.iter
    (fun (name, want_steps) ->
      let label = "check-total @ " ^ name ^ " == true" in
      match run ~fuel:20_000_000 chk [ get_fut name ] with
      | Some v, st ->
          check label (v = tru && st = want_steps)
            (Printf.sprintf "steps=%d want=%d res=%s" st want_steps (enc v))
      | None, st -> check label false (Printf.sprintf "no normal form at %d" st))
    [ ("mix", 644724); ("interp", 181721); ("c_gen", 645695) ];

  (* boundary: the rec-fix compiler is outside the sanctioned subset *)
  let co_art = compile stdlib "../scripts/dialect/compile-opt.sabra" in
  (match run ~fuel:20_000_000 chk [ co_art.tree ] with
   | Some v, st ->
       check "check-total @ compile-opt (rec-fix) == false" (v = fls && st = 4006)
         (Printf.sprintf "steps=%d res=%s" st (enc v))
   | None, st ->
       check "check-total @ compile-opt (rec-fix) == false" false
         (Printf.sprintf "no normal form at %d" st));

  (* 2. compile-total unit + wait + triage checks *)
  let opt_cases =
    [
      ("Leaf -> Leaf", "0", "0");
      ("Stem 0 -> Stem 0", "10", "10");
      ("S(K 10) I -> 10", "21201021100", "10");
      ("S(K I) 10 -> 10", "21202110010", "10");
      ("wait[K, K] -> K1 K", "2121201110102010", "2010");
      ("wait[I, not] -> not", "2121201121100102022102000", "22102000");
      ("Stem(Stem(K I)) -> I", "112021100", "21100");
      ("triage label[K] preserved", "2211020100", "2211020100");
    ]
  in
  List.iter
    (fun (label, inp, want) ->
      match run cmp [ parse inp ] with
      | Some v, st -> check label (enc v = want) (Printf.sprintf "steps=%d" st)
      | None, st -> check label false (Printf.sprintf "no normal form at %d" st))
    opt_cases;

  (* 3. Optimizing inside a live rec-fix loop *)
  let parity_src =
    "(rec-fix (lambda (self) (lambda (n)\n\
    \  ((tree-case %0\n\
    \     (lambda (m) (%21202110021202210200021100 (self m)))\n\
    \     (lambda (l) (lambda (r) %0))) n))))"
  in
  let par = (Tuna_compiler.Bracket.compile_source ~dictionary:stdlib parity_src).tree in
  let par_opt =
    match run cmp [ par ] with
    | Some v, st ->
        check "compile-total @ parity_rec (94 -> 76n)"
          (T.size par = 94 && T.size v = 76 && st = 94736)
          (Printf.sprintf "steps=%d %d->%d" st (T.size par) (T.size v));
        v
    | None, st -> failwith (Printf.sprintf "parity_rec failed at %d" st)
  in
  List.iter
    (fun (label, inp_s, s_old, s_new) ->
      let inp = parse inp_s in
      match (run par [ inp ], run par_opt [ inp ]) with
      | (Some v1, s1), (Some v2, s2) ->
          check ("parity_rec equiv " ^ label) (v1 = v2 && s1 = s_old && s2 = s_new)
            (Printf.sprintf "steps %d -> %d" s1 s2)
      | _ -> check ("parity_rec equiv " ^ label) false "no normal form")
    [ ("n=10", "11111111110", 313, 233); ("n=11", "111111111110", 342, 254) ];

  (* 4. Self-application fixed point: compile-total @ compile-total == compile-total *)
  (match run cmp [ cmp ] with
   | Some c1, st ->
       check "compile-total @ compile-total == itself"
         (c1 = cmp && st = 6403)
         (Printf.sprintf "steps=%d size=%d" st (T.size c1))
   | None, st -> check "compile-total @ compile-total == itself" false (Printf.sprintf "failed at %d" st));

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all total subset (check-total + compile-total) checks passed\n%!"
