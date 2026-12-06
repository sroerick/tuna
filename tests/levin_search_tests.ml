(* levin_search_tests.ml — True Levin Universal Search in pure tree calculus:
     scripts/dialect/eval-fuel.sabra     (total para-run fuel-bounded v0 eval)
     scripts/dialect/sat-verify.sabra    (total para-run CNF SAT verifier)
     scripts/dialect/levin-search.sabra  (Motzkin tree enum + 4^(p-s) schedule)

   Verifies inside pure v0 tree calculus:
   1. `check-total @ eval-fuel == true` and `check-total @ sat-verify == true`.
   2. `eval-fuel` enforces exact `v0` step budgets AND terminates cleanly with
      `%0` (None) on diverging `omega = S I I @ S I I`!
   3. `sat-verify` agrees with host Boolean evaluation on all 8 assignments.
   4. `levin-search @ sat-verify @ phi1` solves a 3-variable CNF SAT formula by
      enumerating raw binary trees and running them under `eval-fuel`.
   5. `levin-search @ eq-para @ big_tree` (Kolmogorov / Occam compression!)
      cannot memorize `K big_tree` (size 11) and AUTOMATICALLY INVENTS the
      Identity combinator `I = 21100` (size 5) in phase 6! *)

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

let run ?(fuel = 30_000_000) ?(cap = 2_000_000) prog args =
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let rec peano_of_int n =
  if n <= 0 then T.Leaf else T.Stem (peano_of_int (n - 1))

let rec int_of_peano = function
  | T.Leaf -> 0
  | T.Stem n -> 1 + int_of_peano n
  | _ -> -1

let rec bin_of_int n =
  if n <= 0 then T.Leaf
  else if n mod 2 = 0 then T.Stem (bin_of_int (n / 2))
  else T.Fork (T.Leaf, bin_of_int (n / 2))

let list_of_trees xs =
  List.fold_right (fun x acc -> T.Fork (x, acc)) xs T.Leaf

let lit pos var =
  T.Fork ((if pos then T.Stem T.Leaf else T.Leaf), peano_of_int var)

let clause lits = list_of_trees lits
let formula clauses = list_of_trees clauses

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-48s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let compile dict path =
    Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)
  in

  let pr_art = compile stdlib "../scripts/dialect/para-run.sabra" in
  let dict1 = ("para-run", pr_art.tree) :: stdlib in
  let eq_art = compile dict1 "../scripts/dialect/eq-para.sabra" in
  let dict2 = ("eq-para", eq_art.tree) :: dict1 in
  let chk_art = compile dict2 "../scripts/dialect/check-total.sabra" in
  let ef_art = compile dict1 "../scripts/dialect/eval-fuel.sabra" in
  let sv_art = compile dict1 "../scripts/dialect/sat-verify.sabra" in
  let ls_art = compile (("eval-fuel", ef_art.tree) :: dict1) "../scripts/dialect/levin-search.sabra" in

  let ef = ef_art.tree and sv = sv_art.tree and ls = ls_art.tree in
  Printf.printf "eval-fuel:    size=%d hash=%s\nsat-verify:   size=%d hash=%s\nlevin-search: size=%d hash=%s\n%!"
    (T.size ef) ef_art.hash_hex
    (T.size sv) sv_art.hash_hex
    (T.size ls) ls_art.hash_hex;

  (* 1. Totality of eval-fuel and sat-verify *)
  (match run ~fuel:5_000_000 chk_art.tree [ ef ] with
   | Some v, st ->
       check "check-total @ eval-fuel == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ eval-fuel == true" false (Printf.sprintf "no nf at %d" st));

  (match run ~fuel:5_000_000 chk_art.tree [ sv ] with
   | Some v, st ->
       check "check-total @ sat-verify == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ sat-verify == true" false (Printf.sprintf "no nf at %d" st));

  (* 2. Exact fuel boundary & omega cutoff *)
  let id_tree = Tuna.Canon.parse "21100" in
  let self_apply = T.Fork (T.Stem id_tree, id_tree) in

  (match run ef [ peano_of_int 0; T.Fork (T.Leaf, T.Leaf) ] with
   | Some v, st ->
       check "eval-fuel 0 (Leaf @ Leaf) == Some (Stem Leaf)"
         (v = T.Stem (T.Stem T.Leaf)) (Printf.sprintf "steps=%d" st)
   | None, st -> check "eval-fuel 0 (Leaf @ Leaf)" false (Printf.sprintf "no nf at %d" st));

  (match run ef [ peano_of_int 1; T.Fork (id_tree, T.Stem T.Leaf) ] with
   | Some v, st ->
       check "eval-fuel 1 (I @ true) == None (needs 2)"
         (v = T.Leaf) (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st -> check "eval-fuel 1 (I @ true)" false (Printf.sprintf "no nf at %d" st));

  (match run ef [ peano_of_int 2; T.Fork (id_tree, T.Stem T.Leaf) ] with
   | Some v, st ->
       check "eval-fuel 2 (I @ true) == Some true"
         (v = T.Stem (T.Stem T.Leaf)) (Printf.sprintf "steps=%d" st)
   | None, st -> check "eval-fuel 2 (I @ true)" false (Printf.sprintf "no nf at %d" st));

  (match run ef [ peano_of_int 8; T.Fork (self_apply, self_apply) ] with
   | Some v, st ->
       check "eval-fuel 8 (omega) == None (survives loop!)"
         (v = T.Leaf) (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st -> check "eval-fuel 8 (omega)" false (Printf.sprintf "no nf at %d" st));

  (* 3. sat-verify on 3-var CNF: phi1 = (x0) /\ (~x1) /\ (~x2)  [unique sol = 1] *)
  let phi1 = formula [
    clause [ lit true 0 ];
    clause [ lit false 1 ];
    clause [ lit false 2 ];
  ] in
  let all8_ok = ref true in
  for a = 0 to 7 do
    let expected = if a = 1 then T.Stem T.Leaf else T.Leaf in
    match run sv [ phi1; bin_of_int a ] with
    | Some v, _ when v = expected -> ()
    | _ -> all8_ok := false
  done;
  check "sat-verify phi1 agrees on all 8 assignments" !all8_ok "unique sol=1 (T,F,F)";

  (* 4. Levin Universal Search #1: solve CNF SAT phi1 from raw binary-tree space *)
  (match run ~fuel:20_000_000 ls [ sv; phi1 ] with
   | Some (T.Fork (prog, T.Fork (out, phase))), st ->
       let verified =
         match run sv [ phi1; out ] with
         | Some v, _ -> v = T.Stem T.Leaf
         | _ -> false
       in
       check "Levin Search solves 3-var SAT phi1" verified
         (Printf.sprintf "steps=%d phase=%d prog=%s (size=%d) assign=%s"
            st (int_of_peano phase) (Tuna.Canon.encode prog) (T.size prog) (Tuna.Canon.encode out))
   | other, st ->
       check "Levin Search solves 3-var SAT phi1" false
         (Printf.sprintf "failed at %d (%s)" st
            (match other with None -> "no nf" | Some t -> Tuna.Canon.encode t)));

  (* 5. Levin Universal Search #2: harder 3-clause SAT phi2 = (x0 v x1) /\ (~x0 v x1) /\ (~x0) /\ (~x2)
        Unique 3-bit solution = 2 (F, T, F) = 1200! *)
  let phi2 = formula [
    clause [ lit true 0; lit true 1 ];
    clause [ lit false 0; lit true 1 ];
    clause [ lit false 0 ];
    clause [ lit false 2 ];
  ] in
  (match run ~fuel:30_000_000 ls [ sv; phi2 ] with
   | Some (T.Fork (prog, T.Fork (out, phase))), st ->
       let verified =
         match run sv [ phi2; out ] with
         | Some v, _ -> v = T.Stem T.Leaf
         | _ -> false
       in
       check "Levin Search solves 4-clause SAT phi2" verified
         (Printf.sprintf "steps=%d phase=%d prog=%s (size=%d) assign=%s"
            st (int_of_peano phase) (Tuna.Canon.encode prog) (T.size prog) (Tuna.Canon.encode out))
   | other, st ->
       check "Levin Search solves 4-clause SAT phi2" false
         (Printf.sprintf "failed at %d (%s)" st
            (match other with None -> "no nf" | Some t -> Tuna.Canon.encode t)));

  (* 6. Levin Universal Search #3 (Kolmogorov / Occam synthesis!):
        Find a tree T such that T @ big_tree == big_tree (size 9).
        Hardcoding K big_tree takes size 11, so Levin Search MUST invent I = 21100 (size 5)! *)
  let big_tree =
    T.Fork (T.Stem T.Leaf, T.Fork (T.Leaf, T.Fork (T.Stem T.Leaf, T.Leaf)))
  in
  (match run ~fuel:30_000_000 ls [ eq_art.tree; big_tree ] with
   | Some (T.Fork (prog, T.Fork (out, phase))), st ->
       let ok = out = big_tree && T.size prog < T.size big_tree in
       check "Levin Search INVENTS 1-step Identity (22000)!" ok
         (Printf.sprintf "steps=%d phase=%d prog=%s (size=%d vs K_size=%d)"
            st (int_of_peano phase) (Tuna.Canon.encode prog) (T.size prog) (T.size big_tree + 2));
       (* Confirm the discovered combinator acts as a 1-step identity on Leaf, Stem, AND Fork! *)
       let id_all =
         List.for_all (fun sample ->
           match run prog [ sample ] with
           | Some r, s -> r = sample && s = 1
           | None, _ -> false)
           [ T.Leaf; T.Stem T.Leaf; big_tree ]
       in
       check "Discovered 22000 is 1-step identity (2x faster!)" id_all
         "1 step on Leaf/Stem/Fork vs 2 steps for S K K (21100)"
   | other, st ->
       check "Levin Search INVENTS 1-step Identity (22000)!" false
         (Printf.sprintf "failed at %d (%s)" st
            (match other with None -> "no nf" | Some t -> Tuna.Canon.encode t)));

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     write "eval_fuel.tern" ef;
     write "sat_verify.tern" sv;
     write "levin_search.tern" ls;
     write "phi1.tern" phi1;
     write "phi2.tern" phi2;
     write "big_tree.tern" big_tree;
     write "eq_para.tern" eq_art.tree;
     write "check_total.tern" chk_art.tree;
     write "omega_pair.tern" (T.Fork (self_apply, self_apply));
     exit 0
   end);

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all Levin Universal Search checks passed\n%!"
