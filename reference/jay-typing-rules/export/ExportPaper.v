(* Export Jay's paper_ontology entries (Options, Sums, Queries) as tuna
   ternary strings: 0 leaf, 1 stem, 2 fork.  Each vector is
   suite | label | program | args | expected, verified against Jay's
   proved Examples in data_types.v, sums.v, and queries.v. *)
From BigStep Require Import tree typing soundness rows identifiers booleans functions updates data_types lists department sums queries.
From Stdlib Require Import String List.
From Stdlib Require Ascii.
Import ListNotations.
Open Scope string_scope.

Fixpoint tern_acc (c : Combination) (acc : list Ascii.ascii) : list Ascii.ascii :=
  match c with
  | Lf => (Ascii.ascii_of_nat 48) :: acc
  | Sm a => (Ascii.ascii_of_nat 49) :: tern_acc a acc
  | Fk a b => (Ascii.ascii_of_nat 50) :: tern_acc a (tern_acc b acc)
  end.
Definition tern (c : Combination) : string := string_of_list_ascii (tern_acc c []).

Definition vec (suite label : string) (p : Combination) (args : list Combination) (r : Combination) : string :=
  suite ++ " " ++ label ++ " " ++ tern p ++ " " ++ String.concat "," (map tern args) ++ " " ++ tern r.

Definition O_sum : Combination := rows_f (O_rows ++ [(empty_nm, D_empty)]) sum_fam.

Definition vectors : list string := [
  (* Options (data_types.v, O_opt) *)
  vec "options" "none_Nat" (infer O_opt) [none Nat] (Sm (Option Nat));
  vec "options" "some_Nat" (infer O_opt) [some Nat zero] (Sm (Option Nat));
  vec "options" "some_wrong" (infer O_opt) [some Nat tt] Lf;
  vec "options" "opt_elim_some" (infer_expression O_opt) [some Nat zero @ (succ zero '* 'K1 zero)] (Sm Nat);
  vec "options" "opt_elim_some_eval" (some Nat (succ zero)) [zero '* 'I] (succ zero);
  vec "options" "opt_elim_none_eval" (none Nat) [zero '* 'I] zero;
  vec "options" "opt_elim_wrong" (tp O_opt) [Option Nat; Nat '* 'K1 Bool] Lf;

  (* Sums (sums.v, O_sum) *)
  vec "sums" "inleft_Nat_Bool" (infer O_sum) [inleft Nat Bool zero] (Sm (Sum Nat Bool));
  vec "sums" "inright_Nat_Bool" (infer O_sum) [inright Nat Bool tt] (Sm (Sum Nat Bool));
  vec "sums" "inleft_wrong" (infer O_sum) [inleft Nat Bool tt] Lf;
  vec "sums" "sum_elim_typed" (tp O_sum) [Sum Nat Bool; ('K1 Nat) '* ('K1 Nat)] (Sm Nat);
  vec "sums" "sum_elim_mixed" (tp O_sum) [Sum Nat Bool; ('K1 Nat) '* ('K1 Bool)] Lf;
  vec "sums" "inleft_eval" (inleft Nat Bool zero) ['I '* ('K1 one)] zero;
  vec "sums" "inright_eval" (inright Nat Bool one) [('K1 zero) '* 'I] one;

  (* Queries (queries.v, O_q) *)
  vec "queries" "Kq_eval" (Kq Nat zero) [tt] zero;
  vec "queries" "Sq_typed" (infer O_q) [Sq Nat (Kq ('K1 Nat) ('K1 zero)) (Kq Bool tt)] (Sm (Query Nat));
  vec "queries" "Sq_eval" (Sq Nat (Kq ('K1 Nat) ('K1 zero)) (Kq Bool tt)) [ff] zero;
  vec "queries" "rec_query_typed" (infer O_q) [rec_query Nat ('K1 (Kq Nat zero)) (Kq Nat zero)] (Sm (Query Nat));
  vec "queries" "rec_query_eval" (rec_query Nat ('K1 (Kq Nat zero)) (Kq Nat zero)) [tt] zero;
  vec "queries" "employee_count_typed" (infer O_q) [employee_count] (Sm (Query Nat));
  vec "queries" "employee_count_dept_eval" employee_count [department_example] (numeral 3);
  vec "queries" "employee_count_dept_typed" (infer_expression O_q) [employee_count @ department_example] (Sm Nat)
].

Redirect "paper_vectors" Eval vm_compute in vectors.
