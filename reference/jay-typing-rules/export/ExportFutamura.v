(* Export Jay's Futamura/partial-evaluation probe (fut_mix.v, fut_projections.v
   of the v3.0 development @ ddbab88b) as tuna ternary strings: 0 leaf,
   1 stem, 2 fork.

   This file is OURS. Every Definition below is transcribed verbatim from
   Jay's development (same terms, same notation), but imported against
   [tree] and [typing] only, so this file compiles without the heavy
   paper_ontology chain: the programs are plain combinations.  The
   projections themselves are computed live on tuna's engines instead of
   by [vm_compute] here ([program_of] / [runp] would need Jay's own
   evaluator; tuna gives step counts and runs fast).

   Printed as [<name> <ternary>] lines, the same shape as the vendored
   [trees] file.  Used by tests/futamura_tests.ml; provenance below. *)

From Stdlib Require Import String List Ascii.
From BigStep Require Import tree typing.
Import ListNotations.
Open Scope string_scope.

Fixpoint tern_acc (c : Combination) (acc : list Ascii.ascii) : list Ascii.ascii :=
  match c with
  | Lf => (Ascii.ascii_of_nat 48) :: acc
  | Sm a => (Ascii.ascii_of_nat 49) :: tern_acc a acc
  | Fk a b => (Ascii.ascii_of_nat 50) :: tern_acc a (tern_acc b acc)
  end.
Definition tern (c : Combination) : string := string_of_list_ascii (tern_acc c []).

(** ** fut_mix.v: [mix], the static-application evaluator *)

Definition mkS (g f : Term) : Term := Val Lf @@ (Val Lf @@ g) @@ f.

Definition get_k1 : Combination := 'triage[Lf, 'K1 Lf, 'triage[Lf, 'K1 ('K1 Lf), 'K1 ('K1 ('K1 Lf))]].

Definition recapp : Combination := Eval cbv in to_tree (star "rec" (star "a" (star "z" (Ref "rec" @@ Ref "a")))).
Definition k1app : Combination := Eval cbv in to_tree (star "a" (star "b" (star "z" (''K @@ (Ref "a" @@ Ref "b"))))).

Definition idcase : Combination := Eval cbn -[equal recapp] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (op equal @@ Ref "f" @@ Val 'I @@ ''wait2[Val recapp, Ref "rec", Ref "a"]
       @@ (''K @@ mkS (''K @@ Ref "a") (Ref "f")) @@ Ref "z"))))).

Definition rule1 : Combination := Eval cbn -[equal k1app self_apply] in to_tree
  (star "a" (star "b" (star "f" (star "z"
    (op equal @@ Ref "a" @@ Val self_apply @@ (''K @@ mkS (''K @@ Ref "a") (Ref "f"))
       @@ ''wait2[Val k1app, Ref "a", Ref "b"] @@ Ref "z"))))).

Definition k1case : Combination := Eval cbn -[get_k1 idcase rule1] in to_tree
  (star "rec" (star "a" (star "f" (star "z"
    (''triage[op idcase @@ Ref "rec" @@ Ref "a" @@ Ref "f",
              star "b" (op rule1 @@ Ref "a" @@ Ref "b" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "f") @@ Ref "z"))))).

Definition simp : Combination := Eval cbn -[get_k1 k1case] in to_tree
  (star "rec" (star "g" (star "f"
    (''triage[''K @@ mkS (Ref "g") (Ref "f"),
              star "a" (op k1case @@ Ref "rec" @@ Ref "a" @@ Ref "f"),
              Val ('K1 ('K1 Lf))] @@ (op get_k1 @@ Ref "g") @@ Val Lf)))).

Definition simp2 : Combination := Eval cbn -[simp] in to_tree
  (star "rec" (star "g" (star "y" (op simp @@ Ref "rec" @@ (Ref "rec" @@ Ref "g") @@ (Ref "rec" @@ Ref "y"))))).

Definition tri2 : Combination := Eval cbv in to_tree
  (star "rec" (star "f0" (star "f1" (star "y"
    (Val Lf @@ (Val Lf @@ Ref "f0" @@ (Ref "rec" @@ Ref "f1")) @@ (Ref "rec" @@ Ref "y")))))).

Definition mixb : Combination := Eval cbn -[simp2 tri2] in to_tree
  (star "rec" (star "v"
    (''triage[Val Lf,
              star "u" (Val Lf @@ Ref "u"),
              star "x" (star "y"
                (''triage[''K @@ Ref "y",
                          star "g" (op simp2 @@ Ref "rec" @@ Ref "g" @@ Ref "y"),
                          star "f0" (star "f1" (op tri2 @@ Ref "rec" @@ Ref "f0" @@ Ref "f1" @@ Ref "y"))]
                   @@ Ref "x"))]
       @@ Ref "v"))).

Definition mix : Combination := Z mixb.

(** Jay's own examples from fut_mix.v (his stated results). *)
Definition ex_redex : Combination := 'S2['K1 'K, 'K1 'K].
Definition ex_redex_out : Combination := 'K1 ('K1 'K).
Definition ex_wait : Combination := 'wait['K, 'K].
Definition ex_wait_out : Combination := 'K1 'K.

(** ** fut_projections.v: the boolean-formula interpreter and its source *)

Definition not_step : Combination := Eval cbv in to_tree
  (star "r" (star "e" (star "x" (Ref "r" @@ Ref "e" @@ Ref "x" @@ Val 'KI @@ Val 'K)))).
Definition and_step : Combination := Eval cbv in to_tree
  (star "r" (star "e1" (star "e2" (star "x"
    (Ref "r" @@ Ref "e1" @@ Ref "x" @@ (Ref "r" @@ Ref "e2" @@ Ref "x") @@ Val 'KI))))).

Definition interp_b : Combination := Eval cbn -[not_step and_step] in to_tree
  (star "r" (star "e"
    (''triage[Val 'I,
              star "e1" (''wait2[Val not_step, Ref "r", Ref "e1"]),
              star "e1" (star "e2" (''S2[''S2[''S2[''S2[''K1 (Val and_step), ''K1 (Ref "r")], ''K1 (Ref "e1")], ''K1 (Ref "e2")], ''I]))]
       @@ Ref "e"))).

Definition interp : Combination := Z interp_b.

Definition vx : Combination := Lf.
Definition fnot (e : Combination) : Combination := Sm e.
Definition fand (e1 e2 : Combination) : Combination := Fk e1 e2.
(** [(not x and x) and not (not x and not (not x))] *)
Definition source : Combination := fand (fand (fnot vx) vx) (fnot (fand (fnot vx) (fnot (fnot vx)))).
(** [not (not x and not (not x))] *)
Definition source2 : Combination := fnot (fand (fnot vx) (fnot (fnot vx))).
(** [not (not x)] *)
Definition source_s : Combination := fnot (fnot vx).

Definition tru : Combination := 'K.
Definition fls : Combination := 'KI.

(** [c_gen @ p = mix o p] (fut_projections.v). *)
Definition c_gen : Combination := Sm (Sm ('K1 mix)).

(** [u '* v] is Jay's canonical Church pair (tree.v).  The shape his
    Example [target_s_shape] states for the first projection of
    [not (not x)]. *)
Definition target_s_shape : Combination := 'S2['S2['KI '* 'K, 'K1 'KI], 'K1 'K].

(** ** The three Futamura projections, as *expressions* (not normal forms).

    Jay composes them with [app_e f e = f @ (value of e)] and normalises
    with [program_of]/[runp] inside Rocq (fut_projections.v).  Here they
    are exported unnormalised, so tuna does the work and reports the step
    counts.

      target_expr   = mix @ (interp @ source)          (fut_projections.v)
      compiler_expr = mix @ (mix 'C interp)            (2nd projection)
      cogen_expr    = mix @ (mix 'C c_gen)             (3rd projection)

    [mix 'C interp] is [Fk (Sm (Fk Lf mix)) interp] by the 'C notation. *)
Definition app_e (f e : Combination) : Combination := Fk (Sm f) e.
Definition target_expr : Combination := app_e mix (Fk (Sm interp) (Sm source)).
Definition target_s_expr : Combination := app_e mix (Fk (Sm interp) (Sm source_s)).
Definition compiler_expr : Combination := app_e mix (mix 'C interp).
Definition cogen_expr : Combination := app_e mix (mix 'C c_gen).

(** ** Provenance of the printed list *)

Definition programs : list (string * Combination) := [
  ("mix", mix);
  ("mixb", mixb);
  ("get_k1", get_k1);
  ("simp", simp);
  ("interp", interp);
  ("interp_b", interp_b);
  ("source", source);
  ("source2", source2);
  ("source_s", source_s);
  ("c_gen", c_gen);
  ("tru", tru);
  ("fls", fls);
  ("ex_redex", ex_redex);
  ("ex_redex_out", ex_redex_out);
  ("ex_wait", ex_wait);
  ("ex_wait_out", ex_wait_out);
  ("target_s_shape", target_s_shape);
  ("target_expr", target_expr);
  ("target_s_expr", target_s_expr);
  ("compiler_expr", compiler_expr);
  ("cogen_expr", cogen_expr)].

Redirect "fut_trees" Eval vm_compute in (map (fun p => fst p ++ " " ++ tern (snd p)) programs).
