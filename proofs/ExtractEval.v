(* ExtractEval.v — Certified OCaml Extraction of `tuna`'s Canonical v0 Evaluator
 * (`borg/metatheory.borg` Rung 3).
 *
 * Proves (with zero axioms):
 *   1. `eval_apps_fuel_iff_EvalCost_apps`:
 *        Multi-argument fuel-bounded application `eval_apps_fuel fuel prog args`
 *        returns `Some (val, rem)` iff `EvalCost_apps prog args k val` with
 *        `k <= fuel` and `rem = fuel - k`.
 *   2. `eval_steps_iff_EvalCost_apps`:
 *        `eval_steps fuel prog args` returns `Some (val, k)` iff
 *        `k <= fuel` and `EvalCost_apps prog args k val`.
 *   3. `eval_steps_det`:
 *        `eval_steps` yields the same unique `(val, k)` across any sufficient
 *        fuel budgets.
 *
 * Extracts `TreeCalc.tree`, `LevinOptimal.eval_fuel`, `eval_apps_fuel`, and
 * `eval_steps` directly to `../tests/extracted_eval.ml`. *)

From Stdlib Require Import Arith Bool PeanoNat List Lia.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Import ListNotations.
From TunaProofs Require Import TreeCalc CostEquiv LevinOptimal.

(* Multi-argument curried application under exact `v0` step counting. *)
Inductive EvalCost_apps : tree -> list tree -> nat -> tree -> Prop :=
| ECA_nil : forall p,
    EvalCost_apps p [] 0 p
| ECA_cons : forall p a args k1 k2 p1 r,
    EvalCost p a k1 p1 ->
    EvalCost_apps p1 args k2 r ->
    EvalCost_apps p (a :: args) (k1 + k2) r.

Lemma EvalCost_apps_det : forall prog args k1 r1 k2 r2,
  EvalCost_apps prog args k1 r1 ->
  EvalCost_apps prog args k2 r2 ->
  k1 = k2 /\ r1 = r2.
Proof.
  intros prog args k1 r1 k2 r2 H1. revert k2 r2.
  induction H1; intros k2' r2' H2; inversion H2; subst.
  - split; reflexivity.
  - assert (E1 : k1 = k0 /\ p1 = p2) by (eapply EvalCost_det; eauto).
    destruct E1 as [? ?]; subst.
    assert (E2 : k2 = k3 /\ r = r2') by (apply IHEvalCost_apps; assumption).
    destruct E2 as [? ?]; subst.
    split; reflexivity.
Qed.

Fixpoint eval_apps_fuel (fuel : nat) (prog : tree) (args : list tree) : option (tree * nat) :=
  match args with
  | [] => Some (prog, fuel)
  | a :: rest =>
      match eval_fuel fuel prog a with
      | None => None
      | Some (p1, rem) => eval_apps_fuel rem p1 rest
      end
  end.

Theorem eval_apps_fuel_iff_EvalCost_apps : forall args fuel prog val rem,
  eval_apps_fuel fuel prog args = Some (val, rem) <->
  exists k, k <= fuel /\ rem = fuel - k /\ EvalCost_apps prog args k val.
Proof.
  induction args as [ | a rest IH ]; intros fuel prog val rem; simpl; split.
  - intro H. inversion H; subst.
    exists 0. repeat split; [lia | lia | apply ECA_nil].
  - intros [k [Hk [Hrem Hec]]]. inversion Hec; subst.
    f_equal. f_equal. lia.
  - intro H.
    destruct (eval_fuel fuel prog a) as [[p1 rem1] | ] eqn:E1; [ | discriminate].
    apply eval_fuel_iff_EvalCost in E1 as [k1 [Hk1 [Hrem1 Hec1]]].
    apply IH in H as [k2 [Hk2 [Hrem2 Hec2]]].
    exists (k1 + k2). repeat split; [lia | lia | eapply ECA_cons; eauto].
  - intros [k [Hk [Hrem Hec]]].
    inversion Hec as [ | p0 a0 args0 k1 k2 p1 r0 Hec1 Hec2 ]; subst.
    assert (E1 : eval_fuel fuel prog a = Some (p1, fuel - k1)).
    { apply eval_fuel_iff_EvalCost. exists k1. split; [lia | split; [reflexivity | exact Hec1]]. }
    rewrite E1.
    apply IH. exists k2. repeat split; [lia | lia | exact Hec2].
Qed.

Definition eval_steps (fuel : nat) (prog : tree) (args : list tree) : option (tree * nat) :=
  match eval_apps_fuel fuel prog args with
  | None => None
  | Some (val, rem) => Some (val, fuel - rem)
  end.

Theorem eval_steps_iff_EvalCost_apps : forall fuel prog args val k,
  eval_steps fuel prog args = Some (val, k) <->
  k <= fuel /\ EvalCost_apps prog args k val.
Proof.
  intros fuel prog args val k. unfold eval_steps. split.
  - intro H.
    destruct (eval_apps_fuel fuel prog args) as [[v rem] | ] eqn:E; [ | discriminate].
    inversion H; subst.
    apply eval_apps_fuel_iff_EvalCost_apps in E as [k0 [Hk0 [Hrem Hec]]].
    assert (Hk_eq : k0 = fuel - rem) by lia. rewrite <- Hk_eq.
    split; assumption.
  - intros [Hk Hec].
    assert (E : eval_apps_fuel fuel prog args = Some (val, fuel - k)).
    { apply eval_apps_fuel_iff_EvalCost_apps. exists k. split; [exact Hk | split; [reflexivity | exact Hec]]. }
    rewrite E. f_equal. f_equal. lia.
Qed.

Theorem eval_steps_det : forall f1 f2 prog args v1 k1 v2 k2,
  eval_steps f1 prog args = Some (v1, k1) ->
  eval_steps f2 prog args = Some (v2, k2) ->
  k1 = k2 /\ v1 = v2.
Proof.
  intros f1 f2 prog args v1 k1 v2 k2 H1 H2.
  apply eval_steps_iff_EvalCost_apps in H1 as [_ Hec1].
  apply eval_steps_iff_EvalCost_apps in H2 as [_ Hec2].
  eapply EvalCost_apps_det; eauto.
Qed.

(* Extract the certified canonical evaluator to OCaml (`tests/extracted_eval.ml`). *)
Extract Inlined Constant Nat.sub => "(fun n m -> Stdlib.max 0 (n - m))".
Set Extraction Output Directory "../tests".
Extraction "extracted_eval.ml"
  TreeCalc.tree
  LevinOptimal.eval_fuel
  eval_apps_fuel
  eval_steps.
