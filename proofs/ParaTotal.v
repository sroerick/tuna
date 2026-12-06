(* ParaTotal.v — Formal termination theorem for the `para-run` total subset,
 * plus the explicit higher-order boundary showing why syntactic checks alone
 * (like `check-total.sabra`) require semantic totality on the spec handlers.
 *
 * Mirrors `scripts/dialect/para-run.sabra` and `scripts/dialect/eq-para.sabra`. *)

From Stdlib Require Import Arith Bool.
From TunaProofs Require Import TreeCalc.

(* A thunk `th` terminates iff forcing it with `Leaf` (`%0`) yields a value. *)
Definition ThunkTotal (th : tree) : Prop :=
  exists v, Eval th Leaf v.

(* A function `f` is total iff applying it to any tree yields a normal form. *)
Definition Total (f : tree) : Prop :=
  forall t, exists v, Eval f t v.

(* Specification of a lazy tree paramorphism instance `P` for `(fl, fs, ff)`:
 *   - On Leaf:       returns `fl`
 *   - On Stem u:     passes `u` and a lazy thunk `th` whose forcing computes `P @ u`
 *   - On Fork (l,r): passes `l`, `r`, and lazy thunks `th_l`, `th_r` for `P @ l`, `P @ r`
 *
 * This matches `para-run.sabra` verbatim:
 *   thunk = lambda s a d -> ((K s) d) a, so `thunk P child @ Leaf ==> P @ child`. *)
Record IsParaInstance (P fl fs ff : tree) : Prop := {
  para_leaf :
    Eval P Leaf fl;
  para_stem : forall u,
    exists th,
      (forall v, Eval P u v -> Eval th Leaf v) /\
      (forall v, Eval2 fs u th v -> Eval P (Stem u) v);
  para_fork : forall l r,
    exists th_l th_r,
      (forall vl, Eval P l vl -> Eval th_l Leaf vl) /\
      (forall vr, Eval P r vr -> Eval th_r Leaf vr) /\
      (forall v, Eval4 ff l r th_l th_r v -> Eval P (Fork l r) v);
}.

(* Semantic totality condition on a paramorphism spec `(fl, fs, ff)`:
 *   - `fs` terminates whenever given a child `u` and a terminating thunk `th`
 *   - `ff` terminates whenever given children `l, r` and terminating thunks `th_l, th_r`. *)
Record ValidSpec (fl fs ff : tree) : Prop := {
  valid_stem : forall u th,
    ThunkTotal th ->
    exists v, Eval2 fs u th v;
  valid_fork : forall l r th_l th_r,
    ThunkTotal th_l ->
    ThunkTotal th_r ->
    exists v, Eval4 ff l r th_l th_r v;
}.

(* ========================================================================
 * Theorem 2 (Structural Totality of `para-run`):
 * Every paramorphism instance with a semantically valid spec terminates on
 * EVERY finite binary tree (proved by structural induction on `t`).
 * ======================================================================== *)
Theorem para_run_total : forall P fl fs ff,
  IsParaInstance P fl fs ff ->
  ValidSpec fl fs ff ->
  Total P.
Proof.
  intros P fl fs ff Hinst Hspec.
  unfold Total.
  induction t as [ | u IHu | l IHl r IHr ].
  - (* Leaf *)
    exists fl. apply (para_leaf P fl fs ff Hinst).
  - (* Stem u *)
    destruct IHu as [vu Hvu].
    destruct (para_stem P fl fs ff Hinst u) as [th [Hth Hstep]].
    assert (Hth_tot : ThunkTotal th) by (exists vu; apply Hth; exact Hvu).
    destruct (valid_stem fl fs ff Hspec u th Hth_tot) as [v Hv].
    exists v. apply Hstep. exact Hv.
  - (* Fork l r *)
    destruct IHl as [vl Hvl].
    destruct IHr as [vr Hvr].
    destruct (para_fork P fl fs ff Hinst l r) as [th_l [th_r [Hthl [Hthr Hstep]]]].
    assert (Htl_tot : ThunkTotal th_l) by (exists vl; apply Hthl; exact Hvl).
    assert (Htr_tot : ThunkTotal th_r) by (exists vr; apply Hthr; exact Hvr).
    destruct (valid_fork fl fs ff Hspec l r th_l th_r Htl_tot Htr_tot) as [v Hv].
    exists v. apply Hstep. exact Hv.
Qed.

(* ========================================================================
 * Corollary 2a (Higher-order / Curried Paramorphisms like `eq-para` and `nat-eq`):
 * When `P @ t` returns a function expecting a second argument `b` (as in
 * `eq-para.sabra` and `nat-eq` in `bracket-compile.sabra`), we get full
 * binary termination AND correctness on all pairs `(a, b)`.
 * ======================================================================== *)
Definition Total2 (f : tree) : Prop :=
  forall a b, exists v, Eval2 f a b v.

(* Direct structural tree equality specification matching `eq-para.sabra`:
 *   eq Leaf b          = is_leaf b
 *   eq (Stem u) b      = match b with Stem v => eq u v | _ => false
 *   eq (Fork l r) b    = match b with Fork bl br => eq l bl && eq r br | _ => false *)
Record IsTreeEq (E : tree) : Prop := {
  eq_leaf_leaf : Eval2 E Leaf Leaf t_true;
  eq_leaf_stem : forall v, Eval2 E Leaf (Stem v) t_false;
  eq_leaf_fork : forall bl br, Eval2 E Leaf (Fork bl br) t_false;
  eq_stem_leaf : forall u, Eval2 E (Stem u) Leaf t_false;
  eq_stem_stem : forall u v r, Eval2 E u v r -> Eval2 E (Stem u) (Stem v) r;
  eq_stem_fork : forall u bl br, Eval2 E (Stem u) (Fork bl br) t_false;
  eq_fork_leaf : forall l r, Eval2 E (Fork l r) Leaf t_false;
  eq_fork_stem : forall l r v, Eval2 E (Fork l r) (Stem v) t_false;
  eq_fork_fork_false : forall l r bl br,
    Eval2 E l bl t_false -> Eval2 E (Fork l r) (Fork bl br) t_false;
  eq_fork_fork_true : forall l r bl br res,
    Eval2 E l bl t_true ->
    Eval2 E r br res ->
    Eval2 E (Fork l r) (Fork bl br) res;
}.

Fixpoint tree_eqb (a b : tree) : bool :=
  match a, b with
  | Leaf, Leaf => true
  | Stem u, Stem v => tree_eqb u v
  | Fork l r, Fork bl br => andb (tree_eqb l bl) (tree_eqb r br)
  | _, _ => false
  end.

Lemma tree_eqb_spec : forall a b, tree_eqb a b = true <-> a = b.
Proof.
  induction a; destruct b; simpl; split; intro H;
    try reflexivity; try discriminate.
  - f_equal. apply IHa. exact H.
  - inversion H; subst. apply IHa. reflexivity.
  - apply andb_true_iff in H as [Hl Hr].
    f_equal; [apply IHa1 | apply IHa2]; assumption.
  - inversion H; subst. apply andb_true_iff.
    split; [apply IHa1 | apply IHa2]; reflexivity.
Qed.

Definition bool_to_tree (b : bool) : tree :=
  if b then t_true else t_false.

Theorem eq_para_total_and_correct : forall E,
  IsTreeEq E ->
  forall a b, Eval2 E a b (bool_to_tree (tree_eqb a b)).
Proof.
  intros E HE.
  induction a as [ | u IHu | l IHl r IHr ]; intros b; destruct b as [ | v | bl br ]; simpl.
  - apply (eq_leaf_leaf E HE).
  - apply (eq_leaf_stem E HE).
  - apply (eq_leaf_fork E HE).
  - apply (eq_stem_leaf E HE).
  - apply (eq_stem_stem E HE). apply IHu.
  - apply (eq_stem_fork E HE).
  - apply (eq_fork_leaf E HE).
  - apply (eq_fork_stem E HE).
  - destruct (tree_eqb l bl) eqn:Hlb; simpl.
    + apply (eq_fork_fork_true E HE).
      * specialize (IHl bl). rewrite Hlb in IHl. exact IHl.
      * exact (IHr br).
    + apply (eq_fork_fork_false E HE).
      specialize (IHl bl). rewrite Hlb in IHl. exact IHl.
Qed.

Corollary eq_para_total : forall E, IsTreeEq E -> Total2 E.
Proof.
  intros E HE a b.
  exists (bool_to_tree (tree_eqb a b)).
  apply eq_para_total_and_correct. exact HE.
Qed.

(* ========================================================================
 * Theorem 3 (Why `ValidSpec` is Necessary — The Untyped Boundary):
 * In untyped tree calculus, `self_apply = S I I` diverges when applied to
 * itself (`omega`), so a purely syntactic first-order check cannot replace
 * the semantic `ValidSpec` hypothesis if an adversary can manufacture
 * self-application inside a higher-order `para-run` handler.
 * ======================================================================== *)
Definition self_apply : tree := Fork (Stem t_I) t_I.

Lemma omega_diverges_aux : forall f a v,
  Eval f a v -> f = self_apply -> a = self_apply -> False.
Proof.
  intros f a v Hev.
  induction Hev; intros Hf Ha; unfold self_apply in Hf; try discriminate.
  (* Only E_S matches `Fork (Stem t_I) t_I` *)
  inversion Hf; subst.
  pose proof (Eval_det _ _ _ _ Hev1 (Eval_I self_apply)); subst.
  pose proof (Eval_det _ _ _ _ Hev2 (Eval_I self_apply)); subst.
  apply IHHev3; reflexivity.
Qed.

Theorem omega_diverges : forall v, ~ Eval self_apply self_apply v.
Proof.
  intros v H. eapply omega_diverges_aux; eauto.
Qed.
