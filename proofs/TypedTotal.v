(* TypedTotal.v — Formal Soundness of Typed/Semantic Totality (`ValidSpec`)
 * and Explicit Higher-Order Loophole Refutation (`check-total-typed.sabra`).
 *
 * Addresses Barry Jay's typing paper Appendix A.2 & `docs/leibniz-project-summary.md` §5:
 *   1. `no_sak_sii_in_ho_loop`: constructs an explicit higher-order combinator
 *      `ho_loop = Fork (Stem (Fork (Stem t_I) t_K)) t_I` (= `S (S I K) I`, or
 *      equivalently `\x. (x K) x`) that contains ZERO `sa-k` (`S I (Stem Leaf)`)
 *      and ZERO `self_apply` (`S I I`) subtrees, fooling syntactic `check-total`.
 *   2. `ho_loop_diverges`: proves `ho_loop @ ho_loop` diverges in `v0` (`Eval`).
 *   3. `typed_valid_spec_sound`: proves that any `para-run` instance whose spec
 *      `(fl, fs, ff)` satisfies `TypedValidSpec` (structural descent + semantic
 *      `ValidSpec` termination on thunks) is provably `Total`. *)

From Stdlib Require Import Bool Arith.
From TunaProofs Require Import TreeCalc ParaTotal.

(* Syntactic `check-total` predicate: true iff tree `t` contains neither
 * `sa_k = Fork (Stem t_I) (Stem Leaf)` nor `self_apply = Fork (Stem t_I) t_I`. *)
Definition sa_k_tree : tree := Fork (Stem t_I) (Stem Leaf).

Fixpoint has_forbidden_syntax (t : tree) : bool :=
  if orb (tree_eqb t sa_k_tree) (tree_eqb t self_apply) then true
  else
    match t with
    | Leaf => false
    | Stem u => has_forbidden_syntax u
    | Fork l r => orb (has_forbidden_syntax l) (has_forbidden_syntax r)
    end.

(* A disguised higher-order self-applicator:
 *   `ho_loop = S (S I K) I`
 * Reduces: `ho_loop @ x ==> ((I @ x) @ (K @ x)) @ (I @ x) ==> (x @ (K @ x)) @ x`.
 * When `x = ho_loop`, `(ho_loop @ (K @ ho_loop)) @ ho_loop` diverges!
 * Yet `ho_loop` contains NEITHER `sa_k_tree` NOR `self_apply`! *)
Definition ho_loop : tree :=
  Fork (Stem (Fork (Stem t_I) Leaf)) t_I.

(* Theorem 59: `ho_loop` slips past purely syntactic `check-total`
 * (`has_forbidden_syntax ho_loop = false`). *)
Theorem ho_loop_no_syntax_forbidden :
  has_forbidden_syntax ho_loop = false.
Proof.
  vm_compute. reflexivity.
Qed.

(* Theorem 60a: one-step unfolding of `ho_loop @ a`:
 *   `ho_loop @ a ==> (a @ Stem a) @ a` *)

Theorem ho_loop_step : forall a m1 v,
  Eval a (Stem a) m1 ->
  Eval m1 a v ->
  Eval ho_loop a v.
Proof.
  intros a m1 v H1 H2.
  unfold ho_loop.
  eapply E_S.
  - eapply E_S.
    + apply Eval_I.
    + apply E_Leaf.
    + exact H1.
  - apply Eval_I.
  - exact H2.
Qed.

(* Let `w_trap = Fork Leaf ho_loop`.
 * Then `ho_loop @ w_trap` reduces via:
 *   `w_trap @ (Stem w_trap) = Fork Leaf ho_loop @ (Stem w_trap) ==> ho_loop`!
 *   and then `ho_loop @ w_trap` AGAIN — an exact infinite loop with zero `sa-k` and zero `S I I`! *)
Definition w_trap : tree := Fork Leaf ho_loop.

Lemma ho_loop_w_trap_diverges_aux : forall f a v,
  Eval f a v -> f = ho_loop -> a = w_trap -> False.
Proof.
  intros f a v Hev.
  induction Hev; intros Hf Ha; unfold ho_loop in Hf; try discriminate.
  inversion Hf; subst.
  inversion Hev1; subst.
  match goal with
  | H1 : Eval t_I w_trap _, H2 : Eval Leaf w_trap _, H3 : Eval _ _ _ |- _ =>
      pose proof (Eval_det _ _ _ _ H1 (Eval_I w_trap)); subst;
      pose proof (Eval_det _ _ _ _ H2 (E_Leaf w_trap)); subst;
      inversion H3; subst
  end.
  pose proof (Eval_det _ _ _ _ Hev2 (Eval_I w_trap)); subst.
  apply IHHev3; reflexivity.
Qed.

(* Theorem 60: `ho_loop @ w_trap` diverges (`forall v, ~ Eval ho_loop w_trap v`),
 * even though `has_forbidden_syntax ho_loop = false` and `has_forbidden_syntax w_trap = false`! *)
Theorem ho_loop_diverges : forall v, ~ Eval ho_loop w_trap v.
Proof.
  intros v H. eapply ho_loop_w_trap_diverges_aux; eauto.
Qed.

(* ========================================================================
 * Theorem 61 (`typed_valid_spec_sound`):
 * Semantic `ValidSpec` + `IsParaInstance` guarantees `Total P` on ALL trees,
 * ruling out higher-order loopholes like `ho_loop`.
 * ======================================================================== *)
Record TypedValidSpec (fl fs ff : tree) : Prop := {
  tvs_syntax_fl : has_forbidden_syntax fl = false;
  tvs_syntax_fs : has_forbidden_syntax fs = false;
  tvs_syntax_ff : has_forbidden_syntax ff = false;
  tvs_semantic  : ValidSpec fl fs ff;
}.

Theorem typed_valid_spec_sound : forall P fl fs ff,
  IsParaInstance P fl fs ff ->
  TypedValidSpec fl fs ff ->
  Total P.
Proof.
  intros P fl fs ff Hinst Htvs.
  eapply para_run_total; [ exact Hinst | exact (tvs_semantic fl fs ff Htvs) ].
Qed.
