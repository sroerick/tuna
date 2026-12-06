(* TreeCalc.v — Formal big-step semantics of tuna's v0 tree calculus.
 *
 * Matches `compiler/lib/bracket.ml` (`apply`) and `interpreter/lib/flat.ml`
 * rule-for-rule: Leaf builds a Stem, Stem builds a Fork, Fork(Leaf, a) is K,
 * Fork(Stem a, b) is S, and Fork(Fork a b, c) is 3-way triage. *)

From Stdlib Require Import Arith Bool.

Inductive tree : Type :=
| Leaf : tree
| Stem : tree -> tree
| Fork : tree -> tree -> tree.

(* Big-step tree calculus application: `Eval f a r` means `f @ a ==> r`. *)
Inductive Eval : tree -> tree -> tree -> Prop :=
| E_Leaf : forall c,
    Eval Leaf c (Stem c)
| E_Stem : forall a c,
    Eval (Stem a) c (Fork a c)
| E_K : forall a c,
    Eval (Fork Leaf a) c a
| E_S : forall a b c l r v,
    Eval a c l ->
    Eval b c r ->
    Eval l r v ->
    Eval (Fork (Stem a) b) c v
| E_Tri_Leaf : forall a b c,
    Eval (Fork (Fork a b) c) Leaf a
| E_Tri_Stem : forall a b c u v,
    Eval b u v ->
    Eval (Fork (Fork a b) c) (Stem u) v
| E_Tri_Fork : forall a b c u v l r,
    Eval c u l ->
    Eval l v r ->
    Eval (Fork (Fork a b) c) (Fork u v) r.

(* Theorem 1: v0 tree calculus evaluation is deterministic. *)
Theorem Eval_det : forall f a r1 r2,
  Eval f a r1 -> Eval f a r2 -> r1 = r2.
Proof.
  intros f a r1 r2 H1.
  revert r2.
  induction H1; intros r2 H2; inversion H2; subst; try reflexivity.
  - (* E_S *)
    assert (Hl : l = l0) by (apply IHEval1; assumption).
    assert (Hr : r = r0) by (apply IHEval2; assumption).
    subst. apply IHEval3. assumption.
  - (* E_Tri_Stem *)
    apply IHEval. assumption.
  - (* E_Tri_Fork *)
    assert (Hl : l = l0) by (apply IHEval1; assumption).
    subst. apply IHEval2. assumption.
Qed.

(* Standard combinators as normal-form trees. *)
Definition t_true : tree := Stem Leaf.
Definition t_false : tree := Leaf.
Definition t_K (a : tree) : tree := Fork Leaf a.
Definition t_S (a b : tree) : tree := Fork (Stem a) b.
Definition t_I : tree := Fork (Stem (Stem Leaf)) Leaf.

Lemma Eval_I : forall x, Eval t_I x x.
Proof.
  intro x.
  unfold t_I.
  eapply E_S.
  - apply E_Stem.
  - apply E_Leaf.
  - apply E_K.
Qed.

(* Peano natural numbers as stem chains: 0 = Leaf, S n = Stem (peano n). *)
Fixpoint peano (n : nat) : tree :=
  match n with
  | 0 => Leaf
  | S k => Stem (peano k)
  end.

Lemma peano_inj : forall m n, peano m = peano n -> m = n.
Proof.
  induction m; destruct n; simpl; intro H; try reflexivity; try discriminate.
  inversion H. f_equal. apply IHm. assumption.
Qed.

(* Tree size, useful for structural-descent arguments. *)
Fixpoint tsize (t : tree) : nat :=
  match t with
  | Leaf => 1
  | Stem u => S (tsize u)
  | Fork l r => S (tsize l + tsize r)
  end.

(* Multi-argument curried application helpers for readability. *)
Definition Eval2 (f a b r : tree) : Prop :=
  exists f1, Eval f a f1 /\ Eval f1 b r.

Definition Eval3 (f a b c r : tree) : Prop :=
  exists f1 f2, Eval f a f1 /\ Eval f1 b f2 /\ Eval f2 c r.

Definition Eval4 (f a b c d r : tree) : Prop :=
  exists f1 f2 f3, Eval f a f1 /\ Eval f1 b f2 /\ Eval f2 c f3 /\ Eval f3 d r.

Lemma Eval2_det : forall f a b r1 r2,
  Eval2 f a b r1 -> Eval2 f a b r2 -> r1 = r2.
Proof.
  intros f a b r1 r2 [f1 [H1 H2]] [f1' [H1' H2']].
  assert (f1 = f1') by (eapply Eval_det; eauto). subst.
  eapply Eval_det; eauto.
Qed.
