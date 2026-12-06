(* CostEquiv.v — Formal exactness proofs for Rung 4 (`cost @ cost`):
 *   - Exact `v0` step-counting big-step semantics (`EvalCost`, matching
 *     `interpreter/lib/flat.ml` rule-for-rule)
 *   - Canonical LSB-first binary tree encoding (`bin_of_nat`, `bin_inc`, `bin_add`)
 *     matching `scripts/dialect/cost-static.sabra` and `cost-eval.sabra`
 *   - Exactness & totality of `cost-static` on all finite binary trees
 *   - Exact single-step agreement of `cost-eval` with `EvalCost` for all
 *     terminating applications `(fn, arg)` (including `cost-eval @ cost-eval`)! *)

From Stdlib Require Import Arith Bool PeanoNat Lia.
From TunaProofs Require Import TreeCalc.

(* ========================================================================
 * 1. Exact `v0` Step-Counting Big-Step Semantics (mirroring `flat.ml`)
 * ======================================================================== *)
Inductive EvalCost : tree -> tree -> nat -> tree -> Prop :=
| EC_Leaf : forall c,
    EvalCost Leaf c 0 (Stem c)
| EC_Stem : forall a c,
    EvalCost (Stem a) c 0 (Fork a c)
| EC_K : forall a c,
    EvalCost (Fork Leaf a) c 1 a
| EC_S : forall a b c k1 k2 k3 l r v,
    EvalCost a c k1 l ->
    EvalCost b c k2 r ->
    EvalCost l r k3 v ->
    EvalCost (Fork (Stem a) b) c (1 + k1 + k2 + k3) v
| EC_Tri_Leaf : forall a b c,
    EvalCost (Fork (Fork a b) c) Leaf 1 a
| EC_Tri_Stem : forall a b c u k1 v,
    EvalCost b u k1 v ->
    EvalCost (Fork (Fork a b) c) (Stem u) (1 + k1) v
| EC_Tri_Fork : forall a b c u v k1 k2 l r,
    EvalCost c u k1 l ->
    EvalCost l v k2 r ->
    EvalCost (Fork (Fork a b) c) (Fork u v) (1 + k1 + k2) r.

(* Theorem 6: `EvalCost` is deterministic in BOTH value and exact step count. *)
Theorem EvalCost_det : forall f a k1 r1 k2 r2,
  EvalCost f a k1 r1 ->
  EvalCost f a k2 r2 ->
  k1 = k2 /\ r1 = r2.
Proof.
  intros f a k1 r1 k2 r2 H1. revert k2 r2.
  induction H1; intros k2' r2' H2; inversion H2; subst; try (split; reflexivity).
  - (* EC_S *)
    assert (E1 : k1 = k0 /\ l = l0) by (apply IHEvalCost1; assumption).
    destruct E1 as [? ?]; subst.
    assert (E2 : k2 = k4 /\ r = r0) by (apply IHEvalCost2; assumption).
    destruct E2 as [? ?]; subst.
    assert (E3 : k3 = k5 /\ v = r2') by (apply IHEvalCost3; assumption).
    destruct E3 as [? ?]; subst.
    split; reflexivity.
  - (* EC_Tri_Stem *)
    assert (E1 : k1 = k0 /\ v = r2') by (apply IHEvalCost; assumption).
    destruct E1 as [? ?]; subst.
    split; reflexivity.
  - (* EC_Tri_Fork *)
    assert (E1 : k1 = k0 /\ l = l0) by (apply IHEvalCost1; assumption).
    destruct E1 as [? ?]; subst.
    assert (E2 : k2 = k3 /\ r = r2') by (apply IHEvalCost2; assumption).
    destruct E2 as [? ?]; subst.
    split; reflexivity.
Qed.

(* Theorem 7: `EvalCost` agrees exactly with `TreeCalc.Eval`. *)
Theorem EvalCost_iff_Eval : forall f a r,
  Eval f a r <-> exists k, EvalCost f a k r.
Proof.
  intros f a r; split.
  - intro H; induction H.
    + exists 0. apply EC_Leaf.
    + exists 0. apply EC_Stem.
    + exists 1. apply EC_K.
    + destruct IHEval1 as [k1 Hk1].
      destruct IHEval2 as [k2 Hk2].
      destruct IHEval3 as [k3 Hk3].
      exists (1 + k1 + k2 + k3). eapply EC_S; eauto.
    + exists 1. apply EC_Tri_Leaf.
    + destruct IHEval as [k1 Hk1].
      exists (1 + k1). apply EC_Tri_Stem; exact Hk1.
    + destruct IHEval1 as [k1 Hk1].
      destruct IHEval2 as [k2 Hk2].
      exists (1 + k1 + k2). eapply EC_Tri_Fork; eauto.
  - intros [k H]; induction H.
    + apply E_Leaf.
    + apply E_Stem.
    + apply E_K.
    + eapply E_S; eauto.
    + apply E_Tri_Leaf.
    + apply E_Tri_Stem; exact IHEvalCost.
    + eapply E_Tri_Fork; eauto.
Qed.

(* ========================================================================
 * 2. Canonical LSB-First Binary Tree Encoding (mirroring `cost-*.sabra`)
 *    0 = Leaf, 2n (n>0) = Stem n, 2n+1 = Fork Leaf n
 * ======================================================================== *)
Fixpoint bin_inc (b : tree) : tree :=
  match b with
  | Leaf => Fork Leaf Leaf
  | Stem n => Fork Leaf n
  | Fork _ n => Stem (bin_inc n)
  end.

Fixpoint bin_of_nat (n : nat) : tree :=
  match n with
  | 0 => Leaf
  | S k => bin_inc (bin_of_nat k)
  end.

Fixpoint bin_add (a b : tree) : tree :=
  match a with
  | Leaf => b
  | Stem ha =>
      match b with
      | Leaf => Stem ha
      | Stem hb => Stem (bin_add ha hb)
      | Fork _ hb => Fork Leaf (bin_add ha hb)
      end
  | Fork _ ha =>
      match b with
      | Leaf => Fork Leaf ha
      | Stem hb => Fork Leaf (bin_add ha hb)
      | Fork _ hb => Stem (bin_inc (bin_add ha hb))
      end
  end.

(* Value of a binary tree as a nat (for clean algebraic proofs). *)
Fixpoint nat_of_bin (b : tree) : nat :=
  match b with
  | Leaf => 0
  | Stem n => 2 * nat_of_bin n
  | Fork _ n => 2 * nat_of_bin n + 1
  end.

(* Canonical binary trees: no leading zero (`Stem Leaf`) and tags are `Leaf`. *)
Inductive IsCanonBin : tree -> Prop :=
| CB_Zero : IsCanonBin Leaf
| CB_Even : forall n, IsCanonBin n -> n <> Leaf -> IsCanonBin (Stem n)
| CB_Odd  : forall n, IsCanonBin n -> IsCanonBin (Fork Leaf n).

Lemma bin_inc_not_leaf : forall b, bin_inc b <> Leaf.
Proof. destruct b; simpl; discriminate. Qed.

Lemma bin_inc_canon : forall b, IsCanonBin b -> IsCanonBin (bin_inc b).
Proof.
  intros b H. induction H; simpl.
  - apply CB_Odd. apply CB_Zero.
  - apply CB_Odd. exact H.
  - apply CB_Even; [exact IHIsCanonBin | apply bin_inc_not_leaf].
Qed.

Lemma bin_of_nat_canon : forall n, IsCanonBin (bin_of_nat n).
Proof.
  induction n; simpl.
  - apply CB_Zero.
  - apply bin_inc_canon. exact IHn.
Qed.

Lemma nat_of_bin_inc : forall b, nat_of_bin (bin_inc b) = S (nat_of_bin b).
Proof.
  induction b; simpl; lia.
Qed.

Lemma nat_of_bin_of_nat : forall n, nat_of_bin (bin_of_nat n) = n.
Proof.
  induction n; simpl; [reflexivity | rewrite nat_of_bin_inc, IHn; reflexivity].
Qed.

Lemma nat_of_bin_add : forall a b,
  nat_of_bin (bin_add a b) = nat_of_bin a + nat_of_bin b.
Proof.
  induction a as [ | ha IH | tag _ ha IH ]; intro b; destruct b; simpl; try lia;
    try rewrite nat_of_bin_inc; rewrite IH; lia.
Qed.

Lemma bin_add_not_leaf : forall a b,
  IsCanonBin a -> IsCanonBin b -> a <> Leaf -> bin_add a b <> Leaf.
Proof.
  intros a b Ha Hb Hne.
  destruct a; [contradiction | | ]; destruct b; simpl; discriminate.
Qed.

Lemma bin_add_canon : forall a b,
  IsCanonBin a -> IsCanonBin b -> IsCanonBin (bin_add a b).
Proof.
  intros a b Ha. revert b.
  induction Ha; intros b Hb; simpl.
  - exact Hb.
  - destruct Hb; simpl.
    + apply CB_Even; assumption.
    + apply CB_Even; [apply IHHa; assumption | apply bin_add_not_leaf; assumption].
    + apply CB_Odd; apply IHHa; assumption.
  - destruct Hb; simpl.
    + apply CB_Odd; exact Ha.
    + apply CB_Odd; apply IHHa; assumption.
    + apply CB_Even; [apply bin_inc_canon; apply IHHa; assumption | apply bin_inc_not_leaf].
Qed.

(* Uniqueness: two canonical binary trees with the same value are identical! *)
Lemma nat_of_bin_pos : forall b, IsCanonBin b -> b <> Leaf -> nat_of_bin b > 0.
Proof.
  intros b H Hne. induction H; simpl in *; try contradiction; try lia.
  specialize (IHIsCanonBin H0). lia.
Qed.

Theorem canon_bin_inj : forall a b,
  IsCanonBin a -> IsCanonBin b ->
  nat_of_bin a = nat_of_bin b ->
  a = b.
Proof.
  intros a b Ha. revert b.
  induction Ha; intros b Hb Hval.
  - destruct Hb; simpl in *; try reflexivity; try lia.
    pose proof (nat_of_bin_pos _ Hb H). lia.
  - destruct Hb; simpl in *; try lia.
    + pose proof (nat_of_bin_pos _ Ha H). lia.
    + f_equal. apply IHHa; [exact Hb | lia].
  - destruct Hb; simpl in *; try lia.
    f_equal. apply IHHa; [exact Hb | lia].
Qed.

Corollary bin_add_of_nat : forall m n,
  bin_add (bin_of_nat m) (bin_of_nat n) = bin_of_nat (m + n).
Proof.
  intros m n.
  apply canon_bin_inj.
  - apply bin_add_canon; apply bin_of_nat_canon.
  - apply bin_of_nat_canon.
  - rewrite nat_of_bin_add, !nat_of_bin_of_nat. reflexivity.
Qed.

(* ========================================================================
 * 3. Exactness of `cost-static.sabra` on All Finite Trees
 * ======================================================================== *)
Fixpoint s_nodes (t : tree) : nat :=
  match t with
  | Leaf => 0
  | Stem u => s_nodes u
  | Fork l r =>
      let cur := match l with Stem _ => 1 | _ => 0 end in
      cur + s_nodes l + s_nodes r
  end.

Fixpoint triage_nodes (t : tree) : nat :=
  match t with
  | Leaf => 0
  | Stem u => triage_nodes u
  | Fork l r =>
      let cur := match l with Fork _ _ => 1 | _ => 0 end in
      cur + triage_nodes l + triage_nodes r
  end.

Definition static_profile (t : tree) : tree :=
  Fork (bin_of_nat (tsize t))
       (Fork (bin_of_nat (s_nodes t))
             (bin_of_nat (triage_nodes t))).

Record IsCostStatic (CS : tree) : Prop := {
  cs_leaf : Eval CS Leaf (Fork (bin_of_nat 1) (Fork Leaf Leaf));
  cs_stem : forall u n s tr,
    Eval CS u (Fork n (Fork s tr)) ->
    Eval CS (Stem u) (Fork (bin_inc n) (Fork s tr));
  cs_fork_k : forall r nl sl trl nr sr trr,
    Eval CS Leaf (Fork nl (Fork sl trl)) ->
    Eval CS r (Fork nr (Fork sr trr)) ->
    Eval CS (Fork Leaf r)
         (Fork (bin_inc (bin_add nl nr))
               (Fork (bin_add sl sr) (bin_add trl trr)));
  cs_fork_s : forall u r nl sl trl nr sr trr,
    Eval CS (Stem u) (Fork nl (Fork sl trl)) ->
    Eval CS r (Fork nr (Fork sr trr)) ->
    Eval CS (Fork (Stem u) r)
         (Fork (bin_inc (bin_add nl nr))
               (Fork (bin_inc (bin_add sl sr)) (bin_add trl trr)));
  cs_fork_tri : forall a b r nl sl trl nr sr trr,
    Eval CS (Fork a b) (Fork nl (Fork sl trl)) ->
    Eval CS r (Fork nr (Fork sr trr)) ->
    Eval CS (Fork (Fork a b) r)
         (Fork (bin_inc (bin_add nl nr))
               (Fork (bin_add sl sr) (bin_inc (bin_add trl trr))));
}.

(* Theorem 8: `cost-static` terminates on EVERY tree and returns exact
 * `(tsize t, s_nodes t, triage_nodes t)` in canonical binary (including
 * `cost-static @ cost-static`!). *)
Theorem cost_static_total_and_exact : forall CS,
  IsCostStatic CS ->
  forall t, Eval CS t (static_profile t).
Proof.
  intros CS HCS.
  induction t as [ | u IHu | l IHl r IHr ]; unfold static_profile in *; simpl.
  - apply (cs_leaf CS HCS).
  - apply (cs_stem CS HCS). exact IHu.
  - destruct l as [ | u | a b ];
      [ pose proof (cs_fork_k CS HCS r _ _ _ _ _ _ IHl IHr) as Hk
      | pose proof (cs_fork_s CS HCS u r _ _ _ _ _ _ IHl IHr) as Hk
      | pose proof (cs_fork_tri CS HCS a b r _ _ _ _ _ _ IHl IHr) as Hk ];
      rewrite !bin_add_of_nat in Hk;
      simpl in *;
      exact Hk.
Qed.

(* ========================================================================
 * 4. Exact Single-Step Soundness of `cost-eval.sabra`
 * ======================================================================== *)
Record IsCostEval (CE : tree) : Prop := {
  ce_leaf : forall arg,
    Eval CE (Fork Leaf arg) (Fork (Stem arg) Leaf);
  ce_stem : forall a arg,
    Eval CE (Fork (Stem a) arg) (Fork (Fork a arg) Leaf);
  ce_k : forall a arg,
    Eval CE (Fork (Fork Leaf a) arg) (Fork a (bin_of_nat 1));
  ce_s : forall a b arg vl kl vr kr vv kv,
    Eval CE (Fork a arg) (Fork vl kl) ->
    Eval CE (Fork b arg) (Fork vr kr) ->
    Eval CE (Fork vl vr) (Fork vv kv) ->
    Eval CE (Fork (Fork (Stem a) b) arg)
         (Fork vv (bin_inc (bin_add kl (bin_add kr kv))));
  ce_tri_leaf : forall a b c,
    Eval CE (Fork (Fork (Fork a b) c) Leaf) (Fork a (bin_of_nat 1));
  ce_tri_stem : forall a b c u v k1,
    Eval CE (Fork b u) (Fork v k1) ->
    Eval CE (Fork (Fork (Fork a b) c) (Stem u)) (Fork v (bin_inc k1));
  ce_tri_fork : forall a b c u v vl k1 vr k2,
    Eval CE (Fork c u) (Fork vl k1) ->
    Eval CE (Fork vl v) (Fork vr k2) ->
    Eval CE (Fork (Fork (Fork a b) c) (Fork u v))
         (Fork vr (bin_inc (bin_add k1 k2)));
}.

(* Theorem 9 (Exact `v0` Step Parity of `cost-eval`):
 * For EVERY terminating application `EvalCost fn arg k val` (including
 * self-application `fn = CE`, `arg = Fork fn0 arg0`!), `CE @ (Fork fn arg)`
 * returns `(val, bin_of_nat k)` — agreeing with tuna's `v0` step counter
 * down to the exact single step! *)
Theorem cost_eval_exact : forall CE,
  IsCostEval CE ->
  forall fn arg k val,
    EvalCost fn arg k val ->
    Eval CE (Fork fn arg) (Fork val (bin_of_nat k)).
Proof.
  intros CE HCE fn arg k val Hec.
  induction Hec.
  - apply (ce_leaf CE HCE).
  - apply (ce_stem CE HCE).
  - apply (ce_k CE HCE).
  - replace (bin_of_nat (1 + k1 + k2 + k3))
      with (bin_inc (bin_add (bin_of_nat k1) (bin_add (bin_of_nat k2) (bin_of_nat k3)))).
    + eapply (ce_s CE HCE); eauto.
    + rewrite !bin_add_of_nat. simpl. f_equal. f_equal. lia.
  - apply (ce_tri_leaf CE HCE).
  - simpl. apply (ce_tri_stem CE HCE). exact IHHec.
  - replace (bin_of_nat (1 + k1 + k2))
      with (bin_inc (bin_add (bin_of_nat k1) (bin_of_nat k2))).
    + eapply (ce_tri_fork CE HCE); eauto.
    + rewrite bin_add_of_nat. reflexivity.
Qed.
