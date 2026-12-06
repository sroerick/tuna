(* DemandSharing.v — Axiom-Free Soundness, Completeness, Garden Persistence,
 * and Cycle-Detection (No-False-Loop) Verification of Tuna's `v1` Demand-Sharing
 * Evaluator (`interpreter/lib/flat.ml` / `prim_eval.ml`).
 *
 * Models the exact `v1` semantics:
 *   - Wrapper applications (`Leaf @ x = Stem x`, `Stem a @ x = Fork a x`) are
 *     free and unmemoized.
 *   - Triage firings (`Fork l r @ x`) check:
 *       1. `memo` (per-run answers + preloaded cross-run `garden`): free hit.
 *       2. `inflight` call stack: re-entry immediately reports `V1_Loop`.
 *       3. Otherwise consume 1 fuel, evaluate sub-calls with `(f, x)` pushed
 *          onto `inflight`, and insert `(f, x, v)` into `memo`.
 *
 * Proves axiom-free (`Closed under the global context`):
 *   - `v1_sound`: Every `V1_Ok v m'` preserves `Eval f x v` and `MemoValid m'`.
 *   - `v1_agrees_with_v0`: `v1` and `v0` always produce the exact same tree.
 *   - `v1_garden_sound`: Multi-run demand-memo garden chaining is sound.
 *   - `v1_no_false_loop`: `v1` NEVER falsely reports `V1_Loop` on any
 *     `v0`-terminating computation (cycle detection is sound!).
 *   - `v1_complete_from_v0`: Every `v0`-terminating computation terminates
 *     under `v1` with the identical normal form for any valid preloaded garden. *)

From Stdlib Require Import Arith Bool List Lia.
From TunaProofs Require Import TreeCalc Intensional.
Import ListNotations.

Definition Memo := list (tree * tree * tree).
Definition Inflight := list (tree * tree).

Inductive v1_res : Type :=
  | V1_Ok (v : tree) (m' : Memo)
  | V1_Loop
  | V1_Fuel.

Fixpoint memo_lookup (m : Memo) (f x : tree) : option tree :=
  match m with
  | [] => None
  | (f', x', v) :: rest =>
      if andb (tree_eqb f f') (tree_eqb x x') then Some v
      else memo_lookup rest f x
  end.

Fixpoint inflight_mem (inf : Inflight) (f x : tree) : bool :=
  match inf with
  | [] => false
  | (f', x') :: rest =>
      if andb (tree_eqb f f') (tree_eqb x x') then true
      else inflight_mem rest f x
  end.

Definition MemoValid (m : Memo) : Prop :=
  forall f x v, In (f, x, v) m -> Eval f x v.

Lemma memo_lookup_in : forall m f x v,
  memo_lookup m f x = Some v -> In (f, x, v) m.
Proof.
  induction m as [ | [[f' x'] v'] rest IH ]; intros f x v H; simpl in H.
  - discriminate.
  - destruct (tree_eqb f f' && tree_eqb x x') eqn:E.
    + inversion H; subst.
      apply andb_true_iff in E as [Ef Ex].
      apply tree_eqb_true_iff in Ef; subst.
      apply tree_eqb_true_iff in Ex; subst.
      left; reflexivity.
    + right; apply IH; exact H.
Qed.

Lemma inflight_mem_true_iff : forall inf f x,
  inflight_mem inf f x = true <-> In (f, x) inf.
Proof.
  induction inf as [ | [f' x'] rest IH ]; intros f x; simpl.
  - split; [ discriminate | contradiction ].
  - destruct (tree_eqb f f' && tree_eqb x x') eqn:E.
    + apply andb_true_iff in E as [Ef Ex].
      apply tree_eqb_true_iff in Ef; subst.
      apply tree_eqb_true_iff in Ex; subst.
      split; [ intros _; left; reflexivity | intros _; reflexivity ].
    + rewrite IH. split.
      * intro H; right; exact H.
      * intros [Heq | Hin].
        -- inversion Heq; subst.
           rewrite (proj2 (tree_eqb_true_iff _ _) eq_refl) in E.
           rewrite (proj2 (tree_eqb_true_iff _ _) eq_refl) in E.
           discriminate.
        -- exact Hin.
Qed.

Lemma memo_valid_cons : forall m f x v,
  MemoValid m -> Eval f x v -> MemoValid ((f, x, v) :: m).
Proof.
  intros m f x v Hm Hev f' x' v' [Heq | Hin].
  - inversion Heq; subst; exact Hev.
  - apply Hm; exact Hin.
Qed.

(* Fuel-indexed `v1` demand-sharing evaluator (exact match to `Flat.ml` / `Prim_eval.ml`). *)
Fixpoint eval_v1 (fuel : nat) (m : Memo) (inf : Inflight) (f x : tree) : v1_res :=
  match f with
  | Leaf => V1_Ok (Stem x) m
  | Stem a => V1_Ok (Fork a x) m
  | Fork l r =>
      match memo_lookup m f x with
      | Some v => V1_Ok v m
      | None =>
          if inflight_mem inf f x then V1_Loop
          else
            match fuel with
            | 0 => V1_Fuel
            | S fuel' =>
                let inf' := (f, x) :: inf in
                match l with
                | Leaf =>
                    V1_Ok r ((f, x, r) :: m)
                | Stem a =>
                    match eval_v1 fuel' m inf' a x with
                    | V1_Ok v1 m1 =>
                        match eval_v1 fuel' m1 inf' r x with
                        | V1_Ok v2 m2 =>
                            match eval_v1 fuel' m2 inf' v1 v2 with
                            | V1_Ok v m3 => V1_Ok v ((f, x, v) :: m3)
                            | err => err
                            end
                        | err => err
                        end
                    | err => err
                    end
                | Fork a b =>
                    match x with
                    | Leaf =>
                        V1_Ok a ((f, x, a) :: m)
                    | Stem u =>
                        match eval_v1 fuel' m inf' b u with
                        | V1_Ok v m1 => V1_Ok v ((f, x, v) :: m1)
                        | err => err
                        end
                    | Fork u w =>
                        match eval_v1 fuel' m inf' r u with
                        | V1_Ok v1 m1 =>
                            match eval_v1 fuel' m1 inf' v1 w with
                            | V1_Ok v m2 => V1_Ok v ((f, x, v) :: m2)
                            | err => err
                            end
                        | err => err
                        end
                    end
                end
            end
      end
  end.

(* ========================================================================
 * 1. Soundness & Agreement with `v0` (`Eval`)
 * ======================================================================== *)

(* Theorem 69: `eval_v1` is sound and preserves `MemoValid` (covers both
   per-run memoization and preloaded cross-run demand-memo gardens!). *)
Theorem v1_sound : forall fuel m inf f x v m',
  MemoValid m ->
  eval_v1 fuel m inf f x = V1_Ok v m' ->
  Eval f x v /\ MemoValid m'.
Proof.
  induction fuel as [ | fuel' IH ]; intros m inf f x v m' Hm Hres;
    destruct f as [ | a | l r ]; simpl in Hres.
  - (* Leaf, fuel=0 *)
    inversion Hres; subst; split; [ apply E_Leaf | exact Hm ].
  - (* Stem, fuel=0 *)
    inversion Hres; subst; split; [ apply E_Stem | exact Hm ].
  - (* Fork, fuel=0 *)
    destruct (memo_lookup m (Fork l r) x) eqn:Elook.
    + inversion Hres; subst.
      split; [ apply Hm; apply memo_lookup_in; exact Elook | exact Hm ].
    + destruct (inflight_mem inf (Fork l r) x); discriminate.
  - (* Leaf, S fuel' *)
    inversion Hres; subst; split; [ apply E_Leaf | exact Hm ].
  - (* Stem, S fuel' *)
    inversion Hres; subst; split; [ apply E_Stem | exact Hm ].
  - (* Fork, S fuel' *)
    destruct (memo_lookup m (Fork l r) x) eqn:Elook.
    + inversion Hres; subst.
      split; [ apply Hm; apply memo_lookup_in; exact Elook | exact Hm ].
    + destruct (inflight_mem inf (Fork l r) x); [ discriminate | ].
      destruct l as [ | a | a b ].
      * (* K rule *)
        inversion Hres; subst.
        split; [ apply E_K | apply memo_valid_cons; [ exact Hm | apply E_K ] ].
      * (* S rule *)
        destruct (eval_v1 fuel' m ((Fork (Stem a) r, x) :: inf) a x) as [ v1 m1 | | ] eqn:E1;
          try discriminate.
        destruct (IH _ _ _ _ _ _ Hm E1) as [Hev1 Hm1].
        destruct (eval_v1 fuel' m1 ((Fork (Stem a) r, x) :: inf) r x) as [ v2 m2 | | ] eqn:E2;
          try discriminate.
        destruct (IH _ _ _ _ _ _ Hm1 E2) as [Hev2 Hm2].
        destruct (eval_v1 fuel' m2 ((Fork (Stem a) r, x) :: inf) v1 v2) as [ v3 m3 | | ] eqn:E3;
          try discriminate.
        destruct (IH _ _ _ _ _ _ Hm2 E3) as [Hev3 Hm3].
        inversion Hres; subst.
        assert (Htot : Eval (Fork (Stem a) r) x v) by (eapply E_S; eauto).
        split; [ exact Htot | apply memo_valid_cons; assumption ].
      * (* Triage rule *)
        destruct x as [ | u | u w ].
        -- inversion Hres; subst.
           split; [ apply E_Tri_Leaf | apply memo_valid_cons; [ exact Hm | apply E_Tri_Leaf ] ].
        -- destruct (eval_v1 fuel' m ((Fork (Fork a b) r, Stem u) :: inf) b u) as [ v1 m1 | | ] eqn:E1;
             try discriminate.
           destruct (IH _ _ _ _ _ _ Hm E1) as [Hev1 Hm1].
           inversion Hres; subst.
           assert (Htot : Eval (Fork (Fork a b) r) (Stem u) v) by (apply E_Tri_Stem; exact Hev1).
           split; [ exact Htot | apply memo_valid_cons; assumption ].
        -- destruct (eval_v1 fuel' m ((Fork (Fork a b) r, Fork u w) :: inf) r u) as [ v1 m1 | | ] eqn:E1;
             try discriminate.
           destruct (IH _ _ _ _ _ _ Hm E1) as [Hev1 Hm1].
           destruct (eval_v1 fuel' m1 ((Fork (Fork a b) r, Fork u w) :: inf) v1 w) as [ v2 m2 | | ] eqn:E2;
             try discriminate.
           destruct (IH _ _ _ _ _ _ Hm1 E2) as [Hev2 Hm2].
           inversion Hres; subst.
           assert (Htot : Eval (Fork (Fork a b) r) (Fork u w) v) by (eapply E_Tri_Fork; eauto).
           split; [ exact Htot | apply memo_valid_cons; assumption ].
Qed.

(* Theorem 70: Whenever both `v1` and `v0` produce normal forms, they are identical. *)
Theorem v1_agrees_with_v0 : forall fuel m inf f x v1 m' v0,
  MemoValid m ->
  eval_v1 fuel m inf f x = V1_Ok v1 m' ->
  Eval f x v0 ->
  v1 = v0.
Proof.
  intros fuel m inf f x v1 m' v0 Hm H1 H0.
  destruct (v1_sound _ _ _ _ _ _ _ Hm H1) as [Hv1 _].
  eapply Eval_det; [ exact Hv1 | exact H0 ].
Qed.

(* Theorem 71: Cross-run demand-memo garden chaining is sound: feeding run 1's
   resulting memo table as run 2's preloaded garden always yields valid `v0` results. *)
Theorem v1_garden_sound : forall fuel1 fuel2 g0 f1 x1 v1 g1 f2 x2 v2 g2,
  MemoValid g0 ->
  eval_v1 fuel1 g0 [] f1 x1 = V1_Ok v1 g1 ->
  eval_v1 fuel2 g1 [] f2 x2 = V1_Ok v2 g2 ->
  Eval f1 x1 v1 /\ Eval f2 x2 v2 /\ MemoValid g2.
Proof.
  intros fuel1 fuel2 g0 f1 x1 v1 g1 f2 x2 v2 g2 Hg0 H1 H2.
  destruct (v1_sound _ _ _ _ _ _ _ Hg0 H1) as [Hev1 Hg1].
  destruct (v1_sound _ _ _ _ _ _ _ Hg1 H2) as [Hev2 Hg2].
  repeat split; assumption.
Qed.

(* ========================================================================
 * 2. Height-Indexed Derivation, Cycle-Detection Soundness & Completeness
 * ======================================================================== *)

(* Exact derivation height of `Eval` (strictly decreases across every triage sub-call). *)
Inductive EvalH : tree -> tree -> tree -> nat -> Prop :=
  | EH_Leaf : forall y,
      EvalH Leaf y (Stem y) 0
  | EH_Stem : forall x y,
      EvalH (Stem x) y (Fork x y) 0
  | EH_K : forall y z,
      EvalH (Fork Leaf y) z y 1
  | EH_S : forall x y z v1 v2 v h1 h2 h3,
      EvalH x z v1 h1 ->
      EvalH y z v2 h2 ->
      EvalH v1 v2 v h3 ->
      EvalH (Fork (Stem x) y) z v (S (max h1 (max h2 h3)))
  | EH_Tri_Leaf : forall w x y,
      EvalH (Fork (Fork w x) y) Leaf w 1
  | EH_Tri_Stem : forall w x y u v h1,
      EvalH x u v h1 ->
      EvalH (Fork (Fork w x) y) (Stem u) v (S h1)
  | EH_Tri_Fork : forall w x y u z v1 v h1 h2,
      EvalH y u v1 h1 ->
      EvalH v1 z v h2 ->
      EvalH (Fork (Fork w x) y) (Fork u z) v (S (max h1 h2)).

Lemma Eval_to_EvalH : forall f x v,
  Eval f x v -> exists h, EvalH f x v h.
Proof.
  induction 1.
  - exists 0; apply EH_Leaf.
  - exists 0; apply EH_Stem.
  - exists 1; apply EH_K.
  - destruct IHEval1 as [h1 Ha].
    destruct IHEval2 as [h2 Hb].
    destruct IHEval3 as [h3 Hc].
    exists (S (max h1 (max h2 h3))). eapply EH_S; eauto.
  - exists 1; apply EH_Tri_Leaf.
  - destruct IHEval as [h1 Ha].
    exists (S h1). apply EH_Tri_Stem; exact Ha.
  - destruct IHEval1 as [h1 Ha].
    destruct IHEval2 as [h2 Hb].
    exists (S (max h1 h2)). eapply EH_Tri_Fork; eauto.
Qed.

Lemma EvalH_det : forall f x v1 h1 v2 h2,
  EvalH f x v1 h1 -> EvalH f x v2 h2 -> v1 = v2 /\ h1 = h2.
Proof.
  intros f x v1 h1 v2 h2 H1.
  revert v2 h2.
  induction H1; intros v' h' H2.
  - inversion H2; subst; split; reflexivity.
  - inversion H2; subst; split; reflexivity.
  - inversion H2; subst; split; reflexivity.
  - inversion H2 as [ | | | ? ? ? ? ? ? ? ? ? Ha Hb Hc | | | ]; subst.
    destruct (IHEvalH1 _ _ Ha) as [<- <-].
    destruct (IHEvalH2 _ _ Hb) as [<- <-].
    destruct (IHEvalH3 _ _ Hc) as [<- <-].
    split; reflexivity.
  - inversion H2; subst; split; reflexivity.
  - inversion H2 as [ | | | | | ? ? ? ? ? ? Ha | ]; subst.
    destruct (IHEvalH _ _ Ha) as [<- <-].
    split; reflexivity.
  - inversion H2 as [ | | | | | | ? ? ? ? ? ? ? ? ? Ha Hb ]; subst.
    destruct (IHEvalH1 _ _ Ha) as [<- <-].
    destruct (IHEvalH2 _ _ Hb) as [<- <-].
    split; reflexivity.
Qed.

(* Strict stack height invariant: every in-flight firing has a strictly larger
   derivation height than the current sub-goal `h` (or diverges). *)
Definition StackStrictlyHigher (inf : Inflight) (h : nat) : Prop :=
  forall f' x' v' h', In (f', x') inf -> EvalH f' x' v' h' -> h < h'.

Lemma not_in_inflight_of_higher : forall inf f x v h,
  EvalH f x v h ->
  StackStrictlyHigher inf h ->
  inflight_mem inf f x = false.
Proof.
  intros inf f x v h Heh Hst.
  destruct (inflight_mem inf f x) eqn:Emem; [ | reflexivity ].
  apply inflight_mem_true_iff in Emem.
  pose proof (Hst f x v h Emem Heh) as Hlt.
  lia.
Qed.

Lemma stack_push_higher : forall inf f x v h h_sub,
  EvalH f x v h ->
  h_sub < h ->
  StackStrictlyHigher inf h ->
  StackStrictlyHigher ((f, x) :: inf) h_sub.
Proof.
  intros inf f x v h h_sub Heh Hlt Hst f' x' v' h' [Heq | Hin] Heh'.
  - inversion Heq; subst.
    destruct (EvalH_det _ _ _ _ _ _ Heh Heh') as [_ <-].
    exact Hlt.
  - pose proof (Hst _ _ _ _ Hin Heh') as Hlt2. lia.
Qed.

(* Master helper: if `EvalH f x v h`, `MemoValid m`, `StackStrictlyHigher inf h`,
   and `fuel >= h`, then `eval_v1` ALWAYS succeeds with `V1_Ok v m'` (never `V1_Loop`,
   never `V1_Fuel`!). *)
Lemma v1_complete_aux : forall f x v h,
  EvalH f x v h ->
  forall fuel m inf,
    h <= fuel ->
    MemoValid m ->
    StackStrictlyHigher inf h ->
    exists m', eval_v1 fuel m inf f x = V1_Ok v m' /\ MemoValid m'.
Proof.
  induction 1; intros fuel m inf Hfuel Hm Hst.
  - (* EH_Leaf *)
    exists m. destruct fuel; simpl; split; [ reflexivity | exact Hm | reflexivity | exact Hm ].
  - (* EH_Stem *)
    exists m. destruct fuel; simpl; split; [ reflexivity | exact Hm | reflexivity | exact Hm ].
  - (* EH_K *)
    destruct fuel as [ | fuel' ]; [ lia | ].
    simpl.
    destruct (memo_lookup m (Fork Leaf y) z) as [ vm | ] eqn:Elook.
    + exists m. split; [ | exact Hm ].
      pose proof (Hm _ _ _ (memo_lookup_in _ _ _ _ Elook)) as Hvm.
      pose proof (Eval_det _ _ _ _ Hvm (E_K y z)) as ->.
      reflexivity.
    + rewrite (not_in_inflight_of_higher inf _ _ _ _ (EH_K y z) Hst).
      exists ((Fork Leaf y, z, y) :: m).
      split; [ reflexivity | apply memo_valid_cons; [ exact Hm | apply E_K ] ].
  - (* EH_S *)
    destruct fuel as [ | fuel' ]; [ lia | ].
    simpl.
    destruct (memo_lookup m (Fork (Stem x) y) z) as [ vm | ] eqn:Elook.
    + exists m. split; [ | exact Hm ].
      pose proof (Hm _ _ _ (memo_lookup_in _ _ _ _ Elook)) as Hvm.
      assert (Hev : Eval (Fork (Stem x) y) z v).
      { assert (H1e : Eval x z v1). { destruct (IHEvalH1 fuel' m ((Fork (Stem x) y, z) :: inf)) as [m1 [Hr1 _]]; try lia; try exact Hm.
          - eapply stack_push_higher; [ eapply EH_S; eauto | lia | exact Hst ].
          - exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm Hr1)). }
        assert (H2e : Eval y z v2). { destruct (IHEvalH2 fuel' m ((Fork (Stem x) y, z) :: inf)) as [m2 [Hr2 _]]; try lia; try exact Hm.
          - eapply stack_push_higher; [ eapply EH_S; eauto | lia | exact Hst ].
          - exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm Hr2)). }
        assert (H3e : Eval v1 v2 v). { destruct (IHEvalH3 fuel' m ((Fork (Stem x) y, z) :: inf)) as [m3 [Hr3 _]]; try lia; try exact Hm.
          - eapply stack_push_higher; [ eapply EH_S; eauto | lia | exact Hst ].
          - exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm Hr3)). }
        eapply E_S; eauto. }
      pose proof (Eval_det _ _ _ _ Hvm Hev) as ->. reflexivity.
    + assert (Hself : EvalH (Fork (Stem x) y) z v (S (max h1 (max h2 h3)))) by (eapply EH_S; eauto).
      rewrite (not_in_inflight_of_higher inf _ _ _ _ Hself Hst).
      destruct (IHEvalH1 fuel' m ((Fork (Stem x) y, z) :: inf)) as [m1 [Hr1 Hm1]];
        [ lia | exact Hm | eapply stack_push_higher; [ exact Hself | lia | exact Hst ] | ].
      rewrite Hr1.
      destruct (IHEvalH2 fuel' m1 ((Fork (Stem x) y, z) :: inf)) as [m2 [Hr2 Hm2]];
        [ lia | exact Hm1 | eapply stack_push_higher; [ exact Hself | lia | exact Hst ] | ].
      rewrite Hr2.
      destruct (IHEvalH3 fuel' m2 ((Fork (Stem x) y, z) :: inf)) as [m3 [Hr3 Hm3]];
        [ lia | exact Hm2 | eapply stack_push_higher; [ exact Hself | lia | exact Hst ] | ].
      rewrite Hr3.
      exists ((Fork (Stem x) y, z, v) :: m3).
      split; [ reflexivity | ].
      apply memo_valid_cons; [ exact Hm3 | ].
      eapply E_S.
      * exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm Hr1)).
      * exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm1 Hr2)).
      * exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm2 Hr3)).
  - (* EH_Tri_Leaf *)
    destruct fuel as [ | fuel' ]; [ lia | ].
    simpl.
    destruct (memo_lookup m (Fork (Fork w x) y) Leaf) as [ vm | ] eqn:Elook.
    + exists m. split; [ | exact Hm ].
      pose proof (Hm _ _ _ (memo_lookup_in _ _ _ _ Elook)) as Hvm.
      pose proof (Eval_det _ _ _ _ Hvm (E_Tri_Leaf w x y)) as ->.
      reflexivity.
    + rewrite (not_in_inflight_of_higher inf _ _ _ _ (EH_Tri_Leaf w x y) Hst).
      exists ((Fork (Fork w x) y, Leaf, w) :: m).
      split; [ reflexivity | apply memo_valid_cons; [ exact Hm | apply E_Tri_Leaf ] ].
  - (* EH_Tri_Stem *)
    destruct fuel as [ | fuel' ]; [ lia | ].
    simpl.
    destruct (memo_lookup m (Fork (Fork w x) y) (Stem u)) as [ vm | ] eqn:Elook.
    + exists m. split; [ | exact Hm ].
      pose proof (Hm _ _ _ (memo_lookup_in _ _ _ _ Elook)) as Hvm.
      assert (Hself : EvalH (Fork (Fork w x) y) (Stem u) v (S h1)) by (apply EH_Tri_Stem; exact H).
      destruct (IHEvalH fuel' m ((Fork (Fork w x) y, Stem u) :: inf)) as [m1 [Hr1 _]];
        [ lia | exact Hm | eapply stack_push_higher; [ exact Hself | lia | exact Hst ] | ].
      pose proof (E_Tri_Stem w x y u v (proj1 (v1_sound _ _ _ _ _ _ _ Hm Hr1))) as Hev.
      pose proof (Eval_det _ _ _ _ Hvm Hev) as ->. reflexivity.
    + assert (Hself : EvalH (Fork (Fork w x) y) (Stem u) v (S h1)) by (apply EH_Tri_Stem; exact H).
      rewrite (not_in_inflight_of_higher inf _ _ _ _ Hself Hst).
      destruct (IHEvalH fuel' m ((Fork (Fork w x) y, Stem u) :: inf)) as [m1 [Hr1 Hm1]];
        [ lia | exact Hm | eapply stack_push_higher; [ exact Hself | lia | exact Hst ] | ].
      rewrite Hr1.
      exists ((Fork (Fork w x) y, Stem u, v) :: m1).
      split; [ reflexivity | ].
      apply memo_valid_cons; [ exact Hm1 | ].
      apply E_Tri_Stem. exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm Hr1)).
  - (* EH_Tri_Fork *)
    destruct fuel as [ | fuel' ]; [ lia | ].
    simpl.
    destruct (memo_lookup m (Fork (Fork w x) y) (Fork u z)) as [ vm | ] eqn:Elook.
    + exists m. split; [ | exact Hm ].
      pose proof (Hm _ _ _ (memo_lookup_in _ _ _ _ Elook)) as Hvm.
      assert (Hself : EvalH (Fork (Fork w x) y) (Fork u z) v (S (max h1 h2))) by (eapply EH_Tri_Fork; eauto).
      destruct (IHEvalH1 fuel' m ((Fork (Fork w x) y, Fork u z) :: inf)) as [m1 [Hr1 Hm1]];
        [ lia | exact Hm | eapply stack_push_higher; [ exact Hself | lia | exact Hst ] | ].
      destruct (IHEvalH2 fuel' m1 ((Fork (Fork w x) y, Fork u z) :: inf)) as [m2 [Hr2 _]];
        [ lia | exact Hm1 | eapply stack_push_higher; [ exact Hself | lia | exact Hst ] | ].
      assert (Hev : Eval (Fork (Fork w x) y) (Fork u z) v).
      { eapply E_Tri_Fork; [ exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm Hr1))
                           | exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm1 Hr2)) ]. }
      pose proof (Eval_det _ _ _ _ Hvm Hev) as ->. reflexivity.
    + assert (Hself : EvalH (Fork (Fork w x) y) (Fork u z) v (S (max h1 h2))) by (eapply EH_Tri_Fork; eauto).
      rewrite (not_in_inflight_of_higher inf _ _ _ _ Hself Hst).
      destruct (IHEvalH1 fuel' m ((Fork (Fork w x) y, Fork u z) :: inf)) as [m1 [Hr1 Hm1]];
        [ lia | exact Hm | eapply stack_push_higher; [ exact Hself | lia | exact Hst ] | ].
      rewrite Hr1.
      destruct (IHEvalH2 fuel' m1 ((Fork (Fork w x) y, Fork u z) :: inf)) as [m2 [Hr2 Hm2]];
        [ lia | exact Hm1 | eapply stack_push_higher; [ exact Hself | lia | exact Hst ] | ].
      rewrite Hr2.
      exists ((Fork (Fork w x) y, Fork u z, v) :: m2).
      split; [ reflexivity | ].
      apply memo_valid_cons; [ exact Hm2 | ].
      eapply E_Tri_Fork.
      * exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm Hr1)).
      * exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm1 Hr2)).
Qed.

(* Theorem 72: Cycle detection soundness (`v1_no_false_loop`):
   `eval_v1` starting from an empty call stack and ANY valid garden NEVER
   reports `V1_Loop` on a `v0`-terminating computation (for ANY fuel!). *)
Theorem v1_no_false_loop : forall f x v fuel m,
  Eval f x v ->
  MemoValid m ->
  eval_v1 fuel m [] f x <> V1_Loop.
Proof.
  intros f x v fuel m Hev Hm.
  destruct (Eval_to_EvalH _ _ _ Hev) as [h Heh].
  (* Generalize over arbitrary fuel and StackStrictlyHigher inf *)
  assert (Hgen : forall f0 x0 v0 h0, EvalH f0 x0 v0 h0 ->
            forall fl m0 inf0, MemoValid m0 -> StackStrictlyHigher inf0 h0 ->
              eval_v1 fl m0 inf0 f0 x0 <> V1_Loop).
  { induction 1; intros fl m0 inf0 Hm0 Hst; destruct fl as [ | fl' ]; simpl;
      try discriminate.
    - (* EH_K, fl=0 *)
      destruct (memo_lookup m0 (Fork Leaf y) z); [ discriminate | ].
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ (EH_K y z) Hst); discriminate.
    - (* EH_K, S fl' *)
      destruct (memo_lookup m0 (Fork Leaf y) z); [ discriminate | ].
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ (EH_K y z) Hst); discriminate.
    - (* EH_S, fl=0 *)
      destruct (memo_lookup m0 (Fork (Stem x0) y) z); [ discriminate | ].
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ (EH_S _ _ _ _ _ _ _ _ _ H H0 H1) Hst); discriminate.
    - (* EH_S, S fl' *)
      destruct (memo_lookup m0 (Fork (Stem x0) y) z); [ discriminate | ].
      assert (Hs : EvalH (Fork (Stem x0) y) z v0 (S (max h1 (max h2 h3)))) by (eapply EH_S; eauto).
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ Hs Hst).
      destruct (eval_v1 fl' m0 ((Fork (Stem x0) y, z) :: inf0) x0 z) as [ va ma | | ] eqn:E1.
      + destruct (v1_sound _ _ _ _ _ _ _ Hm0 E1) as [Heva Hma].
        assert (Hva : va = v1).
        { destruct (v1_complete_aux _ _ _ _ H h1 m0 [] (le_n _) Hm0) as [mx [Hrx _]];
            [ intros ? ? ? ? Hin; inversion Hin | ].
          eapply Eval_det; [ exact Heva | exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm0 Hrx)) ]. }
        subst va.
        destruct (eval_v1 fl' ma ((Fork (Stem x0) y, z) :: inf0) y z) as [ vb mb | | ] eqn:E2.
        * destruct (v1_sound _ _ _ _ _ _ _ Hma E2) as [Hevb Hmb].
          assert (Hvb : vb = v2).
          { destruct (v1_complete_aux _ _ _ _ H0 h2 ma [] (le_n _) Hma) as [mx [Hrx _]];
              [ intros ? ? ? ? Hin; inversion Hin | ].
            eapply Eval_det; [ exact Hevb | exact (proj1 (v1_sound _ _ _ _ _ _ _ Hma Hrx)) ]. }
          subst vb.
          destruct (eval_v1 fl' mb ((Fork (Stem x0) y, z) :: inf0) v1 v2) as [ vc mc | | ] eqn:E3.
          -- discriminate.
          -- exfalso. eapply IHEvalH3; [ exact Hmb | eapply stack_push_higher; [ exact Hs | lia | exact Hst ] | exact E3 ].
          -- discriminate.
        * exfalso. eapply IHEvalH2; [ exact Hma | eapply stack_push_higher; [ exact Hs | lia | exact Hst ] | exact E2 ].
        * discriminate.
      + exfalso. eapply IHEvalH1; [ exact Hm0 | eapply stack_push_higher; [ exact Hs | lia | exact Hst ] | exact E1 ].
      + discriminate.
    - (* EH_Tri_Leaf, fl=0 *)
      destruct (memo_lookup m0 (Fork (Fork w x0) y) Leaf); [ discriminate | ].
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ (EH_Tri_Leaf w x0 y) Hst); discriminate.
    - (* EH_Tri_Leaf, S fl' *)
      destruct (memo_lookup m0 (Fork (Fork w x0) y) Leaf); [ discriminate | ].
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ (EH_Tri_Leaf w x0 y) Hst); discriminate.
    - (* EH_Tri_Stem, fl=0 *)
      destruct (memo_lookup m0 (Fork (Fork w x0) y) (Stem u)); [ discriminate | ].
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ (EH_Tri_Stem _ _ _ _ _ _ H) Hst); discriminate.
    - (* EH_Tri_Stem, S fl' *)
      destruct (memo_lookup m0 (Fork (Fork w x0) y) (Stem u)); [ discriminate | ].
      assert (Hs : EvalH (Fork (Fork w x0) y) (Stem u) v0 (S h1)) by (apply EH_Tri_Stem; exact H).
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ Hs Hst).
      destruct (eval_v1 fl' m0 ((Fork (Fork w x0) y, Stem u) :: inf0) x0 u) as [ va ma | | ] eqn:E1.
      + discriminate.
      + exfalso. eapply IHEvalH; [ exact Hm0 | eapply stack_push_higher; [ exact Hs | lia | exact Hst ] | exact E1 ].
      + discriminate.
    - (* EH_Tri_Fork, fl=0 *)
      destruct (memo_lookup m0 (Fork (Fork w x0) y) (Fork u z)); [ discriminate | ].
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ (EH_Tri_Fork _ _ _ _ _ _ _ _ _ H H0) Hst); discriminate.
    - (* EH_Tri_Fork, S fl' *)
      destruct (memo_lookup m0 (Fork (Fork w x0) y) (Fork u z)); [ discriminate | ].
      assert (Hs : EvalH (Fork (Fork w x0) y) (Fork u z) v0 (S (max h1 h2))) by (eapply EH_Tri_Fork; eauto).
      rewrite (not_in_inflight_of_higher inf0 _ _ _ _ Hs Hst).
      destruct (eval_v1 fl' m0 ((Fork (Fork w x0) y, Fork u z) :: inf0) y u) as [ va ma | | ] eqn:E1.
      + destruct (v1_sound _ _ _ _ _ _ _ Hm0 E1) as [Heva Hma].
        assert (Hva : va = v1).
        { destruct (v1_complete_aux _ _ _ _ H h1 m0 [] (le_n _) Hm0) as [mx [Hrx _]];
            [ intros ? ? ? ? Hin; inversion Hin | ].
          eapply Eval_det; [ exact Heva | exact (proj1 (v1_sound _ _ _ _ _ _ _ Hm0 Hrx)) ]. }
        subst va.
        destruct (eval_v1 fl' ma ((Fork (Fork w x0) y, Fork u z) :: inf0) v1 z) as [ vb mb | | ] eqn:E2.
        * discriminate.
        * exfalso. eapply IHEvalH2; [ exact Hma | eapply stack_push_higher; [ exact Hs | lia | exact Hst ] | exact E2 ].
        * discriminate.
      + exfalso. eapply IHEvalH1; [ exact Hm0 | eapply stack_push_higher; [ exact Hs | lia | exact Hst ] | exact E1 ].
      + discriminate. }
  eapply Hgen; [ exact Heh | exact Hm | intros ? ? ? ? Hin; inversion Hin ].
Qed.

(* Theorem 73: Completeness (`v1_complete_from_v0`):
   Every `v0`-terminating computation terminates under `v1` with the EXACT same
   value for ANY valid preloaded demand-memo garden `m`. *)
Theorem v1_complete_from_v0 : forall f x v m,
  Eval f x v ->
  MemoValid m ->
  exists fuel m', eval_v1 fuel m [] f x = V1_Ok v m' /\ MemoValid m'.
Proof.
  intros f x v m Hev Hm.
  destruct (Eval_to_EvalH _ _ _ Hev) as [h Heh].
  exists h.
  eapply v1_complete_aux; [ exact Heh | lia | exact Hm | intros ? ? ? ? Hin; inversion Hin ].
Qed.
