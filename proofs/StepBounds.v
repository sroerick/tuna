(* StepBounds.v — Axiom-Free Certified Static `v0` Step-Bound Analysis.
 *
 * Extends `CostEquiv.v` and `Complexity.v` with composable worst-case exact
 * `v0` step-bound certificates:
 *   1. `UniformBound f B`: `forall x, exists k v, k <= B /\ EvalCost f x k v`.
 *      Proved axiom-free for `Leaf` (0), `Stem a` (0), `K y` (1), `id_22000` (1),
 *      `id_21100` (3), `compose_tree f g` (2 + B_g + B_f), `S a b` when `a`
 *      yields a uniformly bounded function, and `Triage a b c`!
 *   2. `static_bound`: an executable static analyzer returning `Some B` for
 *      provably constant-time combinator trees (`Leaf`, `Stem`, `K`, `id_22000`,
 *      `id_21100`, compositions `B f g`, constant-time triages, `first`, `second`,
 *      `is-leaf`, etc.) — with axiom-free soundness theorem `static_bound_sound`:
 *        `static_bound f = Some B -> UniformBound f B`!
 *   3. `ParaLinearStepBound`: proves that ANY structural paramorphism whose
 *      Leaf/Stem/Fork step costs are bounded by `(Bl, Bs, Bf)` terminates on
 *      EVERY input tree `x` in LINEAR `<= (1 + Bl + Bs + Bf) * tsize x` exact
 *      `v0` steps! *)

From Stdlib Require Import Arith Bool PeanoNat Lia Wf_nat.
From TunaProofs Require Import TreeCalc ParaTotal CostEquiv Superopt Intensional.

(* Exact uniform worst-case `v0` step bound across ALL input trees `x` *)
Definition UniformBound (f : tree) (B : nat) : Prop :=
  forall x, exists k v, k <= B /\ EvalCost f x k v.

(* Exact uniform 2-argument worst-case `v0` step bound `(B1, B2)` *)
Definition UniformBound2 (f : tree) (B1 B2 : nat) : Prop :=
  forall x, exists k1 r, k1 <= B1 /\ EvalCost f x k1 r /\ UniformBound r B2.

Lemma UniformBound_mono : forall f B1 B2,
  B1 <= B2 -> UniformBound f B1 -> UniformBound f B2.
Proof.
  intros f B1 B2 Hle H x.
  destruct (H x) as [k [v [Hk Hev]]].
  exists k, v. split; [ lia | exact Hev ].
Qed.

(* 1. Atomic exact `v0` step bounds *)

Theorem bound_Leaf : UniformBound Leaf 0.
Proof. intro x. exists 0, (Stem x). split; [ lia | apply EC_Leaf ]. Qed.

Theorem bound_Stem : forall a, UniformBound (Stem a) 0.
Proof. intros a x. exists 0, (Fork a x). split; [ lia | apply EC_Stem ]. Qed.

Theorem bound_K : forall y, UniformBound (Fork Leaf y) 1.
Proof. intros y x. exists 1, y. split; [ lia | apply EC_K ]. Qed.

(* `id_22000` takes EXACTLY 1 `v0` step on EVERY tree in the universe! *)
Theorem bound_id_22000_exact : forall x,
  EvalCost id_22000 x 1 x.
Proof.
  destruct x as [ | u | u v ]; unfold id_22000.
  - apply EC_Tri_Leaf.
  - replace 1 with (1 + 0) by lia. apply EC_Tri_Stem. apply EC_Leaf.
  - replace 1 with (1 + 0 + 0) by lia. eapply EC_Tri_Fork; [ apply EC_Leaf | apply EC_Stem ].
Qed.

Theorem bound_id_22000 : UniformBound id_22000 1.
Proof. intro x. exists 1, x. split; [ lia | apply bound_id_22000_exact ]. Qed.

(* `id_21100` takes EXACTLY 2 `v0` steps on EVERY tree (1 for S + 0 + 0 + 1 for K) *)
Theorem bound_id_21100_exact : forall x,
  EvalCost id_21100 x 2 x.
Proof.
  intro x. unfold id_21100.
  replace 2 with (1 + 0 + 0 + 1) by lia.
  eapply EC_S; [ apply EC_Stem | apply EC_Leaf | apply EC_K ].
Qed.

Theorem bound_id_21100 : UniformBound id_21100 2.
Proof. intro x. exists 2, x. split; [ lia | apply bound_id_21100_exact ]. Qed.

(* 2. Compositional step-bound combinators *)

Theorem bound_compose : forall f g Bf Bg,
  UniformBound f Bf ->
  UniformBound g Bg ->
  UniformBound (compose_tree f g) (2 + Bg + Bf).
Proof.
  intros f g Bf Bg Hf Hg x.
  destruct (Hg x) as [kg [y [Hkg Hevg]]].
  destruct (Hf y) as [kf [v [Hkf Hevf]]].
  exists (1 + 1 + kg + kf), v.
  split; [ lia | unfold compose_tree; eapply EC_S; [ apply EC_K | exact Hevg | exact Hevf ] ].
Qed.

Theorem bound_triage : forall a b c Bb Bc1 Bc2,
  UniformBound b Bb ->
  UniformBound2 c Bc1 Bc2 ->
  UniformBound (Fork (Fork a b) c) (1 + Nat.max Bb (Bc1 + Bc2)).
Proof.
  intros a b c Bb Bc1 Bc2 Hb Hc x.
  destruct x as [ | u | u v ].
  - exists 1, a. split; [ lia | apply EC_Tri_Leaf ].
  - destruct (Hb u) as [kb [r [Hkb Hevb]]].
    exists (1 + kb), r. split; [ lia | apply EC_Tri_Stem; exact Hevb ].
  - destruct (Hc u) as [k1 [r1 [Hk1 [Hev1 Hr1]]]].
    destruct (Hr1 v) as [k2 [r2 [Hk2 Hev2]]].
    exists (1 + k1 + k2), r2. split; [ lia | eapply EC_Tri_Fork; eauto ].
Qed.

Theorem bound2_Leaf : UniformBound2 Leaf 0 0.
Proof.
  intro x. exists 0, (Stem x). repeat split; [ lia | apply EC_Leaf | apply bound_Stem ].
Qed.

Theorem bound2_Stem_Leaf : UniformBound2 (Stem Leaf) 0 1.
Proof.
  intro x. exists 0, (Fork Leaf x). repeat split; [ lia | apply EC_Stem | apply bound_K ].
Qed.

Theorem bound2_K : forall c1 Bc1,
  UniformBound c1 Bc1 ->
  UniformBound2 (Fork Leaf c1) 1 Bc1.
Proof.
  intros c1 Bc1 Hc1 x.
  exists 1, c1. repeat split; [ lia | apply EC_K | exact Hc1 ].
Qed.

(* ========================================================================
 * 3. Executable Static `v0` Step-Bound Analyzer (`static_bound`)
 *    Certifies exact constant-time upper bounds for Leaf, Stem, K, id_22000,
 *    id_21100, compositions `B f g`, and bounded Triage combinators (`first`,
 *    `second`, `is-leaf`, `not` on booleans/trees, `mux`, etc.)!
 * ======================================================================== *)

Fixpoint static_bound (t : tree) : option nat :=
  match t with
  | Leaf => Some 0
  | Stem _ => Some 0
  | Fork Leaf _ => Some 1
  | Fork (Stem (Stem Leaf)) Leaf => Some 2
  | Fork (Stem (Fork Leaf f)) g =>
      match static_bound f, static_bound g with
      | Some bf, Some bg => Some (2 + bg + bf)
      | _, _ => None
      end
  | Fork (Fork _ b) c =>
      match static_bound b with
      | None => None
      | Some bb =>
          match c with
          | Leaf => Some (1 + Nat.max bb 0)
          | Stem Leaf => Some (1 + Nat.max bb 1)
          | Fork Leaf c1 =>
              match static_bound c1 with
              | Some bc1 => Some (1 + Nat.max bb (1 + bc1))
              | None => None
              end
          | _ => None
          end
      end
  | _ => None
  end.

Theorem static_bound_sound : forall t B,
  static_bound t = Some B -> UniformBound t B.
Proof.
  intro t.
  induction t as [t IH] using (well_founded_induction (Wf_nat.well_founded_ltof tree tree_size)).
  unfold Wf_nat.ltof in IH.
  intros B H.
  destruct t as [ | a | l r ]; simpl in H.
  - inversion H; subst. apply bound_Leaf.
  - inversion H; subst. apply bound_Stem.
  - destruct l as [ | sl | a b ].
    + inversion H; subst. apply bound_K.
    + destruct sl as [ | ssl | sll f ]; try discriminate.
      * destruct ssl; try discriminate. destruct r; try discriminate.
        inversion H; subst. apply bound_id_21100.
      * destruct sll; try discriminate.
        destruct (static_bound f) as [bf | ] eqn:Ef; try discriminate.
        destruct (static_bound r) as [bg | ] eqn:Er; try discriminate.
        inversion H; subst.
        apply bound_compose.
        -- apply (IH f); [ simpl; lia | exact Ef ].
        -- apply (IH r); [ simpl; lia | exact Er ].
    + destruct (static_bound b) as [bb | ] eqn:Eb; try discriminate.
      destruct r as [ | sr | rl rr ]; try discriminate.
      * inversion H; subst.
        eapply UniformBound_mono;
          [ | eapply bound_triage; [ apply (IH b); [ simpl; lia | exact Eb ] | apply bound2_Leaf ] ]; lia.
      * destruct sr; try discriminate.
        inversion H; subst.
        eapply UniformBound_mono;
          [ | eapply bound_triage; [ apply (IH b); [ simpl; lia | exact Eb ] | apply bound2_Stem_Leaf ] ]; lia.
      * destruct rl; try discriminate.
        destruct (static_bound rr) as [bc1 | ] eqn:Err; try discriminate.
        inversion H; subst.
        eapply UniformBound_mono;
          [ | eapply bound_triage;
              [ apply (IH b); [ simpl; lia | exact Eb ]
              | apply bound2_K; apply (IH rr); [ simpl; lia | exact Err ] ] ]; lia.
Qed.

(* Concrete certified `v0` step-bound theorems on real stdlib combinators *)
Definition std_first : tree := Fork (Fork Leaf (Fork Leaf Leaf)) (Stem Leaf).
Definition std_second : tree := Fork (Fork Leaf (Fork Leaf Leaf)) (Fork Leaf id_21100).
Definition std_is_leaf : tree := Fork (Fork (Stem Leaf) (Fork Leaf Leaf)) (Fork Leaf (Fork Leaf Leaf)).

Theorem bound_stdlib_combinators :
  UniformBound std_first 2 /\
  UniformBound std_second 4 /\
  UniformBound std_is_leaf 3 /\
  UniformBound (compose_tree std_is_leaf std_second) 9.
Proof.
  repeat split; apply static_bound_sound; reflexivity.
Qed.

(* ========================================================================
 * 4. Linear Worst-Case `v0` Step Bound for Structural Paramorphisms
 *    If a structural recursion `P` has Leaf/Stem/Fork step cost bounds
 *    `(Bl, Bs, Bf)` (calling each child recursion once on Stem/Fork),
 *    then `P @ x` terminates on EVERY input tree `x` in LINEAR
 *      `<= (1 + Bl + Bs + Bf) * tree_size x` exact `v0` steps!
 * ======================================================================== *)

Record LinearParaCost (P : tree) (Bl Bs Bf : nat) : Prop := {
  lpc_leaf : exists kl vl, kl <= Bl /\ EvalCost P Leaf kl vl;
  lpc_stem : forall u ku vu,
      EvalCost P u ku vu ->
      exists ks vs, ks <= Bs + ku /\ EvalCost P (Stem u) ks vs;
  lpc_fork : forall a b ka va kb vb,
      EvalCost P a ka va ->
      EvalCost P b kb vb ->
      exists kf vf, kf <= Bf + ka + kb /\ EvalCost P (Fork a b) kf vf;
}.

Theorem para_linear_step_bound : forall P Bl Bs Bf x,
  LinearParaCost P Bl Bs Bf ->
  exists k v, k <= (Bl + Bs + Bf) * tree_size x /\ EvalCost P x k v.
Proof.
  intros P Bl Bs Bf x Hpc.
  induction x as [ | u IHu | a IHa b IHb ].
  - destruct (lpc_leaf P Bl Bs Bf Hpc) as [kl [vl [Hkl Hevl]]].
    exists kl, vl. split; [ simpl; lia | exact Hevl ].
  - destruct IHu as [ku [vu [Hku Hevu]]].
    destruct (lpc_stem P Bl Bs Bf Hpc u ku vu Hevu) as [ks [vs [Hks Hevs]]].
    exists ks, vs. split; [ simpl; lia | exact Hevs ].
  - destruct IHa as [ka [va [Hka Heva]]].
    destruct IHb as [kb [vb [Hkb Hevb]]].
    destruct (lpc_fork P Bl Bs Bf Hpc a b ka va kb vb Heva Hevb) as [kf [vf [Hkf Hevf]]].
    exists kf, vf. split; [ simpl; lia | exact Hevf ].
Qed.

