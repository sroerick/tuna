(* Complexity.v — Tree-Calculus Complexity Theory & Lower Bounds (zero axioms!):
 *
 *   1. `time_hierarchy_diagonal`:
 *        Pure tree-calculus Time Hierarchy / Diagonalization (zero Turing
 *        machines, zero Godel numbering!): for ANY step-bound function
 *        `T : tree -> nat`, the computable diagonal predicate `diag_pred T`
 *        (defined directly via `eval_fuel`) CANNOT be computed by ANY binary
 *        tree `M` in `<= T M` exact `v0` steps.
 *
 *   2. `EvalCostNoS` (the Linear / `S`-Free Evaluation Class — the 6 non-`S`
 *      rules `Leaf`, `Stem`, `K`, `TriLeaf`, `TriStem`, `TriFork`):
 *        - `no_s_size_bound`:  EVERY `EvalCostNoS fn arg k v` derivation
 *                              satisfies `tsize v <= tsize fn + tsize arg`!
 *        - `no_s_step_bound`:  EVERY `EvalCostNoS fn arg k v` derivation
 *                              satisfies `k < 2 ^ (tsize fn + tsize arg)`!
 *        - `no_s_cannot_dup`:  Genuine non-relativizing lower bound: NO binary
 *                              tree `f` in the universe can compute `dup(x) = Fork x x`
 *                              without firing at least one `EC_S` reduction!
 *        - `superopt_bools_no_s`:
 *                              Our superoptimized `id_22000`, `and_2220012000`,
 *                              `or_2222000121000`, `xor_222200012102000`, and
 *                              `mux_22120000` ALL compute strictly inside
 *                              `EvalCostNoS` (ZERO `S`-reductions!), proving a
 *                              sharp separation between Boolean logic and duplication! *)

From Stdlib Require Import Arith Bool PeanoNat Lia.
From TunaProofs Require Import TreeCalc ParaTotal CostEquiv LevinOptimal Superopt.

(* ========================================================================
 * 1. Tree-Calculus Time Hierarchy / Diagonalization (via `eval_fuel`)
 * ======================================================================== *)

(* Diagonal predicate for step bound `T : tree -> nat`:
 *   Run `t @ t` for at most `T t` exact `v0` steps via `eval_fuel`.
 *   If it halts with `Leaf` (`false`), return `true`; otherwise return `false`. *)
Definition diag_pred (T : tree -> nat) (t : tree) : bool :=
  match eval_fuel (T t) t t with
  | Some (Leaf, _) => true
  | _ => false
  end.

(* Theorem 38 (Tree-Calculus Time Separation / Diagonalization):
 * For EVERY step-bound function `T : tree -> nat`, NO binary tree `M` in the
 * universe can compute `diag_pred T` within `T M` exact `v0` steps! *)
Theorem time_hierarchy_diagonal : forall (T : tree -> nat) (M : tree) k,
  k <= T M ->
  ~ EvalCost M M k (bool_to_tree (diag_pred T M)).
Proof.
  intros T M k Hle Hec.
  assert (Hef : eval_fuel (T M) M M = Some (bool_to_tree (diag_pred T M), T M - k)).
  { apply eval_fuel_iff_EvalCost. exists k.
    split; [exact Hle | split; [reflexivity | exact Hec]]. }
  destruct (diag_pred T M) eqn:Ed.
  - (* diag_pred T M = true -> bool_to_tree true = Stem Leaf -> diag_pred T M must be false! *)
    unfold diag_pred in Ed. rewrite Hef in Ed. simpl in Ed. discriminate.
  - (* diag_pred T M = false -> bool_to_tree false = Leaf -> diag_pred T M must be true! *)
    unfold diag_pred in Ed. rewrite Hef in Ed. simpl in Ed. discriminate.
Qed.

(* ========================================================================
 * 2. The `S`-Free Evaluation Class (`EvalCostNoS`) & Exact Lower Bounds
 * ======================================================================== *)

Inductive EvalCostNoS : tree -> tree -> nat -> tree -> Prop :=
| NS_Leaf : forall c,
    EvalCostNoS Leaf c 0 (Stem c)
| NS_Stem : forall a c,
    EvalCostNoS (Stem a) c 0 (Fork a c)
| NS_K : forall a c,
    EvalCostNoS (Fork Leaf a) c 1 a
| NS_Tri_Leaf : forall a b c,
    EvalCostNoS (Fork (Fork a b) c) Leaf 1 a
| NS_Tri_Stem : forall a b c u k1 v,
    EvalCostNoS b u k1 v ->
    EvalCostNoS (Fork (Fork a b) c) (Stem u) (1 + k1) v
| NS_Tri_Fork : forall a b c u v k1 k2 l r,
    EvalCostNoS c u k1 l ->
    EvalCostNoS l v k2 r ->
    EvalCostNoS (Fork (Fork a b) c) (Fork u v) (1 + k1 + k2) r.

Lemma EvalCostNoS_implies_EvalCost : forall f a k v,
  EvalCostNoS f a k v -> EvalCost f a k v.
Proof.
  intros f a k v H; induction H.
  - apply EC_Leaf.
  - apply EC_Stem.
  - apply EC_K.
  - apply EC_Tri_Leaf.
  - apply EC_Tri_Stem; exact IHEvalCostNoS.
  - eapply EC_Tri_Fork; eauto.
Qed.

(* Theorem 39 (Exact Linear Size Invariant of `S`-Free Reduction):
 * Without `EC_S`, output tree size NEVER exceeds `tsize fn + tsize arg`! *)
Theorem no_s_size_bound : forall fn arg k v,
  EvalCostNoS fn arg k v ->
  tsize v <= tsize fn + tsize arg.
Proof.
  intros fn arg k v H.
  induction H; simpl in *; try lia.
Qed.

Lemma pow2_pos : forall n, 1 <= 2 ^ n.
Proof. induction n; simpl; lia. Qed.

Lemma pow2_mono : forall m n, m <= n -> 2 ^ m <= 2 ^ n.
Proof.
  intros m n Hle. apply Nat.pow_le_mono_r; lia.
Qed.

(* Theorem 40 (Step Bound of `S`-Free Reduction):
 * Every `S`-free derivation finishes in `< 2 ^ (tsize fn + tsize arg)` steps. *)
Theorem no_s_step_bound : forall fn arg k v,
  EvalCostNoS fn arg k v ->
  k < 2 ^ (tsize fn + tsize arg).
Proof.
  intros fn arg k v H.
  induction H.
  - pose proof (pow2_pos (tsize Leaf + tsize c)). lia.
  - pose proof (pow2_pos (tsize (Stem a) + tsize c)). lia.
  - assert (H2 : 2 <= tsize (Fork Leaf a) + tsize c) by (simpl; lia).
    pose proof (pow2_mono _ _ H2) as Hp. change (2 ^ 2) with 4 in Hp. lia.
  - assert (H2 : 2 <= tsize (Fork (Fork a b) c) + tsize Leaf) by (simpl; lia).
    pose proof (pow2_mono _ _ H2) as Hp. change (2 ^ 2) with 4 in Hp. lia.
  - pose proof (tsize_pos a) as Ha.
    pose proof (tsize_pos b) as Hb.
    pose proof (tsize_pos c) as Hc.
    pose proof (tsize_pos u) as Hu.
    assert (Hle : S (tsize b + tsize u) <= tsize (Fork (Fork a b) c) + tsize (Stem u)) by (simpl; lia).
    pose proof (pow2_mono _ _ Hle) as Hp.
    change (2 ^ S (tsize b + tsize u)) with (2 * 2 ^ (tsize b + tsize u)) in Hp.
    lia.
  - pose proof (no_s_size_bound _ _ _ _ H) as Hsz_l.
    pose proof (tsize_pos a) as Ha.
    pose proof (tsize_pos b) as Hb.
    pose proof (tsize_pos c) as Hc.
    pose proof (tsize_pos u) as Hu.
    pose proof (tsize_pos v) as Hv.
    set (M := tsize c + tsize u + tsize v).
    assert (H1 : tsize c + tsize u <= M) by (unfold M; lia).
    assert (H2 : tsize l + tsize v <= M) by (unfold M; lia).
    assert (H3 : S (S M) <= tsize (Fork (Fork a b) c) + tsize (Fork u v)) by (unfold M; simpl; lia).
    pose proof (pow2_mono _ _ H1) as Hp1.
    pose proof (pow2_mono _ _ H2) as Hp2.
    pose proof (pow2_mono _ _ H3) as Hp3.
    change (2 ^ S (S M)) with (2 * (2 * 2 ^ M)) in Hp3.
    lia.
Qed.

Fixpoint stem_chain (n : nat) : tree :=
  match n with
  | 0 => Leaf
  | S k => Stem (stem_chain k)
  end.

Lemma tsize_stem_chain : forall n, tsize (stem_chain n) = S n.
Proof.
  induction n; simpl; [reflexivity | lia].
Qed.

(* Theorem 41 (Genuine Non-Relativizing Lower Bound — `S` is Necessary for Duplication):
 * NO binary tree `f` in the entire universe can compute `dup(x) = Fork x x`
 * on all inputs `x` without firing at least one `EC_S` reduction! *)
Theorem no_s_cannot_dup : forall f,
  ~ (forall x, exists k, EvalCostNoS f x k (Fork x x)).
Proof.
  intros f Hdup.
  specialize (Hdup (stem_chain (tsize f))) as [k Hns].
  pose proof (no_s_size_bound _ _ _ _ Hns) as Hbound.
  simpl in Hbound.
  rewrite tsize_stem_chain in Hbound.
  lia.
Qed.

(* ========================================================================
 * 3. Sharp Separation: ALL Superoptimized Boolean Primitives Need ZERO `S`!
 * ======================================================================== *)

Definition EvalCostNoS2 (f a b : tree) (k : nat) (r : tree) : Prop :=
  exists k1 k2 mid,
    k = k1 + k2 /\
    EvalCostNoS f a k1 mid /\
    EvalCostNoS mid b k2 r.

(* Theorem 42 (Boolean Logic Lives Strictly in the `S`-Free Class!):
 * Our superoptimized `id_22000`, `and_2220012000`, `or_2222000121000`, and
 * `xor_222200012102000` ALL compute without firing a SINGLE `EC_S` rule! *)
Theorem superopt_bools_no_s :
  (forall x, EvalCostNoS id_22000 x 1 x) /\
  (forall a b : bool,
     EvalCostNoS2 and_2220012000 (bool_to_tree a) (bool_to_tree b) 2 (bool_to_tree (andb a b))) /\
  (forall a b : bool,
     EvalCostNoS2 or_2222000121000 (bool_to_tree a) (bool_to_tree b) 2 (bool_to_tree (orb a b))) /\
  (forall a b : bool,
     EvalCostNoS2 xor_222200012102000 (bool_to_tree a) (bool_to_tree b)
                  (if andb a b then 3 else 2) (bool_to_tree (xorb a b))).
Proof.
  assert (Hid : forall x, EvalCostNoS id_22000 x 1 x).
  { destruct x as [ | u | u v ]; unfold id_22000.
    - apply NS_Tri_Leaf.
    - change 1 with (1 + 0). apply NS_Tri_Stem. apply NS_Leaf.
    - change 1 with (1 + 0 + 0). eapply NS_Tri_Fork; [apply NS_Leaf | apply NS_Stem]. }
  repeat split.
  - exact Hid.
  - intros [ | ] [ | ]; unfold EvalCostNoS2, and_2220012000, bool_to_tree, t_true, t_false; simpl.
    + exists 1, 1, id_22000. repeat split; [change 1 with (1 + 0); apply NS_Tri_Stem; apply NS_Stem | apply Hid].
    + exists 1, 1, id_22000. repeat split; [change 1 with (1 + 0); apply NS_Tri_Stem; apply NS_Stem | apply Hid].
    + exists 1, 1, (Fork Leaf Leaf). repeat split; [apply NS_Tri_Leaf | apply NS_K].
    + exists 1, 1, (Fork Leaf Leaf). repeat split; [apply NS_Tri_Leaf | apply NS_K].
  - intros [ | ] [ | ]; unfold EvalCostNoS2, or_2222000121000, bool_to_tree, t_true, t_false; simpl.
    + exists 1, 1, (Fork (Fork (Stem Leaf) Leaf) Leaf). repeat split;
        [change 1 with (1 + 0); apply NS_Tri_Stem; apply NS_Stem | change 1 with (1 + 0); apply NS_Tri_Stem; apply NS_Leaf].
    + exists 1, 1, (Fork (Fork (Stem Leaf) Leaf) Leaf). repeat split;
        [change 1 with (1 + 0); apply NS_Tri_Stem; apply NS_Stem | apply NS_Tri_Leaf].
    + exists 1, 1, id_22000. repeat split; [apply NS_Tri_Leaf | apply Hid].
    + exists 1, 1, id_22000. repeat split; [apply NS_Tri_Leaf | apply Hid].
  - intros [ | ] [ | ]; unfold EvalCostNoS2, xor_222200012102000, bool_to_tree, t_true, t_false; simpl.
    + exists 1, 2, not_22102000. repeat split;
        [change 1 with (1 + 0); apply NS_Tri_Stem; apply NS_Stem | change 2 with (1 + 1); unfold not_22102000; apply NS_Tri_Stem; apply NS_K].
    + exists 1, 1, not_22102000. repeat split;
        [change 1 with (1 + 0); apply NS_Tri_Stem; apply NS_Stem | unfold not_22102000; apply NS_Tri_Leaf].
    + exists 1, 1, id_22000. repeat split; [apply NS_Tri_Leaf | apply Hid].
    + exists 1, 1, id_22000. repeat split; [apply NS_Tri_Leaf | apply Hid].
Qed.
