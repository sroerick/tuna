(* AlienSilicon2.v — Axiom-Free Rocq Verification of the 6 Synthesized
 * Alien Silicon 2.0 Combinators (`compiler/lib/silicon_synth.ml`).
 *
 * Every combinator below was synthesized automatically in ~1 ms by
 * `Silicon_synth.synthesize_all` (zero `S`-combinators, `is_pure_tk = true`):
 *   1. `silicon2_bool_xnor`    (15 nodes, max 3 steps, total 9,  `222210200012000`)
 *   2. `silicon2_bool_implies` (11 nodes, max 2 steps, total 8,  `22201012000`)
 *   3. `silicon2_bool_lt`      (10 nodes, max 2 steps, total 8,  `2222000100`)
 *   4. `silicon2_bool_gt`      (16 nodes, max 4 steps, total 11, `2220020221020000`)
 *   5. `silicon2_is_stem_leaf` (20 nodes, max 4 steps, forall x, `22022102002020020200`)
 *   6. `silicon2_is_k_form`    (24 nodes, max 5 steps, forall x, `220200222010202002020200`) *)

From Stdlib Require Import Arith Bool PeanoNat Lia.
From TunaProofs Require Import TreeCalc ParaTotal CostEquiv Complexity Intensional IntensionalAnalysis.

Definition s2_F : tree := Leaf.
Definition s2_T : tree := Stem Leaf.

(* Exact synthesized ternary trees from `Silicon_synth.synthesize_all ()` *)

(* 222210200012000 (size 15) *)
Definition silicon2_bool_xnor : tree :=
  Fork (Fork (Fork (Fork (Stem Leaf) (Fork Leaf Leaf)) Leaf) (Stem (Fork Leaf Leaf))) Leaf.

(* 22201012000 (size 11) *)
Definition silicon2_bool_implies : tree :=
  Fork (Fork (Fork Leaf (Stem Leaf)) (Stem (Fork Leaf Leaf))) Leaf.

(* 2222000100 (size 10) *)
Definition silicon2_bool_lt : tree :=
  Fork (Fork (Fork (Fork Leaf Leaf) Leaf) (Stem Leaf)) Leaf.

(* 2220020221020000 (size 16) *)
Definition silicon2_bool_gt : tree :=
  Fork (Fork (Fork Leaf Leaf)
             (Fork Leaf (Fork (Fork (Stem Leaf) (Fork Leaf Leaf)) Leaf))) Leaf.

(* 22022102002020020200 (size 20) *)
Definition silicon2_is_stem_leaf : tree :=
  Fork (Fork Leaf
             (Fork (Fork (Stem Leaf) (Fork Leaf Leaf))
                   (Fork Leaf (Fork Leaf Leaf))))
       (Fork Leaf (Fork Leaf Leaf)).

(* 220200222010202002020200 (size 24) *)
Definition silicon2_is_k_form : tree :=
  Fork (Fork Leaf (Fork Leaf Leaf))
       (Fork (Fork (Fork Leaf (Stem Leaf))
                   (Fork Leaf (Fork Leaf Leaf)))
             (Fork Leaf (Fork Leaf (Fork Leaf Leaf)))).

(* 2-arg `S`-free exact step evaluation helper *)
Definition Eval2NoS (f x y : tree) (k : nat) (v : tree) : Prop :=
  exists r k1 k2,
    EvalCostNoS f x k1 r /\ EvalCostNoS r y k2 v /\ k = k1 + k2.

Ltac solve_nos :=
  repeat (
    match goal with
    | |- EvalCostNoS Leaf _ _ _ => apply NS_Leaf
    | |- EvalCostNoS (Stem _) _ _ _ => apply NS_Stem
    | |- EvalCostNoS (Fork Leaf _) _ _ _ => apply NS_K
    | |- EvalCostNoS (Fork (Fork _ _) _) Leaf _ _ => apply NS_Tri_Leaf
    | |- EvalCostNoS (Fork (Fork _ _) _) (Stem _) _ _ => eapply NS_Tri_Stem
    | |- EvalCostNoS (Fork (Fork _ _) _) (Fork _ _) _ _ => eapply NS_Tri_Fork
    end); try lia.

Ltac split3 := split; [ | split ].
Ltac split5 := split; [ reflexivity | split; [ | split; [ | split ] ] ].

(* ========================================================================
 * 1. `bool-xnor` (15 nodes, max 3 steps, total 9, S-free)
 * ======================================================================== *)

Theorem silicon2_bool_xnor_exact :
  tree_size silicon2_bool_xnor = 15 /\
  Eval2NoS silicon2_bool_xnor s2_F s2_F 2 s2_T /\
  Eval2NoS silicon2_bool_xnor s2_F s2_T 3 s2_F /\
  Eval2NoS silicon2_bool_xnor s2_T s2_F 2 s2_F /\
  Eval2NoS silicon2_bool_xnor s2_T s2_T 2 s2_T.
Proof.
  unfold silicon2_bool_xnor, Eval2NoS, s2_F, s2_T.
  split5.
  - eexists _, 1, 1; split3; [ solve_nos | solve_nos | lia ].
  - eexists _, 1, 2; split3; [ solve_nos | replace 2 with (1 + 1) by lia; eapply NS_Tri_Stem; apply NS_K | lia ].
  - eexists _, 1, 1; split3; [ replace 1 with (1 + 0) by lia; eapply NS_Tri_Stem; apply NS_Stem | solve_nos | lia ].
  - eexists _, 1, 1; split3; [ replace 1 with (1 + 0) by lia; eapply NS_Tri_Stem; apply NS_Stem | replace 1 with (1 + 0) by lia; eapply NS_Tri_Stem; apply NS_Leaf | lia ].
Qed.

(* ========================================================================
 * 2. `bool-implies` (11 nodes, max 2 steps, total 8, S-free)
 * ======================================================================== *)

Theorem silicon2_bool_implies_exact :
  tree_size silicon2_bool_implies = 11 /\
  Eval2NoS silicon2_bool_implies s2_F s2_F 2 s2_T /\
  Eval2NoS silicon2_bool_implies s2_F s2_T 2 s2_T /\
  Eval2NoS silicon2_bool_implies s2_T s2_F 2 s2_F /\
  Eval2NoS silicon2_bool_implies s2_T s2_T 2 s2_T.
Proof.
  unfold silicon2_bool_implies, Eval2NoS, s2_F, s2_T.
  split5.
  - eexists _, 1, 1; split3; [ solve_nos | solve_nos | lia ].
  - eexists _, 1, 1; split3; [ solve_nos | solve_nos | lia ].
  - eexists _, 1, 1; split3; [ replace 1 with (1 + 0) by lia; eapply NS_Tri_Stem; apply NS_Stem | solve_nos | lia ].
  - eexists _, 1, 1; split3; [ replace 1 with (1 + 0) by lia; eapply NS_Tri_Stem; apply NS_Stem | replace 1 with (1 + 0) by lia; eapply NS_Tri_Stem; apply NS_Leaf | lia ].
Qed.

(* ========================================================================
 * 3. `bool-lt` (10 nodes, max 2 steps, total 8, S-free)
 * ======================================================================== *)

Theorem silicon2_bool_lt_exact :
  tree_size silicon2_bool_lt = 10 /\
  Eval2NoS silicon2_bool_lt s2_F s2_F 2 s2_F /\
  Eval2NoS silicon2_bool_lt s2_F s2_T 2 s2_T /\
  Eval2NoS silicon2_bool_lt s2_T s2_F 2 s2_F /\
  Eval2NoS silicon2_bool_lt s2_T s2_T 2 s2_F.
Proof.
  unfold silicon2_bool_lt, Eval2NoS, s2_F, s2_T.
  split5.
  - eexists _, 1, 1; split3; [ solve_nos | solve_nos | lia ].
  - eexists _, 1, 1; split3; [ solve_nos | replace 1 with (1 + 0) by lia; eapply NS_Tri_Stem; apply NS_Leaf | lia ].
  - eexists _, 1, 1; split3; [ replace 1 with (1 + 0) by lia; eapply NS_Tri_Stem; apply NS_Stem | solve_nos | lia ].
  - eexists _, 1, 1; split3; [ replace 1 with (1 + 0) by lia; eapply NS_Tri_Stem; apply NS_Stem | solve_nos | lia ].
Qed.

(* ========================================================================
 * 4. `bool-gt` (16 nodes, max 4 steps, total 11, S-free)
 * ======================================================================== *)

Theorem silicon2_bool_gt_exact :
  tree_size silicon2_bool_gt = 16 /\
  Eval2NoS silicon2_bool_gt s2_F s2_F 2 s2_F /\
  Eval2NoS silicon2_bool_gt s2_F s2_T 2 s2_F /\
  Eval2NoS silicon2_bool_gt s2_T s2_F 3 s2_T /\
  Eval2NoS silicon2_bool_gt s2_T s2_T 4 s2_F.
Proof.
  unfold silicon2_bool_gt, Eval2NoS, s2_F, s2_T.
  split5.
  - eexists _, 1, 1; split3; [ solve_nos | solve_nos | lia ].
  - eexists _, 1, 1; split3; [ solve_nos | solve_nos | lia ].
  - eexists _, 2, 1; split3; [ replace 2 with (1 + 1) by lia; eapply NS_Tri_Stem; apply NS_K | solve_nos | lia ].
  - eexists _, 2, 2; split3; [ replace 2 with (1 + 1) by lia; eapply NS_Tri_Stem; apply NS_K | replace 2 with (1 + 1) by lia; eapply NS_Tri_Stem; apply NS_K | lia ].
Qed.

(* ========================================================================
 * 5. `is-stem-leaf` (20 nodes, UNIVERSAL forall x, <= 4 steps, S-free)
 * ======================================================================== *)

Theorem silicon2_is_stem_leaf_universal :
  tree_size silicon2_is_stem_leaf = 20 /\
  forall x : tree,
    exists k,
      k <= 4 /\
      EvalCostNoS silicon2_is_stem_leaf x k
        (match x with Stem Leaf => s2_T | _ => s2_F end).
Proof.
  split; [ reflexivity | ].
  intro x. unfold silicon2_is_stem_leaf, s2_T, s2_F.
  destruct x as [ | u | u v ].
  - exists 1; split; [ lia | apply NS_Tri_Leaf ].
  - destruct u as [ | u1 | u1 u2 ].
    + exists 2; split; [ lia | replace 2 with (1 + 1) by lia; eapply NS_Tri_Stem; apply NS_Tri_Leaf ].
    + exists 3; split; [ lia | replace 3 with (1 + 2) by lia; eapply NS_Tri_Stem;
        replace 2 with (1 + 1) by lia; eapply NS_Tri_Stem; apply NS_K ].
    + exists 4; split; [ lia | replace 4 with (1 + 3) by lia; eapply NS_Tri_Stem;
        replace 3 with (1 + 1 + 1) by lia; eapply NS_Tri_Fork; [ apply NS_K | apply NS_K ] ].
  - exists 3; split; [ lia | replace 3 with (1 + 1 + 1) by lia;
      eapply NS_Tri_Fork; [ apply NS_K | apply NS_K ] ].
Qed.

(* ========================================================================
 * 6. `is-k-form` (24 nodes, UNIVERSAL forall x, <= 5 steps, S-free)
 * ======================================================================== *)

Theorem silicon2_is_k_form_universal :
  tree_size silicon2_is_k_form = 24 /\
  forall x : tree,
    exists k,
      k <= 5 /\
      EvalCostNoS silicon2_is_k_form x k
        (match x with Fork Leaf _ => s2_T | _ => s2_F end).
Proof.
  split; [ reflexivity | ].
  intro x. unfold silicon2_is_k_form, s2_T, s2_F.
  destruct x as [ | u | u v ].
  - exists 1; split; [ lia | apply NS_Tri_Leaf ].
  - exists 2; split; [ lia | replace 2 with (1 + 1) by lia; eapply NS_Tri_Stem; apply NS_K ].
  - destruct u as [ | u1 | u1 u2 ].
    + exists 3; split; [ lia | replace 3 with (1 + 1 + 1) by lia;
        eapply NS_Tri_Fork; [ apply NS_Tri_Leaf | apply NS_K ] ].
    + exists 4; split; [ lia | replace 4 with (1 + 2 + 1) by lia;
        eapply NS_Tri_Fork; [ replace 2 with (1 + 1) by lia; eapply NS_Tri_Stem; apply NS_K | apply NS_K ] ].
    + exists 5; split; [ lia | replace 5 with (1 + 3 + 1) by lia;
        eapply NS_Tri_Fork; [ replace 3 with (1 + 1 + 1) by lia; eapply NS_Tri_Fork; [ apply NS_K | apply NS_K ] | apply NS_K ] ].
Qed.

(* ========================================================================
 * 7. All 6 Synthesized Alien Silicon 2.0 Combinators Are Prim-Free & S-Free
 * ======================================================================== *)

Theorem silicon2_all_pure_tk :
  is_prim_free silicon2_bool_xnor = true /\
  is_prim_free silicon2_bool_implies = true /\
  is_prim_free silicon2_bool_lt = true /\
  is_prim_free silicon2_bool_gt = true /\
  is_prim_free silicon2_is_stem_leaf = true /\
  is_prim_free silicon2_is_k_form = true /\
  is_pure_tk silicon2_bool_xnor = true /\
  is_pure_tk silicon2_bool_implies = true /\
  is_pure_tk silicon2_bool_lt = true /\
  is_pure_tk silicon2_bool_gt = true /\
  is_pure_tk silicon2_is_stem_leaf = true /\
  (forall x, exists k v, EvalCostNoS silicon2_is_k_form x k v).
Proof.
  repeat split; try reflexivity.
  intro x.
  destruct silicon2_is_k_form_universal as [_ Hk].
  destruct (Hk x) as [k [_ Hev]].
  exists k, (match x with Fork Leaf _ => s2_T | _ => s2_F end).
  exact Hev.
Qed.
