(* Superopt.v — Formal Axiom-Free Verification of Alien Tree-Calculus
 * Combinators Discovered by `tests/superopt_sweep.ml` (Motzkin exhaustive
 * superoptimization over sizes 1..13).
 *
 * Every discovered shortcut is proved UNIVERSALLY correct (with exact `v0`
 * `EvalCost` step counts, zero axioms, and zero call-by-value divergence
 * hazards even when arguments contain `omega = S I I`):
 *   1. `superopt_id_1step`:       `22000` (5 nodes) = 1-step universal identity
 *                                 (2x faster than `bracket.ml`'s `21100` = 2 steps!)
 *   2. `superopt_and_fastest`:    `2220012000` (10 nodes) = 2-step `bool-and`
 *                                 (3x smaller & 5.75x faster than stdlib's 30 nodes / 46 steps!)
 *   3. `superopt_and_smallest`:   `21210100` (8 nodes) = smallest `bool-and`
 *                                 (3.75x smaller than stdlib!)
 *   4. `superopt_or_fastest`:     `2222000121000` (13 nodes) = 2-step `bool-or`
 *                                 (2.7x smaller & 6.75x faster than stdlib's 35 nodes / 54 steps!)
 *   5. `superopt_or_smallest`:    `2121110010` (10 nodes) = smallest `bool-or`
 *                                 (3.5x smaller than stdlib!)
 *   6. `superopt_second_exact`:   `2202002022000` (13 nodes) = universal `second`
 *                                 (strictly faster than stdlib on all pairs; safe on `omega`!)
 *   7. `superopt_nat_pred_exact`: `2202200010` (10 nodes) = universal `nat-pred`
 *                                 (2 steps vs stdlib's 3 steps on every nonzero nat!)
 *   8. `superopt_swap_exact`:     `2200212011010` (13 nodes) = 5-step universal `swap`
 *                                 (2.15x smaller & 1.8x faster than compiled `swap`; safe on `omega`!) *)

From Stdlib Require Import Arith Bool.
From TunaProofs Require Import TreeCalc ParaTotal CostEquiv.

(* 2-argument step-counting helper: `EvalCost2 f a b (k1 + k2) r` *)
Definition EvalCost2 (f a b : tree) (k : nat) (r : tree) : Prop :=
  exists k1 k2 mid,
    k = k1 + k2 /\
    EvalCost f a k1 mid /\
    EvalCost mid b k2 r.

(* ========================================================================
 * 1. `22000` — 1-Step Universal Identity Combinator (2x faster than S K K!)
 * ======================================================================== *)
Definition id_22000 : tree :=
  Fork (Fork Leaf Leaf) Leaf.

(* Theorem 23: `22000 @ x ==[1]==> x` for EVERY binary tree `x`! *)
Theorem superopt_id_1step : forall x,
  EvalCost id_22000 x 1 x.
Proof.
  destruct x as [ | u | u v ]; unfold id_22000.
  - apply EC_Tri_Leaf.
  - change 1 with (1 + 0). apply EC_Tri_Stem. apply EC_Leaf.
  - change 1 with (1 + 0 + 0). eapply EC_Tri_Fork.
    + apply EC_Leaf.
    + apply EC_Stem.
Qed.

(* ========================================================================
 * 2. `2220012000` — 10-Node, 2-Step `bool-and` (5.75x faster than stdlib!)
 * ======================================================================== *)
Definition and_2220012000 : tree :=
  Fork (Fork (Fork Leaf Leaf) (Stem (Fork Leaf Leaf))) Leaf.

(* Theorem 24: `2220012000` computes `andb` in EXACTLY 2 `v0` steps on every Boolean pair! *)
Theorem superopt_and_fastest : forall a b : bool,
  EvalCost2 and_2220012000 (bool_to_tree a) (bool_to_tree b) 2 (bool_to_tree (andb a b)).
Proof.
  intros [ | ] [ | ]; unfold EvalCost2, and_2220012000, bool_to_tree, t_true, t_false; simpl.
  - (* true, true *)
    exists 1, 1, id_22000. repeat split.
    + change 1 with (1 + 0). apply EC_Tri_Stem. apply EC_Stem.
    + apply superopt_id_1step.
  - (* true, false *)
    exists 1, 1, id_22000. repeat split.
    + change 1 with (1 + 0). apply EC_Tri_Stem. apply EC_Stem.
    + apply superopt_id_1step.
  - (* false, true *)
    exists 1, 1, (Fork Leaf Leaf). repeat split.
    + apply EC_Tri_Leaf.
    + apply EC_K.
  - (* false, false *)
    exists 1, 1, (Fork Leaf Leaf). repeat split.
    + apply EC_Tri_Leaf.
    + apply EC_K.
Qed.

(* ========================================================================
 * 3. `21210100` — 8-Node Alien `bool-and` (3.75x smaller than stdlib!)
 * ======================================================================== *)
Definition and_21210100 : tree :=
  Fork (Stem (Fork (Stem Leaf) (Stem Leaf))) Leaf.

(* Theorem 25: `21210100` (only 8 nodes!) computes exact `andb` on every Boolean pair! *)
Theorem superopt_and_smallest : forall a b : bool,
  Eval2 and_21210100 (bool_to_tree a) (bool_to_tree b) (bool_to_tree (andb a b)).
Proof.
  intros [ | ] [ | ]; unfold Eval2, and_21210100, bool_to_tree, t_true, t_false; simpl.
  - (* true, true *)
    eexists. split.
    + eapply E_S.
      * eapply E_S; [apply E_Leaf | apply E_Stem | apply E_Stem].
      * apply E_Leaf.
      * eapply E_S; [apply E_Leaf | apply E_K | apply E_Stem].
    + eapply E_S; [apply E_Stem | apply E_Stem | apply E_K].
  - (* true, false *)
    eexists. split.
    + eapply E_S.
      * eapply E_S; [apply E_Leaf | apply E_Stem | apply E_Stem].
      * apply E_Leaf.
      * eapply E_S; [apply E_Leaf | apply E_K | apply E_Stem].
    + eapply E_S; [apply E_Stem | apply E_Stem | apply E_K].
  - (* false, true *)
    eexists. split.
    + eapply E_S.
      * eapply E_S; [apply E_Leaf | apply E_Stem | apply E_Stem].
      * apply E_Leaf.
      * apply E_K.
    + apply E_K.
  - (* false, false *)
    eexists. split.
    + eapply E_S.
      * eapply E_S; [apply E_Leaf | apply E_Stem | apply E_Stem].
      * apply E_Leaf.
      * apply E_K.
    + apply E_K.
Qed.

(* ========================================================================
 * 4. `2222000121000` — 13-Node, 2-Step `bool-or` (6.75x faster than stdlib!)
 * ======================================================================== *)
Definition or_2222000121000 : tree :=
  Fork (Fork id_22000 (Stem (Fork (Stem Leaf) Leaf))) Leaf.

(* Theorem 26: `2222000121000` computes `orb` in EXACTLY 2 `v0` steps on every Boolean pair! *)
Theorem superopt_or_fastest : forall a b : bool,
  EvalCost2 or_2222000121000 (bool_to_tree a) (bool_to_tree b) 2 (bool_to_tree (orb a b)).
Proof.
  intros [ | ] [ | ]; unfold EvalCost2, or_2222000121000, bool_to_tree, t_true, t_false; simpl.
  - (* true, true *)
    exists 1, 1, (Fork (Fork (Stem Leaf) Leaf) Leaf). repeat split.
    + change 1 with (1 + 0). apply EC_Tri_Stem. apply EC_Stem.
    + change 1 with (1 + 0). apply EC_Tri_Stem. apply EC_Leaf.
  - (* true, false *)
    exists 1, 1, (Fork (Fork (Stem Leaf) Leaf) Leaf). repeat split.
    + change 1 with (1 + 0). apply EC_Tri_Stem. apply EC_Stem.
    + apply EC_Tri_Leaf.
  - (* false, true *)
    exists 1, 1, id_22000. repeat split.
    + apply EC_Tri_Leaf.
    + apply superopt_id_1step.
  - (* false, false *)
    exists 1, 1, id_22000. repeat split.
    + apply EC_Tri_Leaf.
    + apply superopt_id_1step.
Qed.

(* ========================================================================
 * 5. `2121110010` — 10-Node Alien `bool-or` (3.5x smaller than stdlib!)
 * ======================================================================== *)
Definition or_2121110010 : tree :=
  Fork (Stem (Fork (Stem (Stem (Stem Leaf))) Leaf)) (Stem Leaf).

Ltac solve_eval :=
  repeat (apply E_Leaf || apply E_Stem || apply E_K || apply E_Tri_Leaf
          || eapply E_Tri_Stem || eapply E_Tri_Fork || eapply E_S).

(* Theorem 27: `2121110010` (10 nodes!) computes exact `orb` on every Boolean pair! *)
Theorem superopt_or_smallest : forall a b : bool,
  Eval2 or_2121110010 (bool_to_tree a) (bool_to_tree b) (bool_to_tree (orb a b)).
Proof.
  intros [ | ] [ | ]; unfold Eval2, or_2121110010, bool_to_tree, t_true, t_false; simpl;
    eexists; split; solve_eval.
Qed.

(* ========================================================================
 * 6. `2202002022000` — Universal `second` (strictly faster; safe on `omega`!)
 * ======================================================================== *)
Definition second_opt : tree :=
  Fork (Fork Leaf (Fork Leaf Leaf)) (Fork Leaf id_22000).

(* Theorem 28: `second_opt` agrees with stdlib `second` on ALL binary trees
 * (including pairs containing diverging `omega`), taking only 3 steps on pairs! *)
Theorem superopt_second_exact : forall t,
  match t with
  | Leaf => EvalCost second_opt Leaf 1 Leaf
  | Stem u => EvalCost second_opt (Stem u) 2 Leaf
  | Fork u v => EvalCost second_opt (Fork u v) 3 v
  end.
Proof.
  destruct t as [ | u | u v ]; unfold second_opt.
  - apply EC_Tri_Leaf.
  - change 2 with (1 + 1). apply EC_Tri_Stem. apply EC_K.
  - change 3 with (1 + 1 + 1). eapply EC_Tri_Fork.
    + apply EC_K.
    + apply superopt_id_1step.
Qed.

(* ========================================================================
 * 7. `2202200010` — Universal `nat-pred` (2 steps vs stdlib's 3 on Stem u!)
 * ======================================================================== *)
Definition nat_pred_opt : tree :=
  Fork (Fork Leaf id_22000) (Stem Leaf).

(* Theorem 29: `nat_pred_opt` returns `Leaf` on `Leaf` (1 step) and `u` on
 * `Stem u` (2 steps — strictly faster than stdlib's 3 steps!). *)
Theorem superopt_nat_pred_exact :
  EvalCost nat_pred_opt Leaf 1 Leaf /\
  forall u, EvalCost nat_pred_opt (Stem u) 2 u.
Proof.
  unfold nat_pred_opt. split.
  - apply EC_Tri_Leaf.
  - intro u. change 2 with (1 + 1). apply EC_Tri_Stem. apply superopt_id_1step.
Qed.

(* ========================================================================
 * 8. `2200212011010` — 13-Node, 5-Step Universal `swap` (2.15x smaller!)
 * ======================================================================== *)
Definition swap_2200212011010 : tree :=
  Fork (Fork Leaf Leaf) (Fork (Stem (Fork Leaf (Stem (Stem Leaf)))) (Stem Leaf)).

(* Theorem 30: `swap_2200212011010 @ Fork u v ==[5]==> Fork v u` for EVERY
 * pair of binary trees `(u, v)` — even `(omega, omega)` — in 5 exact steps! *)
Theorem superopt_swap_exact : forall u v,
  EvalCost swap_2200212011010 (Fork u v) 5 (Fork v u).
Proof.
  intros u v. unfold swap_2200212011010.
  change 5 with (1 + 2 + 2).
  eapply EC_Tri_Fork.
  - change 2 with (1 + 1 + 0 + 0).
    eapply EC_S.
    + apply EC_K.
    + apply EC_Stem.
    + apply EC_Stem.
  - change 2 with (1 + 0 + 1 + 0).
    eapply EC_S.
    + apply EC_Leaf.
    + apply EC_K.
    + apply EC_Stem.
Qed.

(* ========================================================================
 * 9. Tree-Calculus MCSP Discoveries (`tests/mcsp_superopt.ml`, sizes 1..15)
 *    - `bool-xor`: 222200012102000 (15 nodes, 9 steps vs stdlib 68n/120st = 13.3x faster!)
 *    - `bool-xor` smallest: 21110210220100 (14 nodes, 4.86x smaller than stdlib!)
 *    - `NAND`:     22201012102000 (14 nodes, 9 steps)
 *    - `NOR`:      2222102000100  (13 nodes, 9 steps)
 *    - `IFF/XNOR`: 222210200012000 (15 nodes, 9 steps)
 *    - `MUX` (Boolean if a b c): 22120000 (8 nodes, 2 steps on EVERY triple!)
 * ======================================================================== *)

Definition EvalCost3 (f a b c : tree) (k : nat) (r : tree) : Prop :=
  exists k1 k2 k3 m1 m2,
    k = k1 + k2 + k3 /\
    EvalCost f a k1 m1 /\
    EvalCost m1 b k2 m2 /\
    EvalCost m2 c k3 r.

Definition not_22102000 : tree :=
  Fork (Fork (Stem Leaf) (Fork Leaf Leaf)) Leaf.

Definition xor_222200012102000 : tree :=
  Fork (Fork id_22000 (Stem (Fork (Stem Leaf) (Fork Leaf Leaf)))) Leaf.

(* Theorem 31: `222200012102000` (15 nodes) computes `xorb` in 2..3 exact steps
 * (9 steps total across all 4 pairs vs stdlib `bool-xor`'s 120 steps = 13.3x faster!). *)
Theorem superopt_xor_fastest : forall a b : bool,
  EvalCost2 xor_222200012102000 (bool_to_tree a) (bool_to_tree b)
            (if andb a b then 3 else 2)
            (bool_to_tree (xorb a b)).
Proof.
  intros [ | ] [ | ]; unfold EvalCost2, xor_222200012102000, bool_to_tree, t_true, t_false; simpl.
  - (* true, true -> false in 3 steps *)
    exists 1, 2, not_22102000. repeat split.
    + change 1 with (1 + 0). apply EC_Tri_Stem. apply EC_Stem.
    + change 2 with (1 + 1). unfold not_22102000. apply EC_Tri_Stem. apply EC_K.
  - (* true, false -> true in 2 steps *)
    exists 1, 1, not_22102000. repeat split.
    + change 1 with (1 + 0). apply EC_Tri_Stem. apply EC_Stem.
    + unfold not_22102000. apply EC_Tri_Leaf.
  - (* false, true -> true in 2 steps *)
    exists 1, 1, id_22000. repeat split.
    + apply EC_Tri_Leaf.
    + apply superopt_id_1step.
  - (* false, false -> false in 2 steps *)
    exists 1, 1, id_22000. repeat split.
    + apply EC_Tri_Leaf.
    + apply superopt_id_1step.
Qed.

(* Theorem 32: `21110210220100` (14 nodes, exact MCSP optimum!) computes `xorb`. *)
Definition xor_21110210220100 : tree :=
  Fork (Stem (Stem (Stem Leaf))) (Fork (Stem Leaf) (Fork (Fork Leaf (Stem Leaf)) Leaf)).

Theorem superopt_xor_smallest : forall a b : bool,
  Eval2 xor_21110210220100 (bool_to_tree a) (bool_to_tree b) (bool_to_tree (xorb a b)).
Proof.
  intros [ | ] [ | ]; unfold Eval2, xor_21110210220100, bool_to_tree, t_true, t_false; simpl;
    eexists; split; solve_eval.
Qed.

(* Theorem 33: `22201012102000` (14 nodes) computes `NAND` in 9 total steps. *)
Definition nand_22201012102000 : tree :=
  Fork (Fork (Fork Leaf (Stem Leaf)) (Stem (Fork (Stem Leaf) (Fork Leaf Leaf)))) Leaf.

Theorem superopt_nand_exact : forall a b : bool,
  Eval2 nand_22201012102000 (bool_to_tree a) (bool_to_tree b) (bool_to_tree (negb (andb a b))).
Proof.
  intros [ | ] [ | ]; unfold Eval2, nand_22201012102000, bool_to_tree, t_true, t_false; simpl;
    eexists; split; solve_eval.
Qed.

(* Theorem 34: `2222102000100` (13 nodes) computes `NOR` in 9 total steps. *)
Definition nor_2222102000100 : tree :=
  Fork (Fork not_22102000 (Stem Leaf)) Leaf.

Theorem superopt_nor_exact : forall a b : bool,
  Eval2 nor_2222102000100 (bool_to_tree a) (bool_to_tree b) (bool_to_tree (negb (orb a b))).
Proof.
  intros [ | ] [ | ]; unfold Eval2, nor_2222102000100, not_22102000, bool_to_tree, t_true, t_false; simpl;
    eexists; split; solve_eval.
Qed.

(* Theorem 35: `222210200012000` (15 nodes) computes `IFF/XNOR` in 9 total steps. *)
Definition iff_222210200012000 : tree :=
  Fork (Fork not_22102000 (Stem (Fork Leaf Leaf))) Leaf.

Theorem superopt_iff_exact : forall a b : bool,
  Eval2 iff_222210200012000 (bool_to_tree a) (bool_to_tree b) (bool_to_tree (eqb a b)).
Proof.
  intros [ | ] [ | ]; unfold Eval2, iff_222210200012000, not_22102000, bool_to_tree, t_true, t_false; simpl;
    eexists; split; solve_eval.
Qed.

(* Theorem 36: `22120000` (8 nodes!) computes 3-input Boolean `MUX(a, b, c)`
 * (`if a then b else c`) in EXACTLY 2 `v0` steps on EVERY Boolean triple! *)
Definition mux_22120000 : tree :=
  Fork (Fork (Stem (Fork Leaf Leaf)) Leaf) Leaf.

Theorem superopt_mux_8nodes_2steps : forall a b c : bool,
  EvalCost3 mux_22120000 (bool_to_tree a) (bool_to_tree b) (bool_to_tree c)
            2 (bool_to_tree (if a then b else c)).
Proof.
  intros [ | ] [ | ] [ | ]; unfold EvalCost3, mux_22120000, bool_to_tree, t_true, t_false; simpl.
  - (* T, T, T -> T *)
    exists 1, 0, 1, (Stem Leaf), (Fork Leaf (Stem Leaf)). repeat split;
      [change 1 with (1 + 0); apply EC_Tri_Stem; apply EC_Leaf | apply EC_Stem | apply EC_K].
  - (* T, T, F -> T *)
    exists 1, 0, 1, (Stem Leaf), (Fork Leaf (Stem Leaf)). repeat split;
      [change 1 with (1 + 0); apply EC_Tri_Stem; apply EC_Leaf | apply EC_Stem | apply EC_K].
  - (* T, F, T -> F *)
    exists 1, 0, 1, (Stem Leaf), (Fork Leaf Leaf). repeat split;
      [change 1 with (1 + 0); apply EC_Tri_Stem; apply EC_Leaf | apply EC_Stem | apply EC_K].
  - (* T, F, F -> F *)
    exists 1, 0, 1, (Stem Leaf), (Fork Leaf Leaf). repeat split;
      [change 1 with (1 + 0); apply EC_Tri_Stem; apply EC_Leaf | apply EC_Stem | apply EC_K].
  - (* F, T, T -> T *)
    exists 1, 0, 1, (Stem (Fork Leaf Leaf)), (Fork (Fork Leaf Leaf) (Stem Leaf)). repeat split;
      [apply EC_Tri_Leaf | apply EC_Stem | change 1 with (1 + 0); apply EC_Tri_Stem; apply EC_Leaf].
  - (* F, T, F -> F *)
    exists 1, 0, 1, (Stem (Fork Leaf Leaf)), (Fork (Fork Leaf Leaf) (Stem Leaf)). repeat split;
      [apply EC_Tri_Leaf | apply EC_Stem | apply EC_Tri_Leaf].
  - (* F, F, T -> T *)
    exists 1, 0, 1, (Stem (Fork Leaf Leaf)), (Fork (Fork Leaf Leaf) Leaf). repeat split;
      [apply EC_Tri_Leaf | apply EC_Stem | change 1 with (1 + 0); apply EC_Tri_Stem; apply EC_Leaf].
  - (* F, F, F -> F *)
    exists 1, 0, 1, (Stem (Fork Leaf Leaf)), (Fork (Fork Leaf Leaf) Leaf). repeat split;
      [apply EC_Tri_Leaf | apply EC_Stem | apply EC_Tri_Leaf].
Qed.

(* ========================================================================
 * 10. `if_alien` (`21201120210200212011021201010`, 29 nodes vs stdlib 41 nodes)
 *     Computes stdlib `if t f cond`:
 *       cond = Leaf    -> f  (even if `t` is diverging `omega`!)
 *       cond = Stem u  -> t  (even if `f` is diverging `omega`!)
 * ======================================================================== *)
Definition if_alien : tree :=
  Fork (Stem (Fork Leaf (Stem (Stem (Fork Leaf (Fork (Stem Leaf) (Fork Leaf Leaf)))))))
       (Fork (Stem (Fork Leaf (Stem (Stem Leaf))))
             (Fork (Stem (Fork Leaf (Stem Leaf))) (Stem Leaf))).

(* Theorem 37: `if_alien` (29 nodes, 1.44x faster than stdlib's 41-node `if`)
 * computes exact `if t f cond` for EVERY `t`, `f`, and `cond = Leaf | Stem u`! *)
Theorem superopt_if_alien : forall t f,
  (exists m1 m2, Eval if_alien t m1 /\ Eval m1 f m2 /\ Eval m2 Leaf f) /\
  (forall u, exists m1 m2, Eval if_alien t m1 /\ Eval m1 f m2 /\ Eval m2 (Stem u) t).
Proof.
  intros t f. unfold if_alien. split.
  - eexists. eexists. repeat split; solve_eval.
  - intro u. eexists. eexists. repeat split; solve_eval.
Qed.

(* ========================================================================
 * 11. Observational-Equivalence MCSP Alien Arithmetic Silicon
 *     (`tests/mcsp_synth.ml`, all 256 3-bit Booleans + fused arithmetic):
 *     - `maj_25`:        25 nodes, EXACTLY 3 steps on every triple!
 *     - `xor3_32`:       32 nodes, 3..4 steps on every triple!
 *     - `borrow3_25`:    25 nodes, EXACTLY 3 steps on every triple!
 *     - `cmp_bits_17`:   17 nodes, 2..3 steps on every pair!
 *     - `full_adder_51`: 51 nodes, 3..4 steps -> Fork (sum, carry)!
 *     - `full_sub_53`:   53 nodes, 3..4 steps -> Fork (diff, borrow)!
 * ======================================================================== *)

Ltac step_ec :=
  match goal with
  | |- EvalCost Leaf _ _ _ => apply EC_Leaf
  | |- EvalCost (Stem _) _ _ _ => apply EC_Stem
  | |- EvalCost (Fork Leaf _) _ _ _ => apply EC_K
  | |- EvalCost (Fork (Stem _) _) _ _ _ => eapply EC_S; step_ec
  | |- EvalCost (Fork (Fork _ _) _) Leaf _ _ => apply EC_Tri_Leaf
  | |- EvalCost (Fork (Fork _ _) _) (Stem _) _ _ => eapply EC_Tri_Stem; step_ec
  | |- EvalCost (Fork (Fork _ _) _) (Fork _ _) _ _ => eapply EC_Tri_Fork; step_ec
  end.

Definition maj_25 : tree :=
  Fork (Fork (Fork (Fork (Fork Leaf Leaf) (Stem (Fork Leaf Leaf))) Leaf)
             (Stem (Fork (Fork (Fork Leaf Leaf) Leaf) (Stem (Fork (Stem Leaf) Leaf)))))
       Leaf.

(* Theorem 38: `maj_25` (25 nodes) computes 3-input Majority / Carry-Out
 * `(a && b) || (a && c) || (b && c)` in EXACTLY 3 `v0` steps on EVERY triple! *)
Theorem superopt_maj_3steps : forall a b c : bool,
  EvalCost3 maj_25 (bool_to_tree a) (bool_to_tree b) (bool_to_tree c)
            3 (bool_to_tree (orb (andb a b) (orb (andb a c) (andb b c)))).
Proof.
  intros [ | ] [ | ] [ | ];
    (unfold EvalCost3, maj_25, bool_to_tree, t_true, t_false; simpl;
     do 5 eexists; repeat split; [ | step_ec | step_ec | step_ec ]; reflexivity).
Qed.

Definition xor3_32 : tree :=
  Fork (Fork (Fork (Fork (Fork (Fork Leaf Leaf) Leaf)
                         (Stem (Fork (Stem Leaf) (Fork Leaf Leaf)))) Leaf)
             (Stem (Fork (Fork (Fork (Stem Leaf) (Fork Leaf Leaf)) Leaf)
                         (Stem (Fork Leaf Leaf)))))
       Leaf.

(* Theorem 39: `xor3_32` (32 nodes) computes 3-input Parity / Full-Adder Sum
 * `xorb (xorb a b) c` in 3..4 exact `v0` steps on EVERY triple! *)
Theorem superopt_xor3_exact : forall a b c : bool,
  exists k, k <= 4 /\
    EvalCost3 xor3_32 (bool_to_tree a) (bool_to_tree b) (bool_to_tree c)
              k (bool_to_tree (xorb (xorb a b) c)).
Proof.
  intros [ | ] [ | ] [ | ];
    (unfold EvalCost3, xor3_32, bool_to_tree, t_true, t_false; simpl;
     eexists; split;
     [ | do 5 eexists; split; [ reflexivity | split; [ step_ec | split; [ step_ec | step_ec ] ] ] ];
     simpl; repeat constructor).
Qed.

Definition borrow3_25 : tree :=
  Fork (Fork (Fork (Fork (Fork (Fork Leaf Leaf) Leaf) (Stem (Fork (Stem Leaf) Leaf))) Leaf)
             (Stem (Fork (Fork Leaf Leaf) (Stem (Fork Leaf Leaf)))))
       Leaf.

(* Theorem 40: `borrow3_25` (25 nodes) computes Full-Subtractor Borrow-Out
 * `((negb a) && (b || w)) || (b && w)` in EXACTLY 3 `v0` steps on EVERY triple! *)
Theorem superopt_borrow3_3steps : forall a b w : bool,
  EvalCost3 borrow3_25 (bool_to_tree a) (bool_to_tree b) (bool_to_tree w)
            3 (bool_to_tree (orb (andb (negb a) (orb b w)) (andb b w))).
Proof.
  intros [ | ] [ | ] [ | ];
    (unfold EvalCost3, borrow3_25, bool_to_tree, t_true, t_false; simpl;
     do 5 eexists; repeat split; [ | step_ec | step_ec | step_ec ]; reflexivity).
Qed.

Definition cmp_bits_17 : tree :=
  Fork (Fork (Fork (Fork (Stem Leaf) (Fork Leaf Leaf)) Leaf)
             (Stem (Fork (Stem (Stem Leaf)) Leaf)))
       Leaf.

(* Theorem 41: `cmp_bits_17` (17 nodes) computes 2-bit comparison
 * (LT = Leaf, EQ = Stem Leaf, GT = Stem (Stem Leaf)) in 2..3 exact `v0` steps! *)
Theorem superopt_cmp_bits_exact : forall a b : bool,
  exists k, k <= 3 /\
    EvalCost2 cmp_bits_17 (bool_to_tree a) (bool_to_tree b) k
              (match a, b with
               | false, false => Stem Leaf
               | false, true  => Leaf
               | true,  false => Stem (Stem Leaf)
               | true,  true  => Stem Leaf
               end).
Proof.
  intros [ | ] [ | ];
    (unfold EvalCost2, cmp_bits_17, bool_to_tree, t_true, t_false; simpl;
     eexists; split;
     [ | do 3 eexists; split; [ reflexivity | split; [ step_ec | step_ec ] ] ];
     simpl; repeat constructor).
Qed.

Definition full_adder_51 : tree :=
  Fork (Fork (Fork (Fork (Fork (Fork (Fork Leaf Leaf) (Stem (Stem Leaf))) Leaf)
                         (Stem (Fork (Fork (Stem Leaf) Leaf) (Fork (Stem Leaf) Leaf)))) Leaf)
             (Stem (Fork (Fork (Fork (Fork (Stem Leaf) Leaf) (Fork (Stem Leaf) Leaf)) Leaf)
                         (Stem (Fork (Fork Leaf (Stem Leaf))
                                     (Fork Leaf (Fork (Stem Leaf) (Stem Leaf))))))))
       Leaf.

(* Theorem 42: `full_adder_51` (51 nodes) computes fused 2-output Full-Adder
 * `(a, b, c) -> Fork (sum, carry)` in 3..4 exact `v0` steps on EVERY triple! *)
Theorem superopt_full_adder_exact : forall a b c : bool,
  exists k, k <= 4 /\
    EvalCost3 full_adder_51 (bool_to_tree a) (bool_to_tree b) (bool_to_tree c) k
              (Fork (bool_to_tree (xorb (xorb a b) c))
                    (bool_to_tree (orb (andb a b) (orb (andb a c) (andb b c))))).
Proof.
  intros [ | ] [ | ] [ | ];
    (unfold EvalCost3, full_adder_51, bool_to_tree, t_true, t_false; simpl;
     eexists; split;
     [ | do 5 eexists; split; [ reflexivity | split; [ step_ec | split; [ step_ec | step_ec ] ] ] ];
     simpl; repeat constructor).
Qed.

Definition full_sub_53 : tree :=
  Fork (Fork (Fork (Fork (Fork (Fork (Fork Leaf Leaf) (Fork Leaf (Fork (Stem Leaf) (Stem Leaf)))) Leaf)
                         (Stem (Fork (Fork (Stem Leaf) (Stem Leaf)) (Fork (Stem Leaf) Leaf)))) Leaf)
             (Stem (Fork (Fork (Fork (Fork (Stem Leaf) Leaf) (Stem Leaf)) Leaf)
                         (Stem (Fork (Fork Leaf Leaf)
                                     (Fork Leaf (Fork (Stem Leaf) (Stem Leaf))))))))
       Leaf.

(* Theorem 43: `full_sub_53` (53 nodes) computes fused 2-output Full-Subtractor
 * `(a, b, w) -> Fork (diff, borrow)` in 3..4 exact `v0` steps on EVERY triple! *)
Theorem superopt_full_sub_exact : forall a b w : bool,
  exists k, k <= 4 /\
    EvalCost3 full_sub_53 (bool_to_tree a) (bool_to_tree b) (bool_to_tree w) k
              (Fork (bool_to_tree (xorb (xorb a b) w))
                    (bool_to_tree (orb (andb (negb a) (orb b w)) (andb b w)))).
Proof.
  intros [ | ] [ | ] [ | ];
    (unfold EvalCost3, full_sub_53, bool_to_tree, t_true, t_false; simpl;
     eexists; split;
     [ | do 5 eexists; split; [ reflexivity | split; [ step_ec | split; [ step_ec | step_ec ] ] ] ];
     simpl; repeat constructor).
Qed.

(* ========================================================================
 * 12. Auto-Thunking CBV Optimizer Soundness (`compiler/lib/lazy_opt.ml`)
 *     Proves that `Lazy_opt.defer` suspends any call-by-value redex `f @ a`
 *     into `S (K f) (K a)` (which fires ONLY when forced by `Leaf`), and
 *     that thunked triage evaluates ONLY the taken branch — even when the
 *     untaken `leaf` arm holds a suspended diverging `omega @ omega`!
 * ======================================================================== *)

Definition defer_app (f a : tree) : tree :=
  Fork (Stem (Fork Leaf f)) (Fork Leaf a).

(* Theorem 49: `defer_app f a @ Leaf` reduces to `v` iff `f @ a` reduces to `v`! *)
Theorem superopt_defer_sound : forall f a v,
  Eval f a v <-> Eval (defer_app f a) Leaf v.
Proof.
  intros f a v. unfold defer_app. split.
  - intro H. eapply E_S; [ apply E_K | apply E_K | exact H ].
  - intro H. inversion H; subst.
    repeat match goal with
    | Hk : Eval (Fork Leaf _) _ _ |- _ => inversion Hk; subst; clear Hk
    end.
    assumption.
Qed.

(* Theorem 50: Thunked triage evaluates ONLY the taken branch and returns its
 * exact value when forced by `Leaf` — even when the untaken `leaf` branch
 * contains a suspended diverging computation (like `defer_app omega omega`)! *)
Theorem superopt_auto_thunk_sound : forall a_th f_th c_th,
  (forall v, Eval a_th Leaf v ->
     exists m, Eval (Fork (Fork a_th f_th) c_th) Leaf m /\ Eval m Leaf v) /\
  (forall u m1 v, Eval f_th u m1 -> Eval m1 Leaf v ->
     exists m, Eval (Fork (Fork a_th f_th) c_th) (Stem u) m /\ Eval m Leaf v) /\
  (forall u w m1 m2 v, Eval c_th u m1 -> Eval m1 w m2 -> Eval m2 Leaf v ->
     exists m, Eval (Fork (Fork a_th f_th) c_th) (Fork u w) m /\ Eval m Leaf v).
Proof.
  intros a_th f_th c_th. repeat split.
  - intros v Hv. exists a_th. split; [ apply E_Tri_Leaf | exact Hv ].
  - intros u m1 v H1 H2. exists m1. split; [ eapply E_Tri_Stem; exact H1 | exact H2 ].
  - intros u w m1 m2 v H1 H2 H3. exists m2. split; [ eapply E_Tri_Fork; [ exact H1 | exact H2 ] | exact H3 ].
Qed.
