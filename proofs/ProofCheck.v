(* ProofCheck.v — Formal Soundness, Completeness, and Totality for
 * "Mathematics as Trees":
 *   - `scripts/dialect/check-proof.sabra` (total `para-run` EvalCost proof kernel)
 *   - `scripts/dialect/prove-eval.sabra`  (proof-producing `v0` evaluator)
 *
 * Proves (with zero axioms):
 *   1. `check_proof_sound`:    NO forged or malformed binary tree `pf` can ever
 *                              pass `check_proof`; every accepted proof witnesses
 *                              an exact `EvalCost fn arg k val` derivation with
 *                              canonical binary step count `bin_of_nat k`.
 *   2. `check_proof_complete`: EVERY terminating `EvalCost fn arg k val` derivation
 *                              has an explicit derivation tree `pf` (matching
 *                              `prove-eval.sabra`) accepted by `check_proof`.
 *   3. `proof_checker_sound` & `proof_checker_complete`:
 *                              Lifts soundness, completeness, and totality to any
 *                              tree-calculus implementation `CP` satisfying
 *                              `IsProofChecker CP` under `TreeCalc.Eval`. *)

From Stdlib Require Import Arith Bool PeanoNat Lia.
From TunaProofs Require Import TreeCalc ParaTotal CostEquiv.

(* ========================================================================
 * 1. Claim Representation & Structural Helpers (matching `check-proof.sabra`)
 * ======================================================================== *)

Definition mk_claim (fn arg steps val : tree) : tree :=
  Stem (Fork fn (Fork arg (Fork steps val))).

Definition t_fst (t : tree) : tree :=
  match t with
  | Fork l _ => l
  | _ => Leaf
  end.

Definition t_snd (t : tree) : tree :=
  match t with
  | Fork _ r => r
  | _ => Leaf
  end.

Definition check_eq_then (lhs rhs claim : tree) : tree :=
  if tree_eqb lhs rhs then claim else Leaf.

(* ========================================================================
 * 2. Exact Executable Specification of `check-proof.sabra`
 * ======================================================================== *)

Definition check_base (payload : tree) : tree :=
  match payload with
  | Fork Leaf arg =>
      mk_claim Leaf arg Leaf (Stem arg)
  | Fork (Stem a) arg =>
      mk_claim (Stem a) arg Leaf (Fork a arg)
  | Fork (Fork Leaf sub_val) arg =>
      mk_claim (Fork Leaf sub_val) arg (Fork Leaf Leaf) sub_val
  | Fork (Fork (Stem a) sub_val) arg =>
      mk_claim (Fork (Fork a sub_val) arg) Leaf (Fork Leaf Leaf) a
  | _ => Leaf
  end.

Definition verify_tri_stem (ac sub_opt : tree) : tree :=
  match sub_opt with
  | Stem cl1 =>
      let a   := t_fst ac in
      let c   := t_snd ac in
      let b   := t_fst cl1 in
      let r1  := t_snd cl1 in
      let u   := t_fst r1 in
      let kv1 := t_snd r1 in
      mk_claim (Fork (Fork a b) c) (Stem u) (bin_inc (t_fst kv1)) (t_snd kv1)
  | _ => Leaf
  end.

Definition verify_tri_fork (a b sub_pair : tree) : tree :=
  match t_fst sub_pair with
  | Stem cl1 =>
      match t_snd sub_pair with
      | Stem cl2 =>
          let c   := t_fst cl1 in
          let r1  := t_snd cl1 in
          let u   := t_fst r1 in
          let kv1 := t_snd r1 in
          let f2  := t_fst cl2 in
          let r2  := t_snd cl2 in
          let v   := t_fst r2 in
          let kv2 := t_snd r2 in
          check_eq_then f2 (t_snd kv1)
            (mk_claim (Fork (Fork a b) c) (Fork u v)
              (bin_inc (bin_add (t_fst kv1) (t_fst kv2)))
              (t_snd kv2))
      | _ => Leaf
      end
  | _ => Leaf
  end.

Definition verify_s (sub_triple : tree) : tree :=
  match t_fst sub_triple with
  | Stem cl1 =>
      let p23 := t_snd sub_triple in
      match t_fst p23 with
      | Stem cl2 =>
          match t_snd p23 with
          | Stem cl3 =>
              let a    := t_fst cl1 in
              let r1   := t_snd cl1 in
              let arg1 := t_fst r1 in
              let kv1  := t_snd r1 in
              let b    := t_fst cl2 in
              let r2   := t_snd cl2 in
              let arg2 := t_fst r2 in
              let kv2  := t_snd r2 in
              let f3   := t_fst cl3 in
              let r3   := t_snd cl3 in
              let a3   := t_fst r3 in
              let kv3  := t_snd r3 in
              check_eq_then
                (Fork arg1 (Fork f3 a3))
                (Fork arg2 (Fork (t_snd kv1) (t_snd kv2)))
                (mk_claim (Fork (Stem a) b) arg1
                  (bin_inc (bin_add (t_fst kv1) (bin_add (t_fst kv2) (t_fst kv3))))
                  (t_snd kv3))
          | _ => Leaf
          end
      | _ => Leaf
      end
  | _ => Leaf
  end.

(* Three Peano modes of `check-proof.sabra`:
 *   mode = Leaf               (%0)   : single derivation tree
 *   mode = Stem Leaf          (%10)  : pair of derivations `(d1, d2)`
 *   mode = Stem (Stem Leaf)   (%110) : triple `(d1, (d2, d3))` *)
Fixpoint check_proof_mode (pf mode : tree) : tree :=
  match pf with
  | Leaf => Leaf
  | Stem payload =>
      match mode with
      | Leaf => check_base payload
      | _ => Leaf
      end
  | Fork lhs rhs =>
      match mode with
      | Leaf =>
          match lhs with
          | Fork Leaf rest =>
              verify_tri_stem rest (check_proof_mode rhs Leaf)
          | Fork (Stem a) rest =>
              verify_tri_fork a rest (check_proof_mode rhs (Stem Leaf))
          | Fork (Fork _ _) _ =>
              verify_s (check_proof_mode rhs (Stem (Stem Leaf)))
          | _ => Leaf
          end
      | Stem Leaf =>
          Fork (check_proof_mode lhs Leaf) (check_proof_mode rhs Leaf)
      | Stem (Stem _) =>
          Fork (check_proof_mode lhs Leaf) (check_proof_mode rhs (Stem Leaf))
      | _ => Leaf
      end
  end.

Definition check_proof (pf : tree) : tree :=
  check_proof_mode pf Leaf.

(* ========================================================================
 * 3. Soundness: No Forged Tree Can Ever Pass `check_proof`
 * ======================================================================== *)

(* Invariant: for EVERY binary tree `pf`, `check_proof pf` is either `Leaf`
 * (rejected) OR `mk_claim fn arg (bin_of_nat k) val` for a genuine derivation
 * `EvalCost fn arg k val`. *)
Definition ValidResult (res : tree) : Prop :=
  res = Leaf \/
  exists fn arg k val,
    res = mk_claim fn arg (bin_of_nat k) val /\
    EvalCost fn arg k val.

Lemma check_base_valid : forall payload, ValidResult (check_base payload).
Proof.
  intros payload.
  destruct payload as [ | u | tag arg ]; simpl; try (left; reflexivity).
  destruct tag as [ | a | sub_tag sub_val ]; simpl.
  - (* P_Leaf *)
    right. exists Leaf, arg, 0, (Stem arg). split; [reflexivity | apply EC_Leaf].
  - (* P_Stem *)
    right. exists (Stem a), arg, 0, (Fork a arg). split; [reflexivity | apply EC_Stem].
  - destruct sub_tag as [ | a | x y ]; simpl.
    + (* P_K *)
      right. exists (Fork Leaf sub_val), arg, 1, sub_val.
      split; [reflexivity | apply EC_K].
    + (* P_TriLeaf *)
      right. exists (Fork (Fork a sub_val) arg), Leaf, 1, a.
      split; [reflexivity | apply EC_Tri_Leaf].
    + (* Invalid tag *)
      left. reflexivity.
Qed.

Lemma verify_tri_stem_valid : forall ac sub_opt,
  ValidResult sub_opt ->
  ValidResult (verify_tri_stem ac sub_opt).
Proof.
  intros ac sub_opt [Hnone | [b [u [k1 [v1 [Hcl Hec]]]]]]; subst; simpl.
  - left. reflexivity.
  - right.
    exists (Fork (Fork (t_fst ac) b) (t_snd ac)), (Stem u), (1 + k1), v1.
    split; [reflexivity | apply EC_Tri_Stem; exact Hec].
Qed.

Lemma verify_tri_fork_valid : forall a b r1 r2,
  ValidResult r1 ->
  ValidResult r2 ->
  ValidResult (verify_tri_fork a b (Fork r1 r2)).
Proof.
  intros a b r1 r2 Hr1 Hr2.
  destruct Hr1 as [H1 | [c [u [k1 [l [Hcl1 Hec1]]]]]]; subst;
    try (left; reflexivity).
  destruct Hr2 as [H2 | [f2 [v [k2 [res [Hcl2 Hec2]]]]]]; subst;
    try (left; reflexivity).
  unfold verify_tri_fork, check_eq_then, mk_claim. simpl.
  destruct (tree_eqb f2 l) eqn:Heq.
  - apply tree_eqb_spec in Heq. subst f2.
    right.
    exists (Fork (Fork a b) c), (Fork u v), (1 + k1 + k2), res.
    split.
    + unfold mk_claim. simpl. rewrite bin_add_of_nat. reflexivity.
    + eapply EC_Tri_Fork; eauto.
  - left. reflexivity.
Qed.

Lemma verify_s_valid : forall r1 r2 r3,
  ValidResult r1 ->
  ValidResult r2 ->
  ValidResult r3 ->
  ValidResult (verify_s (Fork r1 (Fork r2 r3))).
Proof.
  intros r1 r2 r3 Hr1 Hr2 Hr3.
  destruct Hr1 as [H1 | [a [arg1 [k1 [l [Hcl1 Hec1]]]]]]; subst;
    try (left; reflexivity).
  destruct Hr2 as [H2 | [b [arg2 [k2 [r [Hcl2 Hec2]]]]]]; subst;
    try (left; reflexivity).
  destruct Hr3 as [H3 | [f3 [a3 [k3 [v [Hcl3 Hec3]]]]]]; subst;
    try (left; reflexivity).
  unfold verify_s, check_eq_then, mk_claim. simpl.
  destruct (tree_eqb arg1 arg2) eqn:Heq1; simpl; try (left; reflexivity).
  destruct (tree_eqb f3 l) eqn:Heq2; simpl; try (left; reflexivity).
  destruct (tree_eqb a3 r) eqn:Heq3; simpl; try (left; reflexivity).
  apply tree_eqb_spec in Heq1; subst arg2.
  apply tree_eqb_spec in Heq2; subst f3.
  apply tree_eqb_spec in Heq3; subst a3.
  right.
  exists (Fork (Stem a) b), arg1, (1 + k1 + k2 + k3), v.
  split.
  + unfold mk_claim. simpl. rewrite !bin_add_of_nat.
    replace (k1 + (k2 + k3)) with (k1 + k2 + k3) by lia.
    reflexivity.
  + eapply EC_S; eauto.
Qed.

(* Clean strong induction on `tsize pf` handles depth-1 (`d1`), depth-2
 * (`Fork d1 d2`), and depth-3 (`Fork d1 (Fork d2 d3)`) sub-derivations. *)
Lemma check_proof_all_valid : forall pf,
  ValidResult (check_proof_mode pf Leaf).
Proof.
  (* Strong induction on `tsize pf` handles depth-1 (`d1`), depth-2 (`Fork d1 d2`),
   * and depth-3 (`Fork d1 (Fork d2 d3)`) sub-derivations effortlessly! *)
  intro pf.
  remember (tsize pf) as n eqn:Hn.
  revert pf Hn.
  induction n as [n IH] using lt_wf_ind.
  intros pf Hn.
  destruct pf as [ | payload | lhs rhs ]; simpl in *.
  - left. reflexivity.
  - apply check_base_valid.
  - destruct lhs as [ | u | tag rest ]; try (left; reflexivity).
    destruct tag as [ | a | x y ].
    + (* P_TriStem *)
      apply verify_tri_stem_valid.
      apply (IH (tsize rhs)); [lia | reflexivity].
    + (* P_TriFork *)
      destruct rhs as [ | ru | d1 d2 ]; simpl in *;
        try (unfold verify_tri_fork; simpl; left; reflexivity).
      apply verify_tri_fork_valid.
      * apply (IH (tsize d1)); [lia | reflexivity].
      * apply (IH (tsize d2)); [lia | reflexivity].
    + (* P_S *)
      destruct rhs as [ | ru | d1 d23 ]; simpl in *;
        try (unfold verify_s; simpl; left; reflexivity).
      destruct d23 as [ | ru2 | d2 d3 ]; simpl in *;
        try (unfold verify_s; simpl; destruct (check_proof_mode d1 Leaf); left; reflexivity).
      apply verify_s_valid.
      * apply (IH (tsize d1)); [lia | reflexivity].
      * apply (IH (tsize d2)); [lia | reflexivity].
      * apply (IH (tsize d3)); [lia | reflexivity].
Qed.

(* Theorem 13 (Soundness of `check-proof`):
 * Every tree `pf` accepted by `check_proof` with claim `(fn, arg, k_bin, val)`
 * proves a genuine `EvalCost fn arg k val` derivation with `k_bin = bin_of_nat k`.
 * No forged or tampered tree can EVER pass! *)
Theorem check_proof_sound : forall pf fn arg k_bin val,
  check_proof pf = mk_claim fn arg k_bin val ->
  exists k,
    k_bin = bin_of_nat k /\
    EvalCost fn arg k val.
Proof.
  intros pf fn arg k_bin val Hacc.
  destruct (check_proof_all_valid pf) as [Hnone | [fn' [arg' [k [val' [Heq Hec]]]]]].
  - unfold check_proof in Hacc. rewrite Hnone in Hacc.
    unfold mk_claim in Hacc. discriminate.
  - unfold check_proof in Hacc. rewrite Heq in Hacc.
    unfold mk_claim in Hacc.
    inversion Hacc; subst.
    exists k. split; [reflexivity | exact Hec].
Qed.

(* ========================================================================
 * 4. Completeness: Every `EvalCost` Derivation Has an Accepted Proof Tree
 *    (matching the exact proof constructors of `prove-eval.sabra`)
 * ======================================================================== *)

Definition P_Leaf (arg : tree) : tree :=
  Stem (Fork Leaf arg).

Definition P_Stem (a arg : tree) : tree :=
  Stem (Fork (Stem a) arg).

Definition P_K (a arg : tree) : tree :=
  Stem (Fork (Fork Leaf a) arg).

Definition P_TriLeaf (a b c : tree) : tree :=
  Stem (Fork (Fork (Stem a) b) c).

Definition P_TriStem (a c d1 : tree) : tree :=
  Fork (Fork Leaf (Fork a c)) d1.

Definition P_TriFork (a b d1 d2 : tree) : tree :=
  Fork (Fork (Stem a) b) (Fork d1 d2).

Definition P_S (d1 d2 d3 : tree) : tree :=
  Fork (Fork (Fork Leaf Leaf) Leaf) (Fork d1 (Fork d2 d3)).

(* Theorem 14 (Completeness of `check-proof`):
 * Every terminating evaluation `EvalCost fn arg k val` has a proof tree `pf`
 * accepted by `check_proof` with the exact claim `(fn, arg, bin_of_nat k, val)`. *)
Theorem check_proof_complete : forall fn arg k val,
  EvalCost fn arg k val ->
  exists pf, check_proof pf = mk_claim fn arg (bin_of_nat k) val.
Proof.
  intros fn arg k val Hec.
  induction Hec.
  - (* EC_Leaf *)
    exists (P_Leaf c). reflexivity.
  - (* EC_Stem *)
    exists (P_Stem a c). reflexivity.
  - (* EC_K *)
    exists (P_K a c). reflexivity.
  - (* EC_S *)
    destruct IHHec1 as [d1 Hd1].
    destruct IHHec2 as [d2 Hd2].
    destruct IHHec3 as [d3 Hd3].
    exists (P_S d1 d2 d3).
    unfold check_proof, P_S in *. simpl.
    rewrite Hd1, Hd2, Hd3.
    unfold verify_s, check_eq_then, mk_claim. simpl.
    assert (Hrefl : forall t, tree_eqb t t = true)
      by (intro t; apply tree_eqb_spec; reflexivity).
    rewrite !Hrefl. simpl.
    rewrite !bin_add_of_nat.
    replace (k1 + (k2 + k3)) with (k1 + k2 + k3) by lia.
    reflexivity.
  - (* EC_Tri_Leaf *)
    exists (P_TriLeaf a b c). reflexivity.
  - (* EC_Tri_Stem *)
    destruct IHHec as [d1 Hd1].
    exists (P_TriStem a c d1).
    unfold check_proof, P_TriStem in *. simpl.
    rewrite Hd1. simpl. reflexivity.
  - (* EC_Tri_Fork *)
    destruct IHHec1 as [d1 Hd1].
    destruct IHHec2 as [d2 Hd2].
    exists (P_TriFork a b d1 d2).
    unfold check_proof, P_TriFork in *. simpl.
    rewrite Hd1, Hd2.
    unfold verify_tri_fork, check_eq_then, mk_claim. simpl.
    destruct (tree_eqb l l) eqn:Heq.
    + rewrite bin_add_of_nat. reflexivity.
    + exfalso.
      assert (Hrefl : tree_eqb l l = true) by (apply tree_eqb_spec; reflexivity).
      rewrite Hrefl in Heq. discriminate.
Qed.

(* ========================================================================
 * 5. End-to-End Bridge to Tree-Calculus Evaluation (`TreeCalc.Eval`)
 * ======================================================================== *)

(* Specification of any tree-calculus term `CP` implementing `check-proof.sabra`
 * (`runner pf mode` with `CP @ pf == runner pf Leaf`). *)
Record IsProofChecker (CP R : tree) : Prop := {
  pc_entry : forall pf res,
    Eval2 R pf Leaf res -> Eval CP pf res;
  pc_leaf : forall mode,
    Eval2 R Leaf mode Leaf;
  pc_stem_proof : forall payload,
    Eval2 R (Stem payload) Leaf (check_base payload);
  pc_stem_other : forall payload mode,
    mode <> Leaf -> Eval2 R (Stem payload) mode Leaf;
  pc_fork_tri_stem : forall rest rhs res,
    Eval2 R rhs Leaf res ->
    Eval2 R (Fork (Fork Leaf rest) rhs) Leaf (verify_tri_stem rest res);
  pc_fork_tri_fork : forall a rest rhs res,
    Eval2 R rhs (Stem Leaf) res ->
    Eval2 R (Fork (Fork (Stem a) rest) rhs) Leaf (verify_tri_fork a rest res);
  pc_fork_s : forall x y rest rhs res,
    Eval2 R rhs (Stem (Stem Leaf)) res ->
    Eval2 R (Fork (Fork (Fork x y) rest) rhs) Leaf (verify_s res);
  pc_fork_bad_meta : forall lhs rhs,
    (match lhs with Fork _ _ => False | _ => True end) ->
    Eval2 R (Fork lhs rhs) Leaf Leaf;
  pc_fork_pair : forall lhs rhs rl rr,
    Eval2 R lhs Leaf rl ->
    Eval2 R rhs Leaf rr ->
    Eval2 R (Fork lhs rhs) (Stem Leaf) (Fork rl rr);
  pc_fork_triple : forall lhs rhs m2 rl rr,
    Eval2 R lhs Leaf rl ->
    Eval2 R rhs (Stem Leaf) rr ->
    Eval2 R (Fork lhs rhs) (Stem (Stem m2)) (Fork rl rr);
  pc_fork_other_mode : forall lhs rhs ml mr,
    Eval2 R (Fork lhs rhs) (Fork ml mr) Leaf;
}.

(* The 3 Peano modes used by `check-proof.sabra` (`%0`, `%10`, `%110`). *)
Inductive IsPeanoMode : tree -> Prop :=
| PM_Proof  : IsPeanoMode Leaf
| PM_Pair   : IsPeanoMode (Stem Leaf)
| PM_Triple : IsPeanoMode (Stem (Stem Leaf)).

Lemma proof_checker_mode_exact : forall CP R,
  IsProofChecker CP R ->
  forall pf mode,
    IsPeanoMode mode ->
    Eval2 R pf mode (check_proof_mode pf mode).
Proof.
  intros CP R HPC pf.
  induction pf as [ | payload _ | lhs IHlhs rhs IHrhs ];
    intros mode Hmode; inversion Hmode; subst; simpl.
  - apply (pc_leaf CP R HPC).
  - apply (pc_leaf CP R HPC).
  - apply (pc_leaf CP R HPC).
  - apply (pc_stem_proof CP R HPC).
  - apply (pc_stem_other CP R HPC). discriminate.
  - apply (pc_stem_other CP R HPC). discriminate.
  - destruct lhs as [ | u | tag rest ].
    + apply (pc_fork_bad_meta CP R HPC). exact I.
    + apply (pc_fork_bad_meta CP R HPC). exact I.
    + destruct tag as [ | a | x y ].
      * apply (pc_fork_tri_stem CP R HPC). apply IHrhs. apply PM_Proof.
      * apply (pc_fork_tri_fork CP R HPC). apply IHrhs. apply PM_Pair.
      * apply (pc_fork_s CP R HPC). apply IHrhs. apply PM_Triple.
  - apply (pc_fork_pair CP R HPC).
    + apply IHlhs. apply PM_Proof.
    + apply IHrhs. apply PM_Proof.
  - apply (pc_fork_triple CP R HPC).
    + apply IHlhs. apply PM_Proof.
    + apply IHrhs. apply PM_Pair.
Qed.

(* Theorem 15 (Totality & Exactness of `check-proof` in `TreeCalc.Eval`): *)
Theorem proof_checker_total_and_exact : forall CP R,
  IsProofChecker CP R ->
  forall pf, Eval CP pf (check_proof pf).
Proof.
  intros CP R HPC pf.
  apply (pc_entry CP R HPC).
  apply (proof_checker_mode_exact CP R HPC).
  apply PM_Proof.
Qed.

(* Corollary 15a (End-to-End Tree-Calculus Soundness):
 * If `CP @ pf ==> mk_claim fn arg k_bin val` in `TreeCalc.Eval`, then
 * `EvalCost fn arg k val` holds with `k_bin = bin_of_nat k`! *)
Corollary proof_checker_sound : forall CP R,
  IsProofChecker CP R ->
  forall pf fn arg k_bin val,
    Eval CP pf (mk_claim fn arg k_bin val) ->
    exists k,
      k_bin = bin_of_nat k /\
      EvalCost fn arg k val.
Proof.
  intros CP R HPC pf fn arg k_bin val Hev.
  pose proof (proof_checker_total_and_exact CP R HPC pf) as Hexact.
  pose proof (Eval_det CP pf _ _ Hexact Hev) as Heq.
  apply (check_proof_sound pf fn arg k_bin val Heq).
Qed.

(* Corollary 15b (End-to-End Tree-Calculus Completeness):
 * For every `EvalCost fn arg k val`, there exists a derivation tree `pf`
 * such that `CP @ pf ==> mk_claim fn arg (bin_of_nat k) val` in `TreeCalc.Eval`. *)
Corollary proof_checker_complete : forall CP R,
  IsProofChecker CP R ->
  forall fn arg k val,
    EvalCost fn arg k val ->
    exists pf, Eval CP pf (mk_claim fn arg (bin_of_nat k) val).
Proof.
  intros CP R HPC fn arg k val Hec.
  destruct (check_proof_complete fn arg k val Hec) as [pf Hpf].
  exists pf.
  rewrite <- Hpf.
  apply (proof_checker_total_and_exact CP R HPC pf).
Qed.
