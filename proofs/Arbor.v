(* Arbor.v — Formal Small-Step CEK Machine-as-a-Tree Semantics (`scripts/dialect/step-arbor.sabra`
 * and `scripts/dialect/run-arbor.sabra`).
 *
 * Proves (with zero axioms):
 *   1. `arbor_step_det`:
 *        Single-step CEK transition `step_arbor` is deterministic.
 *   2. `arbor_steps_iff_EvalCost`:
 *        Exact equivalence between small-step Arbor execution
 *        `ArborSteps (AS fn arg [] 0) val k` and big-step `EvalCost fn arg k val`
 *        (matching BOTH normal-form tree value AND exact `v0` triage step count!).
 *   3. `arbor_steps_det`:
 *        Small-step Arbor yields a unique `(val, k)`.
 *   4. `arbor_run_iff_EvalCost`:
 *        Bounded `arbor_run fuel` terminates with `Some (val, k)` iff
 *        `EvalCost fn arg k val` holds within the `fuel` small-step transitions.
 *   5. `arbor_omega_never_halts`:
 *        Starting from `omega = S I I @ S I I`, Arbor NEVER reaches `ADone`
 *        in any finite number of steps. *)

From Stdlib Require Import Arith Bool PeanoNat List Lia.
Import ListNotations.
From TunaProofs Require Import TreeCalc ParaTotal CostEquiv.

(* ========================================================================
 * 1. Small-Step CEK Machine State & Transition (mirroring `step-arbor.sabra`)
 * ======================================================================== *)

Inductive arbor_frame : Type :=
| AF_StemFirst : tree -> tree -> arbor_frame
| AF_StemSecond : tree -> arbor_frame
| AF_ForkAfterFirst : tree -> arbor_frame.

Inductive arbor_state : Type :=
| AS : tree -> tree -> list arbor_frame -> nat -> arbor_state.

Inductive arbor_result : Type :=
| ADone : tree -> nat -> arbor_result
| AStep : arbor_state -> arbor_result.

Definition arbor_deliver (val : tree) (k : list arbor_frame) (steps : nat) : arbor_result :=
  match k with
  | [] => ADone val steps
  | AF_StemFirst a2 x :: rest =>
      AStep (AS a2 x (AF_StemSecond val :: rest) steps)
  | AF_StemSecond l :: rest =>
      AStep (AS l val rest steps)
  | AF_ForkAfterFirst v :: rest =>
      AStep (AS val v rest steps)
  end.

Definition step_arbor (st : arbor_state) : arbor_result :=
  match st with
  | AS fn arg k steps =>
      match fn with
      | Leaf => arbor_deliver (Stem arg) k steps
      | Stem a => arbor_deliver (Fork a arg) k steps
      | Fork lhs rhs =>
          let steps1 := S steps in
          match lhs with
          | Leaf => arbor_deliver rhs k steps1
          | Stem a => AStep (AS a arg (AF_StemFirst rhs arg :: k) steps1)
          | Fork a b =>
              match arg with
              | Leaf => arbor_deliver a k steps1
              | Stem u => AStep (AS b u k steps1)
              | Fork u v => AStep (AS rhs u (AF_ForkAfterFirst v :: k) steps1)
              end
          end
      end
  end.

Theorem arbor_step_det : forall st r1 r2,
  step_arbor st = r1 -> step_arbor st = r2 -> r1 = r2.
Proof.
  intros st r1 r2 H1 H2. congruence.
Qed.

(* Multi-step small-step execution to completion. *)
Inductive ArborSteps : arbor_state -> tree -> nat -> Prop :=
| AS_done : forall st val k,
    step_arbor st = ADone val k ->
    ArborSteps st val k
| AS_step : forall st st' val k,
    step_arbor st = AStep st' ->
    ArborSteps st' val k ->
    ArborSteps st val k.

(* ========================================================================
 * 2. Exact Equivalence Between Small-Step Arbor & Big-Step `EvalCost`
 * ======================================================================== *)

Inductive KontSem : list arbor_frame -> tree -> nat -> tree -> nat -> Prop :=
| KS_nil : forall v s,
    KontSem [] v s v s
| KS_stem_first : forall a2 x rest l s k2 r k3 v final_v final_s,
    EvalCost a2 x k2 r ->
    EvalCost l r k3 v ->
    KontSem rest v (s + k2 + k3) final_v final_s ->
    KontSem (AF_StemFirst a2 x :: rest) l s final_v final_s
| KS_stem_second : forall l rest r s k3 v final_v final_s,
    EvalCost l r k3 v ->
    KontSem rest v (s + k3) final_v final_s ->
    KontSem (AF_StemSecond l :: rest) r s final_v final_s
| KS_fork_after : forall varg rest l s k2 res final_v final_s,
    EvalCost l varg k2 res ->
    KontSem rest res (s + k2) final_v final_s ->
    KontSem (AF_ForkAfterFirst varg :: rest) l s final_v final_s.

Lemma KontSem_stem_first_inv : forall a2 x rest l s final_v final_s,
  KontSem (AF_StemFirst a2 x :: rest) l s final_v final_s ->
  exists k2 r k3 v,
    EvalCost a2 x k2 r /\ EvalCost l r k3 v /\
    KontSem rest v (s + k2 + k3) final_v final_s.
Proof.
  intros a2 x rest l s final_v final_s H.
  inversion H; subst. repeat eexists; eauto.
Qed.

Lemma KontSem_fork_after_inv : forall varg rest l s final_v final_s,
  KontSem (AF_ForkAfterFirst varg :: rest) l s final_v final_s ->
  exists k2 res,
    EvalCost l varg k2 res /\ KontSem rest res (s + k2) final_v final_s.
Proof.
  intros varg rest l s final_v final_s H.
  inversion H; subst. repeat eexists; eauto.
Qed.

Lemma deliver_sound_gen : forall val k s st' final_v final_s,
  arbor_deliver val k s = AStep st' ->
  match st' with
  | AS fn' arg' k' s' =>
      exists k1 v', EvalCost fn' arg' k1 v' /\ KontSem k' v' (s' + k1) final_v final_s
  end ->
  KontSem k val s final_v final_s.
Proof.
  intros val k s st' final_v final_s Hd Hnext.
  destruct k as [ | fr rest ]; simpl in Hd; [discriminate | ].
  destruct fr as [ a2 x | l | varg ]; inversion Hd; subst; clear Hd.
  - destruct Hnext as [k2 [r [Hec2 Hks]]].
    inversion Hks; subst.
    eapply KS_stem_first; eauto.
  - destruct Hnext as [k3 [v [Hec3 Hks]]].
    eapply KS_stem_second; eauto.
  - destruct Hnext as [k2 [res [Hec2 Hks]]].
    eapply KS_fork_after; eauto.
Qed.

Lemma arbor_steps_sound_gen : forall st final_v final_s,
  ArborSteps st final_v final_s ->
  match st with
  | AS fn arg k s =>
      exists k1 v, EvalCost fn arg k1 v /\ KontSem k v (s + k1) final_v final_s
  end.
Proof.
  intros st final_v final_s H.
  induction H.
  - destruct st as [fn arg stk s].
    destruct fn as [ | a | lhs rhs ]; simpl in H.
    + destruct stk; [ | destruct a; discriminate].
      inversion H; subst.
      exists 0, (Stem arg). split; [apply EC_Leaf | ].
      rewrite Nat.add_0_r. apply KS_nil.
    + destruct stk; [ | destruct a0; discriminate].
      inversion H; subst.
      exists 0, (Fork a arg). split; [apply EC_Stem | ].
      rewrite Nat.add_0_r. apply KS_nil.
    + destruct lhs as [ | a | a b ].
      * destruct stk; [ | destruct a; discriminate].
        inversion H; subst.
        eexists 1, _. split; [apply EC_K | ].
        replace (s + 1) with (S s) by lia. apply KS_nil.
      * discriminate.
      * destruct arg as [ | u | u v ].
        -- destruct stk; [ | destruct a0; discriminate].
           inversion H; subst.
           eexists 1, _. split; [apply EC_Tri_Leaf | ].
           replace (s + 1) with (S s) by lia. apply KS_nil.
        -- discriminate.
        -- discriminate.
  - destruct st as [fn arg stk s].
    destruct fn as [ | a | lhs rhs ]; simpl in H.
    + exists 0, (Stem arg). split; [apply EC_Leaf | ].
      replace (s + 0) with s by lia.
      eapply deliver_sound_gen; eauto.
    + exists 0, (Fork a arg). split; [apply EC_Stem | ].
      replace (s + 0) with s by lia.
      eapply deliver_sound_gen; eauto.
    + destruct lhs as [ | a | a b ].
      * exists 1, rhs. split; [apply EC_K | ].
        replace (s + 1) with (S s) by lia.
        eapply deliver_sound_gen; eauto.
      * inversion H; subst; clear H.
        destruct IHArborSteps as [k1 [l [Hec1 Hks]]].
        apply KontSem_stem_first_inv in Hks as [k2 [r [k3 [v0 [Hec2 [Hec3 Hks_rest]]]]]].
        exists (1 + k1 + k2 + k3), v0. split; [eapply EC_S; eauto | ].
        replace (s + (1 + k1 + k2 + k3)) with (S s + k1 + k2 + k3) by lia.
        exact Hks_rest.
      * destruct arg as [ | u | u v ].
        -- exists 1, a. split; [apply EC_Tri_Leaf | ].
           replace (s + 1) with (S s) by lia.
           eapply deliver_sound_gen; eauto.
        -- inversion H; subst; clear H.
           destruct IHArborSteps as [k1 [v [Hec1 Hks]]].
           exists (1 + k1), v. split; [apply EC_Tri_Stem; exact Hec1 | ].
           replace (s + (1 + k1)) with (S s + k1) by lia.
           exact Hks.
        -- inversion H; subst; clear H.
           destruct IHArborSteps as [k1 [l [Hec1 Hks]]].
           apply KontSem_fork_after_inv in Hks as [k2 [res0 [Hec2 Hks_rest]]].
           exists (1 + k1 + k2), res0. split; [eapply EC_Tri_Fork; eauto | ].
           replace (s + (1 + k1 + k2)) with (S s + k1 + k2) by lia.
           exact Hks_rest.
Qed.

Lemma arbor_steps_complete_gen : forall fn arg k1 val,
  EvalCost fn arg k1 val ->
  forall k s final_v final_s,
    (forall s', s' = s + k1 ->
      match arbor_deliver val k s' with
      | ADone r fs => r = final_v /\ fs = final_s
      | AStep st' => ArborSteps st' final_v final_s
      end) ->
    ArborSteps (AS fn arg k s) final_v final_s.
Proof.
  intros fn arg k1 val Hec.
  induction Hec as
    [ c
    | a c
    | a c
    | a b c k1 k2 k3 l r v H1 IH1 H2 IH2 H3 IH3
    | a b c
    | a b c u k1 v H1 IH1
    | a b c u v k1 k2 l r H1 IH1 H2 IH2 ];
    intros k s final_v final_s Hcont.
  - (* EC_Leaf *)
    pose proof (Hcont (s + 0) eq_refl) as Hc.
    destruct (arbor_deliver (Stem c) k (s + 0)) eqn:Hd.
    + destruct Hc as [? ?]; subst.
      apply AS_done. simpl. replace (s + 0) with s in Hd by lia. exact Hd.
    + eapply AS_step; [ | exact Hc].
      simpl. replace (s + 0) with s in Hd by lia. exact Hd.
  - (* EC_Stem *)
    pose proof (Hcont (s + 0) eq_refl) as Hc.
    destruct (arbor_deliver (Fork a c) k (s + 0)) eqn:Hd.
    + destruct Hc as [? ?]; subst.
      apply AS_done. simpl. replace (s + 0) with s in Hd by lia. exact Hd.
    + eapply AS_step; [ | exact Hc].
      simpl. replace (s + 0) with s in Hd by lia. exact Hd.
  - (* EC_K *)
    pose proof (Hcont (s + 1) eq_refl) as Hc.
    destruct (arbor_deliver a k (s + 1)) eqn:Hd.
    + destruct Hc as [? ?]; subst.
      apply AS_done. simpl. replace (S s) with (s + 1) by lia. exact Hd.
    + eapply AS_step; [ | exact Hc].
      simpl. replace (S s) with (s + 1) by lia. exact Hd.
  - (* EC_S *)
    eapply AS_step; [simpl; reflexivity | ].
    apply IH1. intros s1 Hs1. simpl.
    apply IH2. intros s2 Hs2. simpl.
    apply IH3. intros s3 Hs3.
    apply Hcont. lia.
  - (* EC_Tri_Leaf *)
    pose proof (Hcont (s + 1) eq_refl) as Hc.
    destruct (arbor_deliver a k (s + 1)) eqn:Hd.
    + destruct Hc as [? ?]; subst.
      apply AS_done. simpl. replace (S s) with (s + 1) by lia. exact Hd.
    + eapply AS_step; [ | exact Hc].
      simpl. replace (S s) with (s + 1) by lia. exact Hd.
  - (* EC_Tri_Stem *)
    eapply AS_step; [simpl; reflexivity | ].
    apply IH1. intros s1 Hs1.
    apply Hcont. lia.
  - (* EC_Tri_Fork *)
    eapply AS_step; [simpl; reflexivity | ].
    apply IH1. intros s1 Hs1. simpl.
    apply IH2. intros s2 Hs2.
    apply Hcont. lia.
Qed.

(* Theorem: Exact equivalence between small-step Arbor and big-step `EvalCost`. *)
Theorem arbor_steps_iff_EvalCost : forall fn arg k val,
  ArborSteps (AS fn arg [] 0) val k <-> EvalCost fn arg k val.
Proof.
  intros fn arg k val. split.
  - intro H.
    apply arbor_steps_sound_gen in H as [k1 [v [Hec Hks]]].
    inversion Hks; subst.
    replace (0 + k1) with k1 in * by lia.
    exact Hec.
  - intro Hec.
    eapply arbor_steps_complete_gen; [exact Hec | ].
    intros s' Hs'. simpl. split; [reflexivity | lia].
Qed.

Theorem arbor_steps_det : forall fn arg v1 k1 v2 k2,
  ArborSteps (AS fn arg [] 0) v1 k1 ->
  ArborSteps (AS fn arg [] 0) v2 k2 ->
  k1 = k2 /\ v1 = v2.
Proof.
  intros fn arg v1 k1 v2 k2 H1 H2.
  apply arbor_steps_iff_EvalCost in H1.
  apply arbor_steps_iff_EvalCost in H2.
  eapply EvalCost_det; eauto.
Qed.

(* ========================================================================
 * 3. Bounded Small-Step Driver (`run-arbor.sabra`) & `omega` Divergence
 * ======================================================================== *)

Fixpoint arbor_run (fuel : nat) (st : arbor_state) : option (tree * nat) :=
  match fuel with
  | 0 => None
  | S rem =>
      match step_arbor st with
      | ADone val k => Some (val, k)
      | AStep st' => arbor_run rem st'
      end
  end.

Lemma arbor_run_sound : forall fuel st val k,
  arbor_run fuel st = Some (val, k) ->
  ArborSteps st val k.
Proof.
  induction fuel as [ | rem IH ]; intros st val k H; simpl in H; [discriminate | ].
  destruct (step_arbor st) as [v0 k0 | st'] eqn:Hs.
  - inversion H; subst. eapply AS_done; exact Hs.
  - eapply AS_step; [exact Hs | apply IH; exact H].
Qed.

Lemma arbor_run_complete : forall st val k,
  ArborSteps st val k ->
  exists fuel, arbor_run fuel st = Some (val, k).
Proof.
  intros st val k H.
  induction H.
  - exists 1. simpl. rewrite H. reflexivity.
  - destruct IHArborSteps as [fuel Hf].
    exists (S fuel). simpl. rewrite H. exact Hf.
Qed.

Theorem arbor_run_iff_EvalCost : forall fn arg val k,
  (exists fuel, arbor_run fuel (AS fn arg [] 0) = Some (val, k)) <->
  EvalCost fn arg k val.
Proof.
  intros fn arg val k; split.
  - intros [fuel Hrun].
    apply arbor_run_sound in Hrun.
    apply arbor_steps_iff_EvalCost. exact Hrun.
  - intro Hec.
    apply arbor_steps_iff_EvalCost in Hec.
    apply arbor_run_complete. exact Hec.
Qed.

Theorem arbor_omega_never_halts : forall fuel,
  arbor_run fuel (AS self_apply self_apply [] 0) = None.
Proof.
  intro fuel.
  destruct (arbor_run fuel (AS self_apply self_apply [] 0)) as [[val k] | ] eqn:Hr; [ | reflexivity].
  assert (Hec : EvalCost self_apply self_apply k val).
  { apply arbor_run_iff_EvalCost. exists fuel. exact Hr. }
  exfalso. apply (omega_diverges val).
  apply EvalCost_iff_Eval. exists k. exact Hec.
Qed.
