(* SecurityAndGas.v — Axiom-Free Verification of:
 *   1. Intensional Functional Non-Interference (`FunctionalNI` / `certify_ni`)
 *   2. Exact Timing Non-Interference (`TimingNI` / `certify_timing_ni`) —
 *      separating secret-independent functions (`B K g`), constant-time
 *      secret-using functions (`K id_22000`), and timing-leaking functions
 *      (`K first`, 1 step vs 2 steps)!
 *   3. Certified Linear `O(|x|)` Paramorphism Gas Bounds (`linear_para_gas_cert`)! *)

From Stdlib Require Import Arith Bool PeanoNat Lia Wf_nat.
From TunaProofs Require Import TreeCalc ParaTotal CostEquiv Superopt Intensional StepBounds IntensionalAnalysis.

(* ========================================================================
 * 1. Functional & Timing Non-Interference Definitions
 * ======================================================================== *)

(* A 2-argument function `f @ pub @ sec` is Functionally Non-Interfering if
   for EVERY fixed `pub`, changing `sec` from `s1` to `s2` never changes the output. *)
Definition FunctionalNI (f : tree) : Prop :=
  forall pub s1 s2 r1 r2 v1 v2,
    Eval f pub r1 -> Eval r1 s1 v1 ->
    Eval f pub r2 -> Eval r2 s2 v2 ->
    v1 = v2.

(* A 2-argument function `f @ pub @ sec` is Timing Non-Interfering if for
   EVERY fixed `pub`, the exact `v0` step count on `sec` is identical for
   ALL secrets `s1, s2` (zero timing side-channel!). *)
Definition TimingNI (f : tree) : Prop :=
  forall pub s1 s2 k1 k2 r1 r2 v1 v2,
    Eval f pub r1 -> EvalCost r1 s1 k1 v1 ->
    Eval f pub r2 -> EvalCost r2 s2 k2 v2 ->
    k1 = k2.

(* ========================================================================
 * 2. Executable Intensional Non-Interference Certifier (`certify_ni`)
 * ======================================================================== *)

Fixpoint certify_ni (f : tree) : bool :=
  match f with
  (* `K` = `Stem Leaf`: `K @ pub @ sec ==> pub` (ignores `sec`) *)
  | Stem Leaf => true
  (* `K (K v)` = `Fork Leaf (Fork Leaf v)`: ignores both `pub` and `sec` *)
  | Fork Leaf (Fork Leaf _) => true
  (* `B K g` = `Fork (Stem (Fork Leaf (Stem Leaf))) g`: computes `g @ pub`, ignores `sec` *)
  | Fork (Stem (Fork Leaf (Stem Leaf))) _ => true
  (* Triage on `pub`: if every arm returns a `K _`-wrapped or NI handler *)
  | Fork (Fork (Fork Leaf _) b) c =>
      andb (certify_ni b)
        (match c with
         | Fork Leaf c1 => certify_ni c1
         | _ => false
         end)
  | _ => false
  end.

(* Stronger lemma: whenever `certify_ni f = true`, EVERY `Eval f pub r` yields
   a constant combinator `r = Fork Leaf w` (which ignores `sec` in EXACT 1 step!). *)
Lemma certify_ni_returns_K : forall f pub r,
  certify_ni f = true ->
  Eval f pub r ->
  exists w, r = Fork Leaf w.
Proof.
  intro f.
  induction f as [f IH] using (well_founded_induction (Wf_nat.well_founded_ltof tree tree_size)).
  unfold Wf_nat.ltof in IH.
  intros pub r Hni Hev.
  destruct f as [ | sf | l cr ]; simpl in Hni; try discriminate.
  - destruct sf; try discriminate.
    inversion Hev; subst. exists pub; reflexivity.
  - destruct l as [ | sl | a b ].
    + destruct cr as [ | | cl cr2 ]; try discriminate.
      destruct cl; try discriminate.
      inversion Hev; subst. exists cr2; reflexivity.
    + destruct sl as [ | | sll slr ]; try discriminate.
      destruct sll; try discriminate.
      destruct slr as [ | sslr | ]; try discriminate.
      destruct sslr; try discriminate.
      inversion Hev as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
      inversion H1; subst. inversion H3; subst.
      eexists; reflexivity.
    + destruct a as [ | | al ar ]; try discriminate.
      destruct al; try discriminate.
      apply andb_true_iff in Hni as [Hb Hc].
      inversion Hev; subst.
      * exists ar; reflexivity.
      * eapply (IH b ltac:(simpl; lia)); eauto.
      * destruct cr as [ | | rl rr ]; try discriminate.
        destruct rl; try discriminate.
        match goal with
        | H : Eval (Fork Leaf rr) _ _ |- _ => inversion H; subst
        end.
        eapply IH; [ | exact Hc | eassumption ]; simpl; lia.
Qed.

Theorem certify_ni_sound : forall f,
  certify_ni f = true -> FunctionalNI f.
Proof.
  intros f Hni pub s1 s2 r1 r2 v1 v2 Hf1 Hs1 Hf2 Hs2.
  pose proof (Eval_det _ _ _ _ Hf1 Hf2); subst r2.
  destruct (certify_ni_returns_K f pub r1 Hni Hf1) as [w ->].
  inversion Hs1; subst. inversion Hs2; subst. reflexivity.
Qed.

Theorem certify_ni_implies_timing_ni : forall f,
  certify_ni f = true -> TimingNI f.
Proof.
  intros f Hni pub s1 s2 k1 k2 r1 r2 v1 v2 Hf1 Hs1 Hf2 Hs2.
  pose proof (Eval_det _ _ _ _ Hf1 Hf2); subst r2.
  destruct (certify_ni_returns_K f pub r1 Hni Hf1) as [w ->].
  inversion Hs1; subst. inversion Hs2; subst. reflexivity.
Qed.

(* ========================================================================
 * 3. Executable Constant-Time Timing Non-Interference Certifier (`certify_timing_ni`)
 *    Accepts BOTH secret-independent functions (`certify_ni`) AND secret-using
 *    constant-time functions (`K id_22000`, `K (B id_22000 id_21100)`, etc.)!
 * ======================================================================== *)

Definition is_some_nat (o : option nat) : bool :=
  match o with Some _ => true | None => false end.

Fixpoint certify_timing_ni (f : tree) : bool :=
  if certify_ni f then true
  else
    match f with
    (* `K r` where `r` takes exact constant steps on EVERY secret `sec` *)
    | Fork Leaf r => is_some_nat (exact_const_steps r)
    (* Triage on `pub`: every arm yields a constant-time function of `sec` *)
    | Fork (Fork a b) c =>
        andb (is_some_nat (exact_const_steps a))
          (andb (certify_timing_ni b)
            (match c with
             | Fork Leaf c1 => certify_timing_ni c1
             | _ => false
             end))
    | _ => false
    end.

Lemma is_some_nat_elim : forall o,
  is_some_nat o = true -> exists k, o = Some k.
Proof.
  intros [k | ] H; [ exists k; reflexivity | discriminate ].
Qed.

Theorem certify_timing_ni_sound : forall f,
  certify_timing_ni f = true -> TimingNI f.
Proof.
  intro f.
  induction f as [f IH] using (well_founded_induction (Wf_nat.well_founded_ltof tree tree_size)).
  unfold Wf_nat.ltof in IH.
  intro H.
  destruct (certify_ni f) eqn:Eni.
  - apply certify_ni_implies_timing_ni; exact Eni.
  - destruct f as [ | sf | l cr ]; cbn [certify_timing_ni] in H; rewrite Eni in H; try discriminate.
    destruct l as [ | sl | a b ]; try discriminate.
    + (* Fork Leaf cr: cr is exact constant-time! *)
      apply is_some_nat_elim in H as [k Hk].
      pose proof (exact_const_steps_sound cr k Hk) as Hct.
      intros pub s1 s2 k1 k2 r1 r2 v1 v2 Hf1 Hs1 Hf2 Hs2.
      inversion Hf1; subst. inversion Hf2; subst.
      destruct (Hct s1) as [v1' Hv1'].
      destruct (Hct s2) as [v2' Hv2'].
      pose proof (EvalCost_det _ _ _ _ _ _ Hs1 Hv1') as [-> _].
      pose proof (EvalCost_det _ _ _ _ _ _ Hs2 Hv2') as [-> _].
      reflexivity.
    + (* Triage a b cr on pub *)
      apply andb_true_iff in H as [Ha Hbc].
      apply andb_true_iff in Hbc as [Hb Hc].
      intros pub s1 s2 k1 k2 r1 r2 v1 v2 Hf1 Hs1 Hf2 Hs2.
      pose proof (Eval_det _ _ _ _ Hf1 Hf2); subst r2.
      inversion Hf1; subst.
      * apply is_some_nat_elim in Ha as [k Hk].
        pose proof (exact_const_steps_sound _ k Hk) as Hct.
        destruct (Hct s1) as [v1' Hv1'].
        destruct (Hct s2) as [v2' Hv2'].
        pose proof (EvalCost_det _ _ _ _ _ _ Hs1 Hv1') as [-> _].
        pose proof (EvalCost_det _ _ _ _ _ _ Hs2 Hv2') as [-> _].
        reflexivity.
      * eapply (IH b ltac:(simpl; lia) Hb); eauto.
      * destruct cr as [ | | rl rr ]; try discriminate.
        destruct rl; try discriminate.
        match goal with
        | H : Eval (Fork Leaf rr) _ _ |- _ => inversion H; subst
        end.
        eapply IH; [ | exact Hc | eassumption | eassumption | eassumption | eassumption ]; simpl; lia.
Qed.

(* ========================================================================
 * 4. Sharp 3-Way Security Separation (NI vs Constant-Time vs Timing Leak!)
 * ======================================================================== *)

Definition ni_safe_fn : tree := compose_tree (Stem Leaf) std_is_leaf.
Definition const_time_secret_fn : tree := Fork Leaf id_22000.
Definition timing_leak_fn : tree := Fork Leaf std_first.

(* Theorem: `ni_safe_fn` satisfies BOTH FunctionalNI and TimingNI *)
Theorem ni_safe_fn_certified :
  certify_ni ni_safe_fn = true /\
  FunctionalNI ni_safe_fn /\
  TimingNI ni_safe_fn.
Proof.
  assert (H : certify_ni ni_safe_fn = true) by reflexivity.
  split; [ exact H | split; [ apply certify_ni_sound; exact H | apply certify_ni_implies_timing_ni; exact H ] ].
Qed.

(* Theorem: `const_time_secret_fn` (`\pub sec. sec`) VIOLATES FunctionalNI
   (outputs secret!) YET satisfies exact TimingNI (zero timing side-channel!) *)
Theorem const_time_secret_separation :
  ~ FunctionalNI const_time_secret_fn /\
  certify_ni const_time_secret_fn = false /\
  certify_timing_ni const_time_secret_fn = true /\
  TimingNI const_time_secret_fn.
Proof.
  split; [ | split; [ | split ] ].
  - intro Hni.
    assert (Heq : Leaf = Stem Leaf).
    { eapply (Hni Leaf Leaf (Stem Leaf) id_22000 id_22000 Leaf (Stem Leaf)).
      - apply E_K.
      - apply eval_id_22000.
      - apply E_K.
      - apply eval_id_22000. }
    discriminate.
  - reflexivity.
  - reflexivity.
  - apply certify_timing_ni_sound; reflexivity.
Qed.

(* Theorem: `timing_leak_fn` (`\pub sec. first sec`) VIOLATES TimingNI
   (1 step on Leaf vs 2 steps on Fork(Leaf, Leaf)) and is rejected! *)
Theorem timing_leak_refuted :
  ~ TimingNI timing_leak_fn /\
  certify_timing_ni timing_leak_fn = false.
Proof.
  split.
  - intro Htni.
    assert (Heq : 1 = 2).
    { eapply (Htni Leaf Leaf (Fork Leaf Leaf) 1 2 std_first std_first Leaf Leaf).
      - apply E_K.
      - apply EC_Tri_Leaf.
      - apply E_K.
      - unfold std_first. replace 2 with (1 + 0 + 1) by lia.
        eapply EC_Tri_Fork; [ apply EC_Stem | apply EC_K ]. }
    lia.
  - reflexivity.
Qed.

(* ========================================================================
 * 5. Certified Linear `O(|x|)` Recursive Gas Bound Certificate
 * ======================================================================== *)

Theorem linear_para_gas_cert : forall P Bl Bs Bf,
  LinearParaCost P Bl Bs Bf ->
  forall x, exists k v, k <= (Bl + Bs + Bf) * tree_size x /\ EvalCost P x k v.
Proof.
  intros P Bl Bs Bf H x.
  eapply para_linear_step_bound; exact H.
Qed.
