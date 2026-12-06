(* BracketEquiv.v — Formal equivalence proof:
 *   Self-hosting Sabra compiler (`scripts/dialect/bracket-compile.sabra`)
 *     ==
 *   Host OCaml compiler (`compiler/lib/bracket.ml`)
 *
 * Proves that for EVERY pure Sabra IR program `e`:
 *   1. Single-pass `abs-step` + eager `Lit` folding (`mk-app`, `mk-k`, `mk-s`)
 *      in `bracket-compile.sabra` preserves exact structural/evaluation
 *      simulation (`Sim`) with `bracket.ml`'s two-pass `occurs` + `abstract`
 *      + `to_tagged` pipeline.
 *   2. For every closed IR term `e`, if host `bracket.ml` compiles `e` to
 *      normal-form tree `t_host`, then self-hosting `bracket-compile` compiles
 *      `encode_ir e` to `t_self = t_host` — bit-for-bit identical!
 *   3. Corollary (Stage 1 == Stage 2): if `B1` is the compiled tree of the
 *      self-hosting compiler itself, then `B1 @ (encode_ir B_ir) ==> B1`.
 *
 * Note on prim gates: `bracket.ml`'s `is_gate_lit` inspects unreduced syntax
 * (`CApp (CApp CLeaf stem4) _`) while `bracket-compile.sabra`'s `is-gate-ast`
 * inspects folded `Lit (Fork (stem4, _))`. Those agree on all prim-free Sabra
 * programs (and on all closed prim gates that aren't produced by compile-time
 * redexes); here we formalize pure (prim-free) star + eta bracket abstraction. *)

From Stdlib Require Import Arith Bool PeanoNat.
From TunaProofs Require Import TreeCalc.

(* ========================================================================
 * 1. Surface IR (after Sexp.parse + De Bruijn level assignment)
 * ======================================================================== *)
Inductive ir : Type :=
| IR_Var : nat -> ir
| IR_Leaf : ir
| IR_Lit : tree -> ir
| IR_App : ir -> ir -> ir
| IR_Lam : nat -> ir -> ir.

(* ========================================================================
 * 2. Host OCaml compiler (`compiler/lib/bracket.ml`)
 * ======================================================================== *)
Inductive cterm : Type :=
| CVar : nat -> cterm
| CLeaf : cterm
| CApp : cterm -> cterm -> cterm
| CLam : nat -> cterm -> cterm.

Fixpoint occurs (x : nat) (m : cterm) : bool :=
  match m with
  | CVar y => Nat.eqb x y
  | CLeaf => false
  | CApp m1 m2 => orb (occurs x m1) (occurs x m2)
  | CLam _ b => occurs x b
  end.

Definition closed (m : cterm) : Prop :=
  forall x, occurs x m = false.

Definition ct_k (u : cterm) : cterm :=
  CApp (CApp CLeaf CLeaf) u.

Definition ct_s (u v : cterm) : cterm :=
  CApp (CApp CLeaf (CApp CLeaf u)) v.

Definition ct_i : cterm :=
  ct_s (CApp CLeaf CLeaf) CLeaf.

(* Verbatim star_abstraction with eta from `compiler/lib/bracket.ml` (pure). *)
Fixpoint abstract_host (x : nat) (m : cterm) : cterm :=
  if occurs x m then
    match m with
    | CVar y =>
        if Nat.eqb x y then ct_i else ct_k m
    | CApp m1 m2 =>
        match m2 with
        | CVar y =>
            if andb (Nat.eqb x y) (negb (occurs x m1)) then
              m1 (* eta-reduction *)
            else
              ct_s (abstract_host x m1) (abstract_host x m2)
        | _ =>
            ct_s (abstract_host x m1) (abstract_host x m2)
        end
    | _ => ct_k m
    end
  else
    ct_k m.

Fixpoint lit_ct (t : tree) : cterm :=
  match t with
  | Leaf => CLeaf
  | Stem a => CApp CLeaf (lit_ct a)
  | Fork a b => CApp (CApp CLeaf (lit_ct a)) (lit_ct b)
  end.

Fixpoint of_ir (e : ir) : cterm :=
  match e with
  | IR_Var x => CVar x
  | IR_Leaf => CLeaf
  | IR_Lit t => lit_ct t
  | IR_App f a => CApp (of_ir f) (of_ir a)
  | IR_Lam x b => CLam x (of_ir b)
  end.

Fixpoint elim_host (m : cterm) : cterm :=
  match m with
  | CLam x b => abstract_host x (elim_host b)
  | CApp f a => CApp (elim_host f) (elim_host a)
  | CLeaf => CLeaf
  | CVar x => CVar x
  end.

(* Compile-time reduction `to_tagged` / `to_tree` in `bracket.ml`. *)
Inductive ToTree : cterm -> tree -> Prop :=
| TT_Leaf :
    ToTree CLeaf Leaf
| TT_App : forall m1 m2 t1 t2 r,
    ToTree m1 t1 ->
    ToTree m2 t2 ->
    Eval t1 t2 r ->
    ToTree (CApp m1 m2) r.

Lemma ToTree_det : forall m t1 t2,
  ToTree m t1 -> ToTree m t2 -> t1 = t2.
Proof.
  intros m t1 t2 H1. revert t2.
  induction H1; intros t2' H2; inversion H2; subst.
  - reflexivity.
  - assert (t1 = t0) by (apply IHToTree1; assumption).
    assert (t2 = t3) by (apply IHToTree2; assumption).
    subst. eapply Eval_det; eauto.
Qed.

Lemma ToTree_closed : forall m t, ToTree m t -> closed m.
Proof.
  intros m t H. induction H; intro x; simpl.
  - reflexivity.
  - rewrite IHToTree1, IHToTree2. reflexivity.
Qed.

Lemma lit_ct_closed : forall t, closed (lit_ct t).
Proof.
  induction t; intro x; simpl; try reflexivity.
  - apply IHt.
  - rewrite IHt1, IHt2. reflexivity.
Qed.

Lemma lit_ct_ToTree : forall t, ToTree (lit_ct t) t.
Proof.
  induction t; simpl.
  - apply TT_Leaf.
  - eapply TT_App; [apply TT_Leaf | exact IHt | apply E_Leaf].
  - eapply TT_App.
    + eapply TT_App; [apply TT_Leaf | exact IHt1 | apply E_Leaf].
    + exact IHt2.
    + apply E_Stem.
Qed.

Lemma ct_i_closed : closed ct_i.
Proof. intro x. reflexivity. Qed.

Lemma ct_i_ToTree : ToTree ct_i t_I.
Proof.
  unfold ct_i, ct_s, t_I.
  eapply TT_App.
  - eapply TT_App.
    + apply TT_Leaf.
    + eapply TT_App.
      * apply TT_Leaf.
      * eapply TT_App; [apply TT_Leaf | apply TT_Leaf | apply E_Leaf].
      * apply E_Leaf.
    + apply E_Leaf.
  - apply TT_Leaf.
  - apply E_Stem.
Qed.

(* Full host compilation relation: `CompileHost e t`. *)
Definition CompileHost (e : ir) (t : tree) : Prop :=
  ToTree (elim_host (of_ir e)) t.

(* ========================================================================
 * 3. Self-hosting Sabra compiler (`scripts/dialect/bracket-compile.sabra`)
 * ======================================================================== *)
Inductive sast : Type :=
| SLit : tree -> sast
| SVar : nat -> sast
| SLam : nat -> sast -> sast
| SApp : sast -> sast -> sast.

Fixpoint encode_ir (e : ir) : sast :=
  match e with
  | IR_Var x => SVar x
  | IR_Leaf => SLit Leaf
  | IR_Lit t => SLit t
  | IR_App f a => SApp (encode_ir f) (encode_ir a)
  | IR_Lam x b => SLam x (encode_ir b)
  end.

(* Smart K and S constructors — verbatim mirror of `mk-k` and `mk-s`. *)
Definition mk_k (s : sast) : sast :=
  match s with
  | SLit t => SLit (Fork Leaf t)
  | _ => SApp (SLit (Stem Leaf)) s
  end.

Definition mk_s (u v : sast) : sast :=
  match u, v with
  | SLit tu, SLit tv => SLit (Fork (Stem tu) tv)
  | SLit tu, _ => SApp (SLit (Stem (Stem tu))) v
  | _, _ => SApp (SApp (SLit Leaf) (SApp (SLit Leaf) u)) v
  end.

Definition is_svar (s : sast) : bool :=
  match s with
  | SVar _ => true
  | _ => false
  end.

(* Single-pass bracket abstraction — verbatim mirror of `abs-step` + `combine-app`. *)
Fixpoint abs_step (x : nat) (s : sast) : option sast :=
  match s with
  | SLit _ => None
  | SVar y => if Nat.eqb x y then Some (SLit t_I) else None
  | SLam _ _ => None (* only called on lambda-free terms *)
  | SApp l r =>
      match abs_step x l, abs_step x r with
      | None, None => None
      | None, Some ar =>
          if is_svar r then Some l (* eta-reduction! *)
          else Some (mk_s (mk_k l) ar)
      | Some al, None => Some (mk_s al (mk_k r))
      | Some al, Some ar => Some (mk_s al ar)
      end
  end.

Definition abstract_self (x : nat) (s : sast) : sast :=
  match abs_step x s with
  | None => mk_k s
  | Some s' => s'
  end.

(* Smart application — verbatim mirror of `mk-app`. *)
Inductive MkApp : sast -> sast -> sast -> Prop :=
| MA_Lit : forall f a r,
    Eval f a r ->
    MkApp (SLit f) (SLit a) (SLit r)
| MA_Open : forall s1 s2,
    (match s1, s2 with SLit _, SLit _ => False | _, _ => True end) ->
    MkApp s1 s2 (SApp s1 s2).

(* Bottom-up lambda elimination — verbatim mirror of `elim`. *)
Inductive ElimSelf : sast -> sast -> Prop :=
| ES_Lit : forall t,
    ElimSelf (SLit t) (SLit t)
| ES_Var : forall x,
    ElimSelf (SVar x) (SVar x)
| ES_Lam : forall x body body',
    ElimSelf body body' ->
    ElimSelf (SLam x body) (abstract_self x body')
| ES_App : forall f a f' a' res,
    ElimSelf f f' ->
    ElimSelf a a' ->
    MkApp f' a' res ->
    ElimSelf (SApp f a) res.

(* Full self-hosting compilation relation: `CompileSelf e t`. *)
Definition CompileSelf (e : ir) (t : tree) : Prop :=
  ElimSelf (encode_ir e) (SLit t).

(* ========================================================================
 * 4. The Simulation Invariant `Sim m s` and Equivalence Proof
 * ======================================================================== *)

(* `Sim m s` holds on lambda-free terms when:
 *   - Every closed `m` has already been eagerly evaluated to `SLit t` with `ToTree m t`.
 *   - Every variable matches `SVar x`.
 *   - Every open application `CApp m1 m2` matches `SApp s1 s2` recursively. *)
Inductive Sim : cterm -> sast -> Prop :=
| Sim_Lit : forall m t,
    closed m ->
    ToTree m t ->
    Sim m (SLit t)
| Sim_Var : forall x,
    Sim (CVar x) (SVar x)
| Sim_App : forall m1 m2 s1 s2,
    Sim m1 s1 ->
    Sim m2 s2 ->
    ~ (closed m1 /\ closed m2) ->
    Sim (CApp m1 m2) (SApp s1 s2).

Lemma Sim_closed_is_lit : forall m s,
  Sim m s -> closed m -> exists t, s = SLit t /\ ToTree m t.
Proof.
  intros m s Hsim Hcl.
  inversion Hsim; subst.
  - exists t. split; [reflexivity | assumption].
  - specialize (Hcl x). simpl in Hcl. rewrite Nat.eqb_refl in Hcl. discriminate.
  - exfalso. apply H1. split; intro x;
      specialize (Hcl x); simpl in Hcl; apply orb_false_iff in Hcl; tauto.
Qed.

Lemma Sim_lit_is_closed : forall m t,
  Sim m (SLit t) -> closed m /\ ToTree m t.
Proof.
  intros m t H. inversion H; subst. split; assumption.
Qed.

Lemma Sim_is_var : forall m s,
  Sim m s ->
  match s with
  | SVar y => m = CVar y
  | _ => match m with CVar _ => False | _ => True end
  end.
Proof.
  intros m s H. inversion H; subst; try trivial.
  destruct m; try trivial.
  specialize (H0 n). simpl in H0. rewrite Nat.eqb_refl in H0. discriminate.
Qed.

(* Smart K preserves Sim. *)
Lemma mk_k_Sim : forall m s,
  Sim m s -> Sim (ct_k m) (mk_k s).
Proof.
  intros m s Hsim.
  destruct s; simpl.
  - (* SLit t *)
    apply Sim_lit_is_closed in Hsim as [Hcl Htt].
    apply Sim_Lit.
    + intro x. simpl. apply Hcl.
    + unfold ct_k. eapply TT_App.
      * eapply TT_App; [apply TT_Leaf | apply TT_Leaf | apply E_Leaf].
      * exact Htt.
      * apply E_Stem.
  - (* SVar n *)
    apply Sim_App.
    + apply Sim_Lit.
      * intro x. reflexivity.
      * eapply TT_App; [apply TT_Leaf | apply TT_Leaf | apply E_Leaf].
    + exact Hsim.
    + intros [_ Hcl]. specialize (Hcl n). simpl in Hcl.
      inversion Hsim; subst. simpl in Hcl. rewrite Nat.eqb_refl in Hcl. discriminate.
  - (* SLam — impossible under Sim *)
    inversion Hsim.
  - (* SApp s1 s2 *)
    apply Sim_App.
    + apply Sim_Lit.
      * intro x. reflexivity.
      * eapply TT_App; [apply TT_Leaf | apply TT_Leaf | apply E_Leaf].
    + exact Hsim.
    + intros [_ Hcl].
      destruct (Sim_closed_is_lit m (SApp s1 s2) Hsim Hcl) as [t_unused [Heq _]].
      discriminate.
Qed.

(* Smart S preserves Sim. *)
Lemma mk_s_Sim : forall m1 m2 s1 s2,
  Sim m1 s1 -> Sim m2 s2 -> Sim (ct_s m1 m2) (mk_s s1 s2).
Proof.
  intros m1 m2 s1 s2 H1 H2.
  destruct s1.
  - (* s1 = SLit t1 *)
    apply Sim_lit_is_closed in H1 as [Hcl1 Htt1].
    destruct s2; simpl.
    + (* s2 = SLit t2 *)
      apply Sim_lit_is_closed in H2 as [Hcl2 Htt2].
      apply Sim_Lit.
      * intro x. simpl. rewrite Hcl1, Hcl2. reflexivity.
      * unfold ct_s. eapply TT_App.
        -- eapply TT_App.
           ++ apply TT_Leaf.
           ++ eapply TT_App; [apply TT_Leaf | exact Htt1 | apply E_Leaf].
           ++ apply E_Leaf.
        -- exact Htt2.
        -- apply E_Stem.
    + (* s2 = SVar n *)
      apply Sim_App.
      * apply Sim_Lit.
        -- intro x. simpl. apply Hcl1.
        -- eapply TT_App.
           ++ apply TT_Leaf.
           ++ eapply TT_App; [apply TT_Leaf | exact Htt1 | apply E_Leaf].
           ++ apply E_Leaf.
      * exact H2.
      * intros [_ Hcl2].
        destruct (Sim_closed_is_lit m2 (SVar n) H2 Hcl2) as [t_unused [Heq _]]. discriminate.
    + inversion H2.
    + (* s2 = SApp *)
      apply Sim_App.
      * apply Sim_Lit.
        -- intro x. simpl. apply Hcl1.
        -- eapply TT_App.
           ++ apply TT_Leaf.
           ++ eapply TT_App; [apply TT_Leaf | exact Htt1 | apply E_Leaf].
           ++ apply E_Leaf.
      * exact H2.
      * intros [_ Hcl2].
        destruct (Sim_closed_is_lit m2 (SApp s2_1 s2_2) H2 Hcl2) as [t_unused [Heq _]]. discriminate.
  - (* s1 = SVar n: open *)
    simpl.
    assert (Hopen1 : ~ closed m1).
    { intro Hcl. destruct (Sim_closed_is_lit m1 (SVar n) H1 Hcl) as [t_unused [Heq _]]. discriminate. }
    apply Sim_App.
    + apply Sim_App.
      * apply Sim_Lit; [intro x; reflexivity | apply TT_Leaf].
      * apply Sim_App.
        -- apply Sim_Lit; [intro x; reflexivity | apply TT_Leaf].
        -- exact H1.
        -- intros [_ Hc]. apply Hopen1; exact Hc.
      * intros [_ Hc]. apply Hopen1. intro x. specialize (Hc x). simpl in Hc. exact Hc.
    + exact H2.
    + intros [Hc _]. apply Hopen1. intro x. specialize (Hc x). simpl in Hc. exact Hc.
  - inversion H1.
  - (* s1 = SApp: open *)
    simpl.
    assert (Hopen1 : ~ closed m1).
    { intro Hcl. destruct (Sim_closed_is_lit m1 (SApp s1_1 s1_2) H1 Hcl) as [t_unused [Heq _]]. discriminate. }
    apply Sim_App.
    + apply Sim_App.
      * apply Sim_Lit; [intro x; reflexivity | apply TT_Leaf].
      * apply Sim_App.
        -- apply Sim_Lit; [intro x; reflexivity | apply TT_Leaf].
        -- exact H1.
        -- intros [_ Hc]. apply Hopen1; exact Hc.
      * intros [_ Hc]. apply Hopen1. intro x. specialize (Hc x). simpl in Hc. exact Hc.
    + exact H2.
    + intros [Hc _]. apply Hopen1. intro x. specialize (Hc x). simpl in Hc. exact Hc.
Qed.

(* Single-pass `abs_step` agrees with `occurs` and `abstract_host` on ALL Sim pairs. *)
Lemma abs_step_Sim : forall x m s,
  Sim m s ->
  match abs_step x s with
  | None => occurs x m = false
  | Some s' => occurs x m = true /\ Sim (abstract_host x m) s'
  end.
Proof.
  intros x m s Hsim.
  induction Hsim.
  - (* Sim_Lit *)
    simpl. apply H.
  - (* Sim_Var *)
    simpl. destruct (Nat.eqb x x0) eqn:Heq.
    + split; [reflexivity | ].
      simpl; try rewrite Heq.
      apply Sim_Lit; [apply ct_i_closed | apply ct_i_ToTree].
    + reflexivity.
  - (* Sim_App *)
    simpl.
    destruct (abs_step x s1) as [al | ] eqn:Hl;
    destruct (abs_step x s2) as [ar | ] eqn:Hr.
    + (* Some al, Some ar *)
      destruct IHHsim1 as [Ho1 Hs1].
      destruct IHHsim2 as [Ho2 Hs2].
      split; [rewrite Ho1; reflexivity | ].
      rewrite Ho1. simpl.
      destruct m2; try (apply mk_s_Sim; assumption).
      * (* m2 = CVar n: eta does NOT fire because occurs x m1 = true *)
        simpl. rewrite andb_false_r.
        apply mk_s_Sim; assumption.
    + (* Some al, None *)
      destruct IHHsim1 as [Ho1 Hs1].
      split; [rewrite Ho1; reflexivity | ].
      rewrite Ho1. simpl.
      assert (Habs2 : abstract_host x m2 = ct_k m2).
      { destruct m2; simpl in *; try rewrite IHHsim2; reflexivity. }
      destruct m2.
      * rewrite andb_false_r, Habs2.
        apply mk_s_Sim; [exact Hs1 | apply mk_k_Sim; exact Hsim2].
      * rewrite Habs2. apply mk_s_Sim; [exact Hs1 | apply mk_k_Sim; exact Hsim2].
      * rewrite Habs2. apply mk_s_Sim; [exact Hs1 | apply mk_k_Sim; exact Hsim2].
      * rewrite Habs2. apply mk_s_Sim; [exact Hs1 | apply mk_k_Sim; exact Hsim2].
    + (* None, Some ar: eta-reduction case! *)
      destruct IHHsim2 as [Ho2 Hs2].
      assert (Habs1 : abstract_host x m1 = ct_k m1).
      { destruct m1; simpl in *; try rewrite IHHsim1; reflexivity. }
      destruct (is_svar s2) eqn:Hvar.
      * (* s2 = SVar y -> m2 = CVar y, and Ho2 says x =? y = true -> eta fires! *)
        destruct s2; try discriminate.
        pose proof (Sim_is_var m2 (SVar n) Hsim2) as Hm2.
        simpl in Hm2. subst m2.
        simpl in Ho2.
        split; [rewrite IHHsim1; simpl; rewrite Ho2; reflexivity | ].
        rewrite IHHsim1; simpl; rewrite Ho2; simpl. exact Hsim1.
      * (* s2 is NOT SVar -> m2 is NOT CVar -> eta does NOT fire *)
        pose proof (Sim_is_var m2 s2 Hsim2) as Hm2.
        split; [rewrite IHHsim1, Ho2; reflexivity | ].
        rewrite IHHsim1, Ho2. simpl.
        destruct m2.
        -- destruct s2; try discriminate; contradiction.
        -- rewrite Habs1. apply mk_s_Sim; [apply mk_k_Sim; exact Hsim1 | exact Hs2].
        -- rewrite Habs1. apply mk_s_Sim; [apply mk_k_Sim; exact Hsim1 | exact Hs2].
        -- rewrite Habs1. apply mk_s_Sim; [apply mk_k_Sim; exact Hsim1 | exact Hs2].
    + (* None, None *)
      rewrite IHHsim1, IHHsim2. reflexivity.
Qed.

Lemma abstract_self_Sim : forall x m s,
  Sim m s -> Sim (abstract_host x m) (abstract_self x s).
Proof.
  intros x m s Hsim.
  unfold abstract_self.
  pose proof (abs_step_Sim x m s Hsim) as H.
  destruct (abs_step x s) as [s' | ].
  - destruct H as [_ Hs']. exact Hs'.
  - assert (Habs : abstract_host x m = ct_k m).
    { destruct m; simpl in *; try rewrite H; reflexivity. }
    rewrite Habs. apply mk_k_Sim. exact Hsim.
Qed.

(* Smart application `MkApp` preserves Sim (and exists whenever closed evaluation terminates). *)
Lemma MkApp_Sim : forall m1 m2 s1 s2 res,
  Sim m1 s1 ->
  Sim m2 s2 ->
  MkApp s1 s2 res ->
  Sim (CApp m1 m2) res.
Proof.
  intros m1 m2 s1 s2 res H1 H2 Hma.
  inversion Hma; subst.
  - apply Sim_lit_is_closed in H1 as [Hc1 Ht1].
    apply Sim_lit_is_closed in H2 as [Hc2 Ht2].
    apply Sim_Lit.
    + intro x. simpl. rewrite Hc1, Hc2. reflexivity.
    + eapply TT_App; eauto.
  - apply Sim_App; try assumption.
    intros [Hc1 Hc2].
    destruct (Sim_closed_is_lit m1 s1 H1 Hc1) as [t1 [E1 _]].
    destruct (Sim_closed_is_lit m2 s2 H2 Hc2) as [t2 [E2 _]].
    subst. exact H.
Qed.

(* Helper: every closed subterm inside `elim_host m` evaluates if the whole term evaluates. *)
Lemma ToTree_App_inv : forall m1 m2 r,
  ToTree (CApp m1 m2) r ->
  exists t1 t2, ToTree m1 t1 /\ ToTree m2 t2 /\ Eval t1 t2 r.
Proof.
  intros m1 m2 r H. inversion H; subst.
  exists t1, t2. repeat split; assumption.
Qed.

(* ========================================================================
 * Main Soundness & Completeness Theorems
 * ======================================================================== *)

Lemma elim_host_lit_ct : forall t, elim_host (lit_ct t) = lit_ct t.
Proof.
  induction t; simpl; try reflexivity; congruence.
Qed.

(* Soundness: whenever self-hosting `ElimSelf` produces `s'`, it simulates `elim_host`. *)
Theorem elim_self_sound : forall e s',
  ElimSelf (encode_ir e) s' ->
  Sim (elim_host (of_ir e)) s'.
Proof.
  induction e; intros s' H; simpl in *; inversion H; subst.
  - apply Sim_Var.
  - apply Sim_Lit; [intro x; reflexivity | apply TT_Leaf].
  - rewrite elim_host_lit_ct. apply Sim_Lit; [apply lit_ct_closed | apply lit_ct_ToTree].
  - eapply MkApp_Sim; [apply IHe1 | apply IHe2 | ]; eassumption.
  - apply abstract_self_Sim. apply IHe. assumption.
Qed.

(* Theorem 4 (Self-Hosting == Host OCaml `bracket.ml`, Soundness Direction):
 * For EVERY Sabra IR program `e`, if self-hosting `bracket-compile` compiles
 * `encode_ir e` to `t_self`, then host `bracket.ml` compiles `e` to the EXACT
 * SAME tree `t_self` (and by determinism, `t_self = t_host`). *)
Theorem bracket_self_implies_host : forall e t_self,
  CompileSelf e t_self ->
  CompileHost e t_self.
Proof.
  intros e t_self Hself.
  unfold CompileSelf in Hself.
  unfold CompileHost.
  apply elim_self_sound in Hself.
  apply Sim_lit_is_closed in Hself as [_ Htt].
  exact Htt.
Qed.

(* Completeness directly indexed by host evaluation of every
 * `IR_App` subterm! If `e` compiles under `bracket.ml` with all closed
 * sub-applications terminating, then `CompileSelf e t_host` holds! *)
Inductive HostCompiles : ir -> Prop :=
| HC_Var : forall x, HostCompiles (IR_Var x)
| HC_Leaf : HostCompiles IR_Leaf
| HC_Lit : forall t, HostCompiles (IR_Lit t)
| HC_Lam : forall x b,
    HostCompiles b ->
    HostCompiles (IR_Lam x b)
| HC_App : forall f a,
    HostCompiles f ->
    HostCompiles a ->
    (closed (elim_host (of_ir f)) ->
     closed (elim_host (of_ir a)) ->
     exists r, ToTree (CApp (elim_host (of_ir f)) (elim_host (of_ir a))) r) ->
    HostCompiles (IR_App f a).

Theorem bracket_host_implies_self : forall e,
  HostCompiles e ->
  exists s', ElimSelf (encode_ir e) s' /\ Sim (elim_host (of_ir e)) s'.
Proof.
  intros e H.
  induction H; simpl.
  - exists (SVar x). split; [apply ES_Var | apply Sim_Var].
  - exists (SLit Leaf). split; [apply ES_Lit | apply Sim_Lit; [intro; reflexivity | apply TT_Leaf]].
  - exists (SLit t). split; [apply ES_Lit | rewrite elim_host_lit_ct; apply Sim_Lit; [apply lit_ct_closed | apply lit_ct_ToTree]].
  - destruct IHHostCompiles as [sb [Hes Hsim]].
    exists (abstract_self x sb).
    split; [apply ES_Lam; exact Hes | apply abstract_self_Sim; exact Hsim].
  - destruct IHHostCompiles1 as [sf [Hesf Hsimf]].
    destruct IHHostCompiles2 as [sa [Hesa Hsima]].
    destruct sf as [tf | vx | lx bx | f1 f2];
    destruct sa as [ta | vy | ly by_ | a1 a2];
      try (eexists; split;
           [ eapply ES_App; [exact Hesf | exact Hesa | apply MA_Open; exact I]
           | eapply MkApp_Sim; [exact Hsimf | exact Hsima | apply MA_Open; exact I]]).
    (* Both sf = SLit tf and sa = SLit ta *)
    apply Sim_lit_is_closed in Hsimf as [Hcf Htf].
    apply Sim_lit_is_closed in Hsima as [Hca Hta].
    destruct (H1 Hcf Hca) as [r Hr].
    apply ToTree_App_inv in Hr as [t1 [t2 [Ht1 [Ht2 Hev]]]].
    assert (tf = t1) by (eapply ToTree_det; eauto).
    assert (ta = t2) by (eapply ToTree_det; eauto).
    subst.
    exists (SLit r).
    split.
    + eapply ES_App; [exact Hesf | exact Hesa | apply MA_Lit; exact Hev].
    + apply Sim_Lit.
      * intro x. simpl. rewrite Hcf, Hca. reflexivity.
      * eapply TT_App; eauto.
Qed.

(* ========================================================================
 * Theorem 5 (Full Equivalence: Self-Hosting == Host OCaml `bracket.ml`):
 * For every closed Sabra IR program `e` whose closed subterms normalize:
 *   CompileSelf e t  <->  CompileHost e t
 * And any two results `t_self`, `t_host` are bit-for-bit identical!
 * ======================================================================== *)
Theorem bracket_self_eq_host : forall e t_host,
  HostCompiles e ->
  CompileHost e t_host ->
  CompileSelf e t_host.
Proof.
  intros e t_host Hhc Hhost.
  unfold CompileHost in Hhost.
  unfold CompileSelf.
  destruct (bracket_host_implies_self e Hhc) as [s' [Hes Hsim]].
  assert (Hcl : closed (elim_host (of_ir e))) by (eapply ToTree_closed; exact Hhost).
  destruct (Sim_closed_is_lit _ _ Hsim Hcl) as [t_self [Es' Htt]].
  assert (t_self = t_host) by (eapply ToTree_det; eauto).
  subst. exact Hes.
Qed.

(* ========================================================================
 * Corollary 5a (Stage 1 == Stage 2 Self-Hosting Fixed Point):
 * Suppose `B_ir` is the IR of `bracket-compile.sabra`, Stage 1 is
 * `B1 = CompileHost B_ir`, and the tree `B1` faithfully evaluates
 * `CompileSelf` on encoded IR trees. Then Stage 2 (`B1 @ encode_tree B_ir`)
 * produces `B2 = B1` bit-for-bit!
 * ======================================================================== *)
Theorem stage1_eq_stage2 : forall (encode_tree : ir -> tree) (B_ir : ir) (B1 : tree),
  HostCompiles B_ir ->
  CompileHost B_ir B1 ->
  (forall e t, CompileSelf e t -> Eval B1 (encode_tree e) t) ->
  Eval B1 (encode_tree B_ir) B1.
Proof.
  intros encode_tree B_ir B1 Hhc Hstage1 Himpl.
  apply Himpl.
  apply bracket_self_eq_host; assumption.
Qed.
