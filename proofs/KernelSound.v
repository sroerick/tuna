(* KernelSound.v — Axiom-Free Bootstrap Soundness Proof of the Native
 * Tree-Calculus Equational + Structural-Induction Proof Kernel.
 *
 * This single theorem (`kernel_sound`) is the entire external trust anchor
 * for proving universal (`forall x : tree`) and inductive theorems natively
 * INSIDE Tree Calculus (`scripts/dialect/tree-kernel.sabra`) with zero
 * runtime dependency on Rocq:
 *
 *   - Open expressions (`expr`): `EConst t`, `EVar v`, `EStem e`, `EFork a b`, `EApp f x`
 *   - Judgments (`ctx |- lhs = rhs`): all free variables implicitly universally quantified
 *   - Semantics (`SemEq`): exact CBV Kleene equivalence under `TreeCalc.Eval`
 *   - Rules: Refl, Sym, Trans, Hyp, CongStem, CongFork, CongApp,
 *            ConstStem, ConstFork, BetaLeaf, BetaStem, BetaK, BetaS, BetaTri,
 *            Subst (value-expr lemma instantiation + weakening),
 *            Cases (3-way tree case split),
 *            Ind (FULL binary-tree structural induction with IH on Stem and both Fork children!). *)

From Stdlib Require Import Arith Bool PeanoNat Lia List.
Import ListNotations.
From TunaProofs Require Import TreeCalc ParaTotal.

Lemma tree_eqb_true_iff : forall t1 t2,
  tree_eqb t1 t2 = true <-> t1 = t2.
Proof.
  induction t1; destruct t2; simpl; split; intro H;
    try discriminate; try reflexivity.
  - apply IHt1 in H; subst; reflexivity.
  - inversion H; subst; apply IHt1; reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply IHt1_1 in H1; apply IHt1_2 in H2; subst; reflexivity.
  - inversion H; subst; apply andb_true_iff; split;
      [ apply IHt1_1 | apply IHt1_2 ]; reflexivity.
Qed.

(* ========================================================================
 * 1. Open Expressions, Value Expressions, Free Variables, and Substitution
 * ======================================================================== *)

Inductive expr : Type :=
| EConst : tree -> expr
| EVar   : tree -> expr
| EStem  : expr -> expr
| EFork  : expr -> expr -> expr
| EApp   : expr -> expr -> expr.

Fixpoint expr_eqb (e1 e2 : expr) : bool :=
  match e1, e2 with
  | EConst t1, EConst t2 => tree_eqb t1 t2
  | EVar v1, EVar v2 => tree_eqb v1 v2
  | EStem a1, EStem a2 => expr_eqb a1 a2
  | EFork a1 b1, EFork a2 b2 => andb (expr_eqb a1 a2) (expr_eqb b1 b2)
  | EApp f1 x1, EApp f2 x2 => andb (expr_eqb f1 f2) (expr_eqb x1 x2)
  | _, _ => false
  end.

Lemma expr_eqb_true_iff : forall e1 e2,
  expr_eqb e1 e2 = true <-> e1 = e2.
Proof.
  induction e1; destruct e2; simpl; split; intro H;
    try discriminate; try reflexivity.
  - apply tree_eqb_true_iff in H; subst; reflexivity.
  - inversion H; subst; apply tree_eqb_true_iff; reflexivity.
  - apply tree_eqb_true_iff in H; subst; reflexivity.
  - inversion H; subst; apply tree_eqb_true_iff; reflexivity.
  - apply IHe1 in H; subst; reflexivity.
  - inversion H; subst; apply IHe1; reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply IHe1_1 in H1; apply IHe1_2 in H2; subst; reflexivity.
  - inversion H; subst; apply andb_true_iff; split; [ apply IHe1_1 | apply IHe1_2 ]; reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply IHe1_1 in H1; apply IHe1_2 in H2; subst; reflexivity.
  - inversion H; subst; apply andb_true_iff; split; [ apply IHe1_1 | apply IHe1_2 ]; reflexivity.
Qed.

(* Value expressions contain no unreduced applications, so they ALWAYS
   evaluate deterministically to a unique tree under every valuation! *)
Fixpoint is_val_expr (e : expr) : bool :=
  match e with
  | EConst _ => true
  | EVar _ => true
  | EStem a => is_val_expr a
  | EFork a b => andb (is_val_expr a) (is_val_expr b)
  | EApp _ _ => false
  end.

Fixpoint has_var (v : tree) (e : expr) : bool :=
  match e with
  | EConst _ => false
  | EVar w => tree_eqb v w
  | EStem a => has_var v a
  | EFork a b => orb (has_var v a) (has_var v b)
  | EApp f x => orb (has_var v f) (has_var v x)
  end.

Fixpoint ctx_has_var (v : tree) (ctx : list (expr * expr)) : bool :=
  match ctx with
  | [] => false
  | (a, b) :: rest => orb (orb (has_var v a) (has_var v b)) (ctx_has_var v rest)
  end.

Fixpoint subst_expr (v : tree) (rep : expr) (e : expr) : expr :=
  match e with
  | EConst t => EConst t
  | EVar w => if tree_eqb v w then rep else EVar w
  | EStem a => EStem (subst_expr v rep a)
  | EFork a b => EFork (subst_expr v rep a) (subst_expr v rep b)
  | EApp f x => EApp (subst_expr v rep f) (subst_expr v rep x)
  end.

Fixpoint subst_ctx (v : tree) (rep : expr) (ctx : list (expr * expr)) : list (expr * expr) :=
  match ctx with
  | [] => []
  | (a, b) :: rest => (subst_expr v rep a, subst_expr v rep b) :: subst_ctx v rep rest
  end.

Fixpoint ctx_mem (lhs rhs : expr) (ctx : list (expr * expr)) : bool :=
  match ctx with
  | [] => false
  | (a, b) :: rest =>
      if andb (expr_eqb lhs a) (expr_eqb rhs b) then true else ctx_mem lhs rhs rest
  end.

(* ========================================================================
 * 2. Exact CBV Operational Semantics of Open Expressions & Sequents
 * ======================================================================== *)

Definition env := tree -> tree.

Definition env_upd (rho : env) (v : tree) (t : tree) : env :=
  fun w => if tree_eqb v w then t else rho w.

Inductive EvalExpr (rho : env) : expr -> tree -> Prop :=
| EE_Const : forall t,
    EvalExpr rho (EConst t) t
| EE_Var : forall v,
    EvalExpr rho (EVar v) (rho v)
| EE_Stem : forall e u,
    EvalExpr rho e u ->
    EvalExpr rho (EStem e) (Stem u)
| EE_Fork : forall a b va vb,
    EvalExpr rho a va ->
    EvalExpr rho b vb ->
    EvalExpr rho (EFork a b) (Fork va vb)
| EE_App : forall f x vf vx r,
    EvalExpr rho f vf ->
    EvalExpr rho x vx ->
    Eval vf vx r ->
    EvalExpr rho (EApp f x) r.

Lemma EvalExpr_det : forall rho e v1 v2,
  EvalExpr rho e v1 -> EvalExpr rho e v2 -> v1 = v2.
Proof.
  intros rho e v1 v2 H1. revert v2.
  induction H1; intros v2 H2; inversion H2; subst; try reflexivity.
  - f_equal; apply IHEvalExpr; assumption.
  - f_equal; [ apply IHEvalExpr1 | apply IHEvalExpr2 ]; assumption.
  - match goal with
    | Hf : EvalExpr rho f ?vf', Hx : EvalExpr rho x ?vx', He : Eval ?vf' ?vx' v2 |- _ =>
        pose proof (IHEvalExpr1 _ Hf); subst;
        pose proof (IHEvalExpr2 _ Hx); subst;
        eapply Eval_det; eauto
    end.
Qed.

Fixpoint eval_val (rho : env) (e : expr) : tree :=
  match e with
  | EConst t => t
  | EVar v => rho v
  | EStem a => Stem (eval_val rho a)
  | EFork a b => Fork (eval_val rho a) (eval_val rho b)
  | EApp _ _ => Leaf
  end.

Lemma val_expr_eval : forall rho e,
  is_val_expr e = true ->
  EvalExpr rho e (eval_val rho e).
Proof.
  intros rho e. induction e; simpl; intro H; try discriminate.
  - apply EE_Const.
  - apply EE_Var.
  - apply EE_Stem; apply IHe; exact H.
  - apply andb_true_iff in H as [H1 H2].
    apply EE_Fork; [ apply IHe1 | apply IHe2 ]; assumption.
Qed.

Lemma EvalExpr_env_ext : forall rho1 rho2 e v,
  (forall w, has_var w e = true -> rho1 w = rho2 w) ->
  EvalExpr rho1 e v ->
  EvalExpr rho2 e v.
Proof.
  intros rho1 rho2 e v Hext Hev.
  induction Hev.
  - apply EE_Const.
  - rewrite Hext; [ apply EE_Var | simpl; apply tree_eqb_true_iff; reflexivity ].
  - apply EE_Stem; apply IHHev; intros w Hw; apply Hext; exact Hw.
  - apply EE_Fork.
    + apply IHHev1; intros w Hw; apply Hext; simpl; rewrite Hw; reflexivity.
    + apply IHHev2; intros w Hw; apply Hext; simpl; rewrite Hw, orb_true_r; reflexivity.
  - eapply EE_App; [ | | exact H ].
    + apply IHHev1; intros w Hw; apply Hext; simpl; rewrite Hw; reflexivity.
    + apply IHHev2; intros w Hw; apply Hext; simpl; rewrite Hw, orb_true_r; reflexivity.
Qed.

Lemma EvalExpr_subst_iff : forall rho v rep e out,
  is_val_expr rep = true ->
  (EvalExpr rho (subst_expr v rep e) out <->
   EvalExpr (env_upd rho v (eval_val rho rep)) e out).
Proof.
  intros rho v rep e. induction e; intros out Hval; simpl; split; intro H.
  - inversion H; subst; apply EE_Const.
  - inversion H; subst; apply EE_Const.
  - destruct (tree_eqb v t) eqn:E.
    + pose proof (val_expr_eval rho rep Hval) as Hv.
      pose proof (EvalExpr_det _ _ _ _ H Hv) as ->.
      pose proof (EE_Var (env_upd rho v (eval_val rho rep)) t) as Hvar.
      unfold env_upd in Hvar; rewrite E in Hvar; exact Hvar.
    + inversion H; subst.
      pose proof (EE_Var (env_upd rho v (eval_val rho rep)) t) as Hvar.
      unfold env_upd in Hvar; rewrite E in Hvar; exact Hvar.
  - inversion H; subst. unfold env_upd. destruct (tree_eqb v t) eqn:E.
    + apply val_expr_eval; exact Hval.
    + apply EE_Var.
  - inversion H; subst. apply EE_Stem; apply IHe; assumption.
  - inversion H; subst. apply EE_Stem; apply IHe; assumption.
  - inversion H; subst. apply EE_Fork; [ apply IHe1 | apply IHe2 ]; assumption.
  - inversion H; subst. apply EE_Fork; [ apply IHe1 | apply IHe2 ]; assumption.
  - inversion H; subst; eapply EE_App; [ apply IHe1; eassumption | apply IHe2; eassumption | eassumption ].
  - inversion H; subst; eapply EE_App; [ apply IHe1; eassumption | apply IHe2; eassumption | eassumption ].
Qed.

Definition SemEq (rho : env) (e1 e2 : expr) : Prop :=
  forall out, EvalExpr rho e1 out <-> EvalExpr rho e2 out.

Fixpoint CtxSat (rho : env) (ctx : list (expr * expr)) : Prop :=
  match ctx with
  | [] => True
  | (a, b) :: rest => SemEq rho a b /\ CtxSat rho rest
  end.

Definition ValidSequent (ctx : list (expr * expr)) (lhs rhs : expr) : Prop :=
  forall rho, CtxSat rho ctx -> SemEq rho lhs rhs.

Lemma SemEq_env_ext : forall rho1 rho2 e1 e2,
  (forall w, has_var w e1 = true -> rho1 w = rho2 w) ->
  (forall w, has_var w e2 = true -> rho1 w = rho2 w) ->
  SemEq rho1 e1 e2 ->
  SemEq rho2 e1 e2.
Proof.
  intros rho1 rho2 e1 e2 H1 H2 Heq out; split; intro H.
  - apply (EvalExpr_env_ext rho1 rho2); [ exact H2 | ].
    apply Heq; apply (EvalExpr_env_ext rho2 rho1); [ intros w Hw; symmetry; apply H1; exact Hw | exact H ].
  - apply (EvalExpr_env_ext rho1 rho2); [ exact H1 | ].
    apply Heq; apply (EvalExpr_env_ext rho2 rho1); [ intros w Hw; symmetry; apply H2; exact Hw | exact H ].
Qed.

Lemma CtxSat_env_ext : forall rho1 rho2 ctx,
  (forall w, ctx_has_var w ctx = true -> rho1 w = rho2 w) ->
  CtxSat rho1 ctx ->
  CtxSat rho2 ctx.
Proof.
  intros rho1 rho2 ctx. induction ctx as [ | [a b] rest IH ]; simpl; intros Hext Hsat.
  - exact I.
  - destruct Hsat as [Hab Hrest]. split.
    + eapply SemEq_env_ext; [ | | exact Hab ];
        intros w Hw; apply Hext; rewrite Hw; try reflexivity;
        rewrite orb_true_r; reflexivity.
    + apply IH; [ | exact Hrest ].
      intros w Hw; apply Hext; rewrite Hw, orb_true_r; reflexivity.
Qed.

Lemma CtxSat_subst_iff : forall rho v rep ctx,
  is_val_expr rep = true ->
  (CtxSat rho (subst_ctx v rep ctx) <->
   CtxSat (env_upd rho v (eval_val rho rep)) ctx).
Proof.
  intros rho v rep ctx Hval.
  induction ctx as [ | [a b] rest IH ]; simpl; [ tauto | ].
  split; intros [Hab Hrest]; split; try (apply IH; exact Hrest).
  - intro out.
    rewrite <- (EvalExpr_subst_iff rho v rep a out Hval).
    rewrite <- (EvalExpr_subst_iff rho v rep b out Hval).
    apply Hab.
  - intro out.
    rewrite (EvalExpr_subst_iff rho v rep a out Hval).
    rewrite (EvalExpr_subst_iff rho v rep b out Hval).
    apply Hab.
Qed.

Lemma ctx_mem_sound : forall rho lhs rhs ctx,
  ctx_mem lhs rhs ctx = true ->
  CtxSat rho ctx ->
  SemEq rho lhs rhs.
Proof.
  intros rho lhs rhs ctx. induction ctx as [ | [a b] rest IH ]; simpl; intros Hmem Hsat.
  - discriminate.
  - destruct Hsat as [Hab Hrest].
    destruct (andb (expr_eqb lhs a) (expr_eqb rhs b)) eqn:E.
    + apply andb_true_iff in E as [E1 E2].
      apply expr_eqb_true_iff in E1; apply expr_eqb_true_iff in E2; subst; exact Hab.
    + apply IH; assumption.
Qed.

(* ========================================================================
 * 3. Native Proof Tree AST & Executable Kernel Checker (`check_proof`)
 * ======================================================================== *)

Inductive proof : Type :=
| P_Refl      : proof
| P_Sym       : proof -> proof
| P_Trans     : expr -> proof -> proof -> proof
| P_Hyp       : proof
| P_CongStem  : proof -> proof
| P_CongFork  : proof -> proof -> proof
| P_CongApp   : proof -> proof -> proof
| P_ConstStem : proof
| P_ConstFork : proof
| P_BetaLeaf  : proof
| P_BetaStem  : proof
| P_BetaK     : proof
| P_BetaS     : proof
| P_BetaTri   : proof
| P_Subst     : tree -> expr -> expr -> expr -> proof -> proof
| P_Cases     : tree -> tree -> tree -> tree -> proof -> proof -> proof -> proof
| P_Ind       : tree -> tree -> tree -> tree -> proof -> proof -> proof -> proof.

Definition fresh_var (w : tree) (ctx : list (expr * expr)) (lhs rhs : expr) : bool :=
  negb (orb (ctx_has_var w ctx) (orb (has_var w lhs) (has_var w rhs))).

Fixpoint check_proof (ctx : list (expr * expr)) (lhs rhs : expr) (pf : proof) : bool :=
  match pf with
  | P_Refl => expr_eqb lhs rhs
  | P_Sym p => check_proof ctx rhs lhs p
  | P_Trans mid p1 p2 =>
      andb (check_proof ctx lhs mid p1) (check_proof ctx mid rhs p2)
  | P_Hyp => ctx_mem lhs rhs ctx
  | P_CongStem p =>
      match lhs, rhs with
      | EStem a, EStem b => check_proof ctx a b p
      | _, _ => false
      end
  | P_CongFork p1 p2 =>
      match lhs, rhs with
      | EFork a1 b1, EFork a2 b2 =>
          andb (check_proof ctx a1 a2 p1) (check_proof ctx b1 b2 p2)
      | _, _ => false
      end
  | P_CongApp p1 p2 =>
      match lhs, rhs with
      | EApp f1 x1, EApp f2 x2 =>
          andb (check_proof ctx f1 f2 p1) (check_proof ctx x1 x2 p2)
      | _, _ => false
      end
  | P_ConstStem =>
      match lhs, rhs with
      | EStem (EConst a), EConst (Stem a') => tree_eqb a a'
      | _, _ => false
      end
  | P_ConstFork =>
      match lhs, rhs with
      | EFork (EConst a) (EConst b), EConst (Fork a' b') =>
          andb (tree_eqb a a') (tree_eqb b b')
      | _, _ => false
      end
  | P_BetaLeaf =>
      match lhs, rhs with
      | EApp (EConst Leaf) x, EStem x' => expr_eqb x x'
      | _, _ => false
      end
  | P_BetaStem =>
      match lhs, rhs with
      | EApp (EStem a) x, EFork a' x' =>
          andb (expr_eqb a a') (expr_eqb x x')
      | _, _ => false
      end
  | P_BetaK =>
      match lhs with
      | EApp (EFork (EConst Leaf) y) x =>
          andb (is_val_expr x) (expr_eqb y rhs)
      | _ => false
      end
  | P_BetaS =>
      match lhs, rhs with
      | EApp (EFork (EStem a) b) x, EApp (EApp a' x1) (EApp b' x2) =>
          andb (andb (is_val_expr a) (andb (is_val_expr b) (is_val_expr x)))
            (andb (expr_eqb a a')
              (andb (expr_eqb b b')
                (andb (expr_eqb x x1) (expr_eqb x x2))))
      | _, _ => false
      end
  | P_BetaTri =>
      match lhs with
      | EApp (EFork (EFork a b) c) x =>
          if andb (is_val_expr a) (andb (is_val_expr b) (is_val_expr c)) then
            match x with
            | EConst Leaf => expr_eqb rhs a
            | EStem u =>
                andb (is_val_expr u) (expr_eqb rhs (EApp b u))
            | EFork u v =>
                andb (andb (is_val_expr u) (is_val_expr v))
                  (expr_eqb rhs (EApp (EApp c u) v))
            | _ => false
            end
          else false
      | _ => false
      end
  | P_Subst v val_e lhs0 rhs0 p =>
      andb (is_val_expr val_e)
        (andb (expr_eqb (subst_expr v val_e lhs0) lhs)
          (andb (expr_eqb (subst_expr v val_e rhs0) rhs)
            (check_proof [] lhs0 rhs0 p)))
  | P_Cases v a l r p_leaf p_stem p_fork =>
      if andb (fresh_var a ctx lhs rhs)
          (andb (fresh_var l ctx lhs rhs)
            (andb (fresh_var r ctx lhs rhs)
              (andb (negb (tree_eqb v a))
                (andb (negb (tree_eqb v l))
                  (andb (negb (tree_eqb v r))
                    (negb (tree_eqb l r))))))) then
        andb
          (check_proof (subst_ctx v (EConst Leaf) ctx)
                       (subst_expr v (EConst Leaf) lhs)
                       (subst_expr v (EConst Leaf) rhs) p_leaf)
          (andb
            (check_proof (subst_ctx v (EStem (EVar a)) ctx)
                         (subst_expr v (EStem (EVar a)) lhs)
                         (subst_expr v (EStem (EVar a)) rhs) p_stem)
            (check_proof (subst_ctx v (EFork (EVar l) (EVar r)) ctx)
                         (subst_expr v (EFork (EVar l) (EVar r)) lhs)
                         (subst_expr v (EFork (EVar l) (EVar r)) rhs) p_fork))
      else false
  | P_Ind v a l r p_leaf p_stem p_fork =>
      if andb (negb (ctx_has_var v ctx))
          (andb (fresh_var a ctx lhs rhs)
            (andb (fresh_var l ctx lhs rhs)
              (andb (fresh_var r ctx lhs rhs)
                (andb (negb (tree_eqb v a))
                  (andb (negb (tree_eqb v l))
                    (andb (negb (tree_eqb v r))
                      (negb (tree_eqb l r)))))))) then
        andb
          (check_proof ctx
                       (subst_expr v (EConst Leaf) lhs)
                       (subst_expr v (EConst Leaf) rhs) p_leaf)
          (andb
            (check_proof ((subst_expr v (EVar a) lhs, subst_expr v (EVar a) rhs) :: ctx)
                         (subst_expr v (EStem (EVar a)) lhs)
                         (subst_expr v (EStem (EVar a)) rhs) p_stem)
            (check_proof ((subst_expr v (EVar l) lhs, subst_expr v (EVar l) rhs)
                          :: (subst_expr v (EVar r) lhs, subst_expr v (EVar r) rhs)
                          :: ctx)
                         (subst_expr v (EFork (EVar l) (EVar r)) lhs)
                         (subst_expr v (EFork (EVar l) (EVar r)) rhs) p_fork))
      else false
  end.

(* ========================================================================
 * 4. Axiom-Free Soundness Proof (`kernel_sound`)
 * ======================================================================== *)

Lemma env_upd_other : forall rho v t w,
  tree_eqb v w = false ->
  env_upd rho v t w = rho w.
Proof.
  intros rho v t w H; unfold env_upd; rewrite H; reflexivity.
Qed.

Lemma env_upd_self : forall rho v t,
  env_upd rho v t v = t.
Proof.
  intros rho v t; unfold env_upd.
  destruct (tree_eqb v v) eqn:E; [ reflexivity | ].
  exfalso; pose proof (proj2 (tree_eqb_true_iff v v) eq_refl); congruence.
Qed.

Lemma fresh_var_elim : forall w ctx lhs rhs,
  fresh_var w ctx lhs rhs = true ->
  ctx_has_var w ctx = false /\ has_var w lhs = false /\ has_var w rhs = false.
Proof.
  intros w ctx lhs rhs H. unfold fresh_var in H.
  apply negb_true_iff in H.
  apply orb_false_iff in H as [Hc Hlr].
  apply orb_false_iff in Hlr as [Hl Hr].
  repeat split; assumption.
Qed.

Lemma SemEq_fresh_upd : forall rho w u ctx lhs rhs,
  fresh_var w ctx lhs rhs = true ->
  (CtxSat (env_upd rho w u) ctx <-> CtxSat rho ctx) /\
  (SemEq (env_upd rho w u) lhs rhs <-> SemEq rho lhs rhs).
Proof.
  intros rho w u ctx lhs rhs Hf.
  apply fresh_var_elim in Hf as [Hc [Hl Hr]].
  assert (Hagree : forall x, x <> w -> env_upd rho w u x = rho x).
  { intros x Hneq. apply env_upd_other.
    destruct (tree_eqb w x) eqn:E; [ | reflexivity ].
    apply tree_eqb_true_iff in E; subst; contradiction. }
  split.
  - split; apply CtxSat_env_ext; intros x Hx;
      [ apply Hagree | symmetry; apply Hagree ]; intro Heq; subst; congruence.
  - split.
    + intro H; eapply SemEq_env_ext; [ | | exact H ];
        intros x Hx; apply Hagree; intro Heq; subst; congruence.
    + intro H; eapply SemEq_env_ext; [ | | exact H ];
        intros x Hx; symmetry; apply Hagree; intro Heq; subst; congruence.
Qed.

Theorem kernel_sound : forall pf ctx lhs rhs,
  check_proof ctx lhs rhs pf = true ->
  ValidSequent ctx lhs rhs.
Proof.
  induction pf; intros ctx lhs rhs Hchk rho Hsat.
  - (* P_Refl *)
    simpl in Hchk. apply expr_eqb_true_iff in Hchk; subst. intro out; tauto.
  - (* P_Sym *)
    simpl in Hchk. pose proof (IHpf _ _ _ Hchk rho Hsat) as H.
    intro out; symmetry; apply H.
  - (* P_Trans *)
    simpl in Hchk. apply andb_true_iff in Hchk as [H1 H2].
    pose proof (IHpf1 _ _ _ H1 rho Hsat) as E1.
    pose proof (IHpf2 _ _ _ H2 rho Hsat) as E2.
    intro out; transitivity (EvalExpr rho e out); [ apply E1 | apply E2 ].
  - (* P_Hyp *)
    simpl in Hchk. eapply ctx_mem_sound; eassumption.
  - (* P_CongStem *)
    destruct lhs; destruct rhs; simpl in Hchk; try discriminate.
    pose proof (IHpf _ _ _ Hchk rho Hsat) as E.
    intro out; split; intro H; inversion H; subst; apply EE_Stem; apply E; assumption.
  - (* P_CongFork *)
    destruct lhs; destruct rhs; simpl in Hchk; try discriminate.
    apply andb_true_iff in Hchk as [H1 H2].
    pose proof (IHpf1 _ _ _ H1 rho Hsat) as E1.
    pose proof (IHpf2 _ _ _ H2 rho Hsat) as E2.
    intro out; split; intro H; inversion H; subst; apply EE_Fork;
      [ apply E1 | apply E2 | apply E1 | apply E2 ]; assumption.
  - (* P_CongApp *)
    destruct lhs; destruct rhs; simpl in Hchk; try discriminate.
    apply andb_true_iff in Hchk as [H1 H2].
    pose proof (IHpf1 _ _ _ H1 rho Hsat) as E1.
    pose proof (IHpf2 _ _ _ H2 rho Hsat) as E2.
    intro out; split; (intro H; inversion H; subst;
      eapply EE_App; [ apply E1; eassumption | apply E2; eassumption | eassumption ]).
  - (* P_ConstStem *)
    destruct lhs as [ | | a | | ]; simpl in Hchk; try discriminate.
    destruct a; try discriminate.
    destruct rhs as [ t' | | | | ]; try discriminate.
    destruct t'; try discriminate.
    apply tree_eqb_true_iff in Hchk; subst.
    intro out; split; intro H; inversion H; subst.
    + match goal with | Hc : EvalExpr rho (EConst _) _ |- _ => inversion Hc; subst end; apply EE_Const.
    + apply EE_Stem; apply EE_Const.
  - (* P_ConstFork *)
    destruct lhs as [ | | | a b | ]; simpl in Hchk; try discriminate.
    destruct a; try discriminate; destruct b; try discriminate.
    destruct rhs as [ t' | | | | ]; try discriminate.
    destruct t'; try discriminate.
    apply andb_true_iff in Hchk as [H1 H2].
    apply tree_eqb_true_iff in H1; apply tree_eqb_true_iff in H2; subst.
    intro out; split; intro H; inversion H; subst.
    + repeat match goal with | Hc : EvalExpr rho (EConst _) _ |- _ => inversion Hc; subst; clear Hc end; apply EE_Const.
    + apply EE_Fork; apply EE_Const.
  - (* P_BetaLeaf *)
    destruct lhs as [ | | | | f x ]; simpl in Hchk; try discriminate.
    destruct f as [ t | | | | ]; try discriminate; destruct t; try discriminate.
    destruct rhs as [ | | x' | | ]; try discriminate.
    apply expr_eqb_true_iff in Hchk; subst.
    intro out; split; intro H; inversion H; subst.
    + match goal with | Hc : EvalExpr rho (EConst Leaf) _ |- _ => inversion Hc; subst end.
      match goal with | He : Eval Leaf _ _ |- _ => inversion He; subst end.
      apply EE_Stem; assumption.
    + eapply EE_App; [ apply EE_Const | eassumption | apply E_Leaf ].
  - (* P_BetaStem *)
    destruct lhs as [ | | | | f x ]; simpl in Hchk; try discriminate.
    destruct f as [ | | a | | ]; try discriminate.
    destruct rhs as [ | | | a' x' | ]; try discriminate.
    apply andb_true_iff in Hchk as [H1 H2].
    apply expr_eqb_true_iff in H1; apply expr_eqb_true_iff in H2; subst.
    intro out; split; intro H; inversion H; subst.
    + match goal with | Hs : EvalExpr rho (EStem _) _ |- _ => inversion Hs; subst end.
      match goal with | He : Eval (Stem _) _ _ |- _ => inversion He; subst end.
      apply EE_Fork; assumption.
    + eapply EE_App; [ apply EE_Stem; eassumption | eassumption | apply E_Stem ].
  - (* P_BetaK *)
    destruct lhs as [ | | | | f x ]; simpl in Hchk; try discriminate.
    destruct f as [ | | | fl y | ]; try discriminate.
    destruct fl as [ t | | | | ]; try discriminate; destruct t; try discriminate.
    apply andb_true_iff in Hchk as [Hvx Heq].
    apply expr_eqb_true_iff in Heq; subst.
    intro out; split; intro H.
    + inversion H; subst.
      match goal with | Hf : EvalExpr rho (EFork _ _) _ |- _ => inversion Hf; subst end.
      match goal with | Hc : EvalExpr rho (EConst Leaf) _ |- _ => inversion Hc; subst end.
      match goal with | He : Eval (Fork Leaf _) _ _ |- _ => inversion He; subst end.
      assumption.
    + eapply EE_App; [ apply EE_Fork; [ apply EE_Const | exact H ] | apply val_expr_eval; exact Hvx | apply E_K ].
  - (* P_BetaS *)
    destruct lhs as [ | | | | f x ]; simpl in Hchk; try discriminate.
    destruct f as [ | | | fl b | ]; try discriminate.
    destruct fl as [ | | a | | ]; try discriminate.
    destruct rhs as [ | | | | rf rx ]; try discriminate.
    destruct rf as [ | | | | a' x1 ]; try discriminate.
    destruct rx as [ | | | | b' x2 ]; try discriminate.
    apply andb_true_iff in Hchk as [Hvals Heqs].
    apply andb_true_iff in Hvals as [Hva Hvbvx].
    apply andb_true_iff in Hvbvx as [Hvb Hvx].
    apply andb_true_iff in Heqs as [Ea Ebxs].
    apply andb_true_iff in Ebxs as [Eb Ex12].
    apply andb_true_iff in Ex12 as [Ex1 Ex2].
    apply expr_eqb_true_iff in Ea; apply expr_eqb_true_iff in Eb;
    apply expr_eqb_true_iff in Ex1; apply expr_eqb_true_iff in Ex2; subst.
    intro out; split; intro H.
    + inversion H; subst.
      match goal with | Hf : EvalExpr rho (EFork _ _) _ |- _ => inversion Hf; subst end.
      match goal with | Hs : EvalExpr rho (EStem _) _ |- _ => inversion Hs; subst end.
      match goal with | He : Eval (Fork (Stem _) _) _ _ |- _ => inversion He; subst end.
      eapply EE_App; [ eapply EE_App; eauto | eapply EE_App; eauto | eauto ].
    + inversion H; subst.
      match goal with | H1 : EvalExpr rho (EApp a' _) _ |- _ => inversion H1; subst end.
      match goal with | H2 : EvalExpr rho (EApp b' _) _ |- _ => inversion H2; subst end.
      pose proof (val_expr_eval rho x2 Hvx) as Hxv.
      repeat match goal with
      | Hx : EvalExpr rho x2 ?vx' |- _ =>
          match vx' with
          | eval_val rho x2 => fail 1
          | _ => pose proof (EvalExpr_det _ _ _ _ Hx Hxv); subst; clear Hx
          end
      end.
      eapply EE_App; [ apply EE_Fork; [ apply EE_Stem; eassumption | eassumption ] | exact Hxv | eapply E_S; eassumption ].
  - (* P_BetaTri *)
    destruct lhs as [ | | | | f x ]; simpl in Hchk; try discriminate.
    destruct f as [ | | | fl c | ]; try discriminate.
    destruct fl as [ | | | a b | ]; try discriminate.
    destruct (andb (is_val_expr a) (andb (is_val_expr b) (is_val_expr c))) eqn:Habc; try discriminate.
    apply andb_true_iff in Habc as [Hva Hbc].
    apply andb_true_iff in Hbc as [Hvb Hvc].
    destruct x as [ xt | | u | u v | ]; try discriminate.
    + destruct xt; try discriminate.
      apply expr_eqb_true_iff in Hchk; subst.
      intro out; split; intro H.
      * inversion H; subst.
        match goal with | Hf : EvalExpr rho (EFork (EFork _ _) _) _ |- _ => inversion Hf; subst end.
        match goal with | Hf2 : EvalExpr rho (EFork _ _) _ |- _ => inversion Hf2; subst end.
        match goal with | Hc : EvalExpr rho (EConst Leaf) _ |- _ => inversion Hc; subst end.
        match goal with | He : Eval (Fork (Fork _ _) _) Leaf _ |- _ => inversion He; subst end.
        assumption.
      * eapply EE_App;
          [ apply EE_Fork; [ apply EE_Fork; [ exact H | apply val_expr_eval; exact Hvb ] | apply val_expr_eval; exact Hvc ]
          | apply EE_Const
          | apply E_Tri_Leaf ].
    + apply andb_true_iff in Hchk as [Hvu Heq].
      apply expr_eqb_true_iff in Heq; subst.
      intro out; split; intro H.
      * inversion H; subst.
        match goal with | Hf : EvalExpr rho (EFork (EFork _ _) _) _ |- _ => inversion Hf; subst end.
        match goal with | Hf2 : EvalExpr rho (EFork _ _) _ |- _ => inversion Hf2; subst end.
        match goal with | Hs : EvalExpr rho (EStem _) _ |- _ => inversion Hs; subst end.
        match goal with | He : Eval (Fork (Fork _ _) _) (Stem _) _ |- _ => inversion He; subst end.
        eapply EE_App; eassumption.
      * inversion H; subst.
        eapply EE_App;
          [ apply EE_Fork; [ apply EE_Fork; [ apply val_expr_eval; exact Hva | eassumption ] | apply val_expr_eval; exact Hvc ]
          | apply EE_Stem; eassumption
          | apply E_Tri_Stem; eassumption ].
    + apply andb_true_iff in Hchk as [Huv Heq].
      apply andb_true_iff in Huv as [Hvu Hvv].
      apply expr_eqb_true_iff in Heq; subst.
      intro out; split; intro H.
      * inversion H as [ | | | | ? ? ? ? ? Hf Hx Hev ]; subst.
        inversion Hf as [ | | | ? ? ? ? Hfab Hc | ]; subst.
        inversion Hfab; subst.
        inversion Hx; subst.
        inversion Hev; subst.
        eapply EE_App; [ eapply EE_App; eassumption | eassumption | eassumption ].
      * inversion H as [ | | | | ? ? ? ? ? Hcu Hv Hev ]; subst.
        inversion Hcu; subst.
        eapply EE_App;
          [ apply EE_Fork; [ apply EE_Fork; [ apply val_expr_eval; exact Hva | apply val_expr_eval; exact Hvb ] | eassumption ]
          | apply EE_Fork; eassumption
          | eapply E_Tri_Fork; eassumption ].
  - (* P_Subst *)
    simpl in Hchk.
    apply andb_true_iff in Hchk as [Hval Hrest].
    apply andb_true_iff in Hrest as [Hlhs Hrest2].
    apply andb_true_iff in Hrest2 as [Hrhs Hp].
    apply expr_eqb_true_iff in Hlhs; apply expr_eqb_true_iff in Hrhs; subst.
    pose proof (IHpf _ _ _ Hp (env_upd rho t (eval_val rho e)) I) as H0.
    intro out.
    rewrite (EvalExpr_subst_iff rho t e e0 out Hval).
    rewrite (EvalExpr_subst_iff rho t e e1 out Hval).
    apply H0.
  - (* P_Cases *)
    simpl in Hchk.
    destruct (andb (fresh_var t0 ctx lhs rhs)
              (andb (fresh_var t1 ctx lhs rhs)
                (andb (fresh_var t2 ctx lhs rhs)
                  (andb (negb (tree_eqb t t0))
                    (andb (negb (tree_eqb t t1))
                      (andb (negb (tree_eqb t t2))
                        (negb (tree_eqb t1 t2)))))))) eqn:Hfr; try discriminate.
    apply andb_true_iff in Hfr as [Hfa Hfr1].
    apply andb_true_iff in Hfr1 as [Hfl Hfr2].
    apply andb_true_iff in Hfr2 as [Hfrr Hfr3].
    apply andb_true_iff in Hfr3 as [Hva Hfr4].
    apply andb_true_iff in Hfr4 as [Hvl Hfr5].
    apply andb_true_iff in Hfr5 as [Hvr Hlr].
    apply andb_true_iff in Hchk as [HpL HpSF].
    apply andb_true_iff in HpSF as [HpS HpF].
    apply negb_true_iff in Hva; apply negb_true_iff in Hvl;
    apply negb_true_iff in Hvr; apply negb_true_iff in Hlr.
    destruct (rho t) as [ | u | u1 u2 ] eqn:Ev.
    + (* Leaf case *)
      assert (Hupd : forall w, env_upd rho t Leaf w = rho w).
      { intro w. unfold env_upd. destruct (tree_eqb t w) eqn:E; [ apply tree_eqb_true_iff in E; subst; symmetry; exact Ev | reflexivity ]. }
      assert (HsatL : CtxSat rho (subst_ctx t (EConst Leaf) ctx)).
      { apply (CtxSat_subst_iff rho t (EConst Leaf) ctx eq_refl).
        simpl. eapply CtxSat_env_ext; [ intros w _; symmetry; apply Hupd | exact Hsat ]. }
      pose proof (IHpf1 _ _ _ HpL rho HsatL) as HL.
      intro out.
      specialize (HL out).
      rewrite (EvalExpr_subst_iff rho t (EConst Leaf) lhs out eq_refl) in HL.
      rewrite (EvalExpr_subst_iff rho t (EConst Leaf) rhs out eq_refl) in HL.
      simpl in HL.
      split; intro H.
      * eapply EvalExpr_env_ext; [ intros w _; rewrite Hupd; reflexivity | ].
        apply HL; eapply EvalExpr_env_ext; [ intros w _; symmetry; apply Hupd | exact H ].
      * eapply EvalExpr_env_ext; [ intros w _; rewrite Hupd; reflexivity | ].
        apply HL; eapply EvalExpr_env_ext; [ intros w _; symmetry; apply Hupd | exact H ].
    + (* Stem u case *)
      set (rho1 := env_upd rho t0 u).
      destruct (SemEq_fresh_upd rho t0 u ctx lhs rhs Hfa) as [Hcf Hsf].
      assert (Hsat1 : CtxSat rho1 ctx) by (apply Hcf; exact Hsat).
      assert (Hupd : forall w, env_upd rho1 t (Stem (rho1 t0)) w = rho1 w).
      { intro w. unfold env_upd, rho1.
        destruct (tree_eqb t w) eqn:Etw; [ | reflexivity ].
        apply tree_eqb_true_iff in Etw; subst w.
        rewrite env_upd_self.
        destruct (tree_eqb t0 t) eqn:Et0t.
        - apply tree_eqb_true_iff in Et0t; subst t0.
          pose proof (proj2 (tree_eqb_true_iff t t) eq_refl); congruence.
        - rewrite env_upd_other by exact Et0t; symmetry; exact Ev. }
      assert (HsatS : CtxSat rho1 (subst_ctx t (EStem (EVar t0)) ctx)).
      { apply (CtxSat_subst_iff rho1 t (EStem (EVar t0)) ctx eq_refl).
        simpl. eapply CtxSat_env_ext; [ intros w _; symmetry; apply Hupd | exact Hsat1 ]. }
      pose proof (IHpf2 _ _ _ HpS rho1 HsatS) as HS.
      apply Hsf. intro out. specialize (HS out).
      rewrite (EvalExpr_subst_iff rho1 t (EStem (EVar t0)) lhs out eq_refl) in HS.
      rewrite (EvalExpr_subst_iff rho1 t (EStem (EVar t0)) rhs out eq_refl) in HS.
      simpl in HS.
      split; intro H.
      * eapply EvalExpr_env_ext; [ intros w _; rewrite Hupd; reflexivity | ].
        apply HS; eapply EvalExpr_env_ext; [ intros w _; symmetry; apply Hupd | exact H ].
      * eapply EvalExpr_env_ext; [ intros w _; rewrite Hupd; reflexivity | ].
        apply HS; eapply EvalExpr_env_ext; [ intros w _; symmetry; apply Hupd | exact H ].
    + (* Fork u1 u2 case *)
      set (rho1 := env_upd rho t1 u1).
      set (rho2 := env_upd rho1 t2 u2).
      destruct (SemEq_fresh_upd rho t1 u1 ctx lhs rhs Hfl) as [Hcf1 Hsf1].
      assert (Hfrr1 : fresh_var t2 ctx lhs rhs = true) by exact Hfrr.
      destruct (SemEq_fresh_upd rho1 t2 u2 ctx lhs rhs Hfrr1) as [Hcf2 Hsf2].
      assert (Hsat2 : CtxSat rho2 ctx) by (apply Hcf2; apply Hcf1; exact Hsat).
      assert (Hupd : forall w, env_upd rho2 t (Fork (rho2 t1) (rho2 t2)) w = rho2 w).
      { intro w. unfold env_upd, rho2, rho1.
        destruct (tree_eqb t w) eqn:Etw; [ | reflexivity ].
        apply tree_eqb_true_iff in Etw; subst w.
        rewrite env_upd_self.
        assert (Ht2t1 : tree_eqb t2 t1 = false).
        { destruct (tree_eqb t2 t1) eqn:E; [ apply tree_eqb_true_iff in E; subst; pose proof (proj2 (tree_eqb_true_iff t1 t1) eq_refl); congruence | reflexivity ]. }
        rewrite env_upd_other by exact Ht2t1.
        rewrite env_upd_self.
        destruct (tree_eqb t2 t) eqn:Et2t.
        - apply tree_eqb_true_iff in Et2t; subst t2.
          pose proof (proj2 (tree_eqb_true_iff t t) eq_refl); congruence.
        - destruct (tree_eqb t1 t) eqn:Et1t.
          + apply tree_eqb_true_iff in Et1t; subst t1.
            pose proof (proj2 (tree_eqb_true_iff t t) eq_refl); congruence.
          + rewrite env_upd_other by exact Et2t; rewrite env_upd_other by exact Et1t; symmetry; exact Ev. }
      assert (HsatF : CtxSat rho2 (subst_ctx t (EFork (EVar t1) (EVar t2)) ctx)).
      { apply (CtxSat_subst_iff rho2 t (EFork (EVar t1) (EVar t2)) ctx eq_refl).
        simpl. eapply CtxSat_env_ext; [ intros w _; symmetry; apply Hupd | exact Hsat2 ]. }
      pose proof (IHpf3 _ _ _ HpF rho2 HsatF) as HF.
      apply Hsf1; apply Hsf2. intro out. specialize (HF out).
      rewrite (EvalExpr_subst_iff rho2 t (EFork (EVar t1) (EVar t2)) lhs out eq_refl) in HF.
      rewrite (EvalExpr_subst_iff rho2 t (EFork (EVar t1) (EVar t2)) rhs out eq_refl) in HF.
      simpl in HF.
      split; intro H.
      * eapply EvalExpr_env_ext; [ intros w _; rewrite Hupd; reflexivity | ].
        apply HF; eapply EvalExpr_env_ext; [ intros w _; symmetry; apply Hupd | exact H ].
      * eapply EvalExpr_env_ext; [ intros w _; rewrite Hupd; reflexivity | ].
        apply HF; eapply EvalExpr_env_ext; [ intros w _; symmetry; apply Hupd | exact H ].
  - (* P_Ind — Full Structural Induction on `tree`! *)
    simpl in Hchk.
    destruct (andb (negb (ctx_has_var t ctx))
              (andb (fresh_var t0 ctx lhs rhs)
                (andb (fresh_var t1 ctx lhs rhs)
                  (andb (fresh_var t2 ctx lhs rhs)
                    (andb (negb (tree_eqb t t0))
                      (andb (negb (tree_eqb t t1))
                        (andb (negb (tree_eqb t t2))
                          (negb (tree_eqb t1 t2))))))))) eqn:Hfr; try discriminate.
    apply andb_true_iff in Hfr as [Hvctx Hfr0].
    apply andb_true_iff in Hfr0 as [Hfa Hfr1].
    apply andb_true_iff in Hfr1 as [Hfl Hfr2].
    apply andb_true_iff in Hfr2 as [Hfrr Hfr3].
    apply andb_true_iff in Hfr3 as [Hva Hfr4].
    apply andb_true_iff in Hfr4 as [Hvl Hfr5].
    apply andb_true_iff in Hfr5 as [Hvr Hlr].
    apply andb_true_iff in Hchk as [HpL HpSF].
    apply andb_true_iff in HpSF as [HpS HpF].
    apply negb_true_iff in Hvctx; apply negb_true_iff in Hva;
    apply negb_true_iff in Hvl; apply negb_true_iff in Hvr; apply negb_true_iff in Hlr.
    (* Prove `forall x, SemEq (env_upd rho t x) lhs rhs`, then instantiate `x := rho t`! *)
    assert (Hind : forall x, SemEq (env_upd rho t x) lhs rhs).
    { intro x. induction x as [ | u IHu | u1 IH1 u2 IH2 ].
      - (* Base case: x = Leaf *)
        pose proof (IHpf1 _ _ _ HpL rho Hsat) as HL.
        intro out; specialize (HL out).
        rewrite (EvalExpr_subst_iff rho t (EConst Leaf) lhs out eq_refl) in HL.
        rewrite (EvalExpr_subst_iff rho t (EConst Leaf) rhs out eq_refl) in HL.
        exact HL.
      - (* Stem step: x = Stem u, using IHu *)
        set (rho1 := env_upd rho t0 u).
        destruct (SemEq_fresh_upd rho t0 u ctx lhs rhs Hfa) as [Hcf _].
        assert (Hsat1 : CtxSat rho1 ctx) by (apply Hcf; exact Hsat).
        assert (Hih : SemEq rho1 (subst_expr t (EVar t0) lhs) (subst_expr t (EVar t0) rhs)).
        { intro out.
          rewrite (EvalExpr_subst_iff rho1 t (EVar t0) lhs out eq_refl).
          rewrite (EvalExpr_subst_iff rho1 t (EVar t0) rhs out eq_refl).
          simpl.
          assert (Heq_env : forall w, has_var w lhs = true \/ has_var w rhs = true ->
                    env_upd rho1 t (rho1 t0) w = env_upd rho t u w).
          { intros w Hw. unfold env_upd, rho1.
            destruct (tree_eqb t w) eqn:Etw.
            - rewrite env_upd_self; reflexivity.
            - apply fresh_var_elim in Hfa as [_ [Hfl1 Hfr1']].
              destruct (tree_eqb t0 w) eqn:Et0w; [ | rewrite env_upd_other by exact Et0w; reflexivity ].
              apply tree_eqb_true_iff in Et0w; subst w.
              destruct Hw; congruence. }
          split; intro H.
          - eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply Heq_env; right; exact Hw | ].
            apply IHu; eapply EvalExpr_env_ext; [ intros w Hw; apply Heq_env; left; exact Hw | exact H ].
          - eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply Heq_env; left; exact Hw | ].
            apply IHu; eapply EvalExpr_env_ext; [ intros w Hw; apply Heq_env; right; exact Hw | exact H ]. }
        pose proof (IHpf2 _ _ _ HpS rho1 (conj Hih Hsat1)) as HS.
        intro out; specialize (HS out).
        rewrite (EvalExpr_subst_iff rho1 t (EStem (EVar t0)) lhs out eq_refl) in HS.
        rewrite (EvalExpr_subst_iff rho1 t (EStem (EVar t0)) rhs out eq_refl) in HS.
        simpl in HS.
        assert (Heq_env : forall w, has_var w lhs = true \/ has_var w rhs = true ->
                  env_upd rho1 t (Stem (rho1 t0)) w = env_upd rho t (Stem u) w).
        { intros w Hw. unfold env_upd, rho1.
          destruct (tree_eqb t w) eqn:Etw.
          - rewrite env_upd_self; reflexivity.
          - apply fresh_var_elim in Hfa as [_ [Hfl1 Hfr1']].
            destruct (tree_eqb t0 w) eqn:Et0w; [ | rewrite env_upd_other by exact Et0w; reflexivity ].
            apply tree_eqb_true_iff in Et0w; subst w.
            destruct Hw; congruence. }
        split; intro H.
        + eapply EvalExpr_env_ext; [ intros w Hw; apply Heq_env; right; exact Hw | ].
          apply HS; eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply Heq_env; left; exact Hw | exact H ].
        + eapply EvalExpr_env_ext; [ intros w Hw; apply Heq_env; left; exact Hw | ].
          apply HS; eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply Heq_env; right; exact Hw | exact H ].
      - (* Fork step: x = Fork u1 u2, using IH1 and IH2 *)
        set (rho1 := env_upd rho t1 u1).
        set (rho2 := env_upd rho1 t2 u2).
        destruct (SemEq_fresh_upd rho t1 u1 ctx lhs rhs Hfl) as [Hcf1 _].
        destruct (SemEq_fresh_upd rho1 t2 u2 ctx lhs rhs Hfrr) as [Hcf2 _].
        assert (Hsat2 : CtxSat rho2 ctx) by (apply Hcf2; apply Hcf1; exact Hsat).
        assert (Ht2t1 : tree_eqb t2 t1 = false).
        { destruct (tree_eqb t2 t1) eqn:E; [ apply tree_eqb_true_iff in E; subst; pose proof (proj2 (tree_eqb_true_iff t1 t1) eq_refl); congruence | reflexivity ]. }
        assert (Hrho2_t1 : rho2 t1 = u1).
        { unfold rho2, rho1. rewrite env_upd_other by exact Ht2t1. apply env_upd_self. }
        assert (Hrho2_t2 : rho2 t2 = u2) by (unfold rho2; apply env_upd_self).
        assert (Hagree12 : forall w, has_var w lhs = true \/ has_var w rhs = true -> rho2 w = rho w).
        { intros w Hw.
          apply fresh_var_elim in Hfl as [_ [Hll Hrl]].
          apply fresh_var_elim in Hfrr as [_ [Hlr' Hrr']].
          unfold rho2, rho1, env_upd.
          destruct (tree_eqb t2 w) eqn:E2.
          - apply tree_eqb_true_iff in E2; subst w; destruct Hw; congruence.
          - destruct (tree_eqb t1 w) eqn:E1; [ apply tree_eqb_true_iff in E1; subst w; destruct Hw; congruence | reflexivity ]. }
        assert (Hih1 : SemEq rho2 (subst_expr t (EVar t1) lhs) (subst_expr t (EVar t1) rhs)).
        { intro out.
          rewrite (EvalExpr_subst_iff rho2 t (EVar t1) lhs out eq_refl).
          rewrite (EvalExpr_subst_iff rho2 t (EVar t1) rhs out eq_refl).
          simpl; rewrite Hrho2_t1.
          assert (He : forall w, has_var w lhs = true \/ has_var w rhs = true -> env_upd rho2 t u1 w = env_upd rho t u1 w).
          { intros w Hw; unfold env_upd; destruct (tree_eqb t w); [ reflexivity | apply Hagree12; exact Hw ]. }
          split; intro H.
          - eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply He; right; exact Hw | ].
            apply IH1; eapply EvalExpr_env_ext; [ intros w Hw; apply He; left; exact Hw | exact H ].
          - eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply He; left; exact Hw | ].
            apply IH1; eapply EvalExpr_env_ext; [ intros w Hw; apply He; right; exact Hw | exact H ]. }
        assert (Hih2 : SemEq rho2 (subst_expr t (EVar t2) lhs) (subst_expr t (EVar t2) rhs)).
        { intro out.
          rewrite (EvalExpr_subst_iff rho2 t (EVar t2) lhs out eq_refl).
          rewrite (EvalExpr_subst_iff rho2 t (EVar t2) rhs out eq_refl).
          simpl; rewrite Hrho2_t2.
          assert (He : forall w, has_var w lhs = true \/ has_var w rhs = true -> env_upd rho2 t u2 w = env_upd rho t u2 w).
          { intros w Hw; unfold env_upd; destruct (tree_eqb t w); [ reflexivity | apply Hagree12; exact Hw ]. }
          split; intro H.
          - eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply He; right; exact Hw | ].
            apply IH2; eapply EvalExpr_env_ext; [ intros w Hw; apply He; left; exact Hw | exact H ].
          - eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply He; left; exact Hw | ].
            apply IH2; eapply EvalExpr_env_ext; [ intros w Hw; apply He; right; exact Hw | exact H ]. }
        pose proof (IHpf3 _ _ _ HpF rho2 (conj Hih1 (conj Hih2 Hsat2))) as HF.
        intro out; specialize (HF out).
        rewrite (EvalExpr_subst_iff rho2 t (EFork (EVar t1) (EVar t2)) lhs out eq_refl) in HF.
        rewrite (EvalExpr_subst_iff rho2 t (EFork (EVar t1) (EVar t2)) rhs out eq_refl) in HF.
        simpl in HF; rewrite Hrho2_t1, Hrho2_t2 in HF.
        assert (He : forall w, has_var w lhs = true \/ has_var w rhs = true ->
                  env_upd rho2 t (Fork u1 u2) w = env_upd rho t (Fork u1 u2) w).
        { intros w Hw; unfold env_upd; destruct (tree_eqb t w); [ reflexivity | apply Hagree12; exact Hw ]. }
        split; intro H.
        + eapply EvalExpr_env_ext; [ intros w Hw; apply He; right; exact Hw | ].
          apply HF; eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply He; left; exact Hw | exact H ].
        + eapply EvalExpr_env_ext; [ intros w Hw; apply He; left; exact Hw | ].
          apply HF; eapply EvalExpr_env_ext; [ intros w Hw; symmetry; apply He; right; exact Hw | exact H ]. }
    (* Specialize `Hind` at `x := rho t` *)
    pose proof (Hind (rho t)) as Hfin.
    assert (Hsame : forall w, env_upd rho t (rho t) w = rho w).
    { intro w; unfold env_upd; destruct (tree_eqb t w) eqn:E; [ apply tree_eqb_true_iff in E; subst; reflexivity | reflexivity ]. }
    eapply SemEq_env_ext; [ intros w _; apply Hsame | intros w _; apply Hsame | exact Hfin ].
Qed.

(* ========================================================================
 * 5. Concrete Axiom-Free Native Kernel Demonstrations
 * ======================================================================== *)

Definition kv0 : tree := Leaf.
Definition kv1 : tree := Stem Leaf.
Definition kv2 : tree := Stem (Stem Leaf).
Definition kv3 : tree := Fork Leaf Leaf.

(* Universal K-law: `forall x y, (Stem Leaf @ x) @ y = x` proved inside `check_proof`! *)
Definition pf_K_universal : proof :=
  P_Trans
    (EApp (EFork (EConst Leaf) (EVar kv0)) (EVar kv1))
    (P_CongApp
       (P_Trans (EApp (EStem (EConst Leaf)) (EVar kv0))
          (P_CongApp (P_Sym P_ConstStem) P_Refl)
          P_BetaStem)
       P_Refl)
    P_BetaK.

Theorem kernel_proves_K_universal :
  check_proof [] (EApp (EApp (EConst (Stem Leaf)) (EVar kv0)) (EVar kv1)) (EVar kv0) pf_K_universal = true /\
  ValidSequent [] (EApp (EApp (EConst (Stem Leaf)) (EVar kv0)) (EVar kv1)) (EVar kv0).
Proof.
  split; [ reflexivity | apply (kernel_sound pf_K_universal); reflexivity ].
Qed.

(* Universal B-composition law: `forall f g x, B f g @ x = f @ (g @ x)` proved inside `check_proof`! *)
Definition pf_B_universal : proof :=
  P_Trans
    (EApp (EApp (EFork (EConst Leaf) (EVar kv0)) (EVar kv2)) (EApp (EVar kv1) (EVar kv2)))
    P_BetaS
    (P_CongApp P_BetaK P_Refl).

Theorem kernel_proves_B_universal :
  check_proof []
    (EApp (EFork (EStem (EFork (EConst Leaf) (EVar kv0))) (EVar kv1)) (EVar kv2))
    (EApp (EVar kv0) (EApp (EVar kv1) (EVar kv2)))
    pf_B_universal = true /\
  ValidSequent []
    (EApp (EFork (EStem (EFork (EConst Leaf) (EVar kv0))) (EVar kv1)) (EVar kv2))
    (EApp (EVar kv0) (EApp (EVar kv1) (EVar kv2))).
Proof.
  split; [ reflexivity | apply (kernel_sound pf_B_universal); reflexivity ].
Qed.

(* Universal 3-way Case-Split law: `forall x, id_22000 @ x = x` proved via `P_Cases`! *)
Definition id_22000_expr : expr :=
  EFork (EFork (EConst Leaf) (EConst Leaf)) (EConst Leaf).

Definition pf_id_cases : proof :=
  P_Cases kv0 kv1 kv2 kv3
    P_BetaTri
    (P_Trans (EApp (EConst Leaf) (EVar kv1)) P_BetaTri P_BetaLeaf)
    (P_Trans (EApp (EApp (EConst Leaf) (EVar kv2)) (EVar kv3))
       P_BetaTri
       (P_Trans (EApp (EStem (EVar kv2)) (EVar kv3))
          (P_CongApp P_BetaLeaf P_Refl)
          P_BetaStem)).

Theorem kernel_proves_id_universal :
  check_proof [] (EApp id_22000_expr (EVar kv0)) (EVar kv0) pf_id_cases = true /\
  ValidSequent [] (EApp id_22000_expr (EVar kv0)) (EVar kv0).
Proof.
  split; [ reflexivity | apply (kernel_sound pf_id_cases); reflexivity ].
Qed.

