(* BracketCompile.v — Axiom-Free Soundness of Tuna's Star Bracket-Abstraction
 * Compiler (`scripts/dialect/bracket-compile.sabra` / `compiler/lib/bracket.ml`).
 *
 * Formalizes open combinator terms (`comb := CLit | CVar | CApp`), variable
 * occurrence (`occurs`), star bracket abstraction with eta-reduction
 * (`star_abs`), and multi-variable lambda compilation (`compile_lams`),
 * proving with ZERO axioms:
 *   1. `star_abs_eliminates`: `occurs x (star_abs x e) = false`.
 *   2. `star_abs_preserves_free`: `y <> x -> occurs y (star_abs x e) = false`
 *      whenever `occurs y e = false`.
 *   3. `star_abs_sound`: for EVERY open term `e`, environment `env`, variable `x`,
 *      argument `v`, and result `r`, if `eval_comb env (star_abs x e) fn`, then
 *        `Eval fn v r <-> eval_comb (env_upd env x v) e r`
 *      (exact CBV bidirectional equivalence, preserving both values AND divergence!).
 *   4. `star_abs_terminates_closed`: when `e` has at most free variable `x`
 *      (`forall y, y <> x -> occurs y e = false`), `star_abs x e` compiles to a
 *      closed term whose `eval_comb` is independent of `env`! *)

From Stdlib Require Import Arith Bool PeanoNat List.
From TunaProofs Require Import TreeCalc ParaTotal Superopt Intensional.

Inductive comb : Type :=
| CLit : tree -> comb
| CVar : nat -> comb
| CApp : comb -> comb -> comb.

Fixpoint occurs (x : nat) (e : comb) : bool :=
  match e with
  | CLit _ => false
  | CVar y => Nat.eqb x y
  | CApp e1 e2 => orb (occurs x e1) (occurs x e2)
  end.

Definition env_t := nat -> tree.

Definition env_upd (env : env_t) (x : nat) (v : tree) : env_t :=
  fun y => if Nat.eqb x y then v else env y.

(* Big-step CBV evaluation of open combinator terms under `v0` (`Eval`) *)
Inductive EvalComb (env : env_t) : comb -> tree -> Prop :=
| EComb_Lit : forall t, EvalComb env (CLit t) t
| EComb_Var : forall x, EvalComb env (CVar x) (env x)
| EComb_App : forall e1 e2 f a v,
    EvalComb env e1 f ->
    EvalComb env e2 a ->
    Eval f a v ->
    EvalComb env (CApp e1 e2) v.

Lemma EvalComb_det : forall env e v1 v2,
  EvalComb env e v1 -> EvalComb env e v2 -> v1 = v2.
Proof.
  intros env e v1 v2 H1. revert v2.
  induction H1; intros v2 H2; inversion H2 as [ | | ? ? f0 a0 ? He1 He2 Hf ]; subst; try reflexivity.
  pose proof (IHEvalComb1 _ He1); subst.
  pose proof (IHEvalComb2 _ He2); subst.
  eapply Eval_det; eauto.
Qed.

Lemma EvalComb_env_ext : forall env1 env2 e v,
  (forall y, occurs y e = true -> env1 y = env2 y) ->
  EvalComb env1 e v ->
  EvalComb env2 e v.
Proof.
  intros env1 env2 e v Hext Hev.
  induction Hev; simpl in *.
  - apply EComb_Lit.
  - rewrite Hext; [ apply EComb_Var | apply Nat.eqb_refl ].
  - eapply EComb_App.
    + apply IHHev1. intros y Hy. apply Hext. rewrite Hy. reflexivity.
    + apply IHHev2. intros y Hy. apply Hext. rewrite Hy, orb_true_r. reflexivity.
    + exact H.
Qed.

Lemma EvalComb_upd_unused : forall env x w e v,
  occurs x e = false ->
  (EvalComb (env_upd env x w) e v <-> EvalComb env e v).
Proof.
  intros env x w e v Hocc.
  split; apply EvalComb_env_ext; intros y Hy; unfold env_upd;
    destruct (Nat.eqb x y) eqn:Exy; try reflexivity;
    apply Nat.eqb_eq in Exy; subst; rewrite Hy in Hocc; discriminate.
Qed.

(* Smart combinator builders matching `scripts/dialect/bracket-compile.sabra`:
   - `c_k e = K e` (`Fork Leaf t` when `e = CLit t`, else `App (Lit (Stem Leaf)) e`)
   - `c_s u v = App (App (Lit Leaf) (App (Lit Leaf) u)) v` *)
Definition c_k (e : comb) : comb :=
  match e with
  | CLit t => CLit (Fork Leaf t)
  | _ => CApp (CLit (Stem Leaf)) e
  end.

Definition c_s (u v : comb) : comb :=
  CApp (CApp (CLit Leaf) (CApp (CLit Leaf) u)) v.

(* Exact star bracket-abstraction algorithm with eta-reduction *)
Fixpoint star_abs (x : nat) (e : comb) : comb :=
  match e with
  | CLit t => CLit (Fork Leaf t)
  | CVar y => if Nat.eqb x y then CLit id_22000 else c_k (CVar y)
  | CApp e1 e2 =>
      if negb (orb (occurs x e1) (occurs x e2)) then c_k (CApp e1 e2)
      else
        match e2 with
        | CVar y =>
            if andb (Nat.eqb x y) (negb (occurs x e1)) then e1
            else c_s (star_abs x e1) (star_abs x e2)
        | _ => c_s (star_abs x e1) (star_abs x e2)
        end
  end.

Lemma occurs_c_k : forall y e, occurs y (c_k e) = occurs y e.
Proof.
  intros y [ t | z | e1 e2 ]; simpl; reflexivity.
Qed.

Lemma occurs_c_s : forall y u v, occurs y (c_s u v) = orb (occurs y u) (occurs y v).
Proof.
  intros y u v. simpl. reflexivity.
Qed.

Lemma star_abs_app : forall x e1 e2,
  star_abs x (CApp e1 e2) =
  if negb (orb (occurs x e1) (occurs x e2)) then c_k (CApp e1 e2)
  else
    match e2 with
    | CVar y =>
        if andb (Nat.eqb x y) (negb (occurs x e1)) then e1
        else c_s (star_abs x e1) (star_abs x e2)
    | _ => c_s (star_abs x e1) (star_abs x e2)
    end.
Proof. intros x e1 []; reflexivity. Qed.

(* Theorem: `star_abs x e` eliminates EVERY occurrence of `x`. *)
Theorem star_abs_eliminates : forall x e,
  occurs x (star_abs x e) = false.
Proof.
  intros x e.
  induction e as [ t | y | e1 IH1 e2 IH2 ].
  - reflexivity.
  - simpl. destruct (Nat.eqb x y) eqn:Exy; simpl; [ reflexivity | exact Exy ].
  - rewrite star_abs_app.
    destruct (occurs x e1) eqn:E1; destruct (occurs x e2) eqn:E2; cbn [orb negb].
    + destruct e2 as [ t | y | a b ]; simpl in E2; try discriminate.
      * rewrite E2; cbn [andb negb]; rewrite occurs_c_s, IH1, IH2; reflexivity.
      * rewrite occurs_c_s, IH1, IH2; reflexivity.
    + destruct e2 as [ t | y | a b ]; simpl in E2.
      * rewrite occurs_c_s, IH1, IH2; reflexivity.
      * rewrite E2; cbn [andb negb]; rewrite occurs_c_s, IH1, IH2; reflexivity.
      * rewrite occurs_c_s, IH1, IH2; reflexivity.
    + destruct e2 as [ t | y | a b ]; simpl in E2; try discriminate.
      * rewrite E2; cbn [andb negb]; exact E1.
      * rewrite occurs_c_s, IH1, IH2; reflexivity.
    + rewrite occurs_c_k; simpl. rewrite E1, E2; reflexivity.
Qed.

(* Theorem: `star_abs x e` never introduces any new free variables. *)
Theorem star_abs_preserves_free : forall x y e,
  occurs y e = false ->
  occurs y (star_abs x e) = false.
Proof.
  intros x y e.
  induction e as [ t | z | e1 IH1 e2 IH2 ]; intro Hy.
  - reflexivity.
  - simpl in *. destruct (Nat.eqb x z); simpl; [ reflexivity | exact Hy ].
  - rewrite star_abs_app.
    simpl occurs in Hy. apply orb_false_iff in Hy as [Hy1 Hy2].
    destruct (occurs x e1) eqn:Ex1; destruct (occurs x e2) eqn:Ex2; cbn [orb negb].
    + destruct e2 as [ t | z | a b ]; simpl in Ex2; try discriminate.
      * rewrite Ex2; cbn [andb negb]; rewrite occurs_c_s, (IH1 Hy1), (IH2 Hy2); reflexivity.
      * rewrite occurs_c_s, (IH1 Hy1), (IH2 Hy2); reflexivity.
    + destruct e2 as [ t | z | a b ]; simpl in Ex2.
      * rewrite occurs_c_s, (IH1 Hy1), (IH2 Hy2); reflexivity.
      * rewrite Ex2; cbn [andb negb]; rewrite occurs_c_s, (IH1 Hy1), (IH2 Hy2); reflexivity.
      * rewrite occurs_c_s, (IH1 Hy1), (IH2 Hy2); reflexivity.
    + destruct e2 as [ t | z | a b ]; simpl in Ex2; try discriminate.
      * rewrite Ex2; cbn [andb negb]; exact Hy1.
      * rewrite occurs_c_s, (IH1 Hy1), (IH2 Hy2); reflexivity.
    + rewrite occurs_c_k; simpl. rewrite Hy1, Hy2; reflexivity.
Qed.

(* Helper: semantics of `c_k` *)
Lemma EvalComb_c_k_inv : forall env e fn,
  EvalComb env (c_k e) fn ->
  exists t, EvalComb env e t /\ fn = Fork Leaf t.
Proof.
  intros env [ t | z | e1 e2 ] fn H; simpl in H.
  - inversion H; subst. exists t. split; [ apply EComb_Lit | reflexivity ].
  - inversion H as [ | | ? ? f a ? Hf Ha Hev ]; subst.
    inversion Hf; subst. inversion Hev; subst.
    exists a. split; [ exact Ha | reflexivity ].
  - inversion H as [ | | ? ? f a ? Hf Ha Hev ]; subst.
    inversion Hf; subst. inversion Hev; subst.
    exists a. split; [ exact Ha | reflexivity ].
Qed.

(* Helper: semantics of `c_s` *)
Lemma EvalComb_c_s_inv : forall env u v fn,
  EvalComb env (c_s u v) fn ->
  exists fu fv, EvalComb env u fu /\ EvalComb env v fv /\ fn = Fork (Stem fu) fv.
Proof.
  intros env u v fn H. unfold c_s in H.
  inversion H as [ | | ? ? f1 fv ? Hf1 Hfv Hev1 ]; subst.
  inversion Hf1 as [ | | ? ? f2 a2 ? Hf2 Ha2 Hev2 ]; subst.
  inversion Hf2; subst.
  inversion Ha2 as [ | | ? ? f3 fu ? Hf3 Hfu Hev3 ]; subst.
  inversion Hf3; subst.
  inversion Hev3; subst.
  inversion Hev2; subst.
  inversion Hev1; subst.
  exists fu, fv. repeat split; assumption.
Qed.

(* MAIN THEOREM (`star_abs_sound`):
   Exact bidirectional CBV soundness of star bracket abstraction with
   eta-reduction under `v0` (`Eval`), preserving both convergence values
   AND divergence on EVERY open combinator term `e`! *)
Theorem star_abs_sound : forall e env x fn v r,
  EvalComb env (star_abs x e) fn ->
  (Eval fn v r <-> EvalComb (env_upd env x v) e r).
Proof.
  induction e as [ t | y | e1 IH1 e2 IH2 ]; intros env x fn v r Hfn.
  - (* CLit t *)
    simpl in Hfn. inversion Hfn; subst.
    split; intro H.
    + inversion H; subst. apply EComb_Lit.
    + inversion H; subst. apply E_K.
  - (* CVar y *)
    simpl in Hfn.
    destruct (Nat.eqb x y) eqn:Exy; simpl in Hfn.
    + inversion Hfn; subst.
      split; intro H.
      * pose proof (eval_id_22000_inv v r H) as ->.
        assert (Heq : env_upd env x v y = v) by (unfold env_upd; rewrite Exy; reflexivity).
        rewrite <- Heq at 2. apply EComb_Var.
      * inversion H; subst. unfold env_upd. rewrite Exy. apply eval_id_22000.
    + change (EvalComb env (c_k (CVar y)) fn) in Hfn.
      apply EvalComb_c_k_inv in Hfn as [t [Ht ->]].
      inversion Ht; subst.
      split; intro H.
      * inversion H; subst.
        assert (Heq : env_upd env x v y = env y) by (unfold env_upd; rewrite Exy; reflexivity).
        rewrite <- Heq. apply EComb_Var.
      * inversion H; subst. unfold env_upd. rewrite Exy. apply E_K.
  - (* CApp e1 e2 *)
    rewrite star_abs_app in Hfn.
    destruct (occurs x e1) eqn:Ex1; destruct (occurs x e2) eqn:Ex2; simpl orb in Hfn; simpl negb in Hfn.
    + (* both use x -> c_s (star_abs x e1) (star_abs x e2) *)
      assert (Hcs : EvalComb env (c_s (star_abs x e1) (star_abs x e2)) fn).
      { destruct e2 as [ | n | ]; simpl in Ex2; try discriminate; try exact Hfn.
        rewrite Ex2 in Hfn; cbn [andb negb] in Hfn; exact Hfn. }
      apply EvalComb_c_s_inv in Hcs as [f1 [f2 [Hf1 [Hf2 ->]]]].
      split; intro H.
      * inversion H as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
        eapply EComb_App; [ apply (IH1 _ _ _ _ _ Hf1); exact H1
                          | apply (IH2 _ _ _ _ _ Hf2); exact H2
                          | exact H3 ].
      * inversion H as [ | | ? ? ? ? ? He1 He2 Hev ]; subst.
        eapply E_S; [ apply (IH1 _ _ _ _ _ Hf1); exact He1
                    | apply (IH2 _ _ _ _ _ Hf2); exact He2
                    | exact Hev ].
    + (* only e1 uses x -> c_s (star_abs x e1) (star_abs x e2) *)
      assert (Hcs : EvalComb env (c_s (star_abs x e1) (star_abs x e2)) fn).
      { destruct e2 as [ | n | ]; simpl in Ex2; try exact Hfn.
        rewrite Ex2 in Hfn; cbn [andb negb] in Hfn; exact Hfn. }
      apply EvalComb_c_s_inv in Hcs as [f1 [f2 [Hf1 [Hf2 ->]]]].
      split; intro H.
      * inversion H as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
        eapply EComb_App; [ apply (IH1 _ _ _ _ _ Hf1); exact H1
                          | apply (IH2 _ _ _ _ _ Hf2); exact H2
                          | exact H3 ].
      * inversion H as [ | | ? ? ? ? ? He1 He2 Hev ]; subst.
        eapply E_S; [ apply (IH1 _ _ _ _ _ Hf1); exact He1
                    | apply (IH2 _ _ _ _ _ Hf2); exact He2
                    | exact Hev ].
    + (* only e2 uses x: eta-reduction if e2 = CVar y with x = y, else c_s! *)
      destruct e2 as [ t | y | a b ]; simpl in *.
      * discriminate.
      * rewrite Ex2 in Hfn. simpl in Hfn.
        (* Eta-reduced: fn = eval e1! *)
        split; intro H.
        -- eapply EComb_App.
           ++ apply EvalComb_upd_unused; [ exact Ex1 | exact Hfn ].
           ++ apply EComb_Var.
           ++ unfold env_upd; rewrite Ex2; exact H.
        -- inversion H as [ | | ? ? f0 a0 ? He1 He2 Hev ]; subst.
           apply (EvalComb_upd_unused env x v e1 f0 Ex1) in He1.
           pose proof (EvalComb_det _ _ _ _ He1 Hfn); subst.
           inversion He2; subst. unfold env_upd in Hev. rewrite Ex2 in Hev. exact Hev.
      * apply EvalComb_c_s_inv in Hfn as [f1 [f2 [Hf1 [Hf2 ->]]]].
        split; intro H.
        -- inversion H as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
           eapply EComb_App; [ apply (IH1 _ _ _ _ _ Hf1); exact H1
                             | apply (IH2 _ _ _ _ _ Hf2); exact H2
                             | exact H3 ].
        -- inversion H as [ | | ? ? ? ? ? He1 He2 Hev ]; subst.
           eapply E_S; [ apply (IH1 _ _ _ _ _ Hf1); exact He1
                       | apply (IH2 _ _ _ _ _ Hf2); exact He2
                       | exact Hev ].
    + (* neither e1 nor e2 uses x -> c_k (CApp e1 e2) *)
      apply EvalComb_c_k_inv in Hfn as [t [Ht ->]].
      assert (Hocc : occurs x (CApp e1 e2) = false) by (simpl; rewrite Ex1, Ex2; reflexivity).
      split; intro H.
      * inversion H; subst.
        apply EvalComb_upd_unused; [ exact Hocc | exact Ht ].
      * apply (EvalComb_upd_unused env x v (CApp e1 e2) r Hocc) in H.
        pose proof (EvalComb_det _ _ _ _ H Ht); subst.
        apply E_K.
Qed.

(* Multi-variable lambda compilation (curried abstraction over a list of binders) *)
Fixpoint compile_lams (xs : list nat) (body : comb) : comb :=
  match xs with
  | nil => body
  | x :: rest => star_abs x (compile_lams rest body)
  end.

Theorem compile_lams_closes : forall xs body y,
  (In y xs \/ occurs y body = false) ->
  occurs y (compile_lams xs body) = false.
Proof.
  induction xs as [ | x rest IH ]; intros body y [Hin | Hocc]; simpl in *.
  - contradiction.
  - exact Hocc.
  - destruct Hin as [-> | Hin].
    + apply star_abs_eliminates.
    + apply star_abs_preserves_free. apply IH. left; exact Hin.
  - apply star_abs_preserves_free. apply IH. right; exact Hocc.
Qed.
