(* EGraphSound.v — Axiom-Free Soundness of:
 *   1. All 11 Algebraic E-Graph Rewrite Rules (`compiler/lib/egraph_opt.ml`)
 *   2. Intensional-Safe Contextual Congruence (`SafeCong`) — proving that
 *      rewriting callable application positions while leaving data payloads
 *      opaque preserves exact `v0` semantics EVEN for intensional programs
 *      like `check-total` and `reverse-compose`!
 *   3. Proof-Carrying Optimization Certificate Kernel (`check_opt_cert`) —
 *      zero trust in the optimizer: any certificate accepted by `check_opt_cert`
 *      witnesses an axiom-free bidirectional `ext_equiv` theorem under `v0`. *)

From Stdlib Require Import Arith Bool Lia.
From TunaProofs Require Import TreeCalc ParaTotal Superopt Intensional.

(* Bidirectional extensional equivalence under `v0` (`Eval`) *)
Definition ext_equiv (f g : tree) : Prop :=
  forall z v, Eval f z v <-> Eval g z v.

Lemma ext_equiv_refl : forall f, ext_equiv f f.
Proof. intros f z v. reflexivity. Qed.

Lemma ext_equiv_sym : forall f g, ext_equiv f g -> ext_equiv g f.
Proof. intros f g H z v. symmetry. apply H. Qed.

Lemma ext_equiv_trans : forall f g h,
  ext_equiv f g -> ext_equiv g h -> ext_equiv f h.
Proof. intros f g h H1 H2 z v. transitivity (Eval g z v); [ apply H1 | apply H2 ]. Qed.

(* Basic provably-total combinator shapes (matching `is_provably_total_class`
   in `compiler/lib/egraph_opt.ml`). *)
Inductive ProvablyTotal : tree -> Prop :=
| PT_Leaf  : ProvablyTotal Leaf
| PT_Stem  : forall a, ProvablyTotal (Stem a)
| PT_K     : forall b, ProvablyTotal (Fork Leaf b)
| PT_Id22  : ProvablyTotal id_22000
| PT_Id21  : ProvablyTotal id_21100.

Lemma provably_total_sound : forall g, ProvablyTotal g -> Total g.
Proof.
  intros g H z. destruct H.
  - exists (Stem z). apply E_Leaf.
  - exists (Fork a z). apply E_Stem.
  - exists b. apply E_K.
  - exists z. apply eval_id_22000.
  - exists z. apply eval_id_21100.
Qed.

(* ========================================================================
 * 1. Axiom-Free Soundness of the 5 New E-Graph Rewrite Rules (Rules 7-11)
 * ======================================================================== *)

(* Rule 7: `S (K (Triage a b c)) (K Leaf) <-> K a` *)
Theorem egraph_rule7_triage_leaf : forall a b c,
  ext_equiv
    (Fork (Stem (Fork Leaf (Fork (Fork a b) c))) (Fork Leaf Leaf))
    (Fork Leaf a).
Proof.
  intros a b c z v. split; intro H.
  - inversion H as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
    inversion H1; subst. inversion H2; subst. inversion H3; subst.
    apply E_K.
  - inversion H; subst.
    eapply E_S; [ apply E_K | apply E_K | apply E_Tri_Leaf ].
Qed.

(* Rule 8: `B f id_22000 <-> f` (Right identity of composition) *)
Theorem egraph_rule8_B_right_id : forall f,
  ext_equiv (compose_tree f id_22000) f.
Proof.
  intros f z v. unfold compose_tree. split; intro H.
  - inversion H as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
    inversion H1; subst.
    pose proof (eval_id_22000_inv z _ H2) as ->.
    exact H3.
  - eapply E_S; [ apply E_K | apply eval_id_22000 | exact H ].
Qed.

(* Rule 9: `S (K (K y)) g <-> K y` for EVERY provably total `g` *)
Theorem egraph_rule9_K_cancel_total : forall y g,
  Total g ->
  ext_equiv (Fork (Stem (Fork Leaf (Fork Leaf y))) g) (Fork Leaf y).
Proof.
  intros y g Htot z v. split; intro H.
  - inversion H as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
    inversion H1; subst. inversion H3; subst.
    apply E_K.
  - inversion H; subst.
    destruct (Htot z) as [w Hw].
    eapply E_S; [ apply E_K | exact Hw | apply E_K ].
Qed.

(* Rule 10: `S (Stem Leaf) g <-> id_22000` (`S K g <-> I`) for EVERY total `g` *)
Theorem egraph_rule10_SK_total : forall g,
  Total g ->
  ext_equiv (Fork (Stem (Stem Leaf)) g) id_22000.
Proof.
  intros g Htot z v. split; intro H.
  - inversion H as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
    inversion H1; subst. inversion H3; subst.
    apply eval_id_22000.
  - pose proof (eval_id_22000_inv z v H) as ->.
    destruct (Htot z) as [w Hw].
    eapply E_S; [ apply E_Stem | exact Hw | apply E_K ].
Qed.

(* Rule 11: `B (B f g) h <-> B f (B g h)` (Exact CBV Composition Associativity) *)
Theorem egraph_rule11_B_assoc : forall f g h,
  ext_equiv
    (compose_tree (compose_tree f g) h)
    (compose_tree f (compose_tree g h)).
Proof.
  intros f g h z v. unfold compose_tree. split; intro H.
  - inversion H as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
    inversion H1; subst.
    inversion H3 as [ | | | ? ? ? ? ? ? H4 H5 H6 | | | ]; subst.
    inversion H4; subst.
    eapply E_S.
    + apply E_K.
    + eapply E_S; [ apply E_K | exact H2 | exact H5 ].
    + exact H6.
  - inversion H as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
    inversion H1; subst.
    inversion H2 as [ | | | ? ? ? ? ? ? H4 H5 H6 | | | ]; subst.
    inversion H4; subst.
    eapply E_S.
    + apply E_K.
    + exact H5.
    + eapply E_S; [ apply E_K | exact H6 | exact H3 ].
Qed.

(* ========================================================================
 * 2. Intensional-Safe Contextual Congruence (`SafeCong`)
 *    Proves that rewriting ONLY callable application positions (`root`,
 *    `S a b`, `B f g`, `Triage a b c` -> `b, c`, `Triage a b (K c1)` -> `c1`)
 *    while leaving data payloads untouched is UNCONDITIONALLY sound under `v0`
 *    EVEN for intensional programs!
 * ======================================================================== *)

Inductive SafeCong : tree -> tree -> Prop :=
| SC_Refl : forall t, SafeCong t t
| SC_Sym  : forall t1 t2, SafeCong t1 t2 -> SafeCong t2 t1
| SC_Trans : forall t1 t2 t3, SafeCong t1 t2 -> SafeCong t2 t3 -> SafeCong t1 t3
| SC_OptStep : forall t, SafeCong t (opt_step t)
| SC_Rule7 : forall a b c,
    SafeCong (Fork (Stem (Fork Leaf (Fork (Fork a b) c))) (Fork Leaf Leaf)) (Fork Leaf a)
| SC_Rule8 : forall f,
    SafeCong (compose_tree f id_22000) f
| SC_Rule9 : forall y g,
    ProvablyTotal g ->
    SafeCong (Fork (Stem (Fork Leaf (Fork Leaf y))) g) (Fork Leaf y)
| SC_Rule10 : forall g,
    ProvablyTotal g ->
    SafeCong (Fork (Stem (Stem Leaf)) g) id_22000
| SC_Rule11 : forall f g h,
    SafeCong (compose_tree (compose_tree f g) h) (compose_tree f (compose_tree g h))
| SC_CongS : forall a a' b b',
    SafeCong a a' -> SafeCong b b' ->
    SafeCong (Fork (Stem a) b) (Fork (Stem a') b')
| SC_CongB : forall f f' g g',
    SafeCong f f' -> SafeCong g g' ->
    SafeCong (compose_tree f g) (compose_tree f' g')
| SC_CongTri : forall a b b' c c',
    SafeCong b b' -> SafeCong c c' ->
    SafeCong (Fork (Fork a b) c) (Fork (Fork a b') c')
| SC_CongTriK : forall a b b' c1 c1',
    SafeCong b b' -> SafeCong c1 c1' ->
    SafeCong (Fork (Fork a b) (Fork Leaf c1)) (Fork (Fork a b') (Fork Leaf c1')).

Theorem safe_cong_ext_equiv : forall t t',
  SafeCong t t' -> ext_equiv t t'.
Proof.
  intros t t' H.
  induction H.
  - apply ext_equiv_refl.
  - apply ext_equiv_sym; exact IHSafeCong.
  - eapply ext_equiv_trans; eauto.
  - intros z v. symmetry. apply opt_step_ext_equiv.
  - apply egraph_rule7_triage_leaf.
  - apply egraph_rule8_B_right_id.
  - apply egraph_rule9_K_cancel_total. apply provably_total_sound; exact H.
  - apply egraph_rule10_SK_total. apply provably_total_sound; exact H.
  - apply egraph_rule11_B_assoc.
  - (* SC_CongS *)
    intros z v. split; intro Hev.
    + inversion Hev as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
      eapply E_S; [ apply IHSafeCong1; exact H1 | apply IHSafeCong2; exact H2 | exact H3 ].
    + inversion Hev as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
      eapply E_S; [ apply IHSafeCong1; exact H1 | apply IHSafeCong2; exact H2 | exact H3 ].
  - (* SC_CongB *)
    intros z v. unfold compose_tree. split; intro Hev.
    + inversion Hev as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
      inversion H1; subst.
      eapply E_S; [ apply E_K | apply IHSafeCong2; exact H2 | apply IHSafeCong1; exact H3 ].
    + inversion Hev as [ | | | ? ? ? ? ? ? H1 H2 H3 | | | ]; subst.
      inversion H1; subst.
      eapply E_S; [ apply E_K | apply IHSafeCong2; exact H2 | apply IHSafeCong1; exact H3 ].
  - (* SC_CongTri *)
    intros z v. split; intro Hev.
    + inversion Hev; subst.
      * apply E_Tri_Leaf.
      * apply E_Tri_Stem. apply IHSafeCong1; assumption.
      * eapply E_Tri_Fork; [ apply IHSafeCong2; eassumption | eassumption ].
    + inversion Hev; subst.
      * apply E_Tri_Leaf.
      * apply E_Tri_Stem. apply IHSafeCong1; assumption.
      * eapply E_Tri_Fork; [ apply IHSafeCong2; eassumption | eassumption ].
  - (* SC_CongTriK *)
    intros z v. split; intro Hev.
    + inversion Hev as [ | | | | | ? ? ? ? ? Hs | ? ? ? ? ? ? ? Hk1 Hk2 ]; subst.
      * apply E_Tri_Leaf.
      * apply E_Tri_Stem. apply IHSafeCong1; exact Hs.
      * inversion Hk1; subst.
        eapply E_Tri_Fork; [ apply E_K | apply IHSafeCong2; exact Hk2 ].
    + inversion Hev as [ | | | | | ? ? ? ? ? Hs | ? ? ? ? ? ? ? Hk1 Hk2 ]; subst.
      * apply E_Tri_Leaf.
      * apply E_Tri_Stem. apply IHSafeCong1; exact Hs.
      * inversion Hk1; subst.
        eapply E_Tri_Fork; [ apply E_K | apply IHSafeCong2; exact Hk2 ].
Qed.

(* ========================================================================
 * 3. Proof-Carrying Optimization Certificate Checker (`check_opt_cert`)
 *    Zero trust in ANY optimizer: given `(cert, t, t')`, `check_opt_cert`
 *    verifies in linear time that `t` and `t'` are extensionally equivalent.
 * ======================================================================== *)

Definition is_provably_total_b (t : tree) : bool :=
  match t with
  | Leaf => true
  | Stem _ => true
  | Fork Leaf _ => true
  | _ => orb (tree_eqb t id_22000) (tree_eqb t id_21100)
  end.

Lemma is_provably_total_b_sound : forall t,
  is_provably_total_b t = true -> ProvablyTotal t.
Proof.
  intros [ | a | l r ] H; unfold is_provably_total_b in H.
  - apply PT_Leaf.
  - apply PT_Stem.
  - destruct l as [ | sl | ll lr ].
    + apply PT_K.
    + apply orb_true_iff in H as [H | H]; apply tree_eqb_true_iff in H; rewrite H;
      [ apply PT_Id22 | apply PT_Id21 ].
    + apply orb_true_iff in H as [H | H]; apply tree_eqb_true_iff in H; rewrite H;
      [ apply PT_Id22 | apply PT_Id21 ].
Qed.

Inductive opt_cert : Type :=
| OC_Refl
| OC_Sym   (c : opt_cert)
| OC_Trans (mid : tree) (c1 c2 : opt_cert)
| OC_OptStep
| OC_Rule7
| OC_Rule8
| OC_Rule9
| OC_Rule10
| OC_Rule11
| OC_CongS    (ca cb : opt_cert)
| OC_CongB    (cf cg : opt_cert)
| OC_CongTri  (cb cc : opt_cert)
| OC_CongTriK (cb cc1 : opt_cert).

Fixpoint check_opt_cert (c : opt_cert) (t1 t2 : tree) : bool :=
  match c with
  | OC_Refl => tree_eqb t1 t2
  | OC_Sym c1 => check_opt_cert c1 t2 t1
  | OC_Trans mid c1 c2 => andb (check_opt_cert c1 t1 mid) (check_opt_cert c2 mid t2)
  | OC_OptStep => tree_eqb (opt_step t1) t2
  | OC_Rule7 =>
      match t1 with
      | Fork (Stem (Fork Leaf (Fork (Fork a _) _))) (Fork Leaf Leaf) =>
          tree_eqb (Fork Leaf a) t2
      | _ => false
      end
  | OC_Rule8 =>
      match t1 with
      | Fork (Stem (Fork Leaf f)) r =>
          andb (tree_eqb r id_22000) (tree_eqb f t2)
      | _ => false
      end
  | OC_Rule9 =>
      match t1 with
      | Fork (Stem (Fork Leaf (Fork Leaf y))) g =>
          andb (is_provably_total_b g) (tree_eqb (Fork Leaf y) t2)
      | _ => false
      end
  | OC_Rule10 =>
      match t1 with
      | Fork (Stem (Stem Leaf)) g =>
          andb (is_provably_total_b g) (tree_eqb id_22000 t2)
      | _ => false
      end
  | OC_Rule11 =>
      match t1 with
      | Fork (Stem (Fork Leaf (Fork (Stem (Fork Leaf f)) g))) h =>
          tree_eqb (compose_tree f (compose_tree g h)) t2
      | _ => false
      end
  | OC_CongS ca cb =>
      match t1, t2 with
      | Fork (Stem a) b, Fork (Stem a') b' =>
          andb (check_opt_cert ca a a') (check_opt_cert cb b b')
      | _, _ => false
      end
  | OC_CongB cf cg =>
      match t1, t2 with
      | Fork (Stem (Fork Leaf f)) g, Fork (Stem (Fork Leaf f')) g' =>
          andb (check_opt_cert cf f f') (check_opt_cert cg g g')
      | _, _ => false
      end
  | OC_CongTri cb cc =>
      match t1, t2 with
      | Fork (Fork a b) c, Fork (Fork a' b') c' =>
          andb (tree_eqb a a') (andb (check_opt_cert cb b b') (check_opt_cert cc c c'))
      | _, _ => false
      end
  | OC_CongTriK cb cc1 =>
      match t1, t2 with
      | Fork (Fork a b) (Fork Leaf c1), Fork (Fork a' b') (Fork Leaf c1') =>
          andb (tree_eqb a a') (andb (check_opt_cert cb b b') (check_opt_cert cc1 c1 c1'))
      | _, _ => false
      end
  end.

Lemma check_opt_cert_SafeCong : forall c t1 t2,
  check_opt_cert c t1 t2 = true -> SafeCong t1 t2.
Proof.
  induction c; intros t1 t2 H; cbn [check_opt_cert] in H.
  - apply tree_eqb_true_iff in H; subst; apply SC_Refl.
  - apply SC_Sym; apply IHc; exact H.
  - apply andb_true_iff in H as [H1 H2].
    eapply SC_Trans; [ apply IHc1; exact H1 | apply IHc2; exact H2 ].
  - apply tree_eqb_true_iff in H; subst; apply SC_OptStep.
  - destruct t1 as [ | | l r ]; try discriminate.
    destruct l as [ | sl | ]; try discriminate.
    destruct sl as [ | | sll slr ]; try discriminate.
    destruct sll; try discriminate.
    destruct slr as [ | | fl fr ]; try discriminate.
    destruct fl as [ | | a b ]; try discriminate.
    destruct r as [ | | rl rr ]; try discriminate.
    destruct rl; try discriminate.
    destruct rr; try discriminate.
    apply tree_eqb_true_iff in H; subst; apply SC_Rule7.
  - destruct t1 as [ | | l r ]; try discriminate.
    destruct l as [ | sl | ]; try discriminate.
    destruct sl as [ | | sll slr ]; try discriminate.
    destruct sll; try discriminate.
    apply andb_true_iff in H as [Hr Hf].
    apply tree_eqb_true_iff in Hr; apply tree_eqb_true_iff in Hf; subst.
    apply SC_Rule8.
  - destruct t1 as [ | | l r ]; try discriminate.
    destruct l as [ | sl | ]; try discriminate.
    destruct sl as [ | | sll slr ]; try discriminate.
    destruct sll; try discriminate.
    destruct slr as [ | | fl fr ]; try discriminate.
    destruct fl; try discriminate.
    apply andb_true_iff in H as [Htot Ht2].
    apply tree_eqb_true_iff in Ht2; subst.
    apply SC_Rule9; apply is_provably_total_b_sound; exact Htot.
  - destruct t1 as [ | | l r ]; try discriminate.
    destruct l as [ | sl | ]; try discriminate.
    destruct sl as [ | ssl | ]; try discriminate.
    destruct ssl; try discriminate.
    apply andb_true_iff in H as [Htot Ht2].
    apply tree_eqb_true_iff in Ht2; subst.
    apply SC_Rule10; apply is_provably_total_b_sound; exact Htot.
  - destruct t1 as [ | | l r ]; try discriminate.
    destruct l as [ | sl | ]; try discriminate.
    destruct sl as [ | | sll slr ]; try discriminate.
    destruct sll; try discriminate.
    destruct slr as [ | | fl fr ]; try discriminate.
    destruct fl as [ | sfl | ]; try discriminate.
    destruct sfl as [ | | sfll sflr ]; try discriminate.
    destruct sfll; try discriminate.
    apply tree_eqb_true_iff in H; subst.
    apply SC_Rule11.
  - destruct t1 as [ | | l1 r1 ]; try discriminate.
    destruct l1 as [ | a | ]; try discriminate.
    destruct t2 as [ | | l2 r2 ]; try discriminate.
    destruct l2 as [ | a' | ]; try discriminate.
    apply andb_true_iff in H as [H1 H2].
    apply SC_CongS; [ apply IHc1; exact H1 | apply IHc2; exact H2 ].
  - destruct t1 as [ | | l1 r1 ]; try discriminate.
    destruct l1 as [ | sl1 | ]; try discriminate.
    destruct sl1 as [ | | sll1 f ]; try discriminate.
    destruct sll1; try discriminate.
    destruct t2 as [ | | l2 r2 ]; try discriminate.
    destruct l2 as [ | sl2 | ]; try discriminate.
    destruct sl2 as [ | | sll2 f' ]; try discriminate.
    destruct sll2; try discriminate.
    apply andb_true_iff in H as [H1 H2].
    apply SC_CongB; [ apply IHc1; exact H1 | apply IHc2; exact H2 ].
  - destruct t1 as [ | | l1 c ]; try discriminate.
    destruct l1 as [ | | a b ]; try discriminate.
    destruct t2 as [ | | l2 c' ]; try discriminate.
    destruct l2 as [ | | a' b' ]; try discriminate.
    apply andb_true_iff in H as [Ha Hbc].
    apply andb_true_iff in Hbc as [Hb Hc].
    apply tree_eqb_true_iff in Ha; subst.
    apply SC_CongTri; [ apply IHc1; exact Hb | apply IHc2; exact Hc ].
  - destruct t1 as [ | | l1 r1 ]; try discriminate.
    destruct l1 as [ | | a b ]; try discriminate.
    destruct r1 as [ | | rl1 k1 ]; try discriminate.
    destruct rl1; try discriminate.
    destruct t2 as [ | | l2 r2 ]; try discriminate.
    destruct l2 as [ | | a' b' ]; try discriminate.
    destruct r2 as [ | | rl2 k1' ]; try discriminate.
    destruct rl2; try discriminate.
    apply andb_true_iff in H as [Ha Hbc].
    apply andb_true_iff in Hbc as [Hb Hc].
    apply tree_eqb_true_iff in Ha; subst.
    apply SC_CongTriK; [ apply IHc1; exact Hb | apply IHc2; exact Hc ].
Qed.

Theorem check_opt_cert_sound : forall c t1 t2,
  check_opt_cert c t1 t2 = true -> ext_equiv t1 t2.
Proof.
  intros c t1 t2 H.
  apply safe_cong_ext_equiv.
  eapply check_opt_cert_SafeCong; exact H.
Qed.
