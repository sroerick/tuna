(* IntensionalAnalysis.v — Axiom-Free Verification of Tuna's Intensional
 * Program Analysis Suite (`scripts/dialect/intensional-analyze.sabra`):
 *
 *   1. Primitive-Free Purity (`is_prim_free` / `NoPrimGate`):
 *      Statically certifies an opaque combinator tree contains zero primitive
 *      gate heads (`Stem^4 Leaf`), guaranteeing pure side-effect-free execution.
 *
 *   2. Pure `S`-Free Triage-K Class (`is_pure_tk` -> `EvalCostNoS`):
 *      Statically certifies that a function `f` (such as `K`, `first`, `is-leaf`,
 *      `id_22000`, `and`, `or`, `xor`, `mux`, `maj`) executes strictly inside
 *      `EvalCostNoS` on EVERY input tree `a` (even adversarial inputs containing
 *      `S I I`!) — proving BOTH linear output size `tsize v <= tsize f + tsize a`
 *      AND `k < 2 ^ (tsize f + tsize a)`!
 *
 *   3. Exact Constant-Time Step Analyzer (`exact_const_steps`):
 *      Certifies that a combinator `t` executes in the EXACT SAME number `k`
 *      of `v0` steps across EVERY input tree `x` (zero timing variance!).
 *      Distinguishes truly constant-time functions (`id_22000` = exact 1,
 *      `id_21100` = exact 2, `B id_22000 id_21100` = exact 5) from variable-time
 *      bounded functions (`first` takes 1 step on Leaf vs 2 steps on Fork).
 *
 *   4. Intensional Partial Evaluator / Specializer (`specialize_step`):
 *      Statically inspects an opaque function `f` and argument `a` to
 *      synthesize a residual tree `r` with axiom-free soundness
 *      `specialize_step f a = Some r -> Eval f a r` and curried equivalence! *)

From Stdlib Require Import Arith Bool PeanoNat Lia Wf_nat.
From TunaProofs Require Import TreeCalc ParaTotal CostEquiv Superopt Complexity Intensional StepBounds.

(* ========================================================================
 * 1. Primitive-Free Purity Analysis (`is_prim_free`)
 * ======================================================================== *)

Definition prim_gate_head : tree := Stem (Stem (Stem (Stem Leaf))).

Inductive NoPrimGate : tree -> Prop :=
| NPG_Leaf : NoPrimGate Leaf
| NPG_Stem : forall a,
    Stem a <> prim_gate_head ->
    NoPrimGate a ->
    NoPrimGate (Stem a)
| NPG_Fork : forall l r,
    NoPrimGate l -> NoPrimGate r ->
    NoPrimGate (Fork l r).

Fixpoint is_prim_free (t : tree) : bool :=
  match t with
  | Leaf => true
  | Stem a =>
      if tree_eqb (Stem a) prim_gate_head then false
      else is_prim_free a
  | Fork l r => andb (is_prim_free l) (is_prim_free r)
  end.

Theorem is_prim_free_sound : forall t,
  is_prim_free t = true -> NoPrimGate t.
Proof.
  induction t as [ | a IHa | l IHl r IHr ]; intro H; cbn [is_prim_free] in H.
  - apply NPG_Leaf.
  - destruct (tree_eqb (Stem a) prim_gate_head) eqn:E; try discriminate.
    apply NPG_Stem.
    + intro Heq. rewrite Heq in E.
      assert (Ht : tree_eqb prim_gate_head prim_gate_head = true)
        by (apply tree_eqb_true_iff; reflexivity).
      rewrite Ht in E; discriminate.
    + apply IHa; exact H.
  - apply andb_true_iff in H as [Hl Hr].
    apply NPG_Fork; [ apply IHl; exact Hl | apply IHr; exact Hr ].
Qed.

(* ========================================================================
 * 2. Pure `S`-Free Triage-K Class (`is_pure_tk`)
 *    Holds even on ARBITRARY adversarial inputs `a` containing `S I I`!
 * ======================================================================== *)

Fixpoint is_pure_tk (t : tree) : bool :=
  match t with
  | Leaf => true
  | Stem _ => true
  | Fork Leaf _ => true
  | Fork (Stem _) _ => false
  | Fork (Fork _ b) c =>
      andb (is_pure_tk b)
        (match c with
         | Leaf => true
         | Stem Leaf => true
         | Fork Leaf c1 => is_pure_tk c1
         | _ => false
         end)
  end.

Theorem is_pure_tk_eval_no_s : forall f a,
  is_pure_tk f = true ->
  exists k v, EvalCostNoS f a k v.
Proof.
  intro f.
  induction f as [f IH] using (well_founded_induction (Wf_nat.well_founded_ltof tree tree_size)).
  unfold Wf_nat.ltof in IH.
  intros a H.
  destruct f as [ | u | l r ]; simpl in H.
  - exists 0, (Stem a). apply NS_Leaf.
  - exists 0, (Fork u a). apply NS_Stem.
  - destruct l as [ | sl | t_a t_b ]; try discriminate.
    + exists 1, r. apply NS_K.
    + apply andb_true_iff in H as [Hb Hc].
      destruct a as [ | au | au av ].
      * exists 1, t_a. apply NS_Tri_Leaf.
      * destruct (IH t_b ltac:(simpl; lia) au Hb) as [kb [vb Hvb]].
        exists (1 + kb), vb. apply NS_Tri_Stem; exact Hvb.
      * destruct r as [ | sr | rl rr ]; try discriminate.
        -- exists 1, (Fork au av).
           replace 1 with (1 + 0 + 0) by lia.
           eapply NS_Tri_Fork; [ apply NS_Leaf | apply NS_Stem ].
        -- destruct sr; try discriminate.
           exists 2, au.
           replace 2 with (1 + 0 + 1) by lia.
           eapply NS_Tri_Fork; [ apply NS_Stem | apply NS_K ].
        -- destruct rl; try discriminate.
           destruct (IH rr ltac:(simpl; lia) av Hc) as [kc [vc Hvc]].
           exists (1 + 1 + kc), vc.
           eapply NS_Tri_Fork; [ apply NS_K | exact Hvc ].
Qed.

Theorem is_pure_tk_bounds : forall f a k v,
  is_pure_tk f = true ->
  EvalCost f a k v ->
  tsize v <= tsize f + tsize a /\ k < 2 ^ (tsize f + tsize a).
Proof.
  intros f a k v Htk Hev.
  destruct (is_pure_tk_eval_no_s f a Htk) as [k' [v' Hns]].
  pose proof (EvalCostNoS_implies_EvalCost _ _ _ _ Hns) as Hec'.
  pose proof (EvalCost_det _ _ _ _ _ _ Hev Hec') as [<- <-].
  split.
  - eapply no_s_size_bound; exact Hns.
  - eapply no_s_step_bound; exact Hns.
Qed.

Theorem is_pure_tk_examples :
  is_pure_tk id_22000 = true /\
  is_pure_tk std_first = true /\
  is_pure_tk std_is_leaf = true /\
  is_pure_tk (Fork (Fork (Stem Leaf) (Fork Leaf Leaf)) Leaf) = true.
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================
 * 3. Exact Constant-Time Step Analyzer (`exact_const_steps`)
 *    Certifies ZERO timing variance: EVERY input `x` takes EXACTLY `k` steps!
 * ======================================================================== *)

Definition ExactConstTime (f : tree) (k : nat) : Prop :=
  forall x, exists v, EvalCost f x k v.

Fixpoint exact_const_steps (t : tree) : option nat :=
  match t with
  | Leaf => Some 0
  | Stem _ => Some 0
  | Fork Leaf _ => Some 1
  | Fork (Stem (Stem Leaf)) Leaf => Some 2
  | Fork (Stem (Fork Leaf f)) g =>
      match exact_const_steps f, exact_const_steps g with
      | Some bf, Some bg => Some (2 + bg + bf)
      | _, _ => None
      end
  | Fork (Fork _ b) c =>
      match exact_const_steps b with
      | Some 0 =>
          match c with
          | Leaf => Some 1
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

Theorem exact_const_steps_sound : forall t k,
  exact_const_steps t = Some k -> ExactConstTime t k.
Proof.
  intro t.
  induction t as [t IH] using (well_founded_induction (Wf_nat.well_founded_ltof tree tree_size)).
  unfold Wf_nat.ltof in IH.
  intros k H.
  destruct t as [ | a | l r ]; simpl in H.
  - inversion H; subst. intro x. exists (Stem x). apply EC_Leaf.
  - inversion H; subst. intro x. exists (Fork a x). apply EC_Stem.
  - destruct l as [ | sl | a b ].
    + inversion H; subst. intro x. exists r. apply EC_K.
    + destruct sl as [ | ssl | sll f ]; try discriminate.
      * destruct ssl; try discriminate. destruct r; try discriminate.
        inversion H; subst. intro x. exists x. apply bound_id_21100_exact.
      * destruct sll; try discriminate.
        destruct (exact_const_steps f) as [bf | ] eqn:Ef; try discriminate.
        destruct (exact_const_steps r) as [bg | ] eqn:Er; try discriminate.
        inversion H; subst.
        pose proof (IH f ltac:(simpl; lia) bf Ef) as Hf.
        pose proof (IH r ltac:(simpl; lia) bg Er) as Hg.
        intro x.
        destruct (Hg x) as [y Hy].
        destruct (Hf y) as [v Hv].
        exists v.
        replace (S (S (bg + bf))) with (1 + 1 + bg + bf) by lia.
        eapply EC_S; [ apply EC_K | exact Hy | exact Hv ].
    + destruct (exact_const_steps b) as [ [ | bb ] | ] eqn:Eb; try discriminate.
      destruct r; try discriminate.
      inversion H; subst.
      pose proof (IH b ltac:(simpl; lia) 0 Eb) as Hb.
      intro x. destruct x as [ | u | u v ].
      * exists a. apply EC_Tri_Leaf.
      * destruct (Hb u) as [v Hv]. exists v.
        replace 1 with (1 + 0) by lia. apply EC_Tri_Stem; exact Hv.
      * exists (Fork u v).
        replace 1 with (1 + 0 + 0) by lia.
        eapply EC_Tri_Fork; [ apply EC_Leaf | apply EC_Stem ].
Qed.

Theorem exact_const_steps_implies_uniform_bound : forall t k,
  exact_const_steps t = Some k -> UniformBound t k.
Proof.
  intros t k H x.
  destruct (exact_const_steps_sound t k H x) as [v Hv].
  exists k, v. split; [ lia | exact Hv ].
Qed.

Theorem exact_const_steps_examples :
  exact_const_steps id_22000 = Some 1 /\
  exact_const_steps id_21100 = Some 2 /\
  exact_const_steps (compose_tree id_22000 id_21100) = Some 5 /\
  exact_const_steps std_first = None.
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================
 * 4. Certified Intensional Partial Evaluator / Specializer (`specialize_step`)
 * ======================================================================== *)

Fixpoint specialize_step (f a : tree) : option tree :=
  match f with
  | Leaf => Some (Stem a)
  | Stem u => Some (Fork u a)
  | Fork Leaf y => Some y
  | Fork (Stem (Stem Leaf)) Leaf => Some a
  | Fork (Stem (Fork Leaf f1)) g =>
      match g with
      | Fork Leaf y => specialize_step f1 y
      | Fork (Fork Leaf Leaf) Leaf => specialize_step f1 a
      | _ => None
      end
  | Fork (Fork u b) c =>
      match a with
      | Leaf => Some u
      | Stem x => specialize_step b x
      | Fork x y =>
          match c with
          | Leaf => Some (Fork x y)
          | Stem Leaf => Some x
          | Fork Leaf c1 => specialize_step c1 y
          | _ => None
          end
      end
  | _ => None
  end.

Theorem specialize_step_sound : forall f a r,
  specialize_step f a = Some r -> Eval f a r.
Proof.
  intro f.
  induction f as [f IH] using (well_founded_induction (Wf_nat.well_founded_ltof tree tree_size)).
  unfold Wf_nat.ltof in IH.
  intros a r H.
  destruct f as [ | u | l cr ]; simpl in H.
  - inversion H; subst. apply E_Leaf.
  - inversion H; subst. apply E_Stem.
  - destruct l as [ | sl | u b ].
    + inversion H; subst. apply E_K.
    + destruct sl as [ | ssl | sll f1 ]; try discriminate.
      * destruct ssl; try discriminate. destruct cr; try discriminate.
        inversion H; subst. apply eval_id_21100.
      * destruct sll; try discriminate.
        destruct cr as [ | | cl cr2 ]; try discriminate.
        destruct cl as [ | | cll clr ]; try discriminate.
        -- eapply E_S; [ apply E_K | apply E_K | apply (IH f1 ltac:(simpl; lia) cr2 r H) ].
        -- destruct cll; try discriminate. destruct clr; try discriminate.
           destruct cr2; try discriminate.
           eapply E_S; [ apply E_K | apply eval_id_22000 | apply (IH f1 ltac:(simpl; lia) a r H) ].
    + destruct a as [ | x | x y ].
      * inversion H; subst. apply E_Tri_Leaf.
      * apply E_Tri_Stem. apply (IH b ltac:(simpl; lia) x r H).
      * destruct cr as [ | sr | rl rr ]; try discriminate.
        -- inversion H; subst. eapply E_Tri_Fork; [ apply E_Leaf | apply E_Stem ].
        -- destruct sr; try discriminate.
           inversion H; subst. eapply E_Tri_Fork; [ apply E_Stem | apply E_K ].
        -- destruct rl; try discriminate.
           eapply E_Tri_Fork; [ apply E_K | apply (IH rr ltac:(simpl; lia) y r H) ].
Qed.

Theorem specialize_curried_equiv : forall f a r b v,
  specialize_step f a = Some r ->
  (Eval r b v <-> exists r0, Eval f a r0 /\ Eval r0 b v).
Proof.
  intros f a r b v Hspec.
  pose proof (specialize_step_sound f a r Hspec) as Hev.
  split.
  - intro H. exists r. split; assumption.
  - intros [r0 [Hr0 Hv]].
    pose proof (Eval_det _ _ _ _ Hr0 Hev); subst.
    exact Hv.
Qed.
