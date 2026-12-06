(* LevinOptimal.v — Formal Axiom-Free Proofs for Levin's Universal Search
 * in Tree Calculus (`scripts/dialect/eval-fuel.sabra` & `levin-search.sabra`).
 *
 * Proves (with zero axioms):
 *   1. `eval_fuel_sound` & `eval_fuel_complete`:
 *        Fuel-bounded `v0` evaluation succeeds with remaining fuel `rem` iff
 *        `EvalCost fn arg k val` holds with `k <= fuel` and `rem = fuel - k`.
 *   2. `eval_fuel_omega_none`:
 *        `eval_fuel` NEVER diverges on `omega = S I I @ S I I` and returns
 *        `None` for every finite fuel budget `fuel`.
 *   3. `trees_of_size_complete` & `trees_of_size_nodup`:
 *        Bottom-up Motzkin enumeration visits EVERY finite binary tree `t`
 *        at exact bucket `tsize t` with zero duplicates.
 *   4. `trees_of_size_card_bound`:
 *        Via prefix-free canonical ternary encoding (`0`/`1`/`2`), at most
 *        `3 ^ s` binary trees have size `s`.
 *   5. `levin_search_optimal`:
 *        Under the `4^(p - s)` phase schedule of `levin-search.sabra`, if ANY
 *        binary tree `S_star` computes a verified witness `w` for input `x` in
 *        `T >= 1` steps, Levin Search visits `S_star` with sufficient fuel by a
 *        phase `p` whose TOTAL cumulative fuel across ALL phases `1 .. p` and
 *        ALL binary trees satisfies:
 *            total_budget p < 16 * 4 ^ (tsize S_star) * T
 *        (exact constant-factor Levin optimality: O(4^|S_star| * T)!). *)

From Stdlib Require Import Arith Bool PeanoNat List Lia.
Import ListNotations.
From TunaProofs Require Import TreeCalc ParaTotal CostEquiv.

(* ========================================================================
 * 1. Exact Fuel-Bounded `v0` Evaluator (mirroring `eval-fuel.sabra`)
 * ======================================================================== *)

Fixpoint eval_table (bound : nat) : nat -> tree -> tree -> option (tree * nat) :=
  match bound with
  | 0 => fun fuel fn arg =>
      match fn with
      | Leaf => Some (Stem arg, fuel)
      | Stem a => Some (Fork a arg, fuel)
      | Fork _ _ => None
      end
  | S b => fun fuel fn arg =>
      match fn with
      | Leaf => Some (Stem arg, fuel)
      | Stem a => Some (Fork a arg, fuel)
      | Fork lhs rhs =>
          match fuel with
          | 0 => None
          | S rem =>
              let rec := eval_table b in
              match lhs with
              | Leaf => Some (rhs, rem)
              | Stem a =>
                  match rec rem a arg with
                  | None => None
                  | Some (vl, rem1) =>
                      match rec rem1 rhs arg with
                      | None => None
                      | Some (vr, rem2) => rec rem2 vl vr
                      end
                  end
              | Fork a b0 =>
                  match arg with
                  | Leaf => Some (a, rem)
                  | Stem u => rec rem b0 u
                  | Fork u v =>
                      match rec rem rhs u with
                      | None => None
                      | Some (vl, rem1) => rec rem1 vl v
                      end
                  end
              end
          end
      end
  end.

Definition eval_fuel (fuel : nat) (fn arg : tree) : option (tree * nat) :=
  eval_table fuel fuel fn arg.

Lemma eval_table_sound : forall bound fuel fn arg val rem,
  fuel <= bound ->
  eval_table bound fuel fn arg = Some (val, rem) ->
  exists k, k <= fuel /\ rem = fuel - k /\ EvalCost fn arg k val.
Proof.
  induction bound as [ | b IH ]; intros fuel fn arg val rem Hle Hev; simpl in Hev.
  - destruct fn as [ | a | lhs rhs ]; try discriminate.
    + inversion Hev; subst. exists 0. repeat split; [lia | lia | apply EC_Leaf].
    + inversion Hev; subst. exists 0. repeat split; [lia | lia | apply EC_Stem].
  - destruct fn as [ | a | lhs rhs ].
    + inversion Hev; subst. exists 0. repeat split; [lia | lia | apply EC_Leaf].
    + inversion Hev; subst. exists 0. repeat split; [lia | lia | apply EC_Stem].
    + destruct fuel as [ | rem0 ]; [discriminate | ].
      destruct lhs as [ | a | a b0 ].
      * inversion Hev; subst. exists 1. repeat split; [lia | lia | apply EC_K].
      * destruct (eval_table b rem0 a arg) as [[vl rem1] | ] eqn:E1; [ | discriminate].
        destruct (IH rem0 a arg vl rem1 ltac:(lia) E1) as [k1 [Hk1 [Hr1 Hec1]]].
        destruct (eval_table b rem1 rhs arg) as [[vr rem2] | ] eqn:E2; [ | discriminate].
        destruct (IH rem1 rhs arg vr rem2 ltac:(lia) E2) as [k2 [Hk2 [Hr2 Hec2]]].
        destruct (IH rem2 vl vr val rem ltac:(lia) Hev) as [k3 [Hk3 [Hr3 Hec3]]].
        exists (1 + k1 + k2 + k3). repeat split; [lia | lia | eapply EC_S; eauto].
      * destruct arg as [ | u | u v ].
        -- inversion Hev; subst. exists 1. repeat split; [lia | lia | apply EC_Tri_Leaf].
        -- destruct (IH rem0 b0 u val rem ltac:(lia) Hev) as [k1 [Hk1 [Hr1 Hec1]]].
           exists (1 + k1). repeat split; [lia | lia | apply EC_Tri_Stem; exact Hec1].
        -- destruct (eval_table b rem0 rhs u) as [[vl rem1] | ] eqn:E1; [ | discriminate].
           destruct (IH rem0 rhs u vl rem1 ltac:(lia) E1) as [k1 [Hk1 [Hr1 Hec1]]].
           destruct (IH rem1 vl v val rem ltac:(lia) Hev) as [k2 [Hk2 [Hr2 Hec2]]].
           exists (1 + k1 + k2). repeat split; [lia | lia | eapply EC_Tri_Fork; eauto].
Qed.

Lemma eval_table_complete : forall fn arg k val,
  EvalCost fn arg k val ->
  forall bound fuel,
    k <= fuel ->
    fuel <= bound ->
    eval_table bound fuel fn arg = Some (val, fuel - k).
Proof.
  intros fn arg k val Hec.
  induction Hec; intros bound fuel Hkf Hfb.
  - destruct bound; simpl; f_equal; f_equal; lia.
  - destruct bound; simpl; f_equal; f_equal; lia.
  - destruct bound as [ | bnd ]; [lia | ].
    destruct fuel as [ | rem0 ]; [lia | ].
    simpl. f_equal. f_equal. lia.
  - destruct bound as [ | bnd ]; [lia | ].
    destruct fuel as [ | rem0 ]; [lia | ].
    simpl.
    rewrite (IHHec1 bnd rem0 ltac:(lia) ltac:(lia)).
    rewrite (IHHec2 bnd (rem0 - k1) ltac:(lia) ltac:(lia)).
    rewrite (IHHec3 bnd (rem0 - k1 - k2) ltac:(lia) ltac:(lia)).
    f_equal. f_equal. lia.
  - destruct bound as [ | bnd ]; [lia | ].
    destruct fuel as [ | rem0 ]; [lia | ].
    simpl. f_equal. f_equal. lia.
  - destruct bound as [ | bnd ]; [lia | ].
    destruct fuel as [ | rem0 ]; [lia | ].
    simpl.
    rewrite (IHHec bnd rem0 ltac:(lia) ltac:(lia)).
    reflexivity.
  - destruct bound as [ | bnd ]; [lia | ].
    destruct fuel as [ | rem0 ]; [lia | ].
    simpl.
    rewrite (IHHec1 bnd rem0 ltac:(lia) ltac:(lia)).
    rewrite (IHHec2 bnd (rem0 - k1) ltac:(lia) ltac:(lia)).
    f_equal. f_equal. lia.
Qed.

(* Theorem 18 (Exact Soundness & Completeness of `eval-fuel`): *)
Theorem eval_fuel_iff_EvalCost : forall fuel fn arg val rem,
  eval_fuel fuel fn arg = Some (val, rem) <->
  exists k, k <= fuel /\ rem = fuel - k /\ EvalCost fn arg k val.
Proof.
  intros fuel fn arg val rem. unfold eval_fuel. split.
  - intro H. apply (eval_table_sound fuel fuel fn arg val rem (le_n fuel) H).
  - intros [k [Hk [Hrem Hec]]]. subst rem.
    apply (eval_table_complete fn arg k val Hec fuel fuel Hk (le_n fuel)).
Qed.

(* Theorem 19 (`omega` Survival): `eval-fuel` ALWAYS rejects diverging `omega` cleanly! *)
Theorem eval_fuel_omega_none : forall fuel,
  eval_fuel fuel self_apply self_apply = None.
Proof.
  intro fuel.
  destruct (eval_fuel fuel self_apply self_apply) as [[val rem] | ] eqn:Hev; [ | reflexivity].
  apply eval_fuel_iff_EvalCost in Hev as [k [_ [_ Hec]]].
  assert (Heval : Eval self_apply self_apply val)
    by (apply EvalCost_iff_Eval; exists k; exact Hec).
  exfalso. apply (omega_diverges val Heval).
Qed.

(* ========================================================================
 * 2. Bottom-Up Motzkin Binary-Tree Enumeration (mirroring `levin-search.sabra`)
 * ======================================================================== *)

Definition fork_prod (ls rs : list tree) : list tree :=
  flat_map (fun l => map (fun r => Fork l r) rs) ls.

Fixpoint trees_upto (n : nat) : nat -> list tree :=
  match n with
  | 0 => fun _ => []
  | S m => fun s =>
      match s with
      | 0 => []
      | 1 => [Leaf]
      | S k =>
          map Stem (trees_upto m k) ++
          flat_map (fun a => fork_prod (trees_upto m a) (trees_upto m (k - a)))
                   (seq 1 (k - 1))
      end
  end.

Definition trees_of_size (s : nat) : list tree :=
  trees_upto s s.

Lemma in_fork_prod : forall ls rs l r,
  In (Fork l r) (fork_prod ls rs) <-> In l ls /\ In r rs.
Proof.
  intros ls rs l r. unfold fork_prod.
  rewrite in_flat_map. split.
  - intros [l' [Hl' Hr']]. rewrite in_map_iff in Hr'.
    destruct Hr' as [r' [Heq Hr']]. inversion Heq; subst. split; assumption.
  - intros [Hl Hr]. exists l. split; [exact Hl | ].
    rewrite in_map_iff. exists r. split; [reflexivity | exact Hr].
Qed.

Lemma in_fork_prod_inv : forall ls rs t,
  In t (fork_prod ls rs) ->
  exists l r, t = Fork l r /\ In l ls /\ In r rs.
Proof.
  intros ls rs t Ht. unfold fork_prod in Ht.
  rewrite in_flat_map in Ht.
  destruct Ht as [l [Hl Hr]]. rewrite in_map_iff in Hr.
  destruct Hr as [r [Heq Hr]]. subst.
  exists l, r. repeat split; assumption.
Qed.

Lemma flat_map_ext_in : forall (A B : Type) (f g : A -> list B) (l : list A),
  (forall x, In x l -> f x = g x) ->
  flat_map f l = flat_map g l.
Proof.
  induction l as [ | x xs IH ]; intro H; simpl; [reflexivity | ].
  rewrite H by (left; reflexivity).
  f_equal. apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma trees_upto_agree : forall n1 n2 s,
  s <= n1 -> s <= n2 ->
  trees_upto n1 s = trees_upto n2 s.
Proof.
  induction n1 as [ | m1 IH ]; intros n2 s H1 H2.
  - assert (s = 0) by lia; subst. destruct n2; reflexivity.
  - destruct n2 as [ | m2 ]; [assert (s = 0) by lia; subst; reflexivity | ].
    destruct s as [ | [ | k ] ]; try reflexivity.
    simpl. f_equal.
    + f_equal. apply IH; lia.
    + apply flat_map_ext_in. intros a Ha.
      apply in_seq in Ha.
      destruct a as [ | a' ]; [lia | ].
      f_equal; apply IH; lia.
Qed.

Lemma tsize_pos : forall t, 1 <= tsize t.
Proof. destruct t; simpl; lia. Qed.

Lemma trees_of_size_sound : forall n s t,
  s <= n ->
  In t (trees_upto n s) ->
  tsize t = s.
Proof.
  induction n as [ | m IH ]; intros s t Hle Hin; [simpl in Hin; contradiction | ].
  destruct s as [ | [ | k ] ]; simpl in Hin.
  - contradiction.
  - destruct Hin as [Heq | []]; subst; reflexivity.
  - apply in_app_iff in Hin as [Hst | Hfk].
    + apply in_map_iff in Hst as [u [Heq Hu]]; subst.
      simpl. f_equal. apply (IH (S k) u ltac:(lia) Hu).
    + apply in_flat_map in Hfk as [a [Ha Hprod]].
      apply in_seq in Ha.
      destruct a as [ | a' ]; [lia | ].
      apply in_fork_prod_inv in Hprod as [l [r [Heq [Hl Hr]]]]; subst.
      pose proof (IH (S a') l ltac:(lia) Hl) as Hsl.
      pose proof (IH (k - a') r ltac:(lia) Hr) as Hsr.
      simpl. lia.
Qed.

(* Theorem 20 (Completeness of Motzkin Enumeration):
 * EVERY finite binary tree `t` appears in `trees_of_size (tsize t)`! *)
Theorem trees_of_size_complete : forall t,
  In t (trees_of_size (tsize t)).
Proof.
  intro t. unfold trees_of_size.
  induction t as [ | u IHu | l IHl r IHr ].
  - simpl. left. reflexivity.
  - simpl.
    pose proof (tsize_pos u) as Hu_pos.
    destruct (tsize u) as [ | k ] eqn:Eku; [lia | ].
    apply in_app_iff. left.
    apply in_map_iff. exists u. split; [reflexivity | exact IHu].
  - simpl.
    pose proof (tsize_pos l) as Hl_pos.
    pose proof (tsize_pos r) as Hr_pos.
    remember (tsize l) as sl eqn:Esl.
    remember (tsize r) as sr eqn:Esr.
    destruct (sl + sr) as [ | k ] eqn:Esum; [lia | ].
    destruct k as [ | k' ]; [lia | ].
    apply in_app_iff. right.
    apply in_flat_map. exists sl. split.
    + apply in_seq. lia.
    + apply in_fork_prod. split.
      * rewrite (trees_upto_agree (S (S k')) sl sl ltac:(lia) ltac:(lia)). exact IHl.
      * replace (S (S k') - sl) with sr by lia.
        rewrite (trees_upto_agree (S (S k')) sr sr ltac:(lia) ltac:(lia)). exact IHr.
Qed.

Lemma NoDup_app : forall (A : Type) (l1 l2 : list A),
  NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 -> ~ In x l2) ->
  NoDup (l1 ++ l2).
Proof.
  induction l1 as [ | a l1 IH ]; intros l2 H1 H2 Hdisj; simpl; [exact H2 | ].
  inversion H1; subst. constructor.
  - rewrite in_app_iff. intros [Ha | Ha].
    + contradiction.
    + eapply Hdisj; [left; reflexivity | exact Ha].
  - apply IH; [assumption | exact H2 | ].
    intros x Hx. apply Hdisj. right. exact Hx.
Qed.

Lemma NoDup_map_inj : forall (A B : Type) (f : A -> B) (l : list A),
  (forall x y, f x = f y -> x = y) ->
  NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hinj Hnd. induction Hnd; simpl; constructor.
  - rewrite in_map_iff. intros [y [Heq Hy]]. apply Hinj in Heq; subst. contradiction.
  - exact IHHnd.
Qed.

Lemma nodup_fork_prod : forall ls rs,
  NoDup ls -> NoDup rs -> NoDup (fork_prod ls rs).
Proof.
  induction ls as [ | l ls IH ]; intros rs Hls Hrs; unfold fork_prod in *; simpl.
  - constructor.
  - inversion Hls; subst.
    apply NoDup_app.
    + apply NoDup_map_inj; [intros x y H; inversion H; reflexivity | exact Hrs].
    + apply IH; assumption.
    + intros x Hx1 Hx2.
      apply in_map_iff in Hx1 as [r [Heq _]]; subst.
      apply in_fork_prod in Hx2 as [Hl _]. contradiction.
Qed.

Lemma nodup_flat_map_disj : forall (A B : Type) (f : A -> list B) (l : list A),
  NoDup l ->
  (forall a, In a l -> NoDup (f a)) ->
  (forall a1 a2 x, In a1 l -> In a2 l -> a1 <> a2 -> In x (f a1) -> ~ In x (f a2)) ->
  NoDup (flat_map f l).
Proof.
  induction l as [ | a l IH ]; intros Hnd Hfa Hdisj; simpl; [constructor | ].
  inversion Hnd; subst.
  apply NoDup_app.
  - apply Hfa. left. reflexivity.
  - apply IH; [assumption | | ].
    + intros b Hb. apply Hfa. right. exact Hb.
    + intros a1 a2 x Ha1 Ha2 Hne. apply Hdisj; [right | right | ]; assumption.
  - intros x Hx1 Hx2.
    apply in_flat_map in Hx2 as [b [Hb Hxb]].
    assert (Hne : a <> b) by (intro Heq; subst; contradiction).
    eapply Hdisj; [left; reflexivity | right; exact Hb | exact Hne | exact Hx1 | exact Hxb].
Qed.

Lemma trees_upto_nodup : forall n s,
  s <= n -> NoDup (trees_upto n s).
Proof.
  induction n as [ | m IH ]; intros s Hle; [simpl; constructor | ].
  destruct s as [ | [ | k ] ]; simpl.
  - constructor.
  - constructor; [intro H; exact H | constructor].
  - apply NoDup_app.
    + apply NoDup_map_inj; [intros x y H; inversion H; reflexivity | ].
      apply IH; lia.
    + apply nodup_flat_map_disj.
      * apply seq_NoDup.
      * intros a Ha. apply in_seq in Ha.
        destruct a as [ | a' ]; [lia | ].
        apply nodup_fork_prod; apply IH; lia.
      * intros a1 a2 x Ha1 Ha2 Hne Hx1 Hx2.
        apply in_seq in Ha1. apply in_seq in Ha2.
        destruct a1 as [ | a1' ]; [lia | ].
        destruct a2 as [ | a2' ]; [lia | ].
        apply in_fork_prod_inv in Hx1 as [l1 [r1 [Heq1 [Hl1 _]]]].
        apply in_fork_prod_inv in Hx2 as [l2 [r2 [Heq2 [Hl2 _]]]].
        subst x. inversion Heq2; subst l2 r2.
        pose proof (trees_of_size_sound m (S a1') l1 ltac:(lia) Hl1) as H1.
        pose proof (trees_of_size_sound m (S a2') l1 ltac:(lia) Hl2) as H2.
        lia.
    + intros x Hx1 Hx2.
      apply in_map_iff in Hx1 as [u [Heq _]]; subst.
      apply in_flat_map in Hx2 as [a [_ Hprod]].
      apply in_fork_prod_inv in Hprod as [l [r [Heq _]]]. discriminate.
Qed.

Lemma trees_of_size_nodup : forall s, NoDup (trees_of_size s).
Proof. intro s. apply trees_upto_nodup. lia. Qed.

(* ========================================================================
 * 3. Prefix-Free Canonical Ternary Encoding & Cardinality Bound (M_s <= 3^s)
 * ======================================================================== *)

Inductive trit : Type := T0 | T1 | T2.

Fixpoint canon_trits (t : tree) : list trit :=
  match t with
  | Leaf => [T0]
  | Stem u => T1 :: canon_trits u
  | Fork l r => T2 :: canon_trits l ++ canon_trits r
  end.

Lemma canon_trits_length : forall t, length (canon_trits t) = tsize t.
Proof.
  induction t as [ | u IHu | l IHl r IHr ]; simpl; [reflexivity | lia | ].
  rewrite length_app. lia.
Qed.

Lemma canon_trits_prefix_free : forall t1 t2 r1 r2,
  canon_trits t1 ++ r1 = canon_trits t2 ++ r2 ->
  t1 = t2 /\ r1 = r2.
Proof.
  induction t1 as [ | u1 IHu | l1 IHl r1_t IHr ];
    intros t2 rest1 rest2 Heq; destruct t2 as [ | u2 | l2 r2_t ];
    simpl in Heq; try discriminate.
  - inversion Heq; subst. split; reflexivity.
  - inversion Heq; subst.
    destruct (IHu u2 rest1 rest2 H0) as [Hu Hr]; subst.
    split; reflexivity.
  - inversion Heq; subst.
    rewrite <- !app_assoc in H0.
    destruct (IHl l2 (canon_trits r1_t ++ rest1) (canon_trits r2_t ++ rest2) H0)
      as [Hl Hrest]; subst.
    destruct (IHr r2_t rest1 rest2 Hrest) as [Hr Hrest2]; subst.
    split; reflexivity.
Qed.

Lemma canon_trits_inj : forall t1 t2,
  canon_trits t1 = canon_trits t2 -> t1 = t2.
Proof.
  intros t1 t2 Heq.
  assert (H : canon_trits t1 ++ [] = canon_trits t2 ++ [])
    by (rewrite !app_nil_r; exact Heq).
  apply canon_trits_prefix_free in H as [Ht _]. exact Ht.
Qed.

Fixpoint all_trit_lists (n : nat) : list (list trit) :=
  match n with
  | 0 => [[]]
  | S k =>
      let prev := all_trit_lists k in
      map (cons T0) prev ++ map (cons T1) prev ++ map (cons T2) prev
  end.

Lemma all_trit_lists_length : forall n, length (all_trit_lists n) = 3 ^ n.
Proof.
  induction n as [ | k IH ]; simpl; [reflexivity | ].
  rewrite !length_app, !length_map, IH. lia.
Qed.

Lemma all_trit_lists_complete : forall l,
  In l (all_trit_lists (length l)).
Proof.
  induction l as [ | x xs IH ]; simpl; [left; reflexivity | ].
  destruct x; rewrite !in_app_iff.
  - left. apply in_map. exact IH.
  - right. left. apply in_map. exact IH.
  - right. right. apply in_map. exact IH.
Qed.

(* Theorem 21 (Cardinality Bound): at most `3 ^ s` binary trees have size `s`. *)
Theorem trees_of_size_card_bound : forall s,
  length (trees_of_size s) <= 3 ^ s.
Proof.
  intro s.
  rewrite <- (all_trit_lists_length s).
  rewrite <- (length_map canon_trits (trees_of_size s)).
  apply NoDup_incl_length.
  - apply NoDup_map_inj; [exact canon_trits_inj | apply trees_of_size_nodup].
  - intros c Hc.
    apply in_map_iff in Hc as [t [Heq Ht]]; subst.
    pose proof (trees_of_size_sound s s t (le_n s) Ht) as Hsz.
    rewrite <- Hsz, <- canon_trits_length.
    apply all_trit_lists_complete.
Qed.

(* ========================================================================
 * 4. Levin's 4^(p - s) Phase Budget & Exact Constant-Factor Optimality
 * ======================================================================== *)

(* Total fuel allocated in phase `p` across all sizes `s = 1 .. p`:
 *   sum_{s=1}^{p} |trees_of_size s| * 4^(p - s) *)
Fixpoint phase_budget_aux (p m : nat) : nat :=
  match m with
  | 0 => 0
  | S k => phase_budget_aux p k + length (trees_of_size (S k)) * 4 ^ (p - S k)
  end.

Definition phase_budget (p : nat) : nat :=
  phase_budget_aux p p.

(* Cumulative fuel burned across phases `1 .. p`. *)
Fixpoint total_budget (p : nat) : nat :=
  match p with
  | 0 => 0
  | S k => total_budget k + phase_budget (S k)
  end.

(* Geometric sum helper: sum_{s=1}^{m} 3^s * 4^(p - s) <= 3 * 4^p - 3 * 3^m * 4^(p - m). *)
Lemma geom_bound_aux : forall p m,
  m <= p ->
  phase_budget_aux p m + 3 * 3 ^ m * 4 ^ (p - m) <= 3 * 4 ^ p.
Proof.
  intros p m. induction m as [ | k IH ]; intro Hle; simpl.
  - replace (p - 0) with p by lia. lia.
  - specialize (IH ltac:(lia)).
    pose proof (trees_of_size_card_bound (S k)) as Hcard.
    replace (p - k) with (S (p - S k)) in IH by lia.
    change (4 ^ S (p - S k)) with (4 * 4 ^ (p - S k)) in IH.
    change (3 ^ S k) with (3 * 3 ^ k) in *.
    assert (Hmul : length (trees_of_size (S k)) * 4 ^ (p - S k)
                   <= (3 * 3 ^ k) * 4 ^ (p - S k)) by nia.
    nia.
Qed.

Lemma phase_budget_bound : forall p,
  phase_budget p < 3 * 4 ^ p.
Proof.
  intro p. unfold phase_budget.
  pose proof (geom_bound_aux p p (le_n p)) as H.
  replace (p - p) with 0 in H by lia.
  assert (Hpos : 1 <= 3 ^ p) by (apply Nat.le_trans with (1 ^ p); [rewrite Nat.pow_1_l; lia | apply Nat.pow_le_mono_l; lia]).
  simpl in H. lia.
Qed.

Lemma total_budget_bound : forall p,
  total_budget p < 4 * 4 ^ p.
Proof.
  induction p as [ | k IH ]; simpl; [lia | ].
  pose proof (phase_budget_bound (S k)) as Hpb.
  change (4 ^ S k) with (4 * 4 ^ k) in *.
  lia.
Qed.

(* Existence of a minimal power of 4 dominating T >= 1 with < 4*T overshoot. *)
Lemma exists_pow4_cover : forall T,
  1 <= T ->
  exists d, T <= 4 ^ d /\ 4 ^ d < 4 * T.
Proof.
  intro T.
  induction T as [T IH] using lt_wf_ind.
  intro Hpos.
  destruct (le_lt_dec T 1) as [Hle1 | Hgt1].
  - exists 0. simpl. lia.
  - (* Divide by 4 (ceiling = (T + 3) / 4 < T since T >= 2) *)
    set (q := (T + 3) / 4).
    assert (Hq_pos : 1 <= q) by (unfold q; apply Nat.div_str_pos; lia).
    assert (Hq_lt : q < T).
    { unfold q. apply Nat.Div0.div_lt_upper_bound; lia. }
    destruct (IH q Hq_lt Hq_pos) as [d [Hd1 Hd2]].
    exists (S d).
    change (4 ^ S d) with (4 * 4 ^ d).
    assert (Hmod : 4 * q >= T).
    { unfold q. pose proof (Nat.div_mod (T + 3) 4 ltac:(lia)).
      pose proof (Nat.mod_upper_bound (T + 3) 4 ltac:(lia)). lia. }
    assert (Hmod2 : 4 * q <= T + 3).
    { unfold q. pose proof (Nat.div_mod (T + 3) 4 ltac:(lia)). lia. }
    split; [lia | ].
    (* Need 4 * 4^d < 4 * T, i.e., 4^d < T. We have 4^d < 4 * q <= T + 3.
     * Since 4^d <= 4*q - 1 and for d=0: 1 < T; for d>=1: 4 | 4^d so 4^d <= 4*(q-1) < T! *)
    destruct d as [ | d' ]; simpl in *; [lia | ].
    change (4 ^ S d') with (4 * 4 ^ d') in *.
    assert (H4 : 4 ^ d' < q) by lia.
    lia.
Qed.

(* ========================================================================
 * Theorem 22 (Exact Constant-Factor Optimality of Levin's Universal Search):
 *
 * For ANY verifier `V : tree -> bool`, ANY input `x : tree`, and ANY binary
 * tree `S_star` that computes a verified witness `w` in `T >= 1` exact `v0`
 * steps (`EvalCost S_star x T w` and `V w = true`):
 *
 * There exists a phase `p >= tsize S_star` such that:
 *   1. `S_star` is enumerated in `trees_of_size (tsize S_star)`;
 *   2. Its phase-`p` fuel slice `fuel := 4 ^ (p - tsize S_star)` is `>= T`,
 *      so `eval_fuel fuel S_star x = Some (w, fuel - T)` with `V w = true`;
 *   3. The TOTAL cumulative fuel across ALL phases `1 .. p` across ALL
 *      binary trees of ALL sizes is strictly bounded by:
 *          total_budget p < 16 * 4 ^ (tsize S_star) * T
 *      (linear in `T`, with constant factor `16 * 4 ^ |S_star|` independent
 *       of the input `x`!).
 * ======================================================================== *)
Theorem levin_search_optimal : forall (V : tree -> bool) x S_star T w,
  1 <= T ->
  EvalCost S_star x T w ->
  V w = true ->
  exists p,
    tsize S_star <= p /\
    In S_star (trees_of_size (tsize S_star)) /\
    T <= 4 ^ (p - tsize S_star) /\
    eval_fuel (4 ^ (p - tsize S_star)) S_star x = Some (w, 4 ^ (p - tsize S_star) - T) /\
    V w = true /\
    total_budget p < 16 * 4 ^ (tsize S_star) * T.
Proof.
  intros V x S_star T w HT Hec HV.
  destruct (exists_pow4_cover T HT) as [d [Hd1 Hd2]].
  exists (tsize S_star + d).
  replace (tsize S_star + d - tsize S_star) with d by lia.
  repeat split.
  - lia.
  - apply trees_of_size_complete.
  - exact Hd1.
  - apply eval_fuel_iff_EvalCost. exists T. split; [exact Hd1 | split; [reflexivity | exact Hec]].
  - exact HV.
  - pose proof (total_budget_bound (tsize S_star + d)) as Htb.
    rewrite Nat.pow_add_r in Htb.
    nia.
Qed.
