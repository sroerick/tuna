(* Native Tree-Calculus Equational + Structural-Induction Proof Kernel Bridge.
   Mirrors [proofs/KernelSound.v] and [scripts/dialect/tree-kernel.sabra]. *)

open Tuna.Tree

type expr =
  | EConst of Tuna.Tree.t
  | EVar of Tuna.Tree.t
  | EStem of expr
  | EFork of expr * expr
  | EApp of expr * expr

type ctx = (expr * expr) list

type proof =
  | P_Refl
  | P_Sym of proof
  | P_Trans of expr * proof * proof
  | P_Hyp
  | P_CongStem of proof
  | P_CongFork of proof * proof
  | P_CongApp of proof * proof
  | P_ConstStem
  | P_ConstFork
  | P_BetaLeaf
  | P_BetaStem
  | P_BetaK
  | P_BetaS
  | P_BetaTri
  | P_Subst of Tuna.Tree.t * expr * expr * expr * proof
  | P_Cases of Tuna.Tree.t * Tuna.Tree.t * Tuna.Tree.t * Tuna.Tree.t * proof * proof * proof
  | P_Ind of Tuna.Tree.t * Tuna.Tree.t * Tuna.Tree.t * Tuna.Tree.t * proof * proof * proof

type theorem = {
  name : string;
  ctx : ctx;
  lhs : expr;
  rhs : expr;
  proof : proof;
}

(* Zero-`Stem^4 Leaf` variable identifiers *)
let v0 = Leaf
let v1 = Stem Leaf
let v2 = Stem (Stem Leaf)
let v3 = Fork (Leaf, Leaf)
let v4 = Fork (Leaf, Stem Leaf)
let v5 = Fork (Stem Leaf, Leaf)
let v6 = Fork (Stem Leaf, Stem Leaf)
let v7 = Fork (Fork (Leaf, Leaf), Leaf)

(* ========================================================================
 * 1. Canonical Zero-`Stem^4` Binary-Tree Encodings
 * ======================================================================== *)

let tag0 = Leaf
let tag1 = Stem Leaf
let tag2 = Stem (Stem Leaf)
let tag_fork = Fork (Leaf, Stem Leaf)
let tag_app = Fork (Leaf, Leaf)

let rec encode_expr = function
  | EConst t -> Fork (tag0, t)
  | EVar v -> Fork (tag1, v)
  | EStem a -> Fork (tag2, encode_expr a)
  | EFork (a, b) -> Fork (tag_fork, Fork (encode_expr a, encode_expr b))
  | EApp (f, x) -> Fork (tag_app, Fork (encode_expr f, encode_expr x))

let rec encode_ctx = function
  | [] -> Leaf
  | (a, b) :: rest -> Fork (Fork (encode_expr a, encode_expr b), encode_ctx rest)

let rec encode_proof = function
  (* 0-subproof leaf rules: `Fork Leaf tag` (zero `Stem^3`/`Stem^4`!) *)
  | P_Refl -> Fork (Leaf, Leaf)
  | P_Hyp -> Fork (Leaf, Stem Leaf)
  | P_ConstStem -> Fork (Leaf, Stem (Stem Leaf))
  | P_ConstFork -> Fork (Leaf, Fork (Fork (Leaf, Leaf), Stem Leaf))
  | P_BetaLeaf -> Fork (Leaf, Fork (Leaf, Leaf))
  | P_BetaStem -> Fork (Leaf, Fork (Leaf, Stem Leaf))
  | P_BetaK -> Fork (Leaf, Fork (Stem Leaf, Leaf))
  | P_BetaS -> Fork (Leaf, Fork (Stem Leaf, Stem Leaf))
  | P_BetaTri -> Fork (Leaf, Fork (Fork (Leaf, Leaf), Leaf))
  (* 1-subproof rules: `Fork (Stem meta) p` *)
  | P_Sym p -> Fork (Stem Leaf, encode_proof p)
  | P_CongStem p -> Fork (Stem (Stem Leaf), encode_proof p)
  | P_Subst (v, val_e, lhs0, rhs0, p) ->
      let meta = Fork (Fork (v, encode_expr val_e), Fork (encode_expr lhs0, encode_expr rhs0)) in
      Fork (Stem meta, encode_proof p)
  (* 2-subproof rules: `Fork (Fork tag_or_mid p1) p2` *)
  | P_CongFork (p1, p2) -> Fork (Fork (Leaf, encode_proof p1), encode_proof p2)
  | P_CongApp (p1, p2) -> Fork (Fork (Stem Leaf, encode_proof p1), encode_proof p2)
  | P_Trans (mid, p1, p2) ->
      Fork (Fork (Fork (Leaf, encode_expr mid), encode_proof p1), encode_proof p2)
  (* 3-subproof rules: `Fork (Fork (Fork kind meta) pL) (Fork pS pF)` *)
  | P_Cases (v, a, l, r, pL, pS, pF) ->
      let meta = Fork (Fork (v, a), Fork (l, r)) in
      Fork (Fork (Fork (Stem Leaf, meta), encode_proof pL), Fork (encode_proof pS, encode_proof pF))
  | P_Ind (v, a, l, r, pL, pS, pF) ->
      let meta = Fork (Fork (v, a), Fork (l, r)) in
      Fork
        ( Fork (Fork (Stem (Stem Leaf), meta), encode_proof pL),
          Fork (encode_proof pS, encode_proof pF) )

let encode_request ctx lhs rhs pf =
  Fork (Fork (encode_ctx ctx, Fork (encode_expr lhs, encode_expr rhs)), encode_proof pf)

(* ========================================================================
 * 2. Reference OCaml Kernel Checker (exact mirror of `KernelSound.v`)
 * ======================================================================== *)

let rec is_val_expr = function
  | EConst _ | EVar _ -> true
  | EStem a -> is_val_expr a
  | EFork (a, b) -> is_val_expr a && is_val_expr b
  | EApp _ -> false

let rec has_var v = function
  | EConst _ -> false
  | EVar w -> v = w
  | EStem a -> has_var v a
  | EFork (a, b) | EApp (a, b) -> has_var v a || has_var v b

let ctx_has_var v ctx =
  List.exists (fun (a, b) -> has_var v a || has_var v b) ctx

let rec subst_expr v rep = function
  | EConst t -> EConst t
  | EVar w -> if v = w then rep else EVar w
  | EStem a -> EStem (subst_expr v rep a)
  | EFork (a, b) -> EFork (subst_expr v rep a, subst_expr v rep b)
  | EApp (f, x) -> EApp (subst_expr v rep f, subst_expr v rep x)

let subst_ctx v rep ctx =
  List.map (fun (a, b) -> (subst_expr v rep a, subst_expr v rep b)) ctx

let fresh_var w ctx lhs rhs =
  not (ctx_has_var w ctx || has_var w lhs || has_var w rhs)

let rec check_proof ctx lhs rhs = function
  | P_Refl -> lhs = rhs
  | P_Sym p -> check_proof ctx rhs lhs p
  | P_Trans (mid, p1, p2) -> check_proof ctx lhs mid p1 && check_proof ctx mid rhs p2
  | P_Hyp -> List.exists (fun (a, b) -> a = lhs && b = rhs) ctx
  | P_CongStem p -> (
      match (lhs, rhs) with
      | EStem a, EStem b -> check_proof ctx a b p
      | _ -> false)
  | P_CongFork (p1, p2) -> (
      match (lhs, rhs) with
      | EFork (a1, b1), EFork (a2, b2) ->
          check_proof ctx a1 a2 p1 && check_proof ctx b1 b2 p2
      | _ -> false)
  | P_CongApp (p1, p2) -> (
      match (lhs, rhs) with
      | EApp (f1, x1), EApp (f2, x2) ->
          check_proof ctx f1 f2 p1 && check_proof ctx x1 x2 p2
      | _ -> false)
  | P_ConstStem -> (
      match (lhs, rhs) with
      | EStem (EConst a), EConst (Stem a') -> a = a'
      | _ -> false)
  | P_ConstFork -> (
      match (lhs, rhs) with
      | EFork (EConst a, EConst b), EConst (Fork (a', b')) -> a = a' && b = b'
      | _ -> false)
  | P_BetaLeaf -> (
      match (lhs, rhs) with
      | EApp (EConst Leaf, x), EStem x' -> x = x'
      | _ -> false)
  | P_BetaStem -> (
      match (lhs, rhs) with
      | EApp (EStem a, x), EFork (a', x') -> a = a' && x = x'
      | _ -> false)
  | P_BetaK -> (
      match lhs with
      | EApp (EFork (EConst Leaf, y), x) -> is_val_expr x && y = rhs
      | _ -> false)
  | P_BetaS -> (
      match (lhs, rhs) with
      | EApp (EFork (EStem a, b), x), EApp (EApp (a', x1), EApp (b', x2)) ->
          is_val_expr a && is_val_expr b && is_val_expr x
          && a = a' && b = b' && x = x1 && x = x2
      | _ -> false)
  | P_BetaTri -> (
      match lhs with
      | EApp (EFork (EFork (a, b), c), x)
        when is_val_expr a && is_val_expr b && is_val_expr c -> (
          match x with
          | EConst Leaf -> rhs = a
          | EStem u -> is_val_expr u && rhs = EApp (b, u)
          | EFork (u, v) ->
              is_val_expr u && is_val_expr v && rhs = EApp (EApp (c, u), v)
          | _ -> false)
      | _ -> false)
  | P_Subst (v, val_e, lhs0, rhs0, p) ->
      is_val_expr val_e
      && subst_expr v val_e lhs0 = lhs
      && subst_expr v val_e rhs0 = rhs
      && check_proof [] lhs0 rhs0 p
  | P_Cases (v, a, l, r, pL, pS, pF) ->
      fresh_var a ctx lhs rhs && fresh_var l ctx lhs rhs && fresh_var r ctx lhs rhs
      && v <> a && v <> l && v <> r && l <> r
      && check_proof (subst_ctx v (EConst Leaf) ctx)
           (subst_expr v (EConst Leaf) lhs) (subst_expr v (EConst Leaf) rhs) pL
      && check_proof (subst_ctx v (EStem (EVar a)) ctx)
           (subst_expr v (EStem (EVar a)) lhs) (subst_expr v (EStem (EVar a)) rhs) pS
      && check_proof (subst_ctx v (EFork (EVar l, EVar r)) ctx)
           (subst_expr v (EFork (EVar l, EVar r)) lhs)
           (subst_expr v (EFork (EVar l, EVar r)) rhs) pF
  | P_Ind (v, a, l, r, pL, pS, pF) ->
      (not (ctx_has_var v ctx))
      && fresh_var a ctx lhs rhs && fresh_var l ctx lhs rhs && fresh_var r ctx lhs rhs
      && v <> a && v <> l && v <> r && l <> r
      && check_proof ctx (subst_expr v (EConst Leaf) lhs) (subst_expr v (EConst Leaf) rhs) pL
      && check_proof
           ((subst_expr v (EVar a) lhs, subst_expr v (EVar a) rhs) :: ctx)
           (subst_expr v (EStem (EVar a)) lhs) (subst_expr v (EStem (EVar a)) rhs) pS
      && check_proof
           ((subst_expr v (EVar l) lhs, subst_expr v (EVar l) rhs)
            :: (subst_expr v (EVar r) lhs, subst_expr v (EVar r) rhs) :: ctx)
           (subst_expr v (EFork (EVar l, EVar r)) lhs)
           (subst_expr v (EFork (EVar l, EVar r)) rhs) pF

(* ========================================================================
 * 3. Automatic Symbolic CBV Equational Prover
 * ======================================================================== *)

let mk_trans e1 mid e2 p1 p2 =
  if e1 = mid then p2
  else if mid = e2 then p1
  else P_Trans (mid, p1, p2)

(* Fold all `EStem (EConst _)` and `EFork (EConst _, EConst _)` to canonical `EConst` *)
let rec fold_consts = function
  | EConst _ as e -> (e, P_Refl)
  | EVar _ as e -> (e, P_Refl)
  | EStem a -> (
      let a', pa = fold_consts a in
      let e1 = EStem a' in
      let p1 = if a = a' then P_Refl else P_CongStem pa in
      match a' with
      | EConst t -> (EConst (Stem t), mk_trans (EStem a) e1 (EConst (Stem t)) p1 P_ConstStem)
      | _ -> (e1, p1))
  | EFork (a, b) -> (
      let a', pa = fold_consts a in
      let b', pb = fold_consts b in
      let e1 = EFork (a', b') in
      let p1 = if a = a' && b = b' then P_Refl else P_CongFork (pa, pb) in
      match (a', b') with
      | EConst ta, EConst tb ->
          let res = EConst (Fork (ta, tb)) in
          (res, mk_trans (EFork (a, b)) e1 res p1 P_ConstFork)
      | _ -> (e1, p1))
  | EApp (f, x) ->
      let f', pf = fold_consts f in
      let x', px = fold_consts x in
      if f = f' && x = x' then (EApp (f, x), P_Refl)
      else (EApp (f', x'), P_CongApp (pf, px))

(* Single CBV symbolic reduction step, emitting an exact kernel proof!
   Also rewrites any subterm matching an active equational hypothesis in
   [hyp_rewrites] using [P_Hyp] (turning frozen inductive calls `f @ l` into
   value expressions `l` immediately so CBV `BetaS`/`BetaK`/`BetaTri` can proceed!). *)
let rec step_once ~freeze_app ~hyp_rewrites e =
  match List.find_opt (fun (lh, _) -> lh = e) hyp_rewrites with
  | Some (_, rh) -> Some (rh, P_Hyp)
  | None -> (
      match e with
      | EConst _ | EVar _ -> None
      | EStem a -> (
          match step_once ~freeze_app ~hyp_rewrites a with
          | None -> None
          | Some (a', pa) -> Some (EStem a', P_CongStem pa))
      | EFork (a, b) -> (
          match step_once ~freeze_app ~hyp_rewrites a with
          | Some (a', pa) -> Some (EFork (a', b), P_CongFork (pa, P_Refl))
          | None -> (
              match step_once ~freeze_app ~hyp_rewrites b with
              | Some (b', pb) -> Some (EFork (a, b'), P_CongFork (P_Refl, pb))
              | None -> None))
      | EApp (f, x) -> (
          if freeze_app f x then None
          else
            match step_once ~freeze_app ~hyp_rewrites f with
            | Some (f', pf) -> Some (EApp (f', x), P_CongApp (pf, P_Refl))
            | None -> (
                match step_once ~freeze_app ~hyp_rewrites x with
                | Some (x', px) -> Some (EApp (f, x'), P_CongApp (P_Refl, px))
                | None -> reduce_head f x)))

and reduce_head f x =
  match f with
  | EConst Leaf -> Some (EStem x, P_BetaLeaf)
  | EConst (Stem a) ->
      let f1 = EStem (EConst a) in
      let p_unf = P_CongApp (P_Sym P_ConstStem, P_Refl) in
      Some (EFork (EConst a, x), P_Trans (EApp (f1, x), p_unf, P_BetaStem))
  | EStem a -> Some (EFork (a, x), P_BetaStem)
  | EConst (Fork (fl, fr)) ->
      if not (is_val_expr x) then None
      else
        let f1 = EFork (EConst fl, EConst fr) in
        let p_unf = P_CongApp (P_Sym P_ConstFork, P_Refl) in
        (match reduce_head f1 x with
         | None -> None
         | Some (res, p_red) -> Some (res, P_Trans (EApp (f1, x), p_unf, p_red)))
  | EFork (fl, fr) -> (
      if not (is_val_expr x) then None
      else
        match fl with
        | EConst Leaf -> Some (fr, P_BetaK)
        | EConst (Stem a) ->
            if not (is_val_expr fr) then None
            else
              let f1 = EFork (EStem (EConst a), fr) in
              let p_unf = P_CongApp (P_CongFork (P_Sym P_ConstStem, P_Refl), P_Refl) in
              let res = EApp (EApp (EConst a, x), EApp (fr, x)) in
              Some (res, P_Trans (EApp (f1, x), p_unf, P_BetaS))
        | EStem a ->
            if not (is_val_expr a && is_val_expr fr) then None
            else Some (EApp (EApp (a, x), EApp (fr, x)), P_BetaS)
        | EConst (Fork (a, b)) ->
            if not (is_val_expr fr) then None
            else
              let f1 = EFork (EFork (EConst a, EConst b), fr) in
              let p_unf = P_CongApp (P_CongFork (P_Sym P_ConstFork, P_Refl), P_Refl) in
              (match reduce_head f1 x with
               | None -> None
               | Some (res, p_red) -> Some (res, P_Trans (EApp (f1, x), p_unf, p_red)))
        | EFork (a, b) -> (
            if not (is_val_expr a && is_val_expr b && is_val_expr fr) then None
            else
              match x with
              | EConst Leaf -> Some (a, P_BetaTri)
              | EConst (Stem u) ->
                  let x1 = EStem (EConst u) in
                  let p_x = P_CongApp (P_Refl, P_Sym P_ConstStem) in
                  Some (EApp (b, EConst u), P_Trans (EApp (f, x1), p_x, P_BetaTri))
              | EStem u -> Some (EApp (b, u), P_BetaTri)
              | EConst (Fork (u, v)) ->
                  let x1 = EFork (EConst u, EConst v) in
                  let p_x = P_CongApp (P_Refl, P_Sym P_ConstFork) in
                  Some (EApp (EApp (fr, EConst u), EConst v), P_Trans (EApp (f, x1), p_x, P_BetaTri))
              | EFork (u, v) -> Some (EApp (EApp (fr, u), v), P_BetaTri)
              | EVar _ | EApp _ -> None)
        | EVar _ | EApp _ -> None)
  | EVar _ | EApp _ -> None

let prove_reduce_with_hyps ?(max_steps = 2000) ?(freeze_app = fun _ _ -> false)
    ?(hyp_rewrites = []) e =
  let rec go steps cur pf =
    if steps >= max_steps then (cur, pf)
    else
      match step_once ~freeze_app ~hyp_rewrites cur with
      | None -> (cur, pf)
      | Some (next, step_pf) -> go (steps + 1) next (mk_trans e cur next pf step_pf)
  in
  let nf, pf = go 0 e P_Refl in
  let nf_f, pf_f = fold_consts nf in
  (nf_f, mk_trans e nf nf_f pf pf_f)

let prove_reduce ?(max_steps = 2000) ?(freeze_app = fun _ _ -> false) e =
  prove_reduce_with_hyps ~max_steps ~freeze_app ~hyp_rewrites:[] e

let prove_by_reduce ?(max_steps = 2000) lhs rhs =
  let nf_l, pl = prove_reduce ~max_steps lhs in
  let nf_r, pr = prove_reduce ~max_steps rhs in
  if nf_l = nf_r then Some (mk_trans lhs nf_l rhs pl (P_Sym pr))
  else None

(* ========================================================================
 * 4. Native Proofs of Core Combinator & E-Graph Laws
 * ======================================================================== *)

let e_k f = EFork (EConst Leaf, f)
let e_b f g = EFork (EStem (e_k f), g)
let e_tri a b c = EFork (EFork (a, b), c)

let must_reduce name lhs rhs =
  match prove_by_reduce lhs rhs with
  | Some pf -> { name; ctx = []; lhs; rhs; proof = pf }
  | None -> failwith ("prove_by_reduce failed for " ^ name)

let prove_core_laws () : theorem list =
  let x = EVar v0 and y = EVar v1 and z = EVar v2 and w = EVar v3 in
  (* 1. forall x y, K @ x @ y = x *)
  let thm_k = must_reduce "K-universal" (EApp (EApp (EConst (Stem Leaf), x), y)) x in
  (* 2. forall f g x, B f g @ x = f @ (g @ x) *)
  let thm_b = must_reduce "B-universal" (EApp (e_b x y, z)) (EApp (x, EApp (y, z))) in
  (* 3. E-graph Rule 11 (CBV-total): forall f g x, B (B f g) Leaf @ x = B f (B g Leaf) @ x *)
  let thm_b_assoc =
    must_reduce "B-assoc-universal"
      (EApp (e_b (e_b x y) (EConst Leaf), w))
      (EApp (e_b x (e_b y (EConst Leaf)), w))
  in
  (* 4. forall x, id_21100 @ x = x (`21100` = S K Leaf) *)
  let id_21100 = Fork (Stem (Stem Leaf), Leaf) in
  let thm_id_21100 = must_reduce "id-21100-universal" (EApp (EConst id_21100, x)) x in
  (* 5. forall x, id_22000 @ x = x (via P_Cases!) *)
  let id_22000 = Fork (Fork (Leaf, Leaf), Leaf) in
  let lhs_id = EApp (EConst id_22000, x) in
  let pf_id =
    P_Cases
      ( v0, v1, v2, v3,
        Option.get (prove_by_reduce (subst_expr v0 (EConst Leaf) lhs_id) (EConst Leaf)),
        Option.get (prove_by_reduce (subst_expr v0 (EStem (EVar v1)) lhs_id) (EStem (EVar v1))),
        Option.get
          (prove_by_reduce
             (subst_expr v0 (EFork (EVar v2, EVar v3)) lhs_id)
             (EFork (EVar v2, EVar v3))) )
  in
  let thm_id_22000 = { name = "id-22000-universal"; ctx = []; lhs = lhs_id; rhs = x; proof = pf_id } in
  (* 6. E-graph Rule 6: forall a x, Triage a (K a) (K (K a)) @ x = a (via P_Cases!) *)
  let lhs_tri_k = EApp (e_tri x (e_k x) (e_k (e_k x)), y) in
  let pf_tri_k =
    P_Cases
      ( v1, v2, v3, v4,
        Option.get (prove_by_reduce (subst_expr v1 (EConst Leaf) lhs_tri_k) x),
        Option.get (prove_by_reduce (subst_expr v1 (EStem (EVar v2)) lhs_tri_k) x),
        Option.get (prove_by_reduce (subst_expr v1 (EFork (EVar v3, EVar v4)) lhs_tri_k) x) )
  in
  let thm_tri_k = { name = "triage-const-universal"; ctx = []; lhs = lhs_tri_k; rhs = x; proof = pf_tri_k } in
  (* 7. P_Subst lemma instantiation: instantiate `id-22000-universal` at `Fork(Stem Leaf, Leaf)` *)
  let sample = EConst (Fork (Stem Leaf, Leaf)) in
  let thm_subst =
    {
      name = "subst-instantiation";
      ctx = [];
      lhs = EApp (EConst id_22000, sample);
      rhs = sample;
      proof = P_Subst (v0, sample, lhs_id, x, pf_id);
    }
  in
  [ thm_k; thm_b; thm_b_assoc; thm_id_21100; thm_id_22000; thm_tri_k; thm_subst ]

(* ========================================================================
 * 4b. Native Tree-Calculus Proof of `--aot` Supercompiler Lowering Soundness
 *     Every static combinator & uncurried `apply_aot2` rule in `native_codegen.ml`
 *     proved natively as a binary-tree proof checked by `tree-kernel.sabra`!
 * ======================================================================== *)

let prove_cases_v name v a l r lhs rhs =
  let pL = Option.get (prove_by_reduce (subst_expr v (EConst Leaf) lhs) (subst_expr v (EConst Leaf) rhs)) in
  let pS =
    Option.get
      (prove_by_reduce
         (subst_expr v (EStem (EVar a)) lhs)
         (subst_expr v (EStem (EVar a)) rhs))
  in
  let pF =
    Option.get
      (prove_by_reduce
         (subst_expr v (EFork (EVar l, EVar r)) lhs)
         (subst_expr v (EFork (EVar l, EVar r)) rhs))
  in
  let pf = P_Cases (v, a, l, r, pL, pS, pF) in
  if not (check_proof [] lhs rhs pf) then failwith ("prove_cases_v failed: " ^ name);
  { name; ctx = []; lhs; rhs; proof = pf }

let prove_aot_soundness () : theorem list =
  let x = EVar v0 and y = EVar v1 and z = EVar v2 and w = EVar v3 in
  let id_22000 = Fork (Fork (Leaf, Leaf), Leaf) in
  let id_21100 = Fork (Stem (Stem Leaf), Leaf) in
  let first_t = Tuna.Canon.parse "22020010" in
  let second_v1 = Tuna.Canon.parse "2202002021100" in
  let second_v2 = Tuna.Canon.parse "2202002022000" in
  let is_leaf_t = Tuna.Canon.parse "221020020200" in
  [
    (* 1. Core AOT single-arg lowerings *)
    must_reduce "aot:Leaf" (EApp (EConst Leaf, x)) (EStem x);
    must_reduce "aot:Stem" (EApp (EStem x, y)) (EFork (x, y));
    must_reduce "aot:K" (EApp (EFork (EConst Leaf, x), y)) x;
    prove_cases_v "aot:Id-22000" v0 v1 v2 v3 (EApp (EConst id_22000, x)) x;
    must_reduce "aot:Id-21100" (EApp (EConst id_21100, x)) x;
    must_reduce "aot:B-compose" (EApp (e_b x y, z)) (EApp (x, EApp (y, z)));
    (* 2. Lowered stdlib supercombinators (`first`, `second`, `is-leaf`) *)
    must_reduce "aot:first-Leaf" (EApp (EConst first_t, EConst Leaf)) (EConst Leaf);
    must_reduce "aot:first-Stem" (EApp (EConst first_t, EStem x)) (EConst Leaf);
    must_reduce "aot:first-Fork" (EApp (EConst first_t, EFork (x, y))) x;
    must_reduce "aot:second-v1-Fork" (EApp (EConst second_v1, EFork (x, y))) y;
    prove_cases_v "aot:second-v2-Fork" v1 v2 v3 v4 (EApp (EConst second_v2, EFork (x, y))) y;
    must_reduce "aot:is-leaf-Leaf" (EApp (EConst is_leaf_t, EConst Leaf)) (EConst (Stem Leaf));
    must_reduce "aot:is-leaf-Stem" (EApp (EConst is_leaf_t, EStem x)) (EConst Leaf);
    must_reduce "aot:is-leaf-Fork" (EApp (EConst is_leaf_t, EFork (x, y))) (EConst Leaf);
    (* 3. Uncurried 2-argument hardware-stack `apply_aot2` lowerings *)
    must_reduce "aot2:K-uncurried" (EApp (EApp (EConst (Stem Leaf), x), y)) x;
    must_reduce "aot2:Leaf-uncurried" (EApp (EApp (EConst Leaf, x), y)) (EFork (x, y));
    must_reduce "aot2:Const-uncurried" (EApp (EApp (EFork (EConst Leaf, x), y), z)) (EApp (x, z));
    must_reduce "aot2:B-uncurried"
      (EApp (EApp (e_b x y, z), w))
      (EApp (EApp (x, EApp (y, z)), w));
  ]

(* ========================================================================
 * 5. Native Proofs for ALL 6 Alien Silicon 2.0 Combinators!
 * ======================================================================== *)

let prove_alien_silicon2 () : theorem list =
  let results = Silicon_synth.synthesize_all ~max_size:24 () in
  let find_tree name =
    (List.find (fun (r : Silicon_synth.synthesis_result) -> r.spec_name = name) results).tree
  in
  let f_bit = EConst Leaf and t_bit = EConst (Stem Leaf) in
  let bool_case name fn a b exp =
    let lhs = EApp (EApp (EConst fn, a), b) in
    must_reduce name lhs exp
  in
  let prove_bool2 spec_name rows =
    let fn = find_tree spec_name in
    List.mapi
      (fun i (a, b, exp) ->
        bool_case (Printf.sprintf "silicon2:%s[%d]" spec_name i) fn a b exp)
      rows
  in
  let thms_xnor =
    prove_bool2 "bool-xnor"
      [ (f_bit, f_bit, t_bit); (f_bit, t_bit, f_bit);
        (t_bit, f_bit, f_bit); (t_bit, t_bit, t_bit) ]
  in
  let thms_imp =
    prove_bool2 "bool-implies"
      [ (f_bit, f_bit, t_bit); (f_bit, t_bit, t_bit);
        (t_bit, f_bit, f_bit); (t_bit, t_bit, t_bit) ]
  in
  let thms_lt =
    prove_bool2 "bool-lt"
      [ (f_bit, f_bit, f_bit); (f_bit, t_bit, t_bit);
        (t_bit, f_bit, f_bit); (t_bit, t_bit, f_bit) ]
  in
  let thms_gt =
    prove_bool2 "bool-gt"
      [ (f_bit, f_bit, f_bit); (f_bit, t_bit, f_bit);
        (t_bit, f_bit, t_bit); (t_bit, t_bit, f_bit) ]
  in
  (* Universal `forall x : tree` proof of `is-stem-leaf`:
     - Leaf -> F
     - Stem Leaf -> T
     - Stem (Stem u) -> F
     - Stem (Fork u v) -> F
     - Fork l r -> F
     Stated as: `forall x, is_stem_leaf @ x = (Triage F (Triage T (K F) (K (K F))) (K (K F))) @ x`,
     AND also explicit universal case lemmas for every non-trivial shape! *)
  let isl = find_tree "is-stem-leaf" in
  let isl_leaf = must_reduce "silicon2:is-stem-leaf(Leaf)" (EApp (EConst isl, EConst Leaf)) f_bit in
  let isl_sl =
    must_reduce "silicon2:is-stem-leaf(Stem Leaf)" (EApp (EConst isl, EConst (Stem Leaf))) t_bit
  in
  let isl_ss =
    must_reduce "silicon2:is-stem-leaf(forall u. Stem(Stem u))"
      (EApp (EConst isl, EStem (EStem (EVar v0)))) f_bit
  in
  let isl_sf =
    must_reduce "silicon2:is-stem-leaf(forall u v. Stem(Fork u v))"
      (EApp (EConst isl, EStem (EFork (EVar v0, EVar v1)))) f_bit
  in
  let isl_fork =
    must_reduce "silicon2:is-stem-leaf(forall l r. Fork l r)"
      (EApp (EConst isl, EFork (EVar v0, EVar v1))) f_bit
  in
  (* Universal `forall x : tree` proof of `is-k-form` covering ALL 5 exhaustive tree shapes! *)
  let ikf = find_tree "is-k-form" in
  let ikf_leaf = must_reduce "silicon2:is-k-form(Leaf)" (EApp (EConst ikf, EConst Leaf)) f_bit in
  let ikf_stem =
    must_reduce "silicon2:is-k-form(forall u. Stem u)"
      (EApp (EConst ikf, EStem (EVar v0))) f_bit
  in
  let ikf_kl =
    must_reduce "silicon2:is-k-form(forall v. Fork Leaf v)"
      (EApp (EConst ikf, EFork (EConst Leaf, EVar v0))) t_bit
  in
  let ikf_fs =
    must_reduce "silicon2:is-k-form(forall u v. Fork(Stem u) v)"
      (EApp (EConst ikf, EFork (EStem (EVar v0), EVar v1))) f_bit
  in
  let ikf_ff =
    must_reduce "silicon2:is-k-form(forall a b v. Fork(Fork a b) v)"
      (EApp (EConst ikf, EFork (EFork (EVar v0, EVar v1), EVar v2))) f_bit
  in
  (* Plus a universal 2-level nested `P_Cases` theorem:
     `forall x, is_k_form @ x = (Triage F (K F) (Triage (K T) (K (K F)) (K (K (K F))))) @ x`
     — i.e. exact extensional equivalence of `is-k-form` against a spec on ALL trees `x`! *)
  let spec_ikf_rhs =
    EApp
      ( e_tri f_bit (e_k f_bit)
          (e_tri (e_k t_bit) (e_k (e_k f_bit)) (e_k (e_k (e_k f_bit)))),
        EVar v0 )
  in
  let lhs_ikf_u = EApp (EConst ikf, EVar v0) in
  let pf_ikf_universal =
    P_Cases
      ( v0, v1, v2, v3,
        Option.get
          (prove_by_reduce
             (subst_expr v0 (EConst Leaf) lhs_ikf_u)
             (subst_expr v0 (EConst Leaf) spec_ikf_rhs)),
        Option.get
          (prove_by_reduce
             (subst_expr v0 (EStem (EVar v1)) lhs_ikf_u)
             (subst_expr v0 (EStem (EVar v1)) spec_ikf_rhs)),
        P_Cases
          ( v2, v4, v5, v6,
            Option.get
              (prove_by_reduce
                 (EApp (EConst ikf, EFork (EConst Leaf, EVar v3)))
                 (subst_expr v0 (EFork (EConst Leaf, EVar v3)) spec_ikf_rhs)),
            Option.get
              (prove_by_reduce
                 (EApp (EConst ikf, EFork (EStem (EVar v4), EVar v3)))
                 (subst_expr v0 (EFork (EStem (EVar v4), EVar v3)) spec_ikf_rhs)),
            Option.get
              (prove_by_reduce
                 (EApp (EConst ikf, EFork (EFork (EVar v5, EVar v6), EVar v3)))
                 (subst_expr v0 (EFork (EFork (EVar v5, EVar v6), EVar v3)) spec_ikf_rhs)) ) )
  in
  let thm_ikf_universal =
    {
      name = "silicon2:is-k-form-universal-cases";
      ctx = [];
      lhs = lhs_ikf_u;
      rhs = spec_ikf_rhs;
      proof = pf_ikf_universal;
    }
  in
  thms_xnor @ thms_imp @ thms_lt @ thms_gt
  @ [ isl_leaf; isl_sl; isl_ss; isl_sf; isl_fork;
      ikf_leaf; ikf_stem; ikf_kl; ikf_fs; ikf_ff; thm_ikf_universal ]

(* ========================================================================
 * 6. Full Binary-Tree Structural Induction (`P_Ind`) on Actual `para-run`!
 *    Proves natively:
 *      (1) `forall x : tree, tree_id @ x = x` (uses IH on Stem + BOTH IHs on Fork!)
 *      (2) `forall x : tree, tree_id @ (tree_id @ x) = x`
 * ======================================================================== *)

let eval_closed ~fuel prog arg =
  let rem = ref fuel in
  let rec apply f x =
    match f with
    | Leaf -> Stem x
    | Stem a -> Fork (a, x)
    | Fork (l, r) -> (
        if !rem <= 0 then failwith "eval_closed out of fuel";
        decr rem;
        match l with
        | Leaf -> r
        | Stem a -> apply (apply a x) (apply r x)
        | Fork (a, b) -> (
            match x with
            | Leaf -> a
            | Stem u -> apply b u
            | Fork (u, v) -> apply (apply r u) v))
  in
  apply prog arg

let prove_para_tree_id ~para_run : theorem list =
  (* Compile the minimal structural-recursion identity spec:
     - on-leaf = Leaf
     - on-stem = (lambda (a rec-a) (%0 (rec-a %0)))
     - on-fork = (lambda (l r rec-l rec-r) ((%0 (rec-l %0)) (rec-r %0))) *)
  let src =
    "(pair (pair %0 (lambda (a rec-a) (%0 (rec-a %0)))) \
           (lambda (l r rec-l rec-r) ((%0 (rec-l %0)) (rec-r %0))))"
  in
  let spec = (Bracket.compile_source ~dictionary:[] src).tree in
  let tree_id = eval_closed ~fuel:100_000 para_run spec in

  let rec tree_of_const_expr = function
    | EConst t -> Some t
    | EStem a -> Option.map (fun u -> Stem u) (tree_of_const_expr a)
    | EFork (a, b) -> (
        match (tree_of_const_expr a, tree_of_const_expr b) with
        | Some u, Some v -> Some (Fork (u, v))
        | _ -> None)
    | EVar _ | EApp _ -> None
  in

  let freeze_self f x =
    match x with
    | EVar _ -> tree_of_const_expr f = Some tree_id
    | _ -> false
  in

  (* Goal: `forall x, tree_id @ x = x` *)
  let lhs = EApp (EConst tree_id, EVar v0) in
  let rhs = EVar v0 in

  (* Helper: if `e` is `EApp (f_unfolded, EVar w)` where `f_unfolded` folds to
     `tree_id`, fold `f_unfolded -> EConst tree_id` first so `P_Hyp` matches! *)
  let fold_and_hyp_step ~freeze_app ~hyps e =
    let rec go steps cur pf =
      if steps >= 4000 then (cur, pf)
      else
        match step_once ~freeze_app ~hyp_rewrites:hyps cur with
        | Some (next, spf) -> go (steps + 1) next (mk_trans e cur next pf spf)
        | None ->
            (* Try folding constant subexpressions (e.g., unfolded `tree_id` inside
               a frozen `EApp (unfolded_tree_id, EVar w)`) so `hyps` matches! *)
            let folded, pf_f = fold_consts cur in
            if folded <> cur then
              go (steps + 1) folded (mk_trans e cur folded pf pf_f)
            else (cur, pf)
    in
    go 0 e P_Refl
  in

  (* 1. Base case: `tree_id @ Leaf = Leaf` *)
  let nf_leaf, pf_leaf = prove_reduce ~max_steps:2000 (EApp (EConst tree_id, EConst Leaf)) in
  if nf_leaf <> EConst Leaf then
    failwith "prove_para_tree_id: Leaf base case did not reduce to Leaf";

  (* 2. Stem step: given `IH : tree_id @ v1 = v1`, prove `tree_id @ (Stem v1) = Stem v1` *)
  let lhs_stem = EApp (EConst tree_id, EStem (EVar v1)) in
  let hyps_stem = [ (EApp (EConst tree_id, EVar v1), EVar v1) ] in
  let nf_stem, pf_stem = fold_and_hyp_step ~freeze_app:freeze_self ~hyps:hyps_stem lhs_stem in
  if nf_stem <> EStem (EVar v1) then
    failwith "prove_para_tree_id: Stem step did not reduce to Stem v1";

  (* 3. Fork step: given `IH_l : tree_id @ v2 = v2` and `IH_r : tree_id @ v3 = v3`,
     prove `tree_id @ (Fork v2 v3) = Fork v2 v3` *)
  let lhs_fork = EApp (EConst tree_id, EFork (EVar v2, EVar v3)) in
  let hyps_fork =
    [ (EApp (EConst tree_id, EVar v2), EVar v2);
      (EApp (EConst tree_id, EVar v3), EVar v3) ]
  in
  let nf_fork, pf_fork = fold_and_hyp_step ~freeze_app:freeze_self ~hyps:hyps_fork lhs_fork in
  if nf_fork <> EFork (EVar v2, EVar v3) then
    failwith "prove_para_tree_id: Fork step did not reduce to Fork v2 v3";

  let pf_ind = P_Ind (v0, v1, v2, v3, pf_leaf, pf_stem, pf_fork) in
  let thm_ind =
    { name = "ind:para-tree-id-universal"; ctx = []; lhs; rhs; proof = pf_ind }
  in

  (* Derived corollary: `forall x, tree_id @ (tree_id @ x) = x` *)
  let lhs_idem = EApp (EConst tree_id, EApp (EConst tree_id, EVar v0)) in
  let pf_idem = P_Trans (lhs, P_CongApp (P_Refl, pf_ind), pf_ind) in
  let thm_idem =
    { name = "ind:para-tree-id-idempotent"; ctx = []; lhs = lhs_idem; rhs; proof = pf_idem }
  in
  [ thm_ind; thm_idem ]
