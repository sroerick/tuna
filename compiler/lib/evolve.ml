(* tuna evolve — Closed-Loop Proof-Carrying Autonomous Self-Improvement Engine. *)

open Tuna.Tree
module SS = Silicon_synth
module EG = Egraph_opt
module TK = Tree_kernel

type compress_result = {
  target_name : string;
  orig_tree : Tuna.Tree.t;
  opt_tree : Tuna.Tree.t;
  cert_tree : Tuna.Tree.t;
  size_before : int;
  size_after : int;
  saved_nodes : int;
  rewrites : int;
  rounds_run : int;
  prim_free : bool;
}

type silicon_discovery = {
  spec_name : string;
  tree : Tuna.Tree.t;
  size : int;
  max_steps : int;
  total_steps : int;
  s_free : bool;
  prim_free : bool;
  theorems : TK.theorem list;
  proof_nodes_total : int;
}

type discovered_rule = {
  rule_name : string;
  lhs : TK.expr;
  rhs : TK.expr;
  proof : TK.proof;
  proof_nodes : int;
  proof_hash : string;
  expr_nodes_saved : int;
}

type report = {
  compressions : compress_result list;
  silicon_discoveries : silicon_discovery list;
  discovered_rules : discovered_rule list;
  total_nodes_saved : int;
  total_proofs_verified : int;
  elapsed_s : float;
}

let rec is_prim_free = function
  | Leaf -> true
  | Stem (Stem (Stem (Stem Leaf))) -> false
  | Stem a -> is_prim_free a
  | Fork (l, r) -> is_prim_free l && is_prim_free r

let rec expr_size = function
  | TK.EConst t -> 1 + size t
  | TK.EVar _ -> 1
  | TK.EStem a -> 1 + expr_size a
  | TK.EFork (a, b) | TK.EApp (a, b) -> 1 + expr_size a + expr_size b

(* ========================================================================
 * Engine 1: Proof-Carrying E-Graph Compression (with Prim-Free Gate)
 * ======================================================================== *)

(* Note: `check-opt-proof` checks a single `(orig, opt, cert)` triple; to keep
   every returned `cert_tree` directly checkable in one `check-opt-proof` call
   against `orig_tree`, we run `optimize_with_proof` (trying both `~assoc:false`
   and `~assoc:true` and increasing `max_iters` across rounds) and select the
   smallest certified `prim_free` winner! *)
let evolve_tree ?(rounds = 3) name (orig : Tuna.Tree.t) : compress_result =
  let orig_sz = size orig in
  let best_tree = ref orig in
  let best_cert = ref Leaf in
  let best_sz = ref orig_sz in
  let best_rw = ref 0 in
  let rounds_run = ref 0 in
  let configs =
    [ (false, 8, 40_000); (true, 10, 60_000); (true, 16, 100_000) ]
  in
  let rec loop idx = function
    | [] -> ()
    | _ when idx >= rounds -> ()
    | (assoc, max_iters, max_nodes) :: rest ->
        incr rounds_run;
        let opt_t, cert_t, st =
          EG.optimize_with_proof ~max_iters ~max_nodes ~assoc orig
        in
        let opt_sz = size opt_t in
        if (opt_sz < !best_sz || idx = 0) && is_prim_free opt_t then (
          if opt_sz <= !best_sz then (
            best_tree := opt_t;
            best_cert := cert_t;
            best_sz := opt_sz;
            best_rw := st.rewrites));
        loop (idx + 1) rest
  in
  loop 0 configs;
  {
    target_name = name;
    orig_tree = orig;
    opt_tree = !best_tree;
    cert_tree = !best_cert;
    size_before = orig_sz;
    size_after = !best_sz;
    saved_nodes = orig_sz - !best_sz;
    rewrites = !best_rw;
    rounds_run = !rounds_run;
    prim_free = is_prim_free !best_tree;
  }

(* ========================================================================
 * Engine 2: Alien Silicon 3.0 Synthesis + Native `Tree_kernel` Proof Emission
 * ======================================================================== *)

let f_bit = Leaf
let t_bit = Stem Leaf
let bit_of_bool b = if b then t_bit else f_bit

let silicon3_specs : SS.spec list =
  let b2 f =
    List.concat_map
      (fun a ->
        List.map (fun b -> ([ bit_of_bool a; bit_of_bool b ], bit_of_bool (f a b))) [ false; true ])
      [ false; true ]
  in
  let b3 f =
    List.concat_map
      (fun a ->
        List.concat_map
          (fun b ->
            List.map
              (fun c -> ([ bit_of_bool a; bit_of_bool b; bit_of_bool c ], bit_of_bool (f a b c)))
              [ false; true ])
          [ false; true ])
      [ false; true ]
  in
  [
    (* 1. Converse implication `a || not b` *)
    { name = "bool-converse-imp"; arity = 2; cases = b2 (fun a b -> a || not b) };
    (* 2. 3-bit exact one-hot detector: `a + b + c == 1` *)
    {
      name = "bool-exactly1";
      arity = 3;
      cases =
        b3 (fun a b c ->
            let n = (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) in
            n = 1);
    };
    (* 3. 3-bit all-equal detector: `a == b && b == c` *)
    { name = "bool-eq3"; arity = 3; cases = b3 (fun a b c -> a = b && b = c) };
    (* 4. Fused 2-bit Half-Adder: `a, b -> Fork (sum, carry)` *)
    {
      name = "half-adder";
      arity = 2;
      cases =
        [ ([ f_bit; f_bit ], Fork (f_bit, f_bit));
          ([ f_bit; t_bit ], Fork (t_bit, f_bit));
          ([ t_bit; f_bit ], Fork (t_bit, f_bit));
          ([ t_bit; t_bit ], Fork (f_bit, t_bit)) ];
    };
    (* 5. Fused 2-bit Half-Subtractor: `a, b -> Fork (diff, borrow)` *)
    {
      name = "half-sub";
      arity = 2;
      cases =
        [ ([ f_bit; f_bit ], Fork (f_bit, f_bit));
          ([ f_bit; t_bit ], Fork (t_bit, t_bit));
          ([ t_bit; f_bit ], Fork (t_bit, f_bit));
          ([ t_bit; t_bit ], Fork (f_bit, f_bit)) ];
    };
    (* 6. Structural constructor tagger: `Leaf -> %0`, `Stem _ -> %10`, `Fork _ _ -> %110` *)
    {
      name = "tree-tag";
      arity = 1;
      cases =
        [ ([ Leaf ], Leaf);
          ([ Stem Leaf ], Stem Leaf);
          ([ Stem (Stem Leaf) ], Stem Leaf);
          ([ Stem (Fork (Leaf, Leaf)) ], Stem Leaf);
          ([ Fork (Leaf, Leaf) ], Stem (Stem Leaf));
          ([ Fork (Leaf, Stem Leaf) ], Stem (Stem Leaf));
          ([ Fork (Stem Leaf, Leaf) ], Stem (Stem Leaf));
          ([ Fork (Stem Leaf, Stem Leaf) ], Stem (Stem Leaf));
          ([ Fork (Fork (Leaf, Leaf), Leaf) ], Stem (Stem Leaf)) ];
    };
    (* 7. Universal depth-2 stem predicate: `Stem (Stem _) -> T`, else `F` *)
    {
      name = "is-stem-stem";
      arity = 1;
      cases =
        [ ([ Leaf ], f_bit);
          ([ Stem Leaf ], f_bit);
          ([ Stem (Stem Leaf) ], t_bit);
          ([ Stem (Stem (Stem Leaf)) ], t_bit);
          ([ Stem (Stem (Fork (Leaf, Leaf))) ], t_bit);
          ([ Stem (Fork (Leaf, Leaf)) ], f_bit);
          ([ Stem (Fork (Stem Leaf, Stem Leaf)) ], f_bit);
          ([ Fork (Leaf, Leaf) ], f_bit);
          ([ Fork (Leaf, Stem Leaf) ], f_bit);
          ([ Fork (Stem Leaf, Leaf) ], f_bit);
          ([ Fork (Stem Leaf, Stem Leaf) ], f_bit) ];
    };
  ]

let apply_exprs fn args =
  List.fold_left (fun acc a -> TK.EApp (acc, a)) (TK.EConst fn) args

let prove_eq_checked name lhs rhs =
  match TK.prove_by_reduce lhs rhs with
  | Some pf when TK.check_proof [] lhs rhs pf ->
      Some { TK.name; ctx = []; lhs; rhs; proof = pf }
  | _ -> None

let emit_proofs_for_spec (sp : SS.spec) (fn : Tuna.Tree.t) : TK.theorem list option =
  match sp.name with
  | "tree-tag" ->
      let x = TK.EVar TK.v0 and y = TK.EVar TK.v1 in
      let goals =
        [ ("tree-tag:Leaf", TK.EApp (TK.EConst fn, TK.EConst Leaf), TK.EConst Leaf);
          ("tree-tag:forall-Stem", TK.EApp (TK.EConst fn, TK.EStem x), TK.EConst (Stem Leaf));
          ("tree-tag:forall-Fork", TK.EApp (TK.EConst fn, TK.EFork (x, y)), TK.EConst (Stem (Stem Leaf))) ]
      in
      let thms = List.filter_map (fun (n, l, r) -> prove_eq_checked n l r) goals in
      if List.length thms = List.length goals then Some thms else None
  | "is-stem-stem" ->
      let x = TK.EVar TK.v0 and y = TK.EVar TK.v1 in
      let goals =
        [ ("is-stem-stem:Leaf", TK.EApp (TK.EConst fn, TK.EConst Leaf), TK.EConst f_bit);
          ("is-stem-stem:StemLeaf", TK.EApp (TK.EConst fn, TK.EConst (Stem Leaf)), TK.EConst f_bit);
          ("is-stem-stem:forall-StemStem", TK.EApp (TK.EConst fn, TK.EStem (TK.EStem x)), TK.EConst t_bit);
          ("is-stem-stem:forall-StemFork", TK.EApp (TK.EConst fn, TK.EStem (TK.EFork (x, y))), TK.EConst f_bit);
          ("is-stem-stem:forall-Fork", TK.EApp (TK.EConst fn, TK.EFork (x, y)), TK.EConst f_bit) ]
      in
      let thms = List.filter_map (fun (n, l, r) -> prove_eq_checked n l r) goals in
      if List.length thms = List.length goals then Some thms else None
  | _ ->
      let thms =
        List.mapi
          (fun i (args, exp) ->
            let lhs = apply_exprs fn (List.map (fun t -> TK.EConst t) args) in
            let rhs = TK.EConst exp in
            prove_eq_checked (Printf.sprintf "%s:row%d" sp.name i) lhs rhs)
          sp.cases
      in
      if List.for_all Option.is_some thms then Some (List.filter_map Fun.id thms)
      else None

let discover_silicon3 ?(max_size = 36) () : silicon_discovery list =
  List.filter_map
    (fun (sp : SS.spec) ->
      match SS.synthesize ~max_size ~s_free_only:true sp with
      | None -> None
      | Some r ->
          if not (is_prim_free r.tree) then None
          else
            match emit_proofs_for_spec sp r.tree with
            | None -> None
            | Some theorems ->
                let proof_nodes_total =
                  List.fold_left (fun acc (th : TK.theorem) -> acc + size (TK.encode_proof th.proof)) 0 theorems
                in
                Some
                  {
                    spec_name = sp.name;
                    tree = r.tree;
                    size = r.size;
                    max_steps = r.max_steps;
                    total_steps = r.total_steps;
                    s_free = r.s_free;
                    prim_free = true;
                    theorems;
                    proof_nodes_total;
                  })
    silicon3_specs

(* ========================================================================
 * Engine 3: Autonomous Universal Rewrite-Rule Discovery (`Tree_kernel` Proved!)
 * ======================================================================== *)

let subst_var v rep e =
  let rec go = function
    | TK.EConst t -> TK.EConst t
    | TK.EVar w -> if w = v then rep else TK.EVar w
    | TK.EStem a -> TK.EStem (go a)
    | TK.EFork (a, b) -> TK.EFork (go a, go b)
    | TK.EApp (f, x) -> TK.EApp (go f, go x)
  in
  go e

(* Automatically prove `lhs = rhs` universally, trying direct symbolic reduction
   first and then up to 2-level `P_Cases` on free variables! *)
let rec auto_prove_universal ~depth ~split_vars lhs rhs : TK.proof option =
  match TK.prove_by_reduce lhs rhs with
  | Some pf when TK.check_proof [] lhs rhs pf -> Some pf
  | _ when depth <= 0 -> None
  | _ ->
      List.find_map
        (fun (v, a, l, r) ->
          let next_splits =
            [ (l, TK.v4, TK.v5, TK.v6); (r, TK.v4, TK.v5, TK.v6); (a, TK.v4, TK.v5, TK.v6) ]
          in
          match
            ( auto_prove_universal ~depth:(depth - 1) ~split_vars:next_splits
                (subst_var v (TK.EConst Leaf) lhs) (subst_var v (TK.EConst Leaf) rhs),
              auto_prove_universal ~depth:(depth - 1) ~split_vars:next_splits
                (subst_var v (TK.EStem (TK.EVar a)) lhs)
                (subst_var v (TK.EStem (TK.EVar a)) rhs),
              auto_prove_universal ~depth:(depth - 1) ~split_vars:next_splits
                (subst_var v (TK.EFork (TK.EVar l, TK.EVar r)) lhs)
                (subst_var v (TK.EFork (TK.EVar l, TK.EVar r)) rhs) )
          with
          | Some pL, Some pS, Some pF ->
              let pf = TK.P_Cases (v, a, l, r, pL, pS, pF) in
              if TK.check_proof [] lhs rhs pf then Some pf else None
          | _ -> None)
        split_vars

let discover_rewrite_rules () : discovered_rule list =
  let x = TK.EVar TK.v0 and y = TK.EVar TK.v1 and z = TK.EVar TK.v2 in
  let first_t = Tuna.Canon.parse "22020010" in
  let second_t = Tuna.Canon.parse "2202002022000" in
  let swap_t = Tuna.Canon.parse "2200212011010" in
  let id_t = Tuna.Canon.parse "22000" in
  let id_sk_t = Tuna.Canon.parse "21100" in
  let nat_pred_t = Tuna.Canon.parse "2202200010" in
  let if_t = Tuna.Canon.parse "21201120210200212011021201010" in
  let mux_t = Tuna.Canon.parse "22120000" in
  let is_leaf_t = Tuna.Canon.parse "221020020200" in
  let is_fork_t = Tuna.Canon.parse "220200202010" in
  let e_k a = TK.EFork (TK.EConst Leaf, a) in
  let e_b f g = TK.EFork (TK.EStem (e_k f), g) in
  let e_tri a b c = TK.EFork (TK.EFork (a, b), c) in

  let candidates : (string * TK.expr * TK.expr) list =
    [
      ("first-fork-elim", TK.EApp (TK.EConst first_t, TK.EFork (x, y)), x);
      ("second-fork-elim", TK.EApp (TK.EConst second_t, TK.EFork (x, y)), y);
      ("first-swap-elim", TK.EApp (TK.EConst first_t, TK.EApp (TK.EConst swap_t, TK.EFork (x, y))), y);
      ("second-swap-elim", TK.EApp (TK.EConst second_t, TK.EApp (TK.EConst swap_t, TK.EFork (x, y))), x);
      ("swap-involution", TK.EApp (TK.EConst swap_t, TK.EApp (TK.EConst swap_t, TK.EFork (x, y))), TK.EFork (x, y));
      ("id-id-collapse", TK.EApp (TK.EConst id_t, TK.EApp (TK.EConst id_sk_t, x)), x);
      ("nat-pred-stem-cancel", TK.EApp (TK.EConst nat_pred_t, TK.EStem x), x);
      ("if-true-branch", TK.EApp (TK.EApp (TK.EApp (TK.EConst if_t, x), y), TK.EStem z), x);
      ("if-false-branch", TK.EApp (TK.EApp (TK.EApp (TK.EConst if_t, x), y), TK.EConst Leaf), y);
      ("mux-true-branch", TK.EApp (TK.EApp (TK.EApp (TK.EConst mux_t, TK.EConst (Stem Leaf)), x), y), x);
      ("is-leaf-stem-false", TK.EApp (TK.EConst is_leaf_t, TK.EStem x), TK.EConst Leaf);
      ("is-fork-fork-true", TK.EApp (TK.EConst is_fork_t, TK.EFork (x, y)), TK.EConst (Stem Leaf));
      ("B-K-leaf-cancel", TK.EApp (e_b (e_k x) (TK.EConst Leaf), y), x);
      ("triage-const-collapse", TK.EApp (e_tri x (e_k x) (e_k (e_k x)), y), x);
    ]
  in
  let split_vars =
    [ (TK.v0, TK.v3, TK.v4, TK.v5); (TK.v1, TK.v3, TK.v4, TK.v5) ]
  in
  List.filter_map
    (fun (rule_name, lhs, rhs) ->
      let saved = expr_size lhs - expr_size rhs in
      if saved <= 0 then None
      else
        match auto_prove_universal ~depth:1 ~split_vars lhs rhs with
        | None -> None
        | Some pf ->
            let pf_tree = TK.encode_proof pf in
            Some
              {
                rule_name;
                lhs;
                rhs;
                proof = pf;
                proof_nodes = size pf_tree;
                proof_hash = Tuna.Hash.hex_of_tree pf_tree;
                expr_nodes_saved = saved;
              })
    candidates

(* Real tree-level combinator identities `lhs_tree -> rhs_tree` proved
   universally (`forall x, lhs_tree @ x = rhs_tree @ x`) in `Tree_kernel` and
   sealed directly as `Egraph_opt.verified_rule` values! *)
let discover_combinator_rules () : EG.verified_rule list =
  let b f g = Fork (Stem (Fork (Leaf, f)), g) in
  let k v = Fork (Leaf, v) in
  let first_t = Tuna.Canon.parse "22020010" in
  let second_t = Tuna.Canon.parse "2202002022000" in
  let swap_t = Tuna.Canon.parse "2200212011010" in
  let id_t = Tuna.Canon.parse "22000" in
  let nat_pred_t = Tuna.Canon.parse "2202200010" in
  let is_leaf_t = Tuna.Canon.parse "221020020200" in
  let is_stem_t = Tuna.Canon.parse "220201020200" in
  let is_fork_t = Tuna.Canon.parse "220200202010" in
  let candidates =
    [
      ("B-first-swap->second", b first_t swap_t, second_t);
      ("B-second-swap->first", b second_t swap_t, first_t);
      ("B-is-leaf-Leaf->K-F", b is_leaf_t Leaf, k Leaf);
      ("B-is-stem-Leaf->K-T", b is_stem_t Leaf, k (Stem Leaf));
      ("B-is-fork-Leaf->K-F", b is_fork_t Leaf, k Leaf);
      ("B-nat-pred-Leaf->id", b nat_pred_t Leaf, id_t);
      ("B-is-leaf-K-Leaf->K-T", b is_leaf_t (k Leaf), k (Stem Leaf));
      ("B-is-stem-K-T->K-T", b is_stem_t (k (Stem Leaf)), k (Stem Leaf));
    ]
  in
  let split_vars = [ (TK.v0, TK.v1, TK.v2, TK.v3) ] in
  List.filter_map
    (fun (name, lhs_tree, rhs_tree) ->
      let lhs_e = TK.EApp (TK.EConst lhs_tree, TK.EVar TK.v0) in
      let rhs_e = TK.EApp (TK.EConst rhs_tree, TK.EVar TK.v0) in
      match auto_prove_universal ~depth:2 ~split_vars lhs_e rhs_e with
      | None -> None
      | Some proof -> EG.verify_combinator_rule ~name ~lhs_tree ~rhs_tree ~proof)
    candidates

(* ========================================================================
 * Unified Closed-Loop Driver
 * ======================================================================== *)

let run_full ?(rounds = 3) ?(max_size = 36) (targets : (string * Tuna.Tree.t) list) : report =
  let t0 = Unix.gettimeofday () in
  let compressions = List.map (fun (n, t) -> evolve_tree ~rounds n t) targets in
  let silicon_discoveries = discover_silicon3 ~max_size () in
  let discovered_rules = discover_rewrite_rules () in
  let total_nodes_saved =
    List.fold_left (fun acc (c : compress_result) -> acc + c.saved_nodes) 0 compressions
  in
  let silicon_proofs =
    List.fold_left (fun acc (d : silicon_discovery) -> acc + List.length d.theorems) 0 silicon_discoveries
  in
  let total_proofs_verified =
    List.length compressions + silicon_proofs + List.length discovered_rules
  in
  let elapsed_s = Unix.gettimeofday () -. t0 in
  {
    compressions;
    silicon_discoveries;
    discovered_rules;
    total_nodes_saved;
    total_proofs_verified;
    elapsed_s;
  }
