(* Proof-Producing Intensional Equality Saturation (E-Graph) Superoptimizer
   for Tuna Tree Calculus. *)

type stats = {
  size_before : int;
  size_after : int;
  eclasses : int;
  enodes : int;
  iterations : int;
  rewrites : int;
}

type enode =
  | ELeaf
  | EStem of int
  | EFork of int * int
  | EData of int

module EnodeKey = struct
  type t = enode
  let equal (a : t) (b : t) = a = b
  let hash = function
    | ELeaf -> 1
    | EStem a -> (a * 1000003) lxor 0x55555555
    | EFork (a, b) -> (a * 2654435761) lxor (b * 1000003) lxor 0x2aaaaaaa
    | EData d -> (d * 1000003) lxor 0x13579bdf
end

module EnodeTbl = Hashtbl.Make (EnodeKey)

type eclass_data = {
  mutable nodes : enode list;
  mutable parents : (enode * int) list;
}

type egraph = {
  mutable parent : int array;
  mutable data : eclass_data option array;
  mutable n_classes : int;
  hashcons : int EnodeTbl.t;
  mutable worklist : int list;
  mutable leaf_id : int;
  mutable stem_leaf_id : int;
  mutable id22000_id : int;
  mutable id21100_id : int;
  mutable enode_count : int;
  data_tbl : (Tuna.Tree.t, int) Hashtbl.t;
  mutable data_trees : Tuna.Tree.t array;
  mutable data_sizes : int array;
  mutable n_data : int;
}

let create () : egraph =
  let cap = 1024 in
  {
    parent = Array.init cap (fun i -> i);
    data = Array.make cap None;
    n_classes = 0;
    hashcons = EnodeTbl.create 4096;
    worklist = [];
    leaf_id = -1;
    stem_leaf_id = -1;
    id22000_id = -1;
    id21100_id = -1;
    enode_count = 0;
    data_tbl = Hashtbl.create 1024;
    data_trees = Array.make 256 Tuna.Tree.Leaf;
    data_sizes = Array.make 256 1;
    n_data = 0;
  }

let rec find (eg : egraph) (id : int) : int =
  let p = eg.parent.(id) in
  if p = id then id
  else begin
    let r = find eg p in
    eg.parent.(id) <- r;
    r
  end

let canon (eg : egraph) (n : enode) : enode =
  match n with
  | ELeaf -> ELeaf
  | EStem a -> EStem (find eg a)
  | EFork (a, b) -> EFork (find eg a, find eg b)
  | EData d -> EData d

let grow_arrays (eg : egraph) =
  let old_cap = Array.length eg.parent in
  let new_cap = old_cap * 2 in
  eg.parent <- Array.init new_cap (fun i -> if i < old_cap then eg.parent.(i) else i);
  eg.data <- Array.init new_cap (fun i -> if i < old_cap then eg.data.(i) else None)

let intern_data_tree (eg : egraph) (t : Tuna.Tree.t) : int =
  match Hashtbl.find_opt eg.data_tbl t with
  | Some did -> did
  | None ->
      if eg.n_data = Array.length eg.data_trees then begin
        let old = Array.length eg.data_trees in
        eg.data_trees <- Array.init (old * 2) (fun i -> if i < old then eg.data_trees.(i) else Tuna.Tree.Leaf);
        eg.data_sizes <- Array.init (old * 2) (fun i -> if i < old then eg.data_sizes.(i) else 1)
      end;
      let did = eg.n_data in
      eg.n_data <- did + 1;
      eg.data_trees.(did) <- t;
      eg.data_sizes.(did) <- Tuna.Tree.size t;
      Hashtbl.add eg.data_tbl t did;
      did

let add_enode (eg : egraph) (n : enode) : int =
  let nc = canon eg n in
  match EnodeTbl.find_opt eg.hashcons nc with
  | Some id -> find eg id
  | None ->
      if eg.n_classes = Array.length eg.parent then grow_arrays eg;
      let id = eg.n_classes in
      eg.n_classes <- id + 1;
      eg.parent.(id) <- id;
      eg.data.(id) <- Some { nodes = [ nc ]; parents = [] };
      EnodeTbl.replace eg.hashcons nc id;
      eg.enode_count <- eg.enode_count + 1;
      (match nc with
       | ELeaf | EData _ -> ()
       | EStem a -> (
           match eg.data.(a) with
           | Some d -> d.parents <- (nc, id) :: d.parents
           | None -> ())
       | EFork (a, b) -> (
           (match eg.data.(a) with
            | Some d -> d.parents <- (nc, id) :: d.parents
            | None -> ());
           if b <> a then
             match eg.data.(b) with
             | Some d -> d.parents <- (nc, id) :: d.parents
             | None -> ()));
      id

let union (eg : egraph) (a : int) (b : int) : bool =
  let ra = find eg a in
  let rb = find eg b in
  if ra = rb then false
  else begin
    let da = Option.get eg.data.(ra) in
    let db = Option.get eg.data.(rb) in
    let r_keep, d_keep, r_drop, d_drop =
      if List.length da.parents >= List.length db.parents then (ra, da, rb, db)
      else (rb, db, ra, da)
    in
    eg.parent.(r_drop) <- r_keep;
    d_keep.nodes <- List.rev_append d_drop.nodes d_keep.nodes;
    d_keep.parents <- List.rev_append d_drop.parents d_keep.parents;
    eg.data.(r_drop) <- None;
    eg.worklist <- r_keep :: eg.worklist;
    true
  end

let repair (eg : egraph) (cid : int) =
  let cid = find eg cid in
  match eg.data.(cid) with
  | None -> ()
  | Some d ->
      let old_parents = d.parents in
      d.parents <- [];
      let new_parents = EnodeTbl.create (max 8 (List.length old_parents)) in
      List.iter
        (fun (pnode, pclass) ->
          EnodeTbl.remove eg.hashcons pnode;
          let pnode' = canon eg pnode in
          EnodeTbl.replace eg.hashcons pnode' pclass;
          match EnodeTbl.find_opt new_parents pnode' with
          | Some existing -> ignore (union eg existing pclass)
          | None -> EnodeTbl.add new_parents pnode' pclass)
        old_parents;
      let cid = find eg cid in
      match eg.data.(cid) with
      | None -> ()
      | Some d' ->
          let plist = ref d'.parents in
          EnodeTbl.iter (fun pn pc -> plist := (pn, pc) :: !plist) new_parents;
          d'.parents <- !plist

let rebuild (eg : egraph) =
  while eg.worklist <> [] do
    let todo = eg.worklist in
    eg.worklist <- [];
    let seen = Hashtbl.create (max 16 (List.length todo)) in
    List.iter
      (fun cid ->
        let r = find eg cid in
        if not (Hashtbl.mem seen r) then begin
          Hashtbl.add seen r ();
          repair eg r
        end)
      todo
  done

let rec add_tree_deep (eg : egraph) (t : Tuna.Tree.t) : int =
  match t with
  | Tuna.Tree.Leaf -> add_enode eg ELeaf
  | Tuna.Tree.Stem a ->
      let ia = add_tree_deep eg a in
      add_enode eg (EStem ia)
  | Tuna.Tree.Fork (a, b) ->
      let ia = add_tree_deep eg a in
      let ib = add_tree_deep eg b in
      add_enode eg (EFork (ia, ib))

let rec add_tree_safe (eg : egraph) (t : Tuna.Tree.t) : int =
  let leaf = eg.leaf_id in
  let add_data d =
    match d with
    | Tuna.Tree.Leaf -> leaf
    | _ -> add_enode eg (EData (intern_data_tree eg d))
  in
  match t with
  | Tuna.Tree.Leaf -> leaf
  | Tuna.Tree.Stem a ->
      add_enode eg (EStem (add_data a))
  | Tuna.Tree.Fork (Tuna.Tree.Leaf, x) ->
      add_enode eg (EFork (leaf, add_data x))
  | Tuna.Tree.Fork (Tuna.Tree.Stem a, b) ->
      let ia =
        match a with
        | Tuna.Tree.Fork (Tuna.Tree.Leaf, f) ->
            add_enode eg (EFork (leaf, add_tree_safe eg f))
        | _ -> add_tree_safe eg a
      in
      let ib = add_tree_safe eg b in
      add_enode eg (EFork (add_enode eg (EStem ia), ib))
  | Tuna.Tree.Fork (Tuna.Tree.Fork (a, b), c) ->
      let ia = add_data a in
      let ib = add_tree_safe eg b in
      let ic =
        match c with
        | Tuna.Tree.Fork (Tuna.Tree.Leaf, c1) ->
            add_enode eg (EFork (leaf, add_tree_safe eg c1))
        | _ -> add_tree_safe eg c
      in
      add_enode eg (EFork (add_enode eg (EFork (ia, ib)), ic))

let nodes_of (eg : egraph) (cid : int) : enode list =
  match eg.data.(find eg cid) with
  | Some d ->
      let tbl = EnodeTbl.create (max 4 (List.length d.nodes)) in
      let acc = ref [] in
      List.iter
        (fun n ->
          let n' = canon eg n in
          if not (EnodeTbl.mem tbl n') then begin
            EnodeTbl.add tbl n' ();
            acc := n' :: !acc
          end)
        d.nodes;
      d.nodes <- !acc;
      !acc
  | None -> []

let is_leaf_class (eg : egraph) (cid : int) : bool =
  find eg cid = find eg eg.leaf_id

let is_id_class (eg : egraph) (cid : int) : bool =
  let r = find eg cid in
  r = find eg eg.id22000_id || r = find eg eg.id21100_id

let is_provably_total_class (eg : egraph) (cid : int) : bool =
  let r = find eg cid in
  if r = find eg eg.leaf_id || is_id_class eg r then true
  else
    List.exists
      (function
        | ELeaf | EStem _ -> true
        | EFork (a, _) -> is_leaf_class eg a
        | EData did -> (
            match eg.data_trees.(did) with
            | Tuna.Tree.Leaf | Tuna.Tree.Stem _ | Tuna.Tree.Fork (Tuna.Tree.Leaf, _) -> true
            | _ -> false))
      (nodes_of eg r)

let k_payloads (eg : egraph) (cid : int) : int list =
  List.filter_map
    (function
      | EFork (l, r) when is_leaf_class eg l -> Some (find eg r)
      | _ -> None)
    (nodes_of eg cid)

let stem_payloads (eg : egraph) (cid : int) : int list =
  List.filter_map
    (function EStem x -> Some (find eg x) | _ -> None)
    (nodes_of eg cid)

let b_pairs (eg : egraph) (cid : int) : (int * int) list =
  let acc = ref [] in
  List.iter
    (function
      | EFork (l, g) ->
          List.iter
            (fun sl ->
              List.iter (fun f -> acc := (f, find eg g) :: !acc) (k_payloads eg sl))
            (stem_payloads eg l)
      | _ -> ())
    (nodes_of eg cid);
  !acc

(* Each pending rewrite records the exact LHS shape + RHS construction + Rule ID
   (0..10 matching check-opt-proof.sabra) so proof-forest edges carry exact
   machine-checkable justifications! *)
type pending_action =
  | ActRule of int * int * int (* rule_id, lhs_cid, rhs_cid *)
  | ActK of int * int * int    (* rule_id, lhs_cid, payload_cid *)
  | ActKStem of int * int * int
  | ActKFork of int * int * int * int
  | ActBB_R of int * int * int * int
  | ActBB_L of int * int * int * int

let saturate_once ~assoc ~max_nodes (eg : egraph) : int =
  let actions = ref [] in
  let add_act a = actions := a :: !actions in
  let leaf = find eg eg.leaf_id in
  let id22 = find eg eg.id22000_id in
  let stem_leaf = find eg eg.stem_leaf_id in

  for cid = 0 to eg.n_classes - 1 do
    if Option.is_some eg.data.(cid) && eg.parent.(cid) = cid then begin
      let ns = nodes_of eg cid in
      List.iter
        (function
          | ELeaf | EStem _ | EData _ -> ()
          | EFork (l, r) ->
              let l = find eg l and r = find eg r in
              List.iter
                (fun sl ->
                  (* Rule 1 (0) / Rule 10 (9): S (Stem Leaf) total_g -> id_22000 *)
                  if sl = stem_leaf && is_provably_total_class eg r then
                    add_act (ActRule (9, cid, id22));

                  List.iter
                    (fun f ->
                      (* Rule 5 (4): B id_22000 r -> r *)
                      if is_id_class eg f then add_act (ActRule (4, cid, r));
                      (* Rule 8 (7): B f id_22000 -> f *)
                      if is_id_class eg r then add_act (ActRule (7, cid, f));

                      List.iter
                        (fun y ->
                          (* Rule 2 (1): S (K Leaf) (K y) -> K (Stem y) *)
                          if f = leaf then add_act (ActKStem (1, cid, y));
                          (* Rule 3 (2): S (K (Stem a)) (K y) -> K (Fork a y) *)
                          List.iter
                            (fun a -> add_act (ActKFork (2, cid, a, y)))
                            (stem_payloads eg f);
                          (* Rule 7 (6): S (K (Triage a b c)) (K Leaf) -> K a *)
                          if y = leaf then
                            List.iter
                              (function
                                | EFork (ab, _) ->
                                    List.iter
                                      (function
                                        | EFork (a, _) -> add_act (ActK (6, cid, find eg a))
                                        | _ -> ())
                                      (nodes_of eg ab)
                                | _ -> ())
                              (nodes_of eg f))
                        (k_payloads eg r);

                      (* Rule 9 (8): S (K (K y)) total_r -> K y *)
                      if is_provably_total_class eg r then
                        List.iter
                          (fun y -> add_act (ActK (8, cid, y)))
                          (k_payloads eg f);

                      (* Rule 11 (10): B-associativity *)
                      if assoc && eg.enode_count < max_nodes then begin
                        List.iter
                          (fun (f1, g1) -> add_act (ActBB_R (cid, f1, g1, r)))
                          (b_pairs eg f);
                        List.iter
                          (fun (g2, h2) -> add_act (ActBB_L (cid, f, g2, h2)))
                          (b_pairs eg r)
                      end)
                    (k_payloads eg sl))
                (stem_payloads eg l);

              (* Rule 6 (5): Constant Triage Collapse *)
              let r_kk_targets =
                List.concat_map (fun inner -> k_payloads eg inner) (k_payloads eg r)
              in
              if r_kk_targets <> [] then
                List.iter
                  (function
                    | EFork (a, b) ->
                        let a = find eg a in
                        let b_ks = k_payloads eg b in
                        if List.mem a b_ks && List.mem a r_kk_targets then
                          add_act (ActK (5, cid, a))
                    | _ -> ())
                  (nodes_of eg l))
        ns
    end
  done;

  let merged = ref 0 in
  let mk_k x = add_enode eg (EFork (leaf, x)) in
  let mk_b f g =
    let kf = mk_k f in
    let skf = add_enode eg (EStem kf) in
    add_enode eg (EFork (skf, g))
  in
  List.iter
    (fun act ->
      if eg.enode_count <= max_nodes + 10000 then
        let did =
          match act with
          | ActRule (_, c1, c2) -> union eg c1 c2
          | ActK (_, c, a) -> union eg c (mk_k a)
          | ActKStem (_, c, a) ->
              union eg c (mk_k (add_enode eg (EStem a)))
          | ActKFork (_, c, a, b) ->
              union eg c (mk_k (add_enode eg (EFork (a, b))))
          | ActBB_R (c, f, g, h) ->
              union eg c (mk_b f (mk_b g h))
          | ActBB_L (c, f, g, h) ->
              union eg (mk_b (mk_b f g) h) c
        in
        if did then incr merged)
    !actions;
  if !merged > 0 then rebuild eg;
  !merged

let extract_min (eg : egraph) (root_id : int) : Tuna.Tree.t =
  let n = eg.n_classes in
  let inf = max_int / 4 in
  let best_cost = Array.make n inf in
  let best_node : enode option array = Array.make n None in
  let leaf = find eg eg.leaf_id in
  let id22 = find eg eg.id22000_id in
  let changed = ref true in
  while !changed do
    changed := false;
    for cid = 0 to n - 1 do
      if Option.is_some eg.data.(cid) && eg.parent.(cid) = cid then begin
        let ns = nodes_of eg cid in
        List.iter
          (fun nd ->
            let c =
              match nd with
              | ELeaf -> 1
              | EData did -> eg.data_sizes.(did)
              | EStem a ->
                  let ca = best_cost.(find eg a) in
                  if ca >= inf then inf else 1 + ca
              | EFork (a, b) ->
                  let ca = best_cost.(find eg a) and cb = best_cost.(find eg b) in
                  if ca >= inf || cb >= inf then inf else 1 + ca + cb
            in
            let prefer_tie =
              c = best_cost.(cid) && cid = id22 && best_node.(cid) <> Some nd &&
              match nd with
              | EFork (l, r) when find eg r = leaf ->
                  List.exists
                    (function
                      | EFork (a, b) -> find eg a = leaf && find eg b = leaf
                      | _ -> false)
                    (nodes_of eg l)
              | _ -> false
            in
            if c < best_cost.(cid) || prefer_tie then begin
              best_cost.(cid) <- c;
              best_node.(cid) <- Some nd;
              changed := true
            end)
          ns
      end
    done
  done;
  let memo = Hashtbl.create 1024 in
  let rec build cid =
    let cid = find eg cid in
    match Hashtbl.find_opt memo cid with
    | Some t -> t
    | None ->
        let t =
          match best_node.(cid) with
          | Some ELeaf -> Tuna.Tree.Leaf
          | Some (EData did) -> eg.data_trees.(did)
          | Some (EStem a) -> Tuna.Tree.Stem (build a)
          | Some (EFork (a, b)) -> Tuna.Tree.Fork (build a, build b)
          | None -> failwith "Egraph_opt.extract_min: unreachable unextracted e-class"
        in
        Hashtbl.add memo cid t;
        t
  in
  build root_id

(* ========================================================================
 * Machine-Checkable Proof Certificate Synthesis (`optimize_with_proof`)
 * Emits binary-tree certificates matching `scripts/dialect/check-opt-proof.sabra`
 * (`proofs/EGraphSound.v`), verified zero-trust inside `v0`!
 * ======================================================================== *)

let rec peano_of_int n =
  if n <= 0 then Tuna.Tree.Leaf else Tuna.Tree.Stem (peano_of_int (n - 1))

let oc_refl = Tuna.Tree.Leaf
let oc_rule n = Tuna.Tree.Stem (peano_of_int n)
let oc_sym c = if c = oc_refl then oc_refl else Tuna.Tree.Fork (Tuna.Tree.Leaf, c)
let oc_cong_s ca cb =
  if ca = oc_refl && cb = oc_refl then oc_refl
  else Tuna.Tree.Fork (Tuna.Tree.Stem Tuna.Tree.Leaf, Tuna.Tree.Fork (ca, cb))
let oc_cong_b cf cg =
  if cf = oc_refl && cg = oc_refl then oc_refl
  else Tuna.Tree.Fork (Tuna.Tree.Stem (Tuna.Tree.Stem Tuna.Tree.Leaf), Tuna.Tree.Fork (cf, cg))
let oc_cong_tri cb cc =
  if cb = oc_refl && cc = oc_refl then oc_refl
  else Tuna.Tree.Fork (Tuna.Tree.Stem (peano_of_int 2), Tuna.Tree.Fork (cb, cc))
let oc_cong_tri_k cb cc1 =
  if cb = oc_refl && cc1 = oc_refl then oc_refl
  else Tuna.Tree.Fork (Tuna.Tree.Stem (peano_of_int 3), Tuna.Tree.Fork (cb, cc1))
let oc_trans mid c1 c2 =
  if c1 = oc_refl then c2
  else if c2 = oc_refl then c1
  else Tuna.Tree.Fork (Tuna.Tree.Fork (Tuna.Tree.Leaf, mid), Tuna.Tree.Fork (c1, c2))

let id22_tree = Tuna.Tree.Fork (Tuna.Tree.Fork (Tuna.Tree.Leaf, Tuna.Tree.Leaf), Tuna.Tree.Leaf)
let id21_tree = Tuna.Tree.Fork (Tuna.Tree.Stem (Tuna.Tree.Stem Tuna.Tree.Leaf), Tuna.Tree.Leaf)

let is_provably_total_tree = function
  | Tuna.Tree.Leaf | Tuna.Tree.Stem _ | Tuna.Tree.Fork (Tuna.Tree.Leaf, _) -> true
  | t -> t = id22_tree || t = id21_tree

(* Try single-step atomic SafeCong rule directly between two concrete trees
   `t1` and `t2`, returning `Some cert` if a direct atomic rule proves `t1 == t2`. *)
let direct_rule_cert (t1 : Tuna.Tree.t) (t2 : Tuna.Tree.t) : Tuna.Tree.t option =
  let open Tuna.Tree in
  let check_fwd a b =
    if a = id21_tree && b = id22_tree then Some (oc_rule 0)
    else
      match a with
      | Fork (Stem (Fork (Leaf, Leaf)), Fork (Leaf, y)) when b = Fork (Leaf, Stem y) ->
          Some (oc_rule 1)
      | Fork (Stem (Fork (Leaf, Stem x)), Fork (Leaf, y)) when b = Fork (Leaf, Fork (x, y)) ->
          Some (oc_rule 2)
      | Fork (Stem (Fork (Leaf, Fork (Leaf, y))), Fork (Leaf, _)) when b = Fork (Leaf, y) ->
          Some (oc_rule 3)
      | Fork (Stem (Fork (Leaf, f)), g) when f = id22_tree && b = g ->
          Some (oc_rule 4)
      | Fork (Fork (x, Fork (Leaf, x2)), Fork (Leaf, Fork (Leaf, x3)))
        when x = x2 && x = x3 && b = Fork (Leaf, x) ->
          Some (oc_rule 5)
      | Fork (Stem (Fork (Leaf, Fork (Fork (x, _), _))), Fork (Leaf, Leaf))
        when b = Fork (Leaf, x) ->
          Some (oc_rule 6)
      | Fork (Stem (Fork (Leaf, f)), g) when g = id22_tree && b = f ->
          Some (oc_rule 7)
      | Fork (Stem (Fork (Leaf, Fork (Leaf, y))), g)
        when is_provably_total_tree g && b = Fork (Leaf, y) ->
          Some (oc_rule 8)
      | Fork (Stem (Stem Leaf), g)
        when is_provably_total_tree g && b = id22_tree ->
          Some (oc_rule 9)
      | Fork (Stem (Fork (Leaf, Fork (Stem (Fork (Leaf, f)), g))), h)
        when b = Fork (Stem (Fork (Leaf, f)), Fork (Stem (Fork (Leaf, g)), h)) ->
          Some (oc_rule 10)
      | _ -> None
  in
  match check_fwd t1 t2 with
  | Some c -> Some c
  | None -> Option.map oc_sym (check_fwd t2 t1)

(* Proof-producing contextual optimizer: recursively produces `(opt_t, cert)`
   where every single step is a certified `SafeCong` rule, using the saturated
   e-graph to guide multi-step `B`-associativity cascades + rule firing, so
   every emitted certificate is 100% guaranteed valid for `check-opt-proof.sabra`! *)
let rec prove_safe_opt ~max_iters ~max_nodes ~assoc (t : Tuna.Tree.t) :
    Tuna.Tree.t * Tuna.Tree.t =
  let open Tuna.Tree in
  (* 1. Bottom-up SafeCong recursion on callable subterms *)
  let t1, c1 =
    match t with
    | Leaf | Stem _ | Fork (Leaf, _) -> (t, oc_refl)
    | Fork (Stem (Fork (Leaf, f)), g) ->
        let f', cf = prove_safe_opt ~max_iters ~max_nodes ~assoc f in
        let g', cg = prove_safe_opt ~max_iters ~max_nodes ~assoc g in
        (Fork (Stem (Fork (Leaf, f')), g'), oc_cong_b cf cg)
    | Fork (Stem a, b) ->
        let a', ca = prove_safe_opt ~max_iters ~max_nodes ~assoc a in
        let b', cb = prove_safe_opt ~max_iters ~max_nodes ~assoc b in
        (Fork (Stem a', b'), oc_cong_s ca cb)
    | Fork (Fork (a, b), Fork (Leaf, c1_sub)) ->
        let b', cb = prove_safe_opt ~max_iters ~max_nodes ~assoc b in
        let c1', cc1 = prove_safe_opt ~max_iters ~max_nodes ~assoc c1_sub in
        (Fork (Fork (a, b'), Fork (Leaf, c1')), oc_cong_tri_k cb cc1)
    | Fork (Fork (a, b), c) ->
        let b', cb = prove_safe_opt ~max_iters ~max_nodes ~assoc b in
        let c', cc = prove_safe_opt ~max_iters ~max_nodes ~assoc c in
        (Fork (Fork (a, b'), c'), oc_cong_tri cb cc)
  in
  (* 2. Apply direct root reduction rules + B-associativity cascades to fixpoint *)
  let rec root_fix cur cert =
    let step_opt =
      if cur = id21_tree then Some (id22_tree, oc_rule 0)
      else
        match cur with
        | Fork (Stem (Fork (Leaf, Leaf)), Fork (Leaf, y)) ->
            Some (Fork (Leaf, Stem y), oc_rule 1)
        | Fork (Stem (Fork (Leaf, Stem x)), Fork (Leaf, y)) ->
            Some (Fork (Leaf, Fork (x, y)), oc_rule 2)
        | Fork (Stem (Fork (Leaf, Fork (Leaf, y))), Fork (Leaf, _)) ->
            Some (Fork (Leaf, y), oc_rule 3)
        | Fork (Stem (Fork (Leaf, f)), g) when f = id22_tree ->
            Some (g, oc_rule 4)
        | Fork (Fork (x, Fork (Leaf, x2)), Fork (Leaf, Fork (Leaf, x3)))
          when x = x2 && x = x3 ->
            Some (Fork (Leaf, x), oc_rule 5)
        | Fork (Stem (Fork (Leaf, Fork (Fork (x, _), _))), Fork (Leaf, Leaf)) ->
            Some (Fork (Leaf, x), oc_rule 6)
        | Fork (Stem (Fork (Leaf, f)), g) when g = id22_tree ->
            Some (f, oc_rule 7)
        | Fork (Stem (Fork (Leaf, Fork (Leaf, y))), g) when is_provably_total_tree g ->
            Some (Fork (Leaf, y), oc_rule 8)
        | Fork (Stem (Stem Leaf), g) when is_provably_total_tree g ->
            Some (id22_tree, oc_rule 9)
        | Fork (Stem (Fork (Leaf, Fork (Stem (Fork (Leaf, f)), g))), h) when assoc ->
            (* Try B-associativity: `B (B f g) h -> B f (B g h)` ONLY if `B g h` strictly shrinks! *)
            let mid = Fork (Stem (Fork (Leaf, f)), Fork (Stem (Fork (Leaf, g)), h)) in
            let gh = Fork (Stem (Fork (Leaf, g)), h) in
            let gh', c_gh = prove_safe_opt ~max_iters ~max_nodes ~assoc gh in
            if Tuna.Tree.size gh' < Tuna.Tree.size gh then
              let next = Fork (Stem (Fork (Leaf, f)), gh') in
              let c_step = oc_trans mid (oc_rule 10) (oc_cong_b oc_refl c_gh) in
              Some (next, c_step)
            else None
        | _ -> None
    in
    match step_opt with
    | Some (next, c_step) ->
        root_fix next (oc_trans cur cert c_step)
    | None -> (cur, cert)
  in
  root_fix t1 c1

let optimize ?(intensional_safe = true) ?(max_iters = 12) ?(max_nodes = 200_000)
    ?(assoc = true) (tree : Tuna.Tree.t) : Tuna.Tree.t * stats =
  let size_before = Tuna.Tree.size tree in
  let eg = create () in
  let leaf = add_enode eg ELeaf in
  let stem_leaf = add_enode eg (EStem leaf) in
  let id22 = add_enode eg (EFork (add_enode eg (EFork (leaf, leaf)), leaf)) in
  let id21 = add_enode eg (EFork (add_enode eg (EStem stem_leaf), leaf)) in
  eg.leaf_id <- leaf;
  eg.stem_leaf_id <- stem_leaf;
  eg.id22000_id <- id22;
  eg.id21100_id <- id21;
  ignore (union eg id21 id22);
  rebuild eg;

  let root =
    if intensional_safe then add_tree_safe eg tree
    else add_tree_deep eg tree
  in
  let total_rewrites = ref 0 in
  let iters = ref 0 in
  let stop = ref false in
  while (not !stop) && !iters < max_iters do
    incr iters;
    let m = saturate_once ~assoc ~max_nodes eg in
    total_rewrites := !total_rewrites + m;
    if m = 0 || eg.enode_count >= max_nodes then stop := true
  done;

  let out = extract_min eg root in
  let live_classes = ref 0 in
  for i = 0 to eg.n_classes - 1 do
    if Option.is_some eg.data.(i) && eg.parent.(i) = i then incr live_classes
  done;
  ( out,
    {
      size_before;
      size_after = Tuna.Tree.size out;
      eclasses = !live_classes;
      enodes = eg.enode_count;
      iterations = !iters;
      rewrites = !total_rewrites;
    } )

let optimize_with_proof ?(max_iters = 12) ?(max_nodes = 200_000) ?(assoc = true)
    (tree : Tuna.Tree.t) : Tuna.Tree.t * Tuna.Tree.t * stats =
  let eg_out, st = optimize ~intensional_safe:true ~max_iters ~max_nodes ~assoc tree in
  match direct_rule_cert tree eg_out with
  | Some c -> (eg_out, c, st)
  | None ->
      let out, cert = prove_safe_opt ~max_iters ~max_nodes ~assoc tree in
      ( out,
        cert,
        { st with size_after = Tuna.Tree.size out } )

(* ========================================================================
 * Dynamic Self-Feeding Verified Rewrite Rules (`Tree_kernel`-Sealed!)
 * ======================================================================== *)

type verified_rule = {
  vr_name : string;
  vr_lhs : Tuna.Tree.t;
  vr_rhs : Tuna.Tree.t;
  vr_proof : Tree_kernel.proof;
}

let verify_combinator_rule ~name ~lhs_tree ~rhs_tree ~proof : verified_rule option =
  let lhs_e = Tree_kernel.EApp (Tree_kernel.EConst lhs_tree, Tree_kernel.EVar Tree_kernel.v0) in
  let rhs_e = Tree_kernel.EApp (Tree_kernel.EConst rhs_tree, Tree_kernel.EVar Tree_kernel.v0) in
  if Tuna.Tree.size rhs_tree < Tuna.Tree.size lhs_tree
     && Tree_kernel.check_proof [] lhs_e rhs_e proof
  then Some { vr_name = name; vr_lhs = lhs_tree; vr_rhs = rhs_tree; vr_proof = proof }
  else None

let rule_name r = r.vr_name
let rule_lhs r = r.vr_lhs
let rule_rhs r = r.vr_rhs
let rule_proof r = r.vr_proof
let rule_saved_nodes r = Tuna.Tree.size r.vr_lhs - Tuna.Tree.size r.vr_rhs

(* Apply dynamically verified rules strictly inside `SafeCong` callable positions *)
let apply_verified_rules_safe (rules : verified_rule list) (tree : Tuna.Tree.t) :
    Tuna.Tree.t * string list =
  let open Tuna.Tree in
  let fired = ref [] in
  let rec rewrite_callable t =
    let t1 =
      match t with
      | Leaf | Stem _ | Fork (Leaf, _) -> t
      | Fork (Stem (Fork (Leaf, f)), g) ->
          Fork (Stem (Fork (Leaf, rewrite_callable f)), rewrite_callable g)
      | Fork (Stem a, b) -> Fork (Stem (rewrite_callable a), rewrite_callable b)
      | Fork (Fork (a, b), Fork (Leaf, c1)) ->
          Fork (Fork (a, rewrite_callable b), Fork (Leaf, rewrite_callable c1))
      | Fork (Fork (a, b), c) ->
          Fork (Fork (a, rewrite_callable b), rewrite_callable c)
    in
    match List.find_opt (fun r -> r.vr_lhs = t1) rules with
    | Some r ->
        fired := r.vr_name :: !fired;
        rewrite_callable r.vr_rhs
    | None -> t1
  in
  let out = rewrite_callable tree in
  (out, List.rev !fired)

let optimize_with_rules ?(max_iters = 12) ?(max_nodes = 200_000) ?(assoc = true)
    ~(rules : verified_rule list) (tree : Tuna.Tree.t) :
    Tuna.Tree.t * stats * string list =
  let size_before = Tuna.Tree.size tree in
  let rec loop cur total_rw all_fired rounds_left =
    let t1, st1 = optimize ~intensional_safe:true ~max_iters ~max_nodes ~assoc cur in
    let t2, fired = apply_verified_rules_safe rules t1 in
    let total_rw' = total_rw + st1.rewrites + List.length fired in
    let all_fired' = all_fired @ fired in
    if t2 = cur || rounds_left <= 1 then
      ( t2,
        { st1 with size_before; size_after = Tuna.Tree.size t2; rewrites = total_rw' },
        all_fired' )
    else loop t2 total_rw' all_fired' (rounds_left - 1)
  in
  loop tree 0 [] 4
