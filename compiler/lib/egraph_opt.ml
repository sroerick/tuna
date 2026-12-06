(* Intensional Equality Saturation (E-Graph) Superoptimizer for Tuna Tree Calculus. *)

type stats = {
  size_before : int;
  size_after : int;
  eclasses : int;
  enodes : int;
  iterations : int;
  rewrites : int;
}

(* Opaque data payloads (`EData t`) are used in `~intensional_safe:true` mode
   for positions returned as data (`K payload`, `Tri_Leaf`, `Stem` payload) so
   that intensional combinators like `check-total` never have embedded literal
   constants mutated. *)
type enode =
  | ELeaf
  | EStem of int
  | EFork of int * int
  | EData of int (* index into eg.data_trees *)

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
  let np = Array.init new_cap (fun i -> if i < old_cap then eg.parent.(i) else i) in
  let nd = Array.init new_cap (fun i -> if i < old_cap then eg.data.(i) else None) in
  eg.parent <- np;
  eg.data <- nd

let intern_data_tree (eg : egraph) (t : Tuna.Tree.t) : int =
  match Hashtbl.find_opt eg.data_tbl t with
  | Some did -> did
  | None ->
      if eg.n_data = Array.length eg.data_trees then begin
        let old = Array.length eg.data_trees in
        let nt = Array.init (old * 2) (fun i -> if i < old then eg.data_trees.(i) else Tuna.Tree.Leaf) in
        let ns = Array.init (old * 2) (fun i -> if i < old then eg.data_sizes.(i) else 1) in
        eg.data_trees <- nt;
        eg.data_sizes <- ns
      end;
      let did = eg.n_data in
      eg.n_data <- did + 1;
      eg.data_trees.(did) <- t;
      eg.data_sizes.(did) <- Tuna.Tree.size t;
      Hashtbl.add eg.data_tbl t did;
      did

let add_enode (eg : egraph) (n : enode) : int =
  let n = canon eg n in
  match EnodeTbl.find_opt eg.hashcons n with
  | Some id -> find eg id
  | None ->
      if eg.n_classes = Array.length eg.parent then grow_arrays eg;
      let id = eg.n_classes in
      eg.n_classes <- id + 1;
      eg.parent.(id) <- id;
      eg.data.(id) <- Some { nodes = [ n ]; parents = [] };
      EnodeTbl.replace eg.hashcons n id;
      eg.enode_count <- eg.enode_count + 1;
      (match n with
       | ELeaf | EData _ -> ()
       | EStem a -> (
           match eg.data.(a) with
           | Some d -> d.parents <- (n, id) :: d.parents
           | None -> ())
       | EFork (a, b) -> (
           (match eg.data.(a) with
            | Some d -> d.parents <- (n, id) :: d.parents
            | None -> ());
           if b <> a then
             match eg.data.(b) with
             | Some d -> d.parents <- (n, id) :: d.parents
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
          let pclass' = find eg pclass in
          EnodeTbl.replace eg.hashcons pnode' pclass';
          match EnodeTbl.find_opt new_parents pnode' with
          | Some existing -> ignore (union eg existing pclass')
          | None -> EnodeTbl.add new_parents pnode' pclass')
        old_parents;
      let cid = find eg cid in
      match eg.data.(cid) with
      | None -> ()
      | Some d' ->
          let plist = ref d'.parents in
          EnodeTbl.iter (fun pn pc -> plist := (pn, find eg pc) :: !plist) new_parents;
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

(* Add a tree in deep (non-contextual) mode *)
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

(* Add a tree in Provably Intensional-Safe Contextual mode:
   Only application-position subtrees (`root`, `S a b` -> `a, b`, `B f g` -> `f, g`,
   `Triage a b c` -> `b, c`) are exposed to algebraic rewrites. Data payloads
   (`K payload`, `Tri_Leaf a`, `Stem payload`) are wrapped in opaque `EData` so
   they can NEVER be mutated (even if they contain `21100` or `para-run`!). *)
let rec add_tree_safe (eg : egraph) (t : Tuna.Tree.t) : int =
  let leaf = find eg eg.leaf_id in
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
      (* K x: x is returned as data! *)
      add_enode eg (EFork (leaf, add_data x))
  | Tuna.Tree.Fork (Tuna.Tree.Stem a, b) ->
      (* S a b: both a and b are callable; if a = K f, f is callable! *)
      let ia =
        match a with
        | Tuna.Tree.Fork (Tuna.Tree.Leaf, f) ->
            add_enode eg (EFork (leaf, add_tree_safe eg f))
        | _ -> add_tree_safe eg a
      in
      let ib = add_tree_safe eg b in
      add_enode eg (EFork (add_enode eg (EStem ia), ib))
  | Tuna.Tree.Fork (Tuna.Tree.Fork (a, b), c) ->
      (* Triage a b c:
         - `a` is returned on Leaf (data)
         - `b` is applied to `u` on Stem u (arity-1 callable)
         - `c` is applied to `u` then `v` on Fork (u, v) (arity-2 callable:
           if `c = K c1`, `c1` is STILL applied to `v`, so `c1` is callable!) *)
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

(* Conservatively true iff e-class [cid] provably terminates on EVERY argument
   under v0 (Leaf, Stem _, K _, or Identity I). *)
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

(* Collect all `K x` payloads `x` represented in e-class [cid] *)
let k_payloads (eg : egraph) (cid : int) : int list =
  List.filter_map
    (function
      | EFork (l, r) when is_leaf_class eg l -> Some (find eg r)
      | _ -> None)
    (nodes_of eg cid)

(* Collect all `Stem x` payloads `x` represented in e-class [cid] *)
let stem_payloads (eg : egraph) (cid : int) : int list =
  List.filter_map
    (function EStem x -> Some (find eg x) | _ -> None)
    (nodes_of eg cid)

(* Collect all `B f g = Fork(Stem(Fork(Leaf, f)), g)` pairs in e-class [cid] *)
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

type pending_action =
  | UnionClass of int * int
  | UnionK of int * int
  | UnionKStem of int * int
  | UnionKFork of int * int * int
  | UnionBB_R of int * int * int * int
  | UnionBB_L of int * int * int * int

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
              (* --- S-forms: Fork (Stem sl, r) --- *)
              List.iter
                (fun sl ->
                  (* Rule 1 + Rule 10: `S (Stem Leaf) g` -> `id_22000` for provably total `g` *)
                  if sl = stem_leaf && is_provably_total_class eg r then
                    add_act (UnionClass (cid, id22));

                  (* Inspect `K f` inside `sl` -> `B f r = S (K f) r` *)
                  List.iter
                    (fun f ->
                      (* Rule 5: `B I r` -> `r` *)
                      if is_id_class eg f then add_act (UnionClass (cid, r));
                      (* Rule 8: `B f I` -> `f` *)
                      if is_id_class eg r then add_act (UnionClass (cid, f));

                      (* Inspect `r = K y` -> `S (K f) (K y)` *)
                      List.iter
                        (fun y ->
                          (* Rule 2: `S (K Leaf) (K y)` -> `K (Stem y)` *)
                          if f = leaf then add_act (UnionKStem (cid, y));
                          (* Rule 3: `S (K (Stem a)) (K y)` -> `K (Fork a y)` *)
                          List.iter
                            (fun a -> add_act (UnionKFork (cid, a, y)))
                            (stem_payloads eg f);
                          (* Rule 7: `S (K (Triage a b c)) (K Leaf)` -> `K a` *)
                          if y = leaf then
                            List.iter
                              (function
                                | EFork (ab, _) ->
                                    List.iter
                                      (function
                                        | EFork (a, _) -> add_act (UnionK (cid, find eg a))
                                        | _ -> ())
                                      (nodes_of eg ab)
                                | _ -> ())
                              (nodes_of eg f))
                        (k_payloads eg r);

                      (* Rule 4 + 9: `S (K (K y)) r` -> `K y` for any provably total `r` *)
                      if is_provably_total_class eg r then
                        List.iter
                          (fun y -> add_act (UnionK (cid, y)))
                          (k_payloads eg f);

                      (* Rule 11: B-associativity `B (B f1 g1) r <-> B f1 (B g1 r)` *)
                      if assoc && eg.enode_count < max_nodes then begin
                        List.iter
                          (fun (f1, g1) -> add_act (UnionBB_R (cid, f1, g1, r)))
                          (b_pairs eg f);
                        List.iter
                          (fun (g2, h2) -> add_act (UnionBB_L (cid, f, g2, h2)))
                          (b_pairs eg r)
                      end)
                    (k_payloads eg sl))
                (stem_payloads eg l);

              (* --- Rule 6: Constant Triage Collapse modulo e-classes --- *)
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
                          add_act (UnionK (cid, a))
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
          | UnionClass (c1, c2) -> union eg c1 c2
          | UnionK (c, a) -> union eg c (mk_k a)
          | UnionKStem (c, a) -> union eg c (mk_k (add_enode eg (EStem a)))
          | UnionKFork (c, a, b) -> union eg c (mk_k (add_enode eg (EFork (a, b))))
          | UnionBB_R (c, f, g, h) -> union eg c (mk_b f (mk_b g h))
          | UnionBB_L (c, f, g, h) -> union eg c (mk_b (mk_b f g) h)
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
  ignore (union eg id22 id21);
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
