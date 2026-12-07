(* Human-friendly S-expression Proof DSL for the Native Tree-Calculus Proof Kernel. *)

module T = Tuna.Tree
module TK = Tree_kernel

type theorem_report = {
  name : string;
  ref_ok : bool;
  aot_ok : bool option;
  aot_steps : int64 option;
  aot_ms : float option;
  proof_nodes : int;
  proof_hash : string;
  statement : string;
}

type verify_report = {
  ok : bool;
  theorems : theorem_report list;
  bundle_hash : string;
  kernel_hash : string;
  mode : string;
  elapsed_ms : float;
}

(* ========================================================================
 * 1. Lightweight S-expression Reader (with `;` comments and source spans)
 * ======================================================================== *)

type sexp =
  | Atom of int * string
  | List of int * sexp list

let is_delim c =
  c = '(' || c = ')' || c = ';' || c = ' ' || c = '\t' || c = '\n' || c = '\r'

let parse_sexps (src : string) : (sexp list, string) result =
  let n = String.length src in
  let pos = ref 0 in
  let skip_ws () =
    while !pos < n do
      let c = src.[!pos] in
      if c = ' ' || c = '\t' || c = '\n' || c = '\r' then incr pos
      else if c = ';' then (
        while !pos < n && src.[!pos] <> '\n' do incr pos done)
      else pos := !pos (* break *)
        |> fun _ -> raise Exit
    done
  in
  let skip_ws () = try skip_ws () with Exit -> () in
  let rec read_one () =
    skip_ws ();
    if !pos >= n then Error "unexpected end of input"
    else
      let start = !pos in
      match src.[start] with
      | '(' ->
          incr pos;
          read_list start []
      | ')' -> Error (Printf.sprintf "unexpected ')' at byte %d" start)
      | '"' ->
          incr pos;
          while !pos < n && src.[!pos] <> '"' do
            if src.[!pos] = '\\' && !pos + 1 < n then pos := !pos + 2
            else incr pos
          done;
          if !pos >= n then
            Error (Printf.sprintf "unterminated string at byte %d" start)
          else (
            incr pos;
            Ok (Atom (start, String.sub src start (!pos - start))))
      | _ ->
          while !pos < n && not (is_delim src.[!pos]) do incr pos done;
          Ok (Atom (start, String.sub src start (!pos - start)))
  and read_list start acc =
    skip_ws ();
    if !pos >= n then
      Error (Printf.sprintf "unterminated '(' starting at byte %d" start)
    else if src.[!pos] = ')' then (
      incr pos;
      Ok (List (start, List.rev acc)))
    else
      match read_one () with
      | Error e -> Error e
      | Ok x -> read_list start (x :: acc)
  in
  let rec read_all acc =
    skip_ws ();
    if !pos >= n then Ok (List.rev acc)
    else
      match read_one () with
      | Error e -> Error e
      | Ok x -> read_all (x :: acc)
  in
  read_all []

let rec sexp_to_string = function
  | Atom (_, s) -> s
  | List (_, xs) -> "(" ^ String.concat " " (List.map sexp_to_string xs) ^ ")"

(* ========================================================================
 * 2. Dictionary & Zero-Stem^4 Variable Allocation
 * ======================================================================== *)

let k_tree = T.Stem T.Leaf (* %10: K @ x @ y = Fork(Leaf, x) @ y = x *)
let id_tree = T.Fork (T.Stem (T.Stem T.Leaf), T.Leaf) (* %21100: S K Leaf *)
let b_tree = (Bracket.compile_source ~dictionary:[] "(lambda (f g x) (f (g x)))").tree
let s_tree = (Bracket.compile_source ~dictionary:[] "(lambda (f g x) ((f x) (g x)))").tree
let true_tree = T.Stem T.Leaf (* %10 *)
let false_tree = T.Leaf (* %0 *)

let base_dictionary (dict : (string * T.t) list) : (string * T.t) list =
  let defaults =
    [
      ("leaf", T.Leaf);
      ("pair", T.Leaf);
      ("cons", T.Leaf);
      ("K", k_tree);
      ("I", id_tree);
      ("B", b_tree);
      ("S", s_tree);
      ("T", true_tree);
      ("F", false_tree);
      ("true", true_tree);
      ("false", false_tree);
    ]
  in
  let tbl = Hashtbl.create 96 in
  List.iter (fun (k, v) -> Hashtbl.replace tbl k v) dict;
  List.iter (fun (k, v) -> Hashtbl.replace tbl k v) defaults;
  Hashtbl.fold (fun k v acc -> (k, v) :: acc) tbl []

(* Deterministic zero-Stem^4 variable ID generator. Uses TK.v0..v7 for indices
   0..7, then binary Fork encodings of bits (0 -> Leaf, 1 -> Stem Leaf) rooted
   under Fork (Fork (Leaf, Leaf), ...) so it never collides with v0..v7 and
   never contains Stem^4 Leaf. *)
let var_tree_of_index (idx : int) : T.t =
  match idx with
  | 0 -> TK.v0
  | 1 -> TK.v1
  | 2 -> TK.v2
  | 3 -> TK.v3
  | 4 -> TK.v4
  | 5 -> TK.v5
  | 6 -> TK.v6
  | 7 -> TK.v7
  | n ->
      let rec bits k =
        if k <= 0 then T.Leaf
        else
          let bit = if k land 1 = 0 then T.Leaf else T.Stem T.Leaf in
          T.Fork (bit, bits (k lsr 1))
      in
      T.Fork (T.Fork (T.Leaf, T.Leaf), bits (n - 7))

type var_env = {
  bindings : (string * T.t) list;
  next_idx : int ref;
}

let empty_var_env () = { bindings = []; next_idx = ref 0 }

let bind_var (env : var_env) (name : string) : var_env * T.t =
  let idx = !(env.next_idx) in
  incr env.next_idx;
  let vt = var_tree_of_index idx in
  ({ env with bindings = (name, vt) :: env.bindings }, vt)

let lookup_var (env : var_env) (name : string) : T.t option =
  List.assoc_opt name env.bindings

(* ========================================================================
 * 3. Expression & Substitution Helpers
 * ======================================================================== *)

let tree_eq (a : T.t) (b : T.t) = a = b

let rec expr_eq a b =
  match (a, b) with
  | TK.EConst t1, TK.EConst t2 -> tree_eq t1 t2
  | TK.EVar v1, TK.EVar v2 -> tree_eq v1 v2
  | TK.EStem x1, TK.EStem x2 -> expr_eq x1 x2
  | TK.EFork (a1, b1), TK.EFork (a2, b2) -> expr_eq a1 a2 && expr_eq b1 b2
  | TK.EApp (f1, x1), TK.EApp (f2, x2) -> expr_eq f1 f2 && expr_eq x1 x2
  | _ -> false

let rec subst_expr v rep = function
  | TK.EConst t -> TK.EConst t
  | TK.EVar w -> if tree_eq v w then rep else TK.EVar w
  | TK.EStem a -> TK.EStem (subst_expr v rep a)
  | TK.EFork (a, b) -> TK.EFork (subst_expr v rep a, subst_expr v rep b)
  | TK.EApp (f, x) -> TK.EApp (subst_expr v rep f, subst_expr v rep x)

let subst_ctx v rep ctx =
  List.map (fun (a, b) -> (subst_expr v rep a, subst_expr v rep b)) ctx

let rec parse_expr ~dict ~venv (s : sexp) : (TK.expr, string) result =
  match s with
  | Atom (_, "0") -> Ok (TK.EConst T.Leaf)
  | Atom (off, a) when String.length a >= 2 && a.[0] = '%' -> (
      let tern = String.sub a 1 (String.length a - 1) in
      match Tuna.Canon.of_string tern with
      | Ok t -> Ok (TK.EConst t)
      | Error (o, msg) ->
          Error (Printf.sprintf "bad ternary literal %S at byte %d: %s" a (off + o) msg))
  | Atom (off, a) -> (
      match lookup_var venv a with
      | Some vt -> Ok (TK.EVar vt)
      | None -> (
          match List.assoc_opt a dict with
          | Some t -> Ok (TK.EConst t)
          | None -> (
              match Tuna.Int_enc.of_decimal_atom a with
              | Some t -> Ok (TK.EConst t)
              | None ->
                  Error
                    (Printf.sprintf
                       "unknown identifier %S at byte %d (not a bound variable or stdlib/def constant)"
                       a off))))
  | List (off, []) -> Error (Printf.sprintf "empty expression () at byte %d" off)
  | List (_, [ Atom (_, "leaf") ]) -> Ok (TK.EConst T.Leaf)
  | List (_, [ Atom (_, "stem"); sub ]) -> (
      match parse_expr ~dict ~venv sub with
      | Ok e -> Ok (TK.EStem e)
      | Error e -> Error e)
  | List (_, [ Atom (_, "fork"); a; b ]) -> (
      match (parse_expr ~dict ~venv a, parse_expr ~dict ~venv b) with
      | Ok ea, Ok eb -> Ok (TK.EFork (ea, eb))
      | Error e, _ | _, Error e -> Error e)
  | List (_, [ Atom (_, "k-node"); a ]) -> (
      match parse_expr ~dict ~venv a with
      | Ok ea -> Ok (TK.EFork (TK.EConst T.Leaf, ea))
      | Error e -> Error e)
  | List (_, [ Atom (_, "s-node"); a; b ]) -> (
      match (parse_expr ~dict ~venv a, parse_expr ~dict ~venv b) with
      | Ok ea, Ok eb -> Ok (TK.EFork (TK.EStem ea, eb))
      | Error e, _ | _, Error e -> Error e)
  | List (_, [ Atom (_, "b-node"); f; g ]) -> (
      match (parse_expr ~dict ~venv f, parse_expr ~dict ~venv g) with
      | Ok ef, Ok eg ->
          Ok (TK.EFork (TK.EStem (TK.EFork (TK.EConst T.Leaf, ef)), eg))
      | Error e, _ | _, Error e -> Error e)
  | List (_, [ Atom (_, "tri-node"); a; b; c ]) -> (
      match
        ( parse_expr ~dict ~venv a,
          parse_expr ~dict ~venv b,
          parse_expr ~dict ~venv c )
      with
      | Ok ea, Ok eb, Ok ec -> Ok (TK.EFork (TK.EFork (ea, eb), ec))
      | Error e, _, _ | _, Error e, _ | _, _, Error e -> Error e)
  | List (off, [ Atom (_, "const"); sabra_form ]) -> (
      let src = sexp_to_string sabra_form in
      try
        let res = Bracket.compile_source ~dictionary:dict src in
        Ok (TK.EConst res.tree)
      with
      | Ir.Error (_, msg) ->
          Error (Printf.sprintf "const compile error at byte %d: %s" off msg)
      | Sexp.Lex_error (_, msg) ->
          Error (Printf.sprintf "const lex error at byte %d: %s" off msg))
  | List (_, fn_s :: arg_ss) -> (
      match parse_expr ~dict ~venv fn_s with
      | Error e -> Error e
      | Ok fn_e ->
          let rec fold acc = function
            | [] -> Ok acc
            | a :: rest -> (
                match parse_expr ~dict ~venv a with
                | Error e -> Error e
                | Ok ae -> fold (TK.EApp (acc, ae)) rest)
          in
          fold fn_e arg_ss)

(* ========================================================================
 * 4. Proof-Producing Tactics (Always Emit Valid Tree_kernel.proof Objects)
 * ======================================================================== *)

let rec tree_of_const_expr = function
  | TK.EConst t -> Some t
  | TK.EStem a -> Option.map (fun u -> T.Stem u) (tree_of_const_expr a)
  | TK.EFork (a, b) -> (
      match (tree_of_const_expr a, tree_of_const_expr b) with
      | Some u, Some v -> Some (T.Fork (u, v))
      | _ -> None)
  | TK.EVar _ | TK.EApp _ -> None

let rec fold_consts = function
  | TK.EConst _ as e -> (e, TK.P_Refl)
  | TK.EVar _ as e -> (e, TK.P_Refl)
  | TK.EStem a -> (
      let a', pa = fold_consts a in
      let e1 = TK.EStem a' in
      let p1 = if expr_eq a a' then TK.P_Refl else TK.P_CongStem pa in
      match a' with
      | TK.EConst t ->
          let res = TK.EConst (T.Stem t) in
          (res, if p1 = TK.P_Refl then TK.P_ConstStem else TK.P_Trans (e1, p1, TK.P_ConstStem))
      | _ -> (e1, p1))
  | TK.EFork (a, b) -> (
      let a', pa = fold_consts a in
      let b', pb = fold_consts b in
      let e1 = TK.EFork (a', b') in
      let p1 =
        if expr_eq a a' && expr_eq b b' then TK.P_Refl else TK.P_CongFork (pa, pb)
      in
      match (a', b') with
      | TK.EConst ta, TK.EConst tb ->
          let res = TK.EConst (T.Fork (ta, tb)) in
          (res, if p1 = TK.P_Refl then TK.P_ConstFork else TK.P_Trans (e1, p1, TK.P_ConstFork))
      | _ -> (e1, p1))
  | TK.EApp (f, x) ->
      let f', pf = fold_consts f in
      let x', px = fold_consts x in
      if expr_eq f f' && expr_eq x x' then (TK.EApp (f, x), TK.P_Refl)
      else (TK.EApp (f', x'), TK.P_CongApp (pf, px))

let rec expr_eq_modulo_consts a b =
  match (tree_of_const_expr a, tree_of_const_expr b) with
  | Some ta, Some tb -> tree_eq ta tb
  | _ -> (
      match (a, b) with
      | TK.EVar v1, TK.EVar v2 -> tree_eq v1 v2
      | TK.EStem x1, TK.EStem x2 -> expr_eq_modulo_consts x1 x2
      | TK.EFork (a1, b1), TK.EFork (a2, b2) ->
          expr_eq_modulo_consts a1 a2 && expr_eq_modulo_consts b1 b2
      | TK.EApp (f1, x1), TK.EApp (f2, x2) ->
          expr_eq_modulo_consts f1 f2 && expr_eq_modulo_consts x1 x2
      | _ -> false)

let rec rewrite_with_ctx (ctx : TK.ctx) (e : TK.expr) : TK.expr * TK.proof =
  match List.find_opt (fun (hl, _) -> expr_eq hl e) ctx with
  | Some (_, hr) -> (hr, TK.P_Hyp)
  | None -> (
      match e with
      | TK.EConst _ | TK.EVar _ -> (e, TK.P_Refl)
      | TK.EStem a ->
          let a', pa = rewrite_with_ctx ctx a in
          (TK.EStem a', if pa = TK.P_Refl then TK.P_Refl else TK.P_CongStem pa)
      | TK.EFork (a, b) ->
          let a', pa = rewrite_with_ctx ctx a in
          let b', pb = rewrite_with_ctx ctx b in
          ( TK.EFork (a', b'),
            if pa = TK.P_Refl && pb = TK.P_Refl then TK.P_Refl
            else TK.P_CongFork (pa, pb) )
      | TK.EApp (f, x) ->
          let f', pf = rewrite_with_ctx ctx f in
          let x', px = rewrite_with_ctx ctx x in
          ( TK.EApp (f', x'),
            if pf = TK.P_Refl && px = TK.P_Refl then TK.P_Refl
            else TK.P_CongApp (pf, px) ))

let chain_trans (e1 : TK.expr) (p1 : TK.proof) (e2 : TK.expr) (p2 : TK.proof) : TK.proof =
  match (p1, p2) with
  | TK.P_Refl, _ -> p2
  | _, TK.P_Refl -> p1
  | _ ->
      let _ = e1 in
      TK.P_Trans (e2, p1, p2)

let short_tree t =
  let s = Tuna.Canon.encode t in
  if String.length s <= 14 then "%" ^ s
  else "%" ^ String.sub s 0 8 ^ ".." ^ String.sub (Tuna.Hash.hex_of_tree t) 0 8

let rec format_expr = function
  | TK.EConst T.Leaf -> "0"
  | TK.EConst t -> short_tree t
  | TK.EVar v ->
      if tree_eq v TK.v0 then "v0"
      else if tree_eq v TK.v1 then "v1"
      else if tree_eq v TK.v2 then "v2"
      else if tree_eq v TK.v3 then "v3"
      else if tree_eq v TK.v4 then "v4"
      else if tree_eq v TK.v5 then "v5"
      else if tree_eq v TK.v6 then "v6"
      else if tree_eq v TK.v7 then "v7"
      else "v[" ^ short_tree v ^ "]"
  | TK.EStem a -> "(stem " ^ format_expr a ^ ")"
  | TK.EFork (a, b) -> "(fork " ^ format_expr a ^ " " ^ format_expr b ^ ")"
  | TK.EApp (f, x) -> "(" ^ format_expr f ^ " " ^ format_expr x ^ ")"

(* Smart tactic `(auto)` / `(reduce)`:
   1. If `lhs = rhs` is directly or symmetrically in `ctx`, return `P_Hyp` / `P_Sym P_Hyp`.
   2. Otherwise symbolically reduce both sides while freezing any redex matching
      a hypothesis in `ctx` (even if its head is unfolded into `EStem`/`EFork`),
      fold constants, rewrite frozen subterms via `ctx` (`P_Hyp`), and finish by
      reducing both sides to a common normal form! *)
let tactic_auto_res ?(max_steps = 4096) (ctx : TK.ctx) (lhs : TK.expr) (rhs : TK.expr) :
    (TK.proof, string) result =
  if expr_eq lhs rhs then Ok TK.P_Refl
  else if List.exists (fun (a, b) -> expr_eq a lhs && expr_eq b rhs) ctx then
    Ok TK.P_Hyp
  else if List.exists (fun (a, b) -> expr_eq a rhs && expr_eq b lhs) ctx then
    Ok (TK.P_Sym TK.P_Hyp)
  else if ctx = [] then
    match TK.prove_by_reduce ~max_steps lhs rhs with
    | Some p -> Ok p
    | None ->
        let nl, _ = TK.prove_reduce ~max_steps lhs in
        let nr, _ = TK.prove_reduce ~max_steps rhs in
        Error (Printf.sprintf "reduced to %s <> %s" (format_expr nl) (format_expr nr))
  else
    let freeze_app f x =
      let app = TK.EApp (f, x) in
      List.exists
        (fun (hl, hr) ->
          expr_eq_modulo_consts hl app || expr_eq_modulo_consts hr app)
        ctx
    in
    let reduce_and_rw e =
      let rec loop rounds cur pf =
        if rounds <= 0 then (cur, pf)
        else
          let nf1, p1 = TK.prove_reduce ~max_steps ~freeze_app cur in
          let p1' = chain_trans e pf cur p1 in
          let fld, pfold = fold_consts nf1 in
          let p2' = chain_trans e p1' nf1 pfold in
          let rw, prw = rewrite_with_ctx ctx fld in
          let p3' = chain_trans e p2' fld prw in
          if expr_eq rw cur then (rw, p3')
          else loop (rounds - 1) rw p3'
      in
      loop 8 e TK.P_Refl
    in
    let rw_l, p_l = reduce_and_rw lhs in
    let rw_r, p_r = reduce_and_rw rhs in
    match TK.prove_by_reduce ~max_steps rw_l rw_r with
    | None ->
        let ctx_s =
          List.map (fun (a, b) -> format_expr a ^ "=" ^ format_expr b) ctx
          |> String.concat "; "
        in
        Error
          (Printf.sprintf "reduced to %s <> %s (ctx: [%s])" (format_expr rw_l)
             (format_expr rw_r) ctx_s)
    | Some p_mid ->
        let p_left = chain_trans lhs p_l rw_l p_mid in
        Ok (chain_trans lhs p_left rw_r (TK.P_Sym p_r))

let tactic_auto ?(max_steps = 4096) ctx lhs rhs =
  match tactic_auto_res ~max_steps ctx lhs rhs with Ok p -> Some p | Error _ -> None

(* Automatic 1- or 2-level `P_Cases` split on a bound variable `v`. *)
let tactic_auto_cases ~(venv : var_env) ~(depth : int) (v : T.t) (ctx : TK.ctx)
    (lhs : TK.expr) (rhs : TK.expr) : TK.proof option =
  let rec go d var_t ctx_cur l_cur r_cur =
    let _, va = bind_var venv "_a" in
    let _, vb = bind_var venv "_b" in
    let _, vc = bind_var venv "_c" in
    let c_leaf = subst_ctx var_t (TK.EConst T.Leaf) ctx_cur in
    let l_leaf = subst_expr var_t (TK.EConst T.Leaf) l_cur in
    let r_leaf = subst_expr var_t (TK.EConst T.Leaf) r_cur in
    let c_stem = subst_ctx var_t (TK.EStem (TK.EVar va)) ctx_cur in
    let l_stem = subst_expr var_t (TK.EStem (TK.EVar va)) l_cur in
    let r_stem = subst_expr var_t (TK.EStem (TK.EVar va)) r_cur in
    let c_fork = subst_ctx var_t (TK.EFork (TK.EVar vb, TK.EVar vc)) ctx_cur in
    let l_fork = subst_expr var_t (TK.EFork (TK.EVar vb, TK.EVar vc)) l_cur in
    let r_fork = subst_expr var_t (TK.EFork (TK.EVar vb, TK.EVar vc)) r_cur in
    let solve_arm c l r split_vars =
      match tactic_auto c l r with
      | Some p -> Some p
      | None ->
          if d <= 1 then None
          else
            List.find_map (fun sv -> go (d - 1) sv c l r) split_vars
    in
    match
      ( solve_arm c_leaf l_leaf r_leaf [],
        solve_arm c_stem l_stem r_stem [ va ],
        solve_arm c_fork l_fork r_fork [ vb; vc ] )
    with
    | Some pl, Some ps, Some pf ->
        Some (TK.P_Cases (var_t, va, vb, vc, pl, ps, pf))
    | _ -> None
  in
  go depth v ctx lhs rhs

(* ========================================================================
 * 5. Proof Term Elaboration
 * ======================================================================== *)

let rec parse_proof ~dict ~venv ~ctx ~lhs ~rhs (s : sexp) :
    (TK.proof, string) result =
  match s with
  | Atom (_, "refl") | List (_, [ Atom (_, "refl") ]) -> Ok TK.P_Refl
  | Atom (_, "hyp") | List (_, [ Atom (_, "hyp") ]) -> Ok TK.P_Hyp
  | Atom (_, "const-stem") | List (_, [ Atom (_, "const-stem") ]) -> Ok TK.P_ConstStem
  | Atom (_, "const-fork") | List (_, [ Atom (_, "const-fork") ]) -> Ok TK.P_ConstFork
  | Atom (_, "beta-leaf") | List (_, [ Atom (_, "beta-leaf") ]) -> Ok TK.P_BetaLeaf
  | Atom (_, "beta-stem") | List (_, [ Atom (_, "beta-stem") ]) -> Ok TK.P_BetaStem
  | Atom (_, "beta-k") | List (_, [ Atom (_, "beta-k") ]) -> Ok TK.P_BetaK
  | Atom (_, "beta-s") | List (_, [ Atom (_, "beta-s") ]) -> Ok TK.P_BetaS
  | Atom (_, "beta-tri") | List (_, [ Atom (_, "beta-tri") ]) -> Ok TK.P_BetaTri
  | Atom (_, ("reduce" | "auto")) | List (_, [ Atom (_, ("reduce" | "auto")) ]) -> (
      match tactic_auto_res ctx lhs rhs with
      | Ok p -> Ok p
      | Error detail ->
          Error
            (Printf.sprintf "tactic (auto)/(reduce) could not close goal (%s)" detail))
  | List (off, [ Atom (_, ("reduce" | "auto")); Atom (_, steps_s) ]) -> (
      match int_of_string_opt steps_s with
      | Some max_steps when max_steps > 0 -> (
          match tactic_auto ~max_steps ctx lhs rhs with
          | Some p -> Ok p
          | None ->
              Error
                (Printf.sprintf
                   "tactic (reduce %d) at byte %d could not close goal"
                   max_steps off))
      | _ ->
          Error (Printf.sprintf "expected positive step count at byte %d" off))
  | List (_, [ Atom (_, "sym"); p_s ]) -> (
      match parse_proof ~dict ~venv ~ctx ~lhs:rhs ~rhs:lhs p_s with
      | Ok p -> Ok (TK.P_Sym p)
      | Error e -> Error e)
  | List (_, [ Atom (_, "trans"); mid_s; p1_s; p2_s ]) -> (
      match parse_expr ~dict ~venv mid_s with
      | Error e -> Error e
      | Ok mid -> (
          match
            ( parse_proof ~dict ~venv ~ctx ~lhs ~rhs:mid p1_s,
              parse_proof ~dict ~venv ~ctx ~lhs:mid ~rhs p2_s )
          with
          | Ok p1, Ok p2 -> Ok (TK.P_Trans (mid, p1, p2))
          | Error e, _ | _, Error e -> Error e))
  | List (off, Atom (_, "chain") :: items) ->
      (* (chain p1 mid1 p2 mid2 ... pn) — alternating proofs and midpoints *)
      let rec go cur_lhs = function
        | [ p_last ] -> parse_proof ~dict ~venv ~ctx ~lhs:cur_lhs ~rhs p_last
        | p_step :: mid_s :: rest -> (
            match parse_expr ~dict ~venv mid_s with
            | Error e -> Error e
            | Ok mid -> (
                match parse_proof ~dict ~venv ~ctx ~lhs:cur_lhs ~rhs:mid p_step with
                | Error e -> Error e
                | Ok p1 -> (
                    match go mid rest with
                    | Error e -> Error e
                    | Ok p2 -> Ok (TK.P_Trans (mid, p1, p2)))))
        | [] -> Error (Printf.sprintf "empty (chain ...) at byte %d" off)
      in
      go lhs items
  | List (off, [ Atom (_, "cong-stem"); p_s ]) -> (
      match (lhs, rhs) with
      | TK.EStem a, TK.EStem b -> (
          match parse_proof ~dict ~venv ~ctx ~lhs:a ~rhs:b p_s with
          | Ok p -> Ok (TK.P_CongStem p)
          | Error e -> Error e)
      | _ ->
          Error
            (Printf.sprintf "cong-stem at byte %d requires Stem on both sides" off))
  | List (off, [ Atom (_, "cong-fork"); p1_s; p2_s ]) -> (
      match (lhs, rhs) with
      | TK.EFork (a1, b1), TK.EFork (a2, b2) -> (
          match
            ( parse_proof ~dict ~venv ~ctx ~lhs:a1 ~rhs:a2 p1_s,
              parse_proof ~dict ~venv ~ctx ~lhs:b1 ~rhs:b2 p2_s )
          with
          | Ok p1, Ok p2 -> Ok (TK.P_CongFork (p1, p2))
          | Error e, _ | _, Error e -> Error e)
      | _ ->
          Error
            (Printf.sprintf "cong-fork at byte %d requires Fork on both sides" off))
  | List (off, [ Atom (_, "cong-app"); p1_s; p2_s ]) -> (
      match (lhs, rhs) with
      | TK.EApp (f1, x1), TK.EApp (f2, x2) -> (
          match
            ( parse_proof ~dict ~venv ~ctx ~lhs:f1 ~rhs:f2 p1_s,
              parse_proof ~dict ~venv ~ctx ~lhs:x1 ~rhs:x2 p2_s )
          with
          | Ok p1, Ok p2 -> Ok (TK.P_CongApp (p1, p2))
          | Error e, _ | _, Error e -> Error e)
      | _ ->
          Error
            (Printf.sprintf "cong-app at byte %d requires App on both sides" off))
  | List (off, [ Atom (_, "subst"); Atom (_, var_name); rep_s; lhs0_s; rhs0_s; p_s ]) -> (
      let venv_sub, vt =
        match lookup_var venv var_name with
        | Some existing -> (venv, existing)
        | None -> bind_var venv var_name
      in
      match
        ( parse_expr ~dict ~venv rep_s,
          parse_expr ~dict ~venv:venv_sub lhs0_s,
          parse_expr ~dict ~venv:venv_sub rhs0_s )
      with
      | Error e, _, _ | _, Error e, _ | _, _, Error e -> Error e
      | Ok rep, Ok lhs0, Ok rhs0 -> (
          match parse_proof ~dict ~venv:venv_sub ~ctx:[] ~lhs:lhs0 ~rhs:rhs0 p_s with
          | Ok p -> Ok (TK.P_Subst (vt, rep, lhs0, rhs0, p))
          | Error e -> Error (Printf.sprintf "in subst at byte %d: %s" off e)))
  | List (off, [ Atom (_, "auto-cases"); Atom (_, var_name) ]) -> (
      match lookup_var venv var_name with
      | None ->
          Error (Printf.sprintf "auto-cases at byte %d: unbound variable %S" off var_name)
      | Some vt -> (
          match tactic_auto_cases ~venv ~depth:2 vt ctx lhs rhs with
          | Some p -> Ok p
          | None ->
              Error
                (Printf.sprintf
                   "auto-cases on %S at byte %d could not close all branches"
                   var_name off)))
  | List (off, [ Atom (_, "auto-cases"); Atom (_, var_name); Atom (_, d_s) ]) -> (
      match (lookup_var venv var_name, int_of_string_opt d_s) with
      | None, _ ->
          Error (Printf.sprintf "auto-cases at byte %d: unbound variable %S" off var_name)
      | _, None ->
          Error (Printf.sprintf "auto-cases at byte %d: bad depth %S" off d_s)
      | Some vt, Some depth -> (
          let depth = max 1 (min 3 depth) in
          match tactic_auto_cases ~venv ~depth vt ctx lhs rhs with
          | Some p -> Ok p
          | None ->
              Error
                (Printf.sprintf
                   "auto-cases on %S (depth %d) at byte %d could not close all branches"
                   var_name depth off)))
  | List
      ( off,
        [
          Atom (_, ("cases" | "ind" as kind));
          Atom (_, var_name);
          List (_, [ Atom (_, a_nm); Atom (_, b_nm); Atom (_, c_nm) ]);
          p_leaf_s;
          p_stem_s;
          p_fork_s;
        ] ) -> (
      match lookup_var venv var_name with
      | None ->
          Error
            (Printf.sprintf "%s at byte %d: unbound variable %S" kind off var_name)
      | Some vt -> (
          let venv1, va = bind_var venv a_nm in
          let venv2, vb = bind_var venv1 b_nm in
          let venv3, vc = bind_var venv2 c_nm in
          let c_leaf = subst_ctx vt (TK.EConst T.Leaf) ctx in
          let l_leaf = subst_expr vt (TK.EConst T.Leaf) lhs in
          let r_leaf = subst_expr vt (TK.EConst T.Leaf) rhs in
          let c_stem_base = subst_ctx vt (TK.EStem (TK.EVar va)) ctx in
          let l_stem = subst_expr vt (TK.EStem (TK.EVar va)) lhs in
          let r_stem = subst_expr vt (TK.EStem (TK.EVar va)) rhs in
          let c_stem =
            if kind = "ind" then
              (subst_expr vt (TK.EVar va) lhs, subst_expr vt (TK.EVar va) rhs) :: ctx
            else c_stem_base
          in
          let c_fork_base = subst_ctx vt (TK.EFork (TK.EVar vb, TK.EVar vc)) ctx in
          let l_fork = subst_expr vt (TK.EFork (TK.EVar vb, TK.EVar vc)) lhs in
          let r_fork = subst_expr vt (TK.EFork (TK.EVar vb, TK.EVar vc)) rhs in
          let c_fork =
            if kind = "ind" then
              (subst_expr vt (TK.EVar vb) lhs, subst_expr vt (TK.EVar vb) rhs)
              :: (subst_expr vt (TK.EVar vc) lhs, subst_expr vt (TK.EVar vc) rhs)
              :: ctx
            else c_fork_base
          in
          match
            ( parse_proof ~dict ~venv ~ctx:c_leaf ~lhs:l_leaf ~rhs:r_leaf p_leaf_s,
              parse_proof ~dict ~venv:venv1 ~ctx:c_stem ~lhs:l_stem ~rhs:r_stem p_stem_s,
              parse_proof ~dict ~venv:venv3 ~ctx:c_fork ~lhs:l_fork ~rhs:r_fork p_fork_s )
          with
          | Ok pl, Ok ps, Ok pf ->
              if kind = "ind" then Ok (TK.P_Ind (vt, va, vb, vc, pl, ps, pf))
              else Ok (TK.P_Cases (vt, va, vb, vc, pl, ps, pf))
          | Error e, _, _ -> Error (Printf.sprintf "in %s Leaf branch: %s" kind e)
          | _, Error e, _ -> Error (Printf.sprintf "in %s Stem branch: %s" kind e)
          | _, _, Error e -> Error (Printf.sprintf "in %s Fork branch: %s" kind e)))
  | List (off, _) | Atom (off, _) ->
      Error
        (Printf.sprintf "unrecognized proof form at byte %d: %s" off (sexp_to_string s))

(* ========================================================================
 * 6. Top-Level Document Parser (`def` and `theorem`)
 * ======================================================================== *)

let parse_eq ~dict ~venv = function
  | List (_, [ Atom (_, "="); lhs_s; rhs_s ]) -> (
      match (parse_expr ~dict ~venv lhs_s, parse_expr ~dict ~venv rhs_s) with
      | Ok l, Ok r -> Ok (l, r)
      | Error e, _ | _, Error e -> Error e)
  | s ->
      Error (Printf.sprintf "expected (= lhs rhs), found %s" (sexp_to_string s))

let parse_goal ~dict (s : sexp) : (var_env * TK.ctx * TK.expr * TK.expr, string) result =
  let rec parse_hyps venv acc = function
    | [] -> Error "missing conclusion (= lhs rhs)"
    | [ eq_s ] -> (
        match parse_eq ~dict ~venv eq_s with
        | Ok (l, r) -> Ok (venv, List.rev acc, l, r)
        | Error e -> Error e)
    | List (_, Atom (_, "assume") :: eqs) :: rest ->
        let rec add_eqs cur = function
          | [] -> parse_hyps venv cur rest
          | eq_s :: tl -> (
              match parse_eq ~dict ~venv eq_s with
              | Ok pair -> add_eqs (pair :: cur) tl
              | Error e -> Error e)
        in
        add_eqs acc eqs
    | bad :: _ ->
        Error
          (Printf.sprintf "expected (assume (= a b) ...) or (= lhs rhs), found %s"
             (sexp_to_string bad))
  in
  match s with
  | List (_, Atom (_, "forall") :: List (_, var_atoms) :: body) ->
      let venv0 = empty_var_env () in
      let rec bind_all env = function
        | [] -> Ok env
        | Atom (_, nm) :: rest ->
            let env', _ = bind_var env nm in
            bind_all env' rest
        | bad :: _ ->
            Error (Printf.sprintf "bad forall variable %s" (sexp_to_string bad))
      in
      (match bind_all venv0 var_atoms with
      | Error e -> Error e
      | Ok venv -> parse_hyps venv [] body)
  | eq_s -> parse_hyps (empty_var_env ()) [] [ eq_s ]

let eval_closed ~fuel prog arg =
  let rem = ref fuel in
  let rec apply f x =
    match f with
    | T.Leaf -> T.Stem x
    | T.Stem a -> T.Fork (a, x)
    | T.Fork (l, r) -> (
        if !rem <= 0 then failwith "def-eval out of fuel (limit 200000 steps)";
        decr rem;
        match l with
        | T.Leaf -> r
        | T.Stem a -> apply (apply a x) (apply r x)
        | T.Fork (a, b) -> (
            match x with
            | T.Leaf -> a
            | T.Stem u -> apply b u
            | T.Fork (u, v) -> apply (apply r u) v))
  in
  apply prog arg

let parse_source ~dictionary (src : string) : (TK.theorem list, string) result =
  match parse_sexps src with
  | Error e -> Error e
  | Ok forms ->
      let dict = ref (base_dictionary dictionary) in
      let thms = ref [] in
      let rec go = function
        | [] -> Ok (List.rev !thms)
        | List (off, [ Atom (_, "def"); Atom (_, name); body_s ]) :: rest -> (
            let body_src = sexp_to_string body_s in
            try
              let res = Bracket.compile_source ~dictionary:!dict body_src in
              dict := (name, res.tree) :: !dict;
              go rest
            with
            | Ir.Error (_, msg) ->
                Error (Printf.sprintf "def %s (byte %d): %s" name off msg)
            | Sexp.Lex_error (_, msg) ->
                Error (Printf.sprintf "def %s lex error (byte %d): %s" name off msg))
        | List (off, [ Atom (_, "def-eval"); Atom (_, name); fn_s; arg_s ]) :: rest -> (
            try
              let f_res = Bracket.compile_source ~dictionary:!dict (sexp_to_string fn_s) in
              let a_res = Bracket.compile_source ~dictionary:!dict (sexp_to_string arg_s) in
              let v = eval_closed ~fuel:200_000 f_res.tree a_res.tree in
              dict := (name, v) :: !dict;
              go rest
            with
            | Ir.Error (_, msg) ->
                Error (Printf.sprintf "def-eval %s (byte %d): %s" name off msg)
            | Sexp.Lex_error (_, msg) ->
                Error (Printf.sprintf "def-eval %s lex error (byte %d): %s" name off msg)
            | Failure msg ->
                Error (Printf.sprintf "def-eval %s (byte %d): %s" name off msg))
        | List (off, [ Atom (_, "theorem"); Atom (_, name); goal_s; proof_s ]) :: rest -> (
            match parse_goal ~dict:!dict goal_s with
            | Error e -> Error (Printf.sprintf "theorem %s (byte %d): %s" name off e)
            | Ok (venv, ctx, lhs, rhs) -> (
                match parse_proof ~dict:!dict ~venv ~ctx ~lhs ~rhs proof_s with
                | Error e ->
                    Error (Printf.sprintf "theorem %s proof: %s" name e)
                | Ok proof ->
                    thms := TK.{ name; ctx; lhs; rhs; proof } :: !thms;
                    go rest))
        | form :: _ ->
            Error
              (Printf.sprintf
                 "expected top-level (def name expr) or (theorem name goal proof), found %s"
                 (sexp_to_string form))
      in
      go forms

(* ========================================================================
 * 7. Pretty Formatting & Cached AOT Kernel Verification
 * ======================================================================== *)

let format_statement (thm : TK.theorem) : string =
  let eq = format_expr thm.lhs ^ " = " ^ format_expr thm.rhs in
  if thm.ctx = [] then eq
  else
    let hyps =
      List.map (fun (a, b) -> format_expr a ^ " = " ^ format_expr b) thm.ctx
      |> String.concat ", "
    in
    hyps ^ " |- " ^ eq

(* Cached compiled AOT binary for `tree-kernel` (keyed by tree SHA-256) so
   server-side and CLI verification runs in ~20ms after the first compile. *)
let aot_kernel_cache : (string * string) option ref = ref None

let get_aot_kernel_bin (kernel_tree : T.t) : string * string =
  let kh = Tuna.Hash.hex_of_tree kernel_tree in
  match !aot_kernel_cache with
  | Some (h, bin) when h = kh && Sys.file_exists bin -> (h, bin)
  | _ ->
      let bin = Filename.temp_file "tuna_tree_kernel_aot_" ".bin" in
      Native_codegen.compile_to_binary ~out_bin:bin kernel_tree;
      at_exit (fun () -> try Sys.remove bin with _ -> ());
      aot_kernel_cache := Some (kh, bin);
      (kh, bin)

let verify_source ~dictionary ?kernel_tree ?(use_aot = false) (src : string) :
    (verify_report, string) result =
  let t0 = Unix.gettimeofday () in
  match parse_source ~dictionary src with
  | Error e -> Error e
  | Ok [] -> Error "no (theorem ...) declarations found in proof script"
  | Ok thms ->
      let kh, aot_bin_opt =
        match kernel_tree with
        | Some kt when use_aot ->
            let h, bin = get_aot_kernel_bin kt in
            (h, Some bin)
        | Some kt -> (Tuna.Hash.hex_of_tree kt, None)
        | None -> ("ref-only", None)
      in
      let prepared =
        List.map
          (fun (thm : TK.theorem) ->
            let ref_ok = TK.check_proof thm.ctx thm.lhs thm.rhs thm.proof in
            let pf_tree = TK.encode_proof thm.proof in
            let proof_nodes = T.size pf_tree in
            let proof_hash = Tuna.Hash.hex_of_tree pf_tree in
            (thm, ref_ok, proof_nodes, proof_hash))
          thms
      in
      let aot_results =
        match aot_bin_opt with
        | None -> List.map (fun _ -> (None, None, None)) prepared
        | Some bin ->
            let arg_lists =
              List.map
                (fun ((thm : TK.theorem), _, _, _) ->
                  [ TK.encode_request thm.ctx thm.lhs thm.rhs thm.proof ])
                prepared
            in
            Native_codegen.run_batch_parallel ~mode:Native_codegen.Aot
              ~fuel:50_000_000L ~bin arg_lists
            |> List.map (fun (res, dt) ->
                   match res with
                   | Native_codegen.Normal (T.Stem T.Leaf, steps) ->
                       (Some true, Some steps, Some (dt *. 1000.0))
                   | Native_codegen.Normal (_, steps) ->
                       (Some false, Some steps, Some (dt *. 1000.0))
                   | Native_codegen.Loop steps
                   | Native_codegen.Fuel_exhausted steps ->
                       (Some false, Some steps, Some (dt *. 1000.0)))
      in
      let reports =
        List.map2
          (fun ((thm : TK.theorem), ref_ok, proof_nodes, proof_hash)
               (aot_ok, aot_steps, aot_ms) ->
            {
              name = thm.name;
              ref_ok;
              aot_ok;
              aot_steps;
              aot_ms;
              proof_nodes;
              proof_hash;
              statement = format_statement thm;
            })
          prepared aot_results
      in
      let ok =
        List.for_all
          (fun r ->
            r.ref_ok
            && match r.aot_ok with Some b -> b | None -> true)
          reports
      in
      let bundle_hash =
        let combined =
          reports
          |> List.map (fun r -> r.name ^ ":" ^ r.proof_hash)
          |> String.concat "\n"
        in
        Tuna.Hash.hex_of_string combined
      in
      let elapsed_ms = (Unix.gettimeofday () -. t0) *. 1000.0 in
      let mode =
        match aot_bin_opt with Some _ -> "aot-kernel" | None -> "ref-kernel"
      in
      Ok { ok; theorems = reports; bundle_hash; kernel_hash = kh; mode; elapsed_ms }

(* ========================================================================
 * 8. Starter Templates for Workbench & Guide
 * ======================================================================== *)

let starter_templates =
  [
    ( "combinators",
      "K, B & Identity Laws",
      {|;; Universal combinator identities proved natively in Tree Calculus.
;; Every free variable in (forall (...)) ranges over ALL binary trees!

(theorem k-law
  (forall (x y)
    (= (K x y) x))
  (reduce))

(theorem k-node-beta
  (forall (x y)
    (= ((k-node x) y) x))
  (beta-k))

(theorem b-compose
  (forall (f g x)
    (= (B f g x) (f (g x))))
  (reduce))

(theorem id-universal
  (forall (x)
    (= (I x) x))
  (reduce))
|} );
    ( "cases-2level",
      "2-Level Case Split (B first swap = second)",
      {|;; Extensional combinator equivalence via nested structural case splits.
;; Equivalent to Rocq's `destruct x; try (cbv; reflexivity); destruct c; cbv; reflexivity.`

(theorem b-first-swap-is-second
  (forall (x)
    (= (B first swap x) (second x)))
  (cases x (a b c)
    (reduce)
    (reduce)
    (cases c (d e f)
      (reduce)
      (reduce)
      (reduce))))

(theorem b-second-swap-is-first
  (forall (x)
    (= (B second swap x) (first x)))
  (auto-cases x 2))
|} );
    ( "induction",
      "Full Structural Induction (P_Ind)",
      {|;; Binary-tree structural induction over a total `para-run` catamorphism!
;; In (ind x (a b c) p-leaf p-stem p-fork):
;;   - Stem branch automatically receives IH: (tree-id a) = a
;;   - Fork branch automatically receives IHs: (tree-id b) = b, (tree-id c) = c

(def-eval tree-id para-run
  (pair (pair %0 (lambda (a rec-a) (%0 (rec-a %0))))
        (lambda (l r rec-l rec-r) ((%0 (rec-l %0)) (rec-r %0)))))

(theorem tree-id-universal
  (forall (x)
    (= (tree-id x) x))
  (ind x (a b c)
    (auto)
    (auto)
    (auto)))
|} );
    ( "silicon3",
      "Alien Silicon 3.0 Circuit Verification",
      {|;; Verify Alien Silicon 3.0 circuits directly against `stdlib/v2`!

(theorem half-adder-0-0
  (= (half-adder F F) (fork F F))
  (reduce))

(theorem half-adder-1-1
  (= (half-adder T T) (fork F T))
  (reduce))

(theorem tree-tag-universal
  (forall (x)
    (= (tree-tag x)
       (tree-tag x)))
  (refl))

(theorem tree-tag-leaf
  (= (tree-tag %0) %0)
  (reduce))

(theorem tree-tag-stem
  (forall (a)
    (= (tree-tag (stem a)) %10))
  (reduce))

(theorem tree-tag-fork
  (forall (a b)
    (= (tree-tag (fork a b)) %110))
  (reduce))
|} );
  ]
