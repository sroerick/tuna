(* lazy_opt.ml — Auto-thunking CBV optimizer pass for Tuna IR.
   Detects `match` and `tree-case` dispatches whose `leaf` arm is non-trivial
   (contains an application or prim call that would otherwise evaluate eagerly
   in call-by-value `v0` BEFORE inspecting the scrutinee!) and automatically
   thunks all three arms behind `(lambda (__lazy_u) ...)` applied to `%0`.

   Soundness is formally proved axiom-free in `proofs/Superopt.v`
   (`superopt_auto_thunk_sound`). *)

type stats = {
  match_thunks : int;
  tree_case_thunks : int;
}

(* Fresh IR id generator disjoint from Sexp's low ids *)
let next_id = ref 10_000_000
let fresh () =
  let id = !next_id in
  incr next_id;
  id

(* A term is "trivial" (cheap value that cannot diverge or blow up) if it is
   a literal, variable, lambda, or a constructor application `(Leaf a)` /
   `((Leaf a) b)` of trivial terms. Anything else (general application or prim)
   is non-trivial and unsafe to evaluate eagerly in an untaken `leaf` arm! *)
let rec is_trivial (t : Ir.t) : bool =
  match t with
  | Ir.Leaf_lit _ | Ir.Tree_lit _ | Ir.Var _ | Ir.Lam _ -> true
  | Ir.App { fn = Ir.Leaf_lit _; arg; _ } -> is_trivial arg
  | Ir.App { fn = Ir.App { fn = Ir.Leaf_lit _; arg = a; _ }; arg = b; _ } ->
      is_trivial a && is_trivial b
  | Ir.App _ | Ir.Prim _ -> false

(* Recognize Sabra `match` lowering from `sexp.ml`:
     App (App (App (Leaf_lit, App (App (Leaf_lit, a), f)), c), subject) *)
let match_sabra_match = function
  | Ir.App {
      span;
      fn = Ir.App {
        fn = Ir.App {
          fn = Ir.Leaf_lit _;
          arg = Ir.App {
            fn = Ir.App { fn = Ir.Leaf_lit _; arg = a; _ };
            arg = f;
            _;
          };
          _;
        };
        arg = c;
        _;
      };
      arg = subject;
      _;
    } -> Some (span, a, f, c, subject)
  | _ -> None

(* Recognize stdlib `((tree-case a f c) subject)` pattern when `tree-case`
   resolved to `tc_tree` (or `Var "tree-case"`). *)
let is_tree_case_head tc_opt = function
  | Ir.Tree_lit { tree; _ } ->
      (match tc_opt with Some tc -> tree = tc | None -> false)
  | Ir.Var { name = "tree-case"; _ } -> true
  | _ -> false

let match_tree_case tc_opt = function
  | Ir.App {
      span;
      fn = Ir.App {
        fn = Ir.App {
          fn = Ir.App { fn = head; arg = a; _ };
          arg = f;
          _;
        };
        arg = c;
        _;
      };
      arg = subject;
      _;
    } when is_tree_case_head tc_opt head ->
      Some (span, a, f, c, subject)
  | _ -> None

let mk_app sp fn arg = Ir.App { id = fresh (); span = sp; fn; arg }
let mk_lam sp param body = Ir.Lam { id = fresh (); span = sp; param; body }
let mk_var sp name = Ir.Var { id = fresh (); span = sp; name }
let mk_leaf sp = Ir.Leaf_lit { id = fresh (); span = sp }

(* Suspend every call-by-value application in `e` behind dummy parameter `u`:
     App (fn, arg)  ==>  App (App (K (defer u fn), u), defer u arg)
   where `K x = App (App (Leaf, Leaf), x)`.
   Because `u` occurs in function position of every suspended `App`, SKI bracket
   abstraction emits `S` combinators waiting for `u` — guaranteeing ZERO redexes
   in an untaken branch evaluate before `u` (`%0`) arrives at runtime! *)
let rec defer sp u = function
  | Ir.App { fn; arg; _ } ->
      let k_fn = mk_app sp (mk_app sp (mk_leaf sp) (mk_leaf sp)) (defer sp u fn) in
      mk_app sp (mk_app sp k_fn (mk_var sp u)) (defer sp u arg)
  | (Ir.Var _ | Ir.Leaf_lit _ | Ir.Tree_lit _ | Ir.Lam _ | Ir.Prim _) as e -> e

(* Wrap a 0-arg leaf arm `a` into `(lambda (__lu) (defer __lu a))`. *)
let thunk0 sp u a = mk_lam sp u (defer sp u a)

(* Wrap a 1-arg stem arm `f` into `(lambda (x) (lambda (__lu) (defer __lu body)))`. *)
let thunk1 sp u f =
  match f with
  | Ir.Lam { param; body; _ } ->
      mk_lam sp param (mk_lam sp u (defer sp u body))
  | _ ->
      let x = "__lx_" ^ string_of_int (fresh ()) in
      mk_lam sp x (mk_lam sp u (defer sp u (mk_app sp f (mk_var sp x))))

(* Wrap a 2-arg fork arm `c` into `(lambda (l) (lambda (r) (lambda (__lu) (defer __lu body))))`. *)
let thunk2 sp u c =
  match c with
  | Ir.Lam { param = p1; body = Ir.Lam { param = p2; body; _ }; _ } ->
      mk_lam sp p1 (mk_lam sp p2 (mk_lam sp u (defer sp u body)))
  | Ir.Lam { param = p1; body; _ } ->
      let r = "__lr_" ^ string_of_int (fresh ()) in
      mk_lam sp p1 (mk_lam sp r (mk_lam sp u (defer sp u (mk_app sp body (mk_var sp r)))))
  | _ ->
      let l = "__ll_" ^ string_of_int (fresh ()) in
      let r = "__lr_" ^ string_of_int (fresh ()) in
      mk_lam sp l
        (mk_lam sp r
           (mk_lam sp u (defer sp u (mk_app sp (mk_app sp c (mk_var sp l)) (mk_var sp r)))))

(* Rebuild a Sabra `match` IR node: `((0 ((0 a) f)) c) subject` *)
let build_match sp a f c subject =
  let inner = mk_app sp (mk_app sp (mk_leaf sp) a) f in
  let outer = mk_app sp (mk_app sp (mk_leaf sp) inner) c in
  mk_app sp outer subject

let optimize_ir ?tree_case (root : Ir.t) : Ir.t * stats =
  let m_thunks = ref 0 in
  let tc_thunks = ref 0 in

  let rec go (t : Ir.t) : Ir.t =
    match match_sabra_match t with
    | Some (sp, a, f, c, subj) ->
        let a' = go a and f' = go f and c' = go c and subj' = go subj in
        if is_trivial a' then
          build_match sp a' f' c' subj'
        else begin
          incr m_thunks;
          let u = "__lu_" ^ string_of_int (fresh ()) in
          let dispatched =
            build_match sp (thunk0 sp u a') (thunk1 sp u f') (thunk2 sp u c') subj'
          in
          mk_app sp dispatched (mk_leaf sp)
        end
    | None -> (
        match match_tree_case tree_case t with
        | Some (sp, a, f, c, subj) ->
            let a' = go a and f' = go f and c' = go c and subj' = go subj in
            if is_trivial a' then
              build_match sp a' f' c' subj'
            else begin
              incr tc_thunks;
              let u = "__lu_" ^ string_of_int (fresh ()) in
              let dispatched =
                build_match sp (thunk0 sp u a') (thunk1 sp u f') (thunk2 sp u c') subj'
              in
              mk_app sp dispatched (mk_leaf sp)
            end
        | None -> (
            match t with
            | Ir.Var _ | Ir.Leaf_lit _ | Ir.Tree_lit _ -> t
            | Ir.Lam ({ body; _ } as r) -> Ir.Lam { r with body = go body }
            | Ir.App ({ fn; arg; _ } as r) ->
                Ir.App { r with fn = go fn; arg = go arg }
            | Ir.Prim ({ args; _ } as r) ->
                Ir.Prim { r with args = List.map go args }))
  in
  let out = go root in
  (out, { match_thunks = !m_thunks; tree_case_thunks = !tc_thunks })

let compile_source ?fuel ?size_cap ?deadline ?(dictionary = []) src =
  let tc = List.assoc_opt "tree-case" dictionary in
  let ir0 = Sexp.parse ~dictionary src in
  let ir1, lstats = optimize_ir ?tree_case:tc ir0 in
  let art = Bracket.compile ?fuel ?size_cap ?deadline ir1 in
  let opt_tree, sstats = Superopt.optimize_with_stats art.tree in
  let art' = {
    art with
    tree = opt_tree;
    ternary = Tuna.Canon.encode opt_tree;
    hash_hex = Tuna.Hash.hex_of_tree opt_tree;
  } in
  (art', lstats, sstats)
