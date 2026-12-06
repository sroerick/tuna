(* superopt.ml — Rocq-verified bottom-up tree-calculus peephole pass.
   Every rewrite rule below is formally proved axiom-free in `proofs/Superopt.v`. *)

module T = Tuna.Tree

type stats = {
  id_rewrites : int;
  and_rewrites : int;
  or_rewrites : int;
  xor_rewrites : int;
  if_rewrites : int;
  second_rewrites : int;
  nat_pred_rewrites : int;
  nodes_before : int;
  nodes_after : int;
}

let parse = Tuna.Canon.parse

(* Targets (exact frozen stdlib/v1 and bracket.ml shapes) *)
let id_old       = parse "21100"
let bool_and_old = parse "212011212120212001010202020010"
let bool_or_old  = parse "21201121212120112000202010202020010"
let bool_xor_old = parse "21201121212021212002120021201120021201102120101020200221020002110010"
let if_old       = parse "21212002120021201120021201102120101020200"
let second_old   = parse "2202002021100"
let nat_pred_old = parse "2202110010"

(* Superoptimized replacements (proved axiom-free in proofs/Superopt.v) *)
let id_1step      = parse "22000"
let bool_and_fast = parse "2220012000"
let bool_or_fast  = parse "2222000121000"
let bool_xor_fast = parse "222200012102000"
let if_fast       = parse "21201120210200212011021201010"
let second_fast   = parse "2202002022000"
let nat_pred_fast = parse "2202200010"
let swap_fast     = parse "2200212011010"
let mux_bool_fast = parse "22120000"

let optimize_with_stats (root : T.t) : T.t * stats =
  let id_n = ref 0
  and and_n = ref 0
  and or_n = ref 0
  and xor_n = ref 0
  and if_n = ref 0
  and sec_n = ref 0
  and pred_n = ref 0 in

  (* Match larger stdlib shapes top-down BEFORE rewriting inner `21100` nodes,
     then recurse into children and rewrite remaining `21100` -> `22000`.

     Tree-calculus code-is-data safety guard:
     1. In a triage node `Fork (Fork (a, b), c)`, the inner `Fork (a, b)` is a
        dispatch pair `(leaf_branch, stem_branch)`, NEVER an applied `I`-combinator
        (`21100` there encodes `leaf_branch = Stem (Stem Leaf) = %110`, `stem_branch = Leaf`!).
     2. In `b = Stem (Fork (a', b'))` of a triage node, `b @ Leaf = Fork (Fork (a', b'), Leaf)`
        uses `Fork (a', b')` as a triage dispatch pair, NOT as `I`! *)
  let rec go (t : T.t) : T.t =
    if t = bool_xor_old then (incr xor_n; bool_xor_fast)
    else if t = if_old then (incr if_n; if_fast)
    else if t = bool_and_old then (incr and_n; bool_and_fast)
    else if t = bool_or_old then (incr or_n; bool_or_fast)
    else if t = second_old then (incr sec_n; second_fast)
    else if t = nat_pred_old then (incr pred_n; nat_pred_fast)
    else if t = id_old then (incr id_n; id_1step)
    else
      match t with
      | T.Leaf -> T.Leaf
      | T.Stem u -> T.Stem (go u)
      | T.Fork (T.Fork (a, b), c) ->
          let a' = go a in
          let b' =
            match b with
            | T.Stem (T.Fork (u, v)) -> T.Stem (T.Fork (go u, go v))
            | _ -> go b
          in
          let c' = go c in
          T.Fork (T.Fork (a', b'), c')
      | T.Fork (l, r) ->
          let l' = go l and r' = go r in
          let rebuilt = T.Fork (l', r') in
          if rebuilt = id_old then (incr id_n; id_1step) else rebuilt
  in
  let out = go root in
  let st = {
    id_rewrites = !id_n;
    and_rewrites = !and_n;
    or_rewrites = !or_n;
    xor_rewrites = !xor_n;
    if_rewrites = !if_n;
    second_rewrites = !sec_n;
    nat_pred_rewrites = !pred_n;
    nodes_before = T.size root;
    nodes_after = T.size out;
  } in
  (out, st)

let optimize t = fst (optimize_with_stats t)
