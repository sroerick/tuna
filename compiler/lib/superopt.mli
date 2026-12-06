(** Rocq-verified tree-calculus superoptimizer pass ([proofs/Superopt.v]).

    Applies bottom-up peephole rewrites discovered by exhaustive Motzkin tree
    search ([tests/superopt_sweep.ml]) and formally proved extensionally exact
    (and safe on diverging [omega] subterms) with zero axioms in
    [proofs/Superopt.v]:
    - [21100] ([S (Stem Leaf) Leaf]) -> [22000] (1-step universal identity, 2x faster)
    - stdlib [bool-and] (30 nodes)   -> [2220012000] (10 nodes, 5.75x faster)
    - stdlib [bool-or]  (35 nodes)   -> [2222000121000] (13 nodes, 6.75x faster)
    - stdlib [bool-xor] (68 nodes)   -> [222200012102000] (15 nodes, 13.3x faster)
    - stdlib [if]       (41 nodes)   -> [21201120210200212011021201010] (29 nodes, 1.44x faster)
    - stdlib [second]   (13 nodes)   -> [2202002022000] (13 nodes, 1.2x faster)
    - stdlib [nat-pred] (10 nodes)   -> [2202200010] (10 nodes, 1.5x faster)

    Kept as an explicit opt-in pass separate from {!Bracket.compile_source} so
    frozen [stdlib/v1] content hashes and provenance tags remain bit-for-bit
    invariant. *)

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

val id_1step : Tuna.Tree.t
val bool_and_fast : Tuna.Tree.t
val bool_or_fast : Tuna.Tree.t
val bool_xor_fast : Tuna.Tree.t
val if_fast : Tuna.Tree.t
val second_fast : Tuna.Tree.t
val nat_pred_fast : Tuna.Tree.t
val swap_fast : Tuna.Tree.t
val mux_bool_fast : Tuna.Tree.t

(** Bottom-up superoptimization of a compiled tree (extensionally sound;
    do not apply to trees whose exact syntactic hash is inspected by
    intensional tools like [eq-para] or pinned [stdlib/v1] references). *)
val optimize : Tuna.Tree.t -> Tuna.Tree.t

(** Like {!optimize}, also returning rewrite counts and before/after sizes. *)
val optimize_with_stats : Tuna.Tree.t -> Tuna.Tree.t * stats
