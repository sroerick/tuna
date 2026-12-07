(* tuna evolve — Closed-Loop Proof-Carrying Autonomous Self-Improvement Engine.
 *
 * Connects four verified engines into a zero-trust improvement loop with zero
 * external `coqc` calls at runtime:
 *   1. E-Graph Proof-Carrying Compression ([Egraph_opt.optimize_with_proof]):
 *      iteratively saturates target trees, emits binary-tree equivalence certs,
 *      and verifies `is_prim_free` + cert validity.
 *   2. Alien Silicon 3.0 Synthesis + Native Proof Emission ([Silicon_synth] +
 *      [Tree_kernel]): discovers compact `S`-free circuits (half-adder, half-sub,
 *      3-bit one-hot/all-equal, structural taggers) and emits machine-checked
 *      native `tree-kernel` proof trees.
 *   3. Autonomous Universal Rewrite-Rule Discovery ([Tree_kernel]): discovers
 *      and universally proves strictly-shrinking combinator rewrite identities
 *      (`forall x y`) using symbolic reduction + `P_Cases`. *)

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
  theorems : Tree_kernel.theorem list;
  proof_nodes_total : int;
}

type discovered_rule = {
  rule_name : string;
  lhs : Tree_kernel.expr;
  rhs : Tree_kernel.expr;
  proof : Tree_kernel.proof;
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

(** [is_prim_free t] returns [true] iff [t] contains no `Stem^4 Leaf` prim gate. *)
val is_prim_free : Tuna.Tree.t -> bool

(** [evolve_tree ?rounds name tree] runs up to [rounds] (default 3) of
    intensional-safe proof-carrying E-graph optimization on [tree], keeping the
    proof certificate for the winning pass (and strictly preserving [is_prim_free]). *)
val evolve_tree : ?rounds:int -> string -> Tuna.Tree.t -> compress_result

(** [discover_silicon3 ?max_size ()] synthesizes Alien Silicon 3.0 combinators
    (`bool-converse-imp`, `bool-exactly1`, `bool-eq3`, `half-adder`, `half-sub`,
    `tree-tag`, `is-stem-stem`) and emits + checks native [Tree_kernel] proofs
    for every single one. *)
val discover_silicon3 : ?max_size:int -> unit -> silicon_discovery list

(** [discover_rewrite_rules ()] searches candidate combinator identities,
    filters by ground evaluation, and emits native [Tree_kernel] universal
    proofs (`forall x y`) for every strictly-shrinking law that passes the
    kernel. *)
val discover_rewrite_rules : unit -> discovered_rule list

(** [discover_combinator_rules ()] discovers and proves closed combinator-level
    identities (`forall x, lhs_tree @ x = rhs_tree @ x`) natively in [Tree_kernel]
    and seals them as [Egraph_opt.verified_rule] values ready to feed directly
    back into [Egraph_opt.optimize_with_rules] (true self-feeding compiler loop!). *)
val discover_combinator_rules : unit -> Egraph_opt.verified_rule list

(** [run_full ?rounds ?max_size targets] runs all three autonomous self-improvement
    engines across [targets] (e.g. `stdlib/v2` entries) and returns the complete
    proof-carrying [report]. *)
val run_full :
  ?rounds:int ->
  ?max_size:int ->
  (string * Tuna.Tree.t) list ->
  report
