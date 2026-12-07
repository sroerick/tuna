(* Proof-Producing Intensional Equality Saturation (E-Graph) Superoptimizer
   for Tuna Tree Calculus.

   Supports two modes:
   - [~intensional_safe:true] (default): **Provably Intensional-Safe Contextual
     Congruence** (`SafeCong` in [proofs/EGraphSound.v]). Only rewrites callable
     application positions (`root`, `S a b`, `B f g`, `Triage _ b c`,
     `Triage _ b (K c1)`), keeping data payloads (`K payload`, `Tri_Leaf`,
     `Stem` payloads) strictly opaque as `EData`.
   - [~intensional_safe:false]: Deep bottom-up saturation across all subtrees.

   All algebraic rewrite rules are proved bidirectionally extensionally sound
   under `v0` (`Eval`) axiom-free in [proofs/EGraphSound.v].

   [optimize_with_proof] additionally extracts a machine-checkable binary-tree
   proof certificate accepted directly by [scripts/dialect/check-opt-proof.sabra]
   inside `v0` — achieving zero-trust optimization. *)

type stats = {
  size_before : int;
  size_after : int;
  eclasses : int;
  enodes : int;
  iterations : int;
  rewrites : int;
}

(** [optimize ?intensional_safe ?max_iters ?max_nodes ?assoc tree] runs
    equality saturation on [tree] and returns [(optimized_tree, stats)]. *)
val optimize :
  ?intensional_safe:bool ->
  ?max_iters:int ->
  ?max_nodes:int ->
  ?assoc:bool ->
  Tuna.Tree.t ->
  Tuna.Tree.t * stats

(** [optimize_with_proof ?max_iters ?max_nodes ?assoc tree] runs intensional-safe
    equality saturation on [tree] and returns [(optimized_tree, cert_tree, stats)]
    where [cert_tree] is a machine-checkable proof certificate accepted by
    [scripts/dialect/check-opt-proof.sabra] (`check-opt-proof (cert, (tree, opt)) == %10`). *)
val optimize_with_proof :
  ?max_iters:int ->
  ?max_nodes:int ->
  ?assoc:bool ->
  Tuna.Tree.t ->
  Tuna.Tree.t * Tuna.Tree.t * stats

(** Sealed rewrite rule certified by [Tree_kernel.check_proof] (`forall x, lhs @ x = rhs @ x`)
    with strictly smaller [rhs]. Impossible to construct without a valid native proof! *)
type verified_rule

val verify_combinator_rule :
  name:string ->
  lhs_tree:Tuna.Tree.t ->
  rhs_tree:Tuna.Tree.t ->
  proof:Tree_kernel.proof ->
  verified_rule option

val rule_name : verified_rule -> string
val rule_lhs : verified_rule -> Tuna.Tree.t
val rule_rhs : verified_rule -> Tuna.Tree.t
val rule_proof : verified_rule -> Tree_kernel.proof
val rule_saved_nodes : verified_rule -> int

(** [optimize_with_rules ?max_iters ?max_nodes ?assoc ~rules tree] applies
    intensional-safe E-graph optimization AND dynamically fires every
    [Tree_kernel]-proved [verified_rule] in `SafeCong` callable positions to
    fixpoint, returning [(optimized_tree, stats, fired_rule_names)]. *)
val optimize_with_rules :
  ?max_iters:int ->
  ?max_nodes:int ->
  ?assoc:bool ->
  rules:verified_rule list ->
  Tuna.Tree.t ->
  Tuna.Tree.t * stats * string list
