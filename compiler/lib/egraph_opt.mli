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
