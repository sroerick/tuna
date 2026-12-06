(* Intensional Equality Saturation (E-Graph) Superoptimizer for Tuna Tree Calculus.

   Supports two modes:
   - [~intensional_safe:true] (default): **Provably Intensional-Safe Contextual
     Congruence**. Only rewrites callable application positions (`root`, `S a b`,
     `B f g`, `Triage _ b c`), keeping data payloads (`K payload`, `Tri_Leaf`,
     `Stem` payloads) strictly opaque as `EData` so even intensional programs
     (`check-total`, `reverse-compose`, `sexp-parse`) preserve 100% bit-for-bit
     semantics on every input!
   - [~intensional_safe:false]: Deep bottom-up saturation across all subtrees
     (ideal for pure extensional combinator expressions).

   All algebraic rewrite rules are proved bidirectionally extensionally sound
   under `v0` (`Eval`) axiom-free in [proofs/Intensional.v]. *)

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
