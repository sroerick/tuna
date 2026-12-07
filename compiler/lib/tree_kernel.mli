(* Native Tree-Calculus Equational + Structural-Induction Proof Kernel Bridge.
   Mirrors [proofs/KernelSound.v] (proved axiom-free in Rocq) and
   [scripts/dialect/tree-kernel.sabra] (total `para-run` in-calculus checker). *)

type expr =
  | EConst of Tuna.Tree.t
  | EVar of Tuna.Tree.t
  | EStem of expr
  | EFork of expr * expr
  | EApp of expr * expr

type ctx = (expr * expr) list

type proof =
  | P_Refl
  | P_Sym of proof
  | P_Trans of expr * proof * proof
  | P_Hyp
  | P_CongStem of proof
  | P_CongFork of proof * proof
  | P_CongApp of proof * proof
  | P_ConstStem
  | P_ConstFork
  | P_BetaLeaf
  | P_BetaStem
  | P_BetaK
  | P_BetaS
  | P_BetaTri
  | P_Subst of Tuna.Tree.t * expr * expr * expr * proof
  | P_Cases of Tuna.Tree.t * Tuna.Tree.t * Tuna.Tree.t * Tuna.Tree.t * proof * proof * proof
  | P_Ind of Tuna.Tree.t * Tuna.Tree.t * Tuna.Tree.t * Tuna.Tree.t * proof * proof * proof

type theorem = {
  name : string;
  ctx : ctx;
  lhs : expr;
  rhs : expr;
  proof : proof;
}

(** Canonical zero-`Stem^4 Leaf` binary-tree encodings matching [tree-kernel.sabra]. *)
val encode_expr : expr -> Tuna.Tree.t
val encode_ctx : ctx -> Tuna.Tree.t
val encode_proof : proof -> Tuna.Tree.t
val encode_request : ctx -> expr -> expr -> proof -> Tuna.Tree.t

(** Fast OCaml reference kernel checker matching [KernelSound.v] and [tree-kernel.sabra]. *)
val check_proof : ctx -> expr -> expr -> proof -> bool

(** Standard zero-`Stem^4` variable IDs (`v0`..`v7`). *)
val v0 : Tuna.Tree.t
val v1 : Tuna.Tree.t
val v2 : Tuna.Tree.t
val v3 : Tuna.Tree.t
val v4 : Tuna.Tree.t
val v5 : Tuna.Tree.t
val v6 : Tuna.Tree.t
val v7 : Tuna.Tree.t

(** [prove_reduce ?max_steps ?freeze_app e] symbolically reduces [e] under CBV
    `v0` rules, returning [(nf, proof_of_e_eq_nf)]. When [freeze_app] returns
    [true] on an `EApp (f, x)`, reduction stops at that redex (used to preserve
    inductive hypotheses in [P_Ind] steps). *)
val prove_reduce :
  ?max_steps:int ->
  ?freeze_app:(expr -> expr -> bool) ->
  expr ->
  expr * proof

(** [prove_by_reduce ?max_steps lhs rhs] proves [lhs = rhs] by reducing both
    sides to a common normal form (after constant folding). *)
val prove_by_reduce : ?max_steps:int -> expr -> expr -> proof option

(** Built-in suite of universal combinator & E-graph rewrite theorems proved
    natively as binary-tree proof objects (`K`, `B`, `B`-assoc, `id_22000`,
    `id_21100`, `Triage`-const, `Subst` instantiation). *)
val prove_core_laws : unit -> theorem list

(** Native Tree-Calculus soundness proofs for every static supercombinator and
    uncurried `apply_aot2` lowering rule in [Native_codegen] (`--aot`), proved
    directly as binary-tree proofs checked by [tree-kernel.sabra] with zero Rocq! *)
val prove_aot_soundness : unit -> theorem list

(** Automatically synthesizes ALL 6 Alien Silicon 2.0 combinators via
    [Silicon_synth.synthesize_all] and emits native Tree-Calculus proofs for
    every truth-table row PLUS universal `forall x : tree` proofs for
    `is-stem-leaf` and `is-k-form`! *)
val prove_alien_silicon2 : unit -> theorem list

(** [prove_para_tree_id ~para_run] compiles `tree_id` using the actual
    [para_run] combinator and emits BOTH:
    1. A full binary-tree structural induction (`P_Ind`) proof of
       `forall x : tree, tree_id @ x = x`
    2. A derived proof of `forall x : tree, tree_id @ (tree_id @ x) = x`. *)
val prove_para_tree_id : para_run:Tuna.Tree.t -> theorem list
