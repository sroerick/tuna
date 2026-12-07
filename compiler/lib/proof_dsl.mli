(* Human-friendly S-expression Proof DSL for the Native Tree-Calculus Proof Kernel.
 *
 * Parses `.tpf` proof scripts directly into [Tree_kernel.theorem] values with
 * Rocq-familiar rules and proof-producing tactics (`reduce`, `auto`, `cases`,
 * `auto-cases`, `ind`, `chain`, `subst`, `hyp`, `refl`, `sym`, `trans`,
 * `cong-*`, `beta-*`, `const-*`). Every tactic emits a genuine binary-tree
 * [Tree_kernel.proof] checked by both the OCaml reference kernel and
 * `stdlib/v2`'s embedded `tree-kernel` AOT binary. *)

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

(** Built-in combinator aliases (`K`, `I`, `B`, `S`, `T`, `F`, `pair`) merged
    with a caller-supplied dictionary (typically `Std_dict.dictionary_v2 ()`). *)
val base_dictionary : (string * Tuna.Tree.t) list -> (string * Tuna.Tree.t) list

(** [parse_source ~dictionary src] parses a `.tpf` proof document into a list
    of [Tree_kernel.theorem]s. Returns [Error msg] on syntax, scope, or tactic
    elaboration errors. *)
val parse_source :
  dictionary:(string * Tuna.Tree.t) list ->
  string ->
  (Tree_kernel.theorem list, string) result

(** Pretty-prints a theorem's statement (`ctx |- lhs = rhs`) for humans. *)
val format_statement : Tree_kernel.theorem -> string

(** [verify_source ~dictionary ?kernel_tree ?use_aot src] parses and verifies
    all theorems in [src]. When [use_aot = true] and [kernel_tree] is supplied,
    compiles `tree-kernel` to a cached native AOT C binary once per process and
    verifies every emitted binary-tree proof object directly in Tree Calculus. *)
val verify_source :
  dictionary:(string * Tuna.Tree.t) list ->
  ?kernel_tree:Tuna.Tree.t ->
  ?use_aot:bool ->
  string ->
  (verify_report, string) result

(** Ready-to-run starter templates for the Tuna `/proofs` workbench and guide. *)
val starter_templates : (string * string * string) list
