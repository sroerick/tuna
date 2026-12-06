(* Alien Silicon 2.0 — Bottom-up Enumerative Combinator Synthesizer for Tuna
   Tree Calculus (`v0` canonical semantics, optimizing exact node count and
   worst-case `v0` step count). *)

type spec = {
  name : string;
  arity : int;
  cases : (Tuna.Tree.t list * Tuna.Tree.t) list;
}

type synthesis_result = {
  spec_name : string;
  tree : Tuna.Tree.t;
  size : int;
  max_steps : int;
  total_steps : int;
  s_free : bool;
}

(** [synthesize ?max_size ?max_fuel ?s_free_only spec] searches all trees up to
    [max_size] (default 14) in size-increasing order, returning the smallest
    (and fastest on ties) tree satisfying every input/output pair in [spec.cases]. *)
val synthesize :
  ?max_size:int ->
  ?max_fuel:int ->
  ?s_free_only:bool ->
  spec ->
  synthesis_result option

(** Built-in Alien Silicon 2.0 specifications (`bool-xnor`, `bool-implies`,
    `bool-lt`, `bool-gt`, `is-stem-leaf`, `is-k-form`). *)
val builtin_specs : spec list

(** [synthesize_all ?max_size ()] runs synthesis across all [builtin_specs]. *)
val synthesize_all : ?max_size:int -> unit -> synthesis_result list
