(* lazy_opt.mli — Auto-thunking CBV optimizer pass for Tuna IR.
   Eliminates eager call-by-value evaluation of untaken `match` / `tree-case`
   leaf branches (the exact class of bug that made stdlib/v1 `int-mul` O(2^n)!). *)

type stats = {
  match_thunks : int;
  tree_case_thunks : int;
}

(* Rewrite non-trivial `match` and `tree-case` leaf branches in an IR term
   into thunked `(lambda (__unit) ...)` arms applied to `%0`.
   Optionally pass `~tree_case` (the compiled stdlib `tree-case` tree) so
   `((tree-case a f c) scrut)` calls are recognized too. *)
val optimize_ir : ?tree_case:Tuna.Tree.t -> Ir.t -> Ir.t * stats

(* Full optimizing compilation pipeline:
   `Sexp.parse -> Lazy_opt.optimize_ir -> Bracket.compile -> Superopt.optimize`. *)
val compile_source :
  ?fuel:int ->
  ?size_cap:int ->
  ?deadline:float ->
  ?dictionary:(string * Tuna.Tree.t) list ->
  string ->
  Bracket.artifact * stats * Superopt.stats
