(* Native C code generator & AOT Tree-to-C Supercompiler for certified Tuna
   tree-calculus programs. Compiles any [Tuna.Tree.t] into a standalone C99
   binary supporting four execution modes:
   - [Canonical] (`--v0`): zero-hash bump-allocated CEK machine with exact
     step-count identity against [Tuna_interp.Flat] `v0`.
   - [Sharing] (`--v1`): hash-consed 8-byte DAG arena + demand-sharing memo
     table (proved sound & complete in [proofs/DemandSharing.v]).
   - [Supercompiled] (`--fast`): demand-sharing `v1` CEK plus content-addressed
     intensional supercombinator lowering (`para-run`, O(1) `eq-para`/`tree-eq`,
     `B`, `K`, `I`, `first`, `second`, `is-leaf`).
   - [Aot] (`--aot`): Ahead-of-Time Tree-to-C Supercompiler lowering static
     closed combinator DAGs (`B`, `S`, `K`, `I`, `Triage`, `wait[para-run, spec]`,
     `eq-para`, `first`, `second`, `is-leaf`) directly into native C functions
     on the hardware call stack with L3 2-way demand-sharing memoization. *)

type mode =
  | Canonical
  | Sharing
  | Supercompiled
  | Aot

type run_result =
  | Normal of Tuna.Tree.t * int64
  | Loop of int64
  | Fuel_exhausted of int64

(** [emit_c prog] emits a self-contained C99 source file embedding the
    deduplicated DAG of [prog], AOT-compiled native C functions for static
    combinators, and the multi-mode runtime. *)
val emit_c : Tuna.Tree.t -> string

(** [compile_to_binary ?cc ~out_bin prog] emits C for [prog] and compiles it
    with [cc -O2] to [out_bin]. *)
val compile_to_binary : ?cc:string -> out_bin:string -> Tuna.Tree.t -> unit

(** [run_binary ?mode ?fuel ~bin args] executes a compiled native binary on
    [args], returning [(result, elapsed_seconds)]. *)
val run_binary :
  ?mode:mode ->
  ?fuel:int64 ->
  bin:string ->
  Tuna.Tree.t list ->
  run_result * float

(** [run_batch_parallel ?mode ?fuel ~bin arg_lists] executes multiple independent
    invocations of [bin] concurrently across CPU cores (justified by confluence
    and [DemandSharing.v]), returning each [(result, elapsed_seconds)] in input order. *)
val run_batch_parallel :
  ?mode:mode ->
  ?fuel:int64 ->
  bin:string ->
  Tuna.Tree.t list list ->
  (run_result * float) list
