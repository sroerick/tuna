(* Native C code generator & supercompiling runner for certified Tuna
   tree-calculus programs. Compiles any [Tuna.Tree.t] into a standalone C99
   binary supporting three execution modes:
   - [Canonical] (`--v0`): zero-hash bump-allocated CEK machine with exact
     step-count identity against [Tuna_interp.Flat] `v0`.
   - [Sharing] (`--v1`): hash-consed 8-byte DAG arena + demand-sharing memo
     table (proved sound & complete in [proofs/DemandSharing.v]).
   - [Supercompiled] (`--fast`): demand-sharing `v1` plus content-addressed
     intensional supercombinator lowering (`para-run`, O(1) hash-consed
     `eq-para`/`tree-eq`, `B`, `K`, `I`, `first`, `second`, `is-leaf`) with
     automatic lazy materialization under intensional triage. *)

type mode =
  | Canonical
  | Sharing
  | Supercompiled

type run_result =
  | Normal of Tuna.Tree.t * int64
  | Loop of int64
  | Fuel_exhausted of int64

(** [emit_c prog] emits a self-contained C99 source file embedding the
    deduplicated DAG of [prog], content-addressed supercombinator tags, and
    the multi-mode CEK/supercompiled runtime. *)
val emit_c : Tuna.Tree.t -> string

(** [compile_to_binary ?cc ~out_bin prog] emits C for [prog] and compiles it
    with [cc -O3] to [out_bin]. *)
val compile_to_binary : ?cc:string -> out_bin:string -> Tuna.Tree.t -> unit

(** [run_binary ?mode ?fuel ~bin args] executes a compiled native binary on
    [args], returning [(result, elapsed_seconds)]. *)
val run_binary :
  ?mode:mode ->
  ?fuel:int64 ->
  bin:string ->
  Tuna.Tree.t list ->
  run_result * float
