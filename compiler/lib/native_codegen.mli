(* Native C code generator & runner for certified Tuna tree-calculus programs.
   Compiles any [Tuna.Tree.t] into a standalone C program with a hash-consed
   node arena (O(1) structural equality) and an explicit CEK abstract machine
   implementing both canonical [v0] (exact step-count identity with [Flat])
   and demand-sharing [v1] (proved sound & complete in [proofs/DemandSharing.v]). *)

type mode =
  | Canonical
  | Sharing

type run_result =
  | Normal of Tuna.Tree.t * int64
  | Loop of int64
  | Fuel_exhausted of int64

(** [emit_c prog] emits a self-contained C99 source file embedding the
    deduplicated DAG of [prog] and the CEK runtime. *)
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
