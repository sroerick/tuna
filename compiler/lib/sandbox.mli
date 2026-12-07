(* Zero-Trust Proof-Carrying Sandbox & Verifiable Execution Engine.
 *
 * Inspects any untrusted compiled Tree-Calculus program using `stdlib/v2`'s
 * own embedded in-calculus verifiers (`check-total`, `certify-security`,
 * `check-opt-proof`) compiled to native AOT C binaries BEFORE executing a
 * single instruction. Only programs passing every policy gate are compiled
 * to native `--aot` C and executed, returning a content-addressed receipt. *)

type policy = {
  require_total : bool;
  require_prim_free : bool;
  require_timing_ni : bool;
  optimize_with_cert : bool;
  fuel : int64;
}

val default_policy : policy

type verifiers

(** [create_verifiers ~check_total ~certify_security ~check_opt_proof] compiles
    the three in-calculus verifier trees to native AOT C binaries for fast
    reusable zero-trust admission control. *)
val create_verifiers :
  check_total:Tuna.Tree.t ->
  certify_security:Tuna.Tree.t ->
  check_opt_proof:Tuna.Tree.t ->
  verifiers

val cleanup_verifiers : verifiers -> unit

type receipt = {
  program_hash : string;
  opt_hash : string;
  cert_hash : string option;
  size_before : int;
  size_after : int;
  total_ok : bool;
  prim_free_ok : bool;
  timing_ni_ok : bool;
  cert_ok : bool;
  result_tree : Tuna.Tree.t;
  result_hash : string;
  steps : int64;
  run_ms : float;
}

type rejection =
  | Prim_gate_detected
  | Not_certified_total
  | Timing_side_channel
  | Opt_cert_failed
  | Execution_failed of string

val rejection_to_string : rejection -> string

(** [execute ~verifiers ~policy ~program args] runs the full zero-trust
    admission pipeline on [program] and, if every gate passes, executes the
    verified tree natively via `--aot` on [args]. *)
val execute :
  verifiers:verifiers ->
  policy:policy ->
  program:Tuna.Tree.t ->
  Tuna.Tree.t list ->
  (receipt, rejection) result
