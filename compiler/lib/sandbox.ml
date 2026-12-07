(* Zero-Trust Proof-Carrying Sandbox & Verifiable Execution Engine. *)

open Tuna.Tree
module NC = Native_codegen
module EV = Evolve

type policy = {
  require_total : bool;
  require_prim_free : bool;
  require_timing_ni : bool;
  optimize_with_cert : bool;
  fuel : int64;
}

let default_policy =
  {
    require_total = true;
    require_prim_free = true;
    require_timing_ni = false;
    optimize_with_cert = true;
    fuel = 50_000_000L;
  }

type verifiers = {
  tot_bin : string;
  sec_bin : string;
  cop_bin : string;
}

let create_verifiers ~check_total ~certify_security ~check_opt_proof =
  let tot_bin = Filename.temp_file "tuna_sbx_tot_" ".bin" in
  let sec_bin = Filename.temp_file "tuna_sbx_sec_" ".bin" in
  let cop_bin = Filename.temp_file "tuna_sbx_cop_" ".bin" in
  NC.compile_to_binary ~out_bin:tot_bin check_total;
  NC.compile_to_binary ~out_bin:sec_bin certify_security;
  NC.compile_to_binary ~out_bin:cop_bin check_opt_proof;
  { tot_bin; sec_bin; cop_bin }

let cleanup_verifiers v =
  (try Sys.remove v.tot_bin with _ -> ());
  (try Sys.remove v.sec_bin with _ -> ());
  (try Sys.remove v.cop_bin with _ -> ())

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

let rejection_to_string = function
  | Prim_gate_detected -> "REJECTED: prim gate (Stem^4 Leaf) detected"
  | Not_certified_total -> "REJECTED: program failed check-total totality gate"
  | Timing_side_channel -> "REJECTED: program failed certify-timing-ni constant-time gate"
  | Opt_cert_failed -> "REJECTED: optimization proof certificate failed check-opt-proof"
  | Execution_failed msg -> "EXECUTION_FAILED: " ^ msg

let run_bool_aot bin arg =
  match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin [ arg ] with
  | NC.Normal (Stem Leaf, _), _ -> true
  | _ -> false

let execute ~verifiers ~policy ~program args : (receipt, rejection) result =
  let program_hash = Tuna.Hash.hex_of_tree program in
  let size_before = size program in

  (* Gate 1: Zero side-effects (`is_prim_free`) *)
  let prim_free_ok = EV.is_prim_free program in
  if policy.require_prim_free && not prim_free_ok then Error Prim_gate_detected
  else
    (* Gate 2: Totality (`check-total` via AOT) *)
    let total_ok = run_bool_aot verifiers.tot_bin program in
    if policy.require_total && not total_ok then Error Not_certified_total
    else
      (* Gate 3: Timing Non-Interference (`certify-security` mode = %10 via AOT) *)
      let timing_ni_ok =
        if policy.require_timing_ni then
          run_bool_aot verifiers.sec_bin (Fork (Stem Leaf, program))
        else false
      in
      if policy.require_timing_ni && not timing_ni_ok then Error Timing_side_channel
      else
        (* Gate 4: Optional proof-carrying E-graph optimization + `check-opt-proof` *)
        let run_tree, cert_hash, cert_ok =
          if not policy.optimize_with_cert then (program, None, true)
          else
            let c = EV.evolve_tree ~rounds:2 "sandbox-target" program in
            let req = Fork (c.cert_tree, Fork (c.orig_tree, c.opt_tree)) in
            let ok = run_bool_aot verifiers.cop_bin req && EV.is_prim_free c.opt_tree in
            (c.opt_tree, Some (Tuna.Hash.hex_of_tree c.cert_tree), ok)
        in
        if not cert_ok then Error Opt_cert_failed
        else
          (* Gate 5: Compile verified tree to native `--aot` C and execute! *)
          let prog_bin = Filename.temp_file "tuna_sbx_run_" ".bin" in
          NC.compile_to_binary ~out_bin:prog_bin run_tree;
          let res, dt =
            try
              let r = NC.run_binary ~mode:NC.Aot ~fuel:policy.fuel ~bin:prog_bin args in
              (try Sys.remove prog_bin with _ -> ());
              r
            with exn ->
              (try Sys.remove prog_bin with _ -> ());
              raise exn
          in
          match res with
          | NC.Normal (result_tree, steps) ->
              Ok
                {
                  program_hash;
                  opt_hash = Tuna.Hash.hex_of_tree run_tree;
                  cert_hash;
                  size_before;
                  size_after = size run_tree;
                  total_ok;
                  prim_free_ok;
                  timing_ni_ok;
                  cert_ok;
                  result_tree;
                  result_hash = Tuna.Hash.hex_of_tree result_tree;
                  steps;
                  run_ms = dt *. 1000.0;
                }
          | NC.Loop st -> Error (Execution_failed (Printf.sprintf "loop at %Ld" st))
          | NC.Fuel_exhausted st -> Error (Execution_failed (Printf.sprintf "fuel exhausted at %Ld" st))
