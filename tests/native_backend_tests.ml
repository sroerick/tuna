(* native_backend_tests.ml — Verifies Frontier 3 (Native C Backend + v1 Sharing)
   AND Frontier 1's Grand Finale (Full-ASCII Self-Hosting Fixed Point of
   eq-para.sabra, check-total.sabra, bracket-compile.sabra, and sexp-parse.sabra
   itself — Stage 1 == Stage 2 from raw ASCII bytes!). *)

module F = Tuna_interp.Flat
module T = Tuna.Tree
module NC = Tuna_compiler.Native_codegen

let read_file path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

let load_stdlib () =
  let acc = ref [] in
  let ic = open_in_bin "../stdlib/v1/trees" in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then
         match String.split_on_char ' ' line with
         | name :: _hash :: tern :: _ ->
             acc := (name, Tuna.Canon.parse tern) :: !acc
         | _ -> ()
     done
   with End_of_file -> close_in ic);
  !acc

let encode_byte (c : char) : T.t =
  let code = Char.code c in
  let rec bits i =
    if i = 8 then T.Leaf
    else
      let b = if ((code lsr i) land 1) = 1 then T.Stem T.Leaf else T.Leaf in
      T.Fork (b, bits (i + 1))
  in
  bits 0

let encode_bytes (s : string) : T.t =
  let rec go i =
    if i = String.length s then T.Leaf
    else T.Fork (encode_byte s.[i], go (i + 1))
  in
  go 0

let encode_dict (entries : (string * T.t) list) : T.t =
  List.fold_right
    (fun (k, v) acc -> T.Fork (T.Fork (encode_bytes k, v), acc))
    entries T.Leaf

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let run_flat ?(fuel = 20_000_000) ?(cap = 8_000_000) prog args =
  let t0 = Unix.gettimeofday () in
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:cap ~program:prog ~args () in
  let res =
    match F.run ~host m with
    | Tuna_interp.Prim_eval.Normal (v, _) -> Some (v, F.steps m)
    | _ -> None
  in
  (res, Unix.gettimeofday () -. t0)

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-54s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let lookup name = List.assoc name stdlib in
  let compile dict path =
    (Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)).tree
  in
  let para_run = compile stdlib "../scripts/dialect/para-run.sabra" in
  let d1 = ("para-run", para_run) :: stdlib in
  let eq_para = compile d1 "../scripts/dialect/eq-para.sabra" in
  let d2 = ("eq-para", eq_para) :: d1 in
  let check_total = compile d2 "../scripts/dialect/check-total.sabra" in
  let eval_fuel = compile d1 "../scripts/dialect/eval-fuel.sabra" in
  let d3 = ("eval-fuel", eval_fuel) :: d2 in
  let check_total_typed = compile d3 "../scripts/dialect/check-total-typed.sabra" in
  let bracket_compile = compile d2 "../scripts/dialect/bracket-compile.sabra" in
  let sexp_parse = compile d2 "../scripts/dialect/sexp-parse.sabra" in
  let sabra_compile =
    (Tuna_compiler.Bracket.compile_source
       ~dictionary:[ ("sexp-parse", sexp_parse); ("bracket-compile", bracket_compile) ]
       "(lambda (req) (bracket-compile (sexp-parse req)))").tree
  in

  let tmp = Filename.temp_dir "tuna_nb_test_" "" in
  let cleanup () =
    Array.iter (fun f -> try Sys.remove (Filename.concat tmp f) with _ -> ()) (Sys.readdir tmp);
    try Unix.rmdir tmp with _ -> ()
  in
  at_exit cleanup;

  (* 1. Exact v0 step-count + bit-for-bit parity & speedup benchmark: check-total @ check-total-typed *)
  let bin_chk = Filename.concat tmp "check_total_bin" in
  NC.compile_to_binary ~out_bin:bin_chk check_total;
  let flat_res, flat_dt = run_flat check_total [ check_total_typed ] in
  let nat_res, nat_dt = NC.run_binary ~mode:NC.Canonical ~bin:bin_chk [ check_total_typed ] in
  (match (flat_res, nat_res) with
   | Some (fv, fst), NC.Normal (nv, nst) ->
       let ok = fv = nv && Int64.of_int fst = nst && nv = T.Stem T.Leaf in
       check "v0 parity: check-total @ check-total-typed" ok
         (Printf.sprintf "steps=%Ld flat=%.3fs native=%.3fs (%.1fx faster)"
            nst flat_dt nat_dt (flat_dt /. max 0.0001 nat_dt))
   | _ -> check "v0 parity: check-total @ check-total-typed" false "unexpected result");

  (* 2. v1 Demand-Sharing parity + finite Loop detection on omega = (S I I) (S I I) *)
  let nat_v1_res, nat_v1_dt = NC.run_binary ~mode:NC.Sharing ~bin:bin_chk [ check_total_typed ] in
  (match nat_v1_res with
   | NC.Normal (nv, nst) ->
       check "v1 sharing: check-total @ check-total-typed == true" (nv = T.Stem T.Leaf)
         (Printf.sprintf "v1_steps=%Ld time=%.3fs" nst nat_v1_dt)
   | _ -> check "v1 sharing: check-total @ check-total-typed == true" false "unexpected result");

  let sii = Tuna.Canon.parse "212110021100" in
  let bin_sii = Filename.concat tmp "sii_bin" in
  NC.compile_to_binary ~out_bin:bin_sii sii;
  let loop_res, _ = NC.run_binary ~mode:NC.Sharing ~fuel:10_000L ~bin:bin_sii [ sii ] in
  (match loop_res with
   | NC.Loop st -> check "v1 loop detection: (S I I) @ (S I I) -> Loop" true (Printf.sprintf "steps=%Ld" st)
   | _ -> check "v1 loop detection: (S I I) @ (S I I) -> Loop" false "did not report Loop");

  (* 3. Compile `sabra-compile` (46,883 nodes) to a standalone native C binary! *)
  let bin_sc = Filename.concat tmp "sabra_compile_bin" in
  let t0 = Unix.gettimeofday () in
  NC.compile_to_binary ~out_bin:bin_sc sabra_compile;
  let compile_dt = Unix.gettimeofday () -. t0 in
  Printf.printf "Compiled sabra-compile (%d nodes) to native binary in %.2fs\n%!"
    (T.size sabra_compile) compile_dt;

  let boot_dict_entries =
    [ ("pair", T.Leaf);
      ("is-leaf", lookup "is-leaf");
      ("bool-and", lookup "bool-and");
      ("bool-or", lookup "bool-or");
      ("first", lookup "first");
      ("second", lookup "second");
      ("para-run", para_run);
      ("eq-para", eq_para) ]
  in
  let encoded_boot_dict = encode_dict boot_dict_entries in

  (* Exact v0 step-count parity on `not` against Flat v0 *)
  let not_src = "(lambda (x) (match x ((leaf) %10) ((stem u) %0) ((fork l r) %0)))" in
  let not_req = T.Fork (encoded_boot_dict, encode_bytes not_src) in
  let not_expected = (Tuna_compiler.Bracket.compile_source ~dictionary:(boot_dict_entries @ stdlib) not_src).tree in
  let flat_not, dt_flat_not = run_flat ~fuel:2_000_000 ~cap:4_000_000 sabra_compile [ not_req ] in
  (match flat_not, NC.run_binary ~mode:NC.Canonical ~bin:bin_sc [ not_req ] with
   | Some (fv, fst), (NC.Normal (v, st), dt) ->
       check "v0 native sabra-compile(not) exact steps & hash"
         (v = not_expected && fv = v && st = Int64.of_int fst)
         (Printf.sprintf "steps=%Ld hash=%s flat=%.3fs native=%.3fs (%.1fx)"
            st (String.sub (Tuna.Hash.hex_of_tree v) 0 12) dt_flat_not dt
            (if dt > 0.0 then dt_flat_not /. dt else 0.0))
   | _ -> check "v0 native sabra-compile(not)" false "failed");

  (* 4. GRAND FINALE: Full-ASCII Self-Hosting Fixed Points on ALL 4 real .sabra files! *)
  let check_ascii_file ~mode ~fuel label path expected_tree =
    let src = read_file path in
    let req = T.Fork (encoded_boot_dict, encode_bytes src) in
    let mode_s =
      match mode with
      | NC.Canonical -> "v0"
      | NC.Sharing -> "v1"
      | NC.Supercompiled -> "fast"
      | NC.Aot -> "aot"
    in
    match NC.run_binary ~mode ~fuel ~bin:bin_sc [ req ] with
    | NC.Normal (actual, st), dt ->
        let ok = actual = expected_tree in
        check (Printf.sprintf "[%s] ASCII %s (%dB)" mode_s label (String.length src)) ok
          (Printf.sprintf "steps=%Ld time=%.3fs hash=%s"
             st dt (String.sub (Tuna.Hash.hex_of_tree actual) 0 12))
    | NC.Loop st, dt ->
        check (Printf.sprintf "[%s] ASCII %s" mode_s label) false
          (Printf.sprintf "Loop at %Ld (%.3fs)" st dt)
    | NC.Fuel_exhausted st, dt ->
        check (Printf.sprintf "[%s] ASCII %s" mode_s label) false
          (Printf.sprintf "Fuel exhausted at %Ld (%.3fs)" st dt)
  in

  check_ascii_file ~mode:NC.Canonical ~fuel:50_000_000L
    "eq-para.sabra" "../scripts/dialect/eq-para.sabra" eq_para;
  check_ascii_file ~mode:NC.Sharing ~fuel:50_000_000L
    "eq-para.sabra" "../scripts/dialect/eq-para.sabra" eq_para;
  check_ascii_file ~mode:NC.Supercompiled ~fuel:50_000_000L
    "eq-para.sabra" "../scripts/dialect/eq-para.sabra" eq_para;
  check_ascii_file ~mode:NC.Aot ~fuel:50_000_000L
    "eq-para.sabra" "../scripts/dialect/eq-para.sabra" eq_para;
  check_ascii_file ~mode:NC.Aot ~fuel:100_000_000L
    "check-total.sabra" "../scripts/dialect/check-total.sabra" check_total;
  check_ascii_file ~mode:NC.Aot ~fuel:200_000_000L
    "bracket-compile.sabra" "../scripts/dialect/bracket-compile.sabra" bracket_compile;
  check_ascii_file ~mode:NC.Sharing ~fuel:500_000_000L
    "sexp-parse.sabra (STAGE1==STAGE2)" "../scripts/dialect/sexp-parse.sabra" sexp_parse;
  check_ascii_file ~mode:NC.Supercompiled ~fuel:500_000_000L
    "sexp-parse.sabra (STAGE1==STAGE2)" "../scripts/dialect/sexp-parse.sabra" sexp_parse;
  check_ascii_file ~mode:NC.Aot ~fuel:500_000_000L
    "sexp-parse.sabra (STAGE1==STAGE2)" "../scripts/dialect/sexp-parse.sabra" sexp_parse;

  (* 5. Parallel multi-core AOT batch compilation (justified by DemandSharing.v confluence!) *)
  let t_par0 = Unix.gettimeofday () in
  let batch_reqs =
    List.map
      (fun path -> [ T.Fork (encoded_boot_dict, encode_bytes (read_file path)) ])
      [ "../scripts/dialect/eq-para.sabra";
        "../scripts/dialect/check-total.sabra";
        "../scripts/dialect/bracket-compile.sabra" ]
  in
  let batch_res = NC.run_batch_parallel ~mode:NC.Aot ~fuel:200_000_000L ~bin:bin_sc batch_reqs in
  let dt_par = Unix.gettimeofday () -. t_par0 in
  let par_ok =
    match batch_res with
    | [ (NC.Normal (r1, _), _); (NC.Normal (r2, _), _); (NC.Normal (r3, _), _) ] ->
        r1 = eq_para && r2 = check_total && r3 = bracket_compile
    | _ -> false
  in
  check "Parallel AOT batch: 3 .sabra files concurrently" par_ok
    (Printf.sprintf "wall=%.3fs (all 3 bit-for-bit == OCaml)" dt_par);

  if !failures > 0 then begin
    Printf.eprintf "FAILED: %d native backend checks failed\n" !failures;
    exit 1
  end;
  Printf.printf "all native backend & full-ASCII self-hosting checks passed\n"
