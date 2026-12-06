(* arbor_tests.ml — Arbor: Small-Step Machine-as-a-Tree (`scripts/dialect/step-arbor.sabra`
 * and `scripts/dialect/run-arbor.sabra`).
 *
 * Verifies:
 *   1. `check-total @ step-arbor == true` and `check-total @ run-arbor == true`
 *      (100% total `para-run`, zero `rec-fix`).
 *   2. Exact step-by-step parity between `step-arbor` and `Tuna_interp.Flat.step` (`v0`)
 *      at EVERY intermediate transition (both active `Step` states and `Done`).
 *   3. `run-arbor` bounded driver + `omega` fuel-exhaustion safety (`None`).
 *   4. Self-stepping `step-arbor` evaluating `step-arbor @ state` on non-trivial
 *      reductions (`not @ true`, `bool-and @ true @ false`).
 *   5. Trace-to-proof certificate verification with `scripts/dialect/check-proof.sabra`
 *      (plus negative forgery test). *)

module F = Tuna_interp.Flat
module T = Tuna.Tree

let resolve_path rel =
  let up = Filename.concat ".." rel in
  if Sys.file_exists up then up else rel

let read_file path =
  let ic = open_in_bin (resolve_path path) in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

let load_stdlib () =
  let acc = ref [] in
  let ic = open_in_bin (resolve_path "stdlib/v1/trees") in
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

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let run ?(sharing = false) ?(fuel = 30_000_000) ?(cap = 4_000_000) prog args =
  let mode = if sharing then F.Sharing else F.Canonical in
  let m = F.start ~mode ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let rec peano = function
  | 0 -> T.Leaf
  | n -> T.Stem (peano (n - 1))

let rec decode_bin = function
  | T.Leaf -> 0
  | T.Stem n -> 2 * decode_bin n
  | T.Fork (T.Leaf, n) -> 2 * decode_bin n + 1
  | _ -> failwith "non-canonical binary"

let rec decode_list = function
  | T.Leaf -> []
  | T.Fork (x, xs) -> x :: decode_list xs
  | _ -> failwith "malformed list"

let decode_claim = function
  | T.Stem (T.Fork (fn, T.Fork (arg, T.Fork (k_bin, v)))) ->
      Some (fn, arg, decode_bin k_bin, v)
  | T.Leaf -> None
  | other -> failwith ("unexpected check-proof result: " ^ Tuna.Canon.encode other)

let encode_init_state fn arg =
  T.Fork (T.Fork (fn, arg), T.Fork (T.Leaf, T.Leaf))

let state_steps = function
  | T.Fork (_, T.Fork (_, s_bin)) -> decode_bin s_bin
  | _ -> failwith "malformed arbor state"

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-52s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let compile dict path =
    Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)
  in

  let pr_art = compile stdlib "scripts/dialect/para-run.sabra" in
  let dict1 = ("para-run", pr_art.tree) :: stdlib in
  let eq_art = compile dict1 "scripts/dialect/eq-para.sabra" in
  let dict2 = ("eq-para", eq_art.tree) :: dict1 in
  let chk_art = compile dict2 "scripts/dialect/check-total.sabra" in
  let cp_art = compile dict2 "scripts/dialect/check-proof.sabra" in
  let step_art = compile dict1 "scripts/dialect/step-arbor.sabra" in
  let dict_step = ("step-arbor", step_art.tree) :: dict1 in
  let run_art = compile dict_step "scripts/dialect/run-arbor.sabra" in

  let step_arbor = step_art.tree in
  let run_arbor = run_art.tree in
  let check_proof = cp_art.tree in
  Printf.printf "step-arbor: size=%d hash=%s\nrun-arbor:  size=%d hash=%s\n%!"
    (T.size step_arbor) step_art.hash_hex (T.size run_arbor) run_art.hash_hex;

  (* 1. Totality certifications via check-total *)
  (match run ~fuel:15_000_000 chk_art.tree [ step_arbor ] with
   | Some v, st ->
       check "check-total @ step-arbor == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ step-arbor == true" false (Printf.sprintf "no nf at %d" st));

  (match run ~fuel:25_000_000 chk_art.tree [ run_arbor ] with
   | Some v, st ->
       check "check-total @ run-arbor == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ run-arbor == true" false (Printf.sprintf "no nf at %d" st));

  (* 2. Exact step-by-step parity between `step-arbor` and `Tuna_interp.Flat.step` *)
  let verify_step_parity label fn arg =
    let m = F.start ~mode:F.Canonical ~fuel:100_000 ~size_cap:2_000_000 ~program:fn ~args:[ arg ] () in
    let rec loop st_tree n_trans =
      let flat_stepped = F.step m in
      match run ~fuel:50_000 step_arbor [ st_tree ], flat_stepped, F.result m with
      | (Some (T.Stem (T.Fork (av, ak_bin))), _), _, Some (Tuna_interp.Prim_eval.Normal (fv, fk)) ->
          let ak = decode_bin ak_bin in
          let ok = av = fv && ak = fk in
          check label ok (Printf.sprintf "transitions=%d v0_steps=%d" (n_trans + 1) ak)
      | (Some (T.Fork (T.Leaf, next_st)), _), Some _, None ->
          let arbor_k = state_steps next_st in
          let flat_k = F.steps m in
          if arbor_k <> flat_k then
            check label false (Printf.sprintf "step mismatch at t=%d: arbor=%d flat=%d" n_trans arbor_k flat_k)
          else
            loop next_st (n_trans + 1)
      | (Some other, _), _, _ ->
          check label false (Printf.sprintf "desync at t=%d res=%s" n_trans (Tuna.Canon.encode other))
      | (None, st), _, _ ->
          check label false (Printf.sprintf "step-arbor stalled at %d" st)
    in
    loop (encode_init_state fn arg) 0
  in

  let t_true = T.Stem T.Leaf and t_false = T.Leaf in
  let not_tree = List.assoc "not" stdlib in
  let and_tree = List.assoc "bool-and" stdlib in
  let xor_tree = List.assoc "bool-xor" stdlib in
  let id_tree = Tuna.Canon.parse "21100" in
  let and_true = match run and_tree [ t_true ] with Some v, _ -> v | _ -> failwith "and_true" in
  let xor_true = match run xor_tree [ t_true ] with Some v, _ -> v | _ -> failwith "xor_true" in
  let not_true_val = match run not_tree [ t_true ] with Some v, _ -> v | _ -> failwith "not_true" in

  verify_step_parity "parity: Leaf @ Leaf" T.Leaf T.Leaf;
  verify_step_parity "parity: Stem %10 @ %0" (T.Stem t_true) T.Leaf;
  verify_step_parity "parity: I @ (not @ true)" id_tree not_true_val;
  verify_step_parity "parity: not @ true" not_tree t_true;
  verify_step_parity "parity: (bool-and true) @ false" and_true t_false;
  verify_step_parity "parity: (bool-xor true) @ true" xor_true t_true;

  (* 3. `run-arbor` + `check-proof` trace certificate verification *)
  let verify_run_and_proof ?(sharing = false) label fuel fn arg =
    let host_v, host_k =
      match run ~fuel:1_000_000 fn [ arg ] with
      | Some v, st -> (v, st)
      | None, _ -> failwith ("host failed: " ^ label)
    in
    match run ~sharing ~fuel:30_000_000 ~cap:10_000_000 run_arbor [ peano fuel; T.Fork (fn, arg) ] with
    | Some (T.Stem (T.Fork (av, T.Fork (ak_bin, T.Fork (trace_t, pf))))), r_st -> (
        let ak = decode_bin ak_bin in
        let trace = decode_list trace_t in
        match run ~sharing ~fuel:30_000_000 ~cap:10_000_000 check_proof [ pf ] with
        | Some res, cp_st -> (
            match decode_claim res with
            | Some (cf, ca, ck, cv) ->
                let ok =
                  av = host_v && ak = host_k && cf = fn && ca = arg && ck = host_k && cv = host_v
                  && List.length trace > 0
                in
                check label ok
                  (Printf.sprintf "val_ok=%b steps=%d trace_len=%d pf_size=%d run_st=%d chk_st=%d"
                     (av = host_v) ck (List.length trace) (T.size pf) r_st cp_st);
                pf
            | None ->
                check label false "check-proof rejected run-arbor certificate";
                pf)
        | None, st ->
            check label false (Printf.sprintf "check-proof stalled at %d" st);
            pf)
    | Some other, st ->
        check label false (Printf.sprintf "run-arbor returned %s at %d" (Tuna.Canon.encode other) st);
        T.Leaf
    | None, st ->
        check label false (Printf.sprintf "run-arbor stalled at %d" st);
        T.Leaf
  in

  let _pf1 = verify_run_and_proof "run-arbor+proof: Leaf @ Leaf" 10 T.Leaf T.Leaf in
  let pf_not = verify_run_and_proof "run-arbor+proof: not @ true" 20 not_tree t_true in
  let _pf_and = verify_run_and_proof "run-arbor+proof: (bool-and true) @ false" 30 and_true t_false in
  let _pf_xor = verify_run_and_proof ~sharing:true "run-arbor+proof: (bool-xor true) @ true" 60 xor_true t_true in

  (* Forgery check: corrupting the emitted proof must be rejected by check-proof *)
  let bad_pf = T.Fork (T.Leaf, pf_not) in
  (match run ~fuel:5_000_000 check_proof [ bad_pf ] with
   | Some T.Leaf, st ->
       check "forged arbor proof rejected by check-proof" true (Printf.sprintf "steps=%d" st)
   | other, st ->
       let s = match other with Some t -> Tuna.Canon.encode t | None -> "None" in
       check "forged arbor proof rejected by check-proof" false (Printf.sprintf "got=%s at %d" s st));

  (* 4. `omega` survival: run-arbor bounds divergence cleanly to None (%0) *)
  let s_i_i = Tuna.Canon.parse "212110021100" in
  (match run ~fuel:10_000_000 run_arbor [ peano 10; T.Fork (s_i_i, s_i_i) ] with
   | Some T.Leaf, st ->
       check "run-arbor(10, omega) == None (%0)" true (Printf.sprintf "steps=%d" st)
   | other, st ->
       let s = match other with Some t -> Tuna.Canon.encode t | None -> "None" in
       check "run-arbor(10, omega) == None (%0)" false (Printf.sprintf "got=%s at %d" s st));

  (* 5. Self-stepping: step-arbor evaluating `step-arbor @ s0` on non-trivial reductions *)
  let verify_self_step label fn arg =
    let s0 = encode_init_state fn arg in
    let expected, direct_steps =
      match run ~fuel:50_000 step_arbor [ s0 ] with
      | Some v, st -> (v, st)
      | None, _ -> failwith ("direct step-arbor failed: " ^ label)
    in
    let rec self_loop meta_st arbor_trans =
      match run ~fuel:50_000 step_arbor [ meta_st ] with
      | Some (T.Stem (T.Fork (av, ak_bin))), _ ->
          let ak = decode_bin ak_bin in
          let ok = av = expected && ak = direct_steps in
          check label ok
            (Printf.sprintf "arbor_trans=%d v0_steps=%d (direct=%d)"
               (arbor_trans + 1) ak direct_steps)
      | Some (T.Fork (T.Leaf, next_meta)), _ ->
          self_loop next_meta (arbor_trans + 1)
      | Some other, _ ->
          check label false (Printf.sprintf "self-step unexpected: %s" (Tuna.Canon.encode other))
      | None, st ->
          check label false (Printf.sprintf "self-step stalled at %d" st)
    in
    self_loop (encode_init_state step_arbor s0) 0
  in

  verify_self_step "self-step: step-arbor @ (not @ true)" not_tree t_true;
  verify_self_step "self-step: step-arbor @ (bool-and true @ false)" and_true t_false;

  Printf.printf "Summary: %d failures\n%!" !failures;
  if !failures > 0 then exit 1
