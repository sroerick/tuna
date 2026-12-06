(* intensional_crypto_aot_tests.ml — Verifies Pillar 3 (Intensional Program
   Analysis Suite) and Pillar 4 (Verified Merkle Inclusion Proofs + Pure
   Tree-Calculus RSA + Post-Quantum Regev LWE at AOT Native Speed). *)

module T = Tuna.Tree
module F = Tuna_interp.Flat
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

let compile dict path =
  (Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)).tree

let failures = ref 0

let check label ok detail =
  if ok then Printf.printf "  [OK] %-54s %s\n%!" label detail
  else begin
    incr failures;
    Printf.printf "  [FAIL] %-52s %s\n%!" label detail
  end

let rec peano_of_int n =
  if n <= 0 then T.Leaf else T.Stem (peano_of_int (n - 1))

let rec int_of_peano = function
  | T.Leaf -> Some 0
  | T.Stem p -> Option.map (( + ) 1) (int_of_peano p)
  | T.Fork _ -> None

let decode_opt_nat = function
  | T.Leaf -> None
  | T.Stem p -> int_of_peano p
  | T.Fork _ -> None

let encode_bits8 n =
  let rec go i =
    if i = 8 then T.Leaf
    else
      let b = if ((n lsr i) land 1) = 1 then T.Stem T.Leaf else T.Leaf in
      T.Fork (b, go (i + 1))
  in
  go 0

(* Canonical LSB-first bit-list for non-negative int (0 = Leaf) *)
let rec encode_mag n =
  if n <= 0 then T.Leaf
  else
    let b = if (n land 1) = 1 then T.Stem T.Leaf else T.Leaf in
    T.Fork (b, encode_mag (n lsr 1))

let rec decode_mag = function
  | T.Leaf -> 0
  | T.Fork (b, rest) ->
      let bit = match b with T.Stem _ -> 1 | _ -> 0 in
      bit + (2 * decode_mag rest)
  | T.Stem _ -> 0

let encode_pos_int n = T.Fork (T.Leaf, encode_mag n)

let decode_pos_int = function
  | T.Fork (T.Leaf, m) -> decode_mag m
  | _ -> -1

let encode_list xs = List.fold_right (fun x acc -> T.Fork (x, acc)) xs T.Leaf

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

let k x = T.Fork (T.Leaf, x)
let s a b = T.Fork (T.Stem a, b)
let b f g = s (k f) g
let id21 = T.Fork (T.Stem (T.Stem T.Leaf), T.Leaf)
let id22 = T.Fork (T.Fork (T.Leaf, T.Leaf), T.Leaf)
let omega = s id21 id21
let ho_loop = s (s id21 T.Leaf) id21
let prim_gate = T.Stem (T.Stem (T.Stem (T.Stem T.Leaf)))

let () =
  let stdlib = load_stdlib () in
  let para_run = compile stdlib "../scripts/dialect/para-run.sabra" in
  let d1 = ("para-run", para_run) :: stdlib in
  let eq_para = compile d1 "../scripts/dialect/eq-para.sabra" in
  let d2 = ("eq-para", eq_para) :: d1 in
  let check_total = compile d2 "../scripts/dialect/check-total.sabra" in
  let intensional_analyze = compile d2 "../scripts/dialect/intensional-analyze.sabra" in
  let merkle_verify = compile d2 "../scripts/dialect/merkle-verify.sabra" in
  let fast_modexp = compile d1 "../scripts/dialect/fast-modexp.sabra" in
  let fast_lwe = compile d1 "../scripts/dialect/fast-lwe.sabra" in

  Printf.printf "sizes: intensional-analyze=%d merkle-verify=%d fast-modexp=%d fast-lwe=%d\n%!"
    (T.size intensional_analyze) (T.size merkle_verify)
    (T.size fast_modexp) (T.size fast_lwe);

  let bin_ct = Filename.temp_file "tuna_p34_ct_" ".bin" in
  let bin_ia = Filename.temp_file "tuna_p34_ia_" ".bin" in
  let bin_mk = Filename.temp_file "tuna_p34_mk_" ".bin" in
  let bin_me = Filename.temp_file "tuna_p34_me_" ".bin" in
  let bin_lw = Filename.temp_file "tuna_p34_lw_" ".bin" in
  NC.compile_to_binary ~out_bin:bin_ct check_total;
  NC.compile_to_binary ~out_bin:bin_ia intensional_analyze;
  NC.compile_to_binary ~out_bin:bin_mk merkle_verify;
  NC.compile_to_binary ~out_bin:bin_me fast_modexp;
  NC.compile_to_binary ~out_bin:bin_lw fast_lwe;

  (* ========================================================================
   * PILLAR 3: Certified Intensional Program Analysis Suite
   * ======================================================================== *)
  let check_tot label prog =
    match NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_ct [ prog ] with
    | NC.Normal (v, st), dt ->
        check (Printf.sprintf "check-total @ %s == true" label) (v = T.Stem T.Leaf)
          (Printf.sprintf "v0_steps=%Ld time=%.3fs" st dt)
    | _ -> check (Printf.sprintf "check-total @ %s == true" label) false "failed"
  in
  check_tot "intensional-analyze" intensional_analyze;
  check_tot "merkle-verify" merkle_verify;
  check_tot "fast-modexp" fast_modexp;
  check_tot "fast-lwe" fast_lwe;

  let run_ia mode payload =
    let req = T.Fork (peano_of_int mode, payload) in
    match NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_ia [ req ] with
    | NC.Normal (v, st), _ -> (v, st)
    | NC.Loop st, _ -> failwith (Printf.sprintf "intensional-analyze mode=%d Loop at %Ld" mode st)
    | NC.Fuel_exhausted st, _ -> failwith (Printf.sprintf "intensional-analyze mode=%d Fuel at %Ld" mode st)
  in

  (* Mode 0: Primitive-Free Purity (`is-prim-free`) *)
  let v_pf_mk, st_pf_mk = run_ia 0 merkle_verify in
  check "is-prim-free(merkle-verify) == true" (v_pf_mk = T.Stem T.Leaf)
    (Printf.sprintf "v0_steps=%Ld" st_pf_mk);
  let v_pf_lw, st_pf_lw = run_ia 0 fast_lwe in
  check "is-prim-free(fast-lwe) == true" (v_pf_lw = T.Stem T.Leaf)
    (Printf.sprintf "v0_steps=%Ld" st_pf_lw);
  let tainted = T.Fork (T.Leaf, T.Fork (prim_gate, T.Leaf)) in
  let v_pf_bad, st_pf_bad = run_ia 0 tainted in
  check "is-prim-free(prim_gate tree) == false" (v_pf_bad = T.Leaf)
    (Printf.sprintf "v0_steps=%Ld" st_pf_bad);

  (* Mode 1: Pure `S`-Free Triage-K Class (`is-pure-tk`) *)
  let std_first = List.assoc "first" stdlib in
  let std_second = List.assoc "second" stdlib in
  let std_is_leaf = List.assoc "is-leaf" stdlib in
  List.iter
    (fun (lbl, t, exp) ->
      let v, st = run_ia 1 t in
      check (Printf.sprintf "is-pure-tk(%s) == %b" lbl exp)
        ((v = T.Stem T.Leaf) = exp)
        (Printf.sprintf "v0_steps=%Ld" st))
    [ ("id_22000", id22, true);
      ("first", std_first, true);
      ("is-leaf", std_is_leaf, true);
      ("omega (S I I)", omega, false);
      ("ho_loop", ho_loop, false) ];

  (* Mode 2: Exact Constant-Time Step Analyzer (`exact-const-steps`) *)
  List.iter
    (fun (lbl, t, exp) ->
      let v, st = run_ia 2 t in
      let got = decode_opt_nat v in
      let fmt = function None -> "None" | Some n -> Printf.sprintf "Some %d" n in
      check (Printf.sprintf "exact-const-steps(%s) == %s" lbl (fmt exp))
        (got = exp)
        (Printf.sprintf "got=%s v0_steps=%Ld" (fmt got) st))
    [ ("id_22000 (exact 1 step)", id22, Some 1);
      ("id_21100 (exact 2 steps)", id21, Some 2);
      ("B id_22000 id_21100 (exact 5 steps)", b id22 id21, Some 5);
      ("first (timing leak: 1 vs 2 -> None)", std_first, None);
      ("omega -> None", omega, None) ];

  (* Mode 3: Intensional Specializer (`specialize`) *)
  let test_spec lbl f a exp =
    let v, st = run_ia 3 (T.Fork (f, a)) in
    let got = match v with T.Stem r -> Some r | _ -> None in
    check (Printf.sprintf "specialize(%s)" lbl) (got = exp)
      (Printf.sprintf "v0_steps=%Ld" st)
  in
  let pair_ab = T.Fork (T.Stem T.Leaf, T.Leaf) in
  test_spec "first @ (1, 0) -> Some 1" std_first pair_ab (Some (T.Stem T.Leaf));
  test_spec "second @ (0, 1) -> Some 1" std_second (T.Fork (T.Leaf, T.Stem T.Leaf)) (Some (T.Stem T.Leaf));
  test_spec "B is-leaf id_22000 @ Leaf -> Some true" (b std_is_leaf id22) T.Leaf (Some (T.Stem T.Leaf));
  test_spec "S (K first) (K (1, 0)) @ _ -> Some 1" (s (k std_first) (k pair_ab)) omega (Some (T.Stem T.Leaf));
  test_spec "omega @ Leaf -> None" omega T.Leaf None;

  (* ========================================================================
   * PILLAR 4: Verified Crypto Kernels at AOT Native Speed
   * ======================================================================== *)

  (* 4A. Certified Merkle Inclusion Proof (depth 12 = 4,096 leaves!) *)
  let leaf0 = encode_bits8 0x5A in
  let path12 =
    List.init 12 (fun i ->
      let dir = if i mod 2 = 0 then T.Leaf else T.Stem T.Leaf in
      let sib = encode_bits8 ((i * 37 + 19) land 0xFF) in
      T.Fork (dir, sib))
  in
  let path_t = encode_list path12 in
  let req_root = T.Fork (T.Leaf, T.Fork (leaf0, path_t)) in
  let root_v0, st_root_v0, dt_root_v0 =
    match NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_mk [ req_root ] with
    | NC.Normal (v, st), dt -> (v, st, dt)
    | _ -> failwith "merkle compute root v0 failed"
  in
  let root_aot, dt_root_aot =
    match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:bin_mk [ req_root ] with
    | NC.Normal (v, _), dt -> (v, dt)
    | _ -> failwith "merkle compute root aot failed"
  in
  check "Merkle depth-12 root: AOT == v0 bit-for-bit"
    (root_aot = root_v0)
    (Printf.sprintf "v0_steps=%Ld v0=%.3fs aot=%.3fs hash=%s"
       st_root_v0 dt_root_v0 dt_root_aot (String.sub (Tuna.Hash.hex_of_tree root_v0) 0 12));

  (* Verify valid inclusion proof + confirm 1-bit flip tamper rejection! *)
  let mk_verify_req l p r = T.Fork (T.Stem T.Leaf, T.Fork (l, T.Fork (p, r))) in
  let run_mk_v0 req =
    match NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_mk [ req ] with
    | NC.Normal (v, st), dt -> (v = T.Stem T.Leaf, st, dt)
    | _ -> (false, 0L, 0.0)
  in
  let ok_valid, st_v, dt_v = run_mk_v0 (mk_verify_req leaf0 path_t root_v0) in
  check "Merkle depth-12 valid inclusion proof -> true" ok_valid
    (Printf.sprintf "v0_steps=%Ld time=%.3fs" st_v dt_v);
  let leaf_flipped = encode_bits8 (0x5A lxor 1) in
  let ok_bad_leaf, _, _ = run_mk_v0 (mk_verify_req leaf_flipped path_t root_v0) in
  check "Merkle depth-12 1-bit leaf flip -> REJECTED" (not ok_bad_leaf) "accepted=false";
  let path_bad_dir =
    match path12 with
    | T.Fork (d, s) :: tl ->
        let d' = match d with T.Leaf -> T.Stem T.Leaf | _ -> T.Leaf in
        encode_list (T.Fork (d', s) :: tl)
    | _ -> path_t
  in
  let ok_bad_dir, _, _ = run_mk_v0 (mk_verify_req leaf0 path_bad_dir root_v0) in
  check "Merkle depth-12 flipped direction bit -> REJECTED" (not ok_bad_dir) "accepted=false";

  (* 4B. Pure Tree-Calculus RSA (`fast-modexp.sabra`): p=61, q=53, N=3233, e=17, d=2753, m=65 *)
  let rsa_m = encode_pos_int 65 in
  let rsa_e = encode_pos_int 17 in
  let rsa_d = encode_pos_int 2753 in
  let rsa_n = encode_pos_int 3233 in
  let flat_enc, dt_flat_enc = run_flat ~fuel:50_000_000 ~cap:16_000_000 fast_modexp [ rsa_m; rsa_e; rsa_n ] in
  let nat_enc_v0, dt_v0_enc = NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_me [ rsa_m; rsa_e; rsa_n ] in
  let nat_enc_aot, dt_aot_enc = NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:bin_me [ rsa_m; rsa_e; rsa_n ] in
  let cipher_t =
    match flat_enc, nat_enc_v0, nat_enc_aot with
    | Some (fv, fst), NC.Normal (nv, nst), NC.Normal (av, _) ->
        let c_val = decode_pos_int nv in
        check "RSA encrypt 65^17 mod 3233 == 2790 (Flat == v0 == AOT)"
          (c_val = 2790 && fv = nv && av = nv && nst = Int64.of_int fst)
          (Printf.sprintf "c=%d steps=%Ld flat=%.3fs v0=%.3fs (%.1fx) aot=%.3fs"
             c_val nst dt_flat_enc dt_v0_enc
             (if dt_v0_enc > 0.0 then dt_flat_enc /. dt_v0_enc else 0.0)
             dt_aot_enc);
        nv
    | _ ->
        check "RSA encrypt 65^17 mod 3233 == 2790" false "failed";
        encode_pos_int 0
  in
  (* RSA Decrypt 2790^2753 mod 3233 == 65! (Hard 12-bit exponent — effortless in Native/AOT!) *)
  let dec_v0, dt_v0_dec = NC.run_binary ~mode:NC.Canonical ~fuel:200_000_000L ~bin:bin_me [ cipher_t; rsa_d; rsa_n ] in
  let dec_aot, dt_aot_dec = NC.run_binary ~mode:NC.Aot ~fuel:200_000_000L ~bin:bin_me [ cipher_t; rsa_d; rsa_n ] in
  (match dec_v0, dec_aot with
   | NC.Normal (dv, dst), NC.Normal (av, _) ->
       check "RSA decrypt 2790^2753 mod 3233 == 65 (v0 == AOT)"
         (decode_pos_int dv = 65 && av = dv)
         (Printf.sprintf "m=%d v0_steps=%Ld v0=%.3fs aot=%.3fs"
            (decode_pos_int dv) dst dt_v0_dec dt_aot_dec)
   | _ -> check "RSA decrypt 2790^2753 mod 3233 == 65" false "failed");

  (* 4C. Post-Quantum Regev LWE (`fast-lwe.sabra`, q=97, n=4, m=4) Encrypt + Decrypt bit 0 & bit 1 *)
  let q = 97 in
  let a_mat = [ [| 12; 45; 7; 81 |]; [| 33; 19; 64; 5 |]; [| 71; 2; 38; 50 |]; [| 9; 88; 14; 27 |] ] in
  let s_vec = [| 3; 11; 5; 2 |] in
  let e_vec = [| 1; 96; 2; 95 |] in (* small noise: +1, -1, +2, -2 mod 97 *)
  let b_vec =
    List.mapi
      (fun i row ->
        let dot = ref 0 in
        for j = 0 to 3 do dot := !dot + row.(j) * s_vec.(j) done;
        (!dot + e_vec.(i)) mod q)
      a_mat
  in
  let r_vec = [ 1; 0; 1; 1 ] in (* binary subset r -> |e^T r| = |1 + 2 - 2| = 1 < 24 *)
  let enc_vec xs = encode_list (List.map encode_mag xs) in
  let enc_mat rows = encode_list (List.map (fun r -> enc_vec (Array.to_list r)) rows) in
  let a_t = enc_mat a_mat in
  let b_t = enc_vec b_vec in
  let s_t = enc_vec (Array.to_list s_vec) in
  let r_t = enc_vec r_vec in

  List.iter
    (fun bit ->
      let bit_t = if bit = 1 then T.Stem T.Leaf else T.Leaf in
      let enc_req = T.Fork (T.Leaf, T.Fork (T.Fork (a_t, b_t), T.Fork (r_t, bit_t))) in
      let flat_ct, dt_f = run_flat ~fuel:50_000_000 ~cap:16_000_000 fast_lwe [ enc_req ] in
      let v0_ct, dt_v0 = NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_lw [ enc_req ] in
      let aot_ct, dt_aot = NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:bin_lw [ enc_req ] in
      match flat_ct, v0_ct, aot_ct with
      | Some (fv, fst), NC.Normal (ct, nst), NC.Normal (act, _) ->
          let dec_req = T.Fork (T.Stem T.Leaf, T.Fork (s_t, ct)) in
          let dec_v0, dt_dv0 = NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_lw [ dec_req ] in
          let dec_aot, dt_daot = NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:bin_lw [ dec_req ] in
          (match dec_v0, dec_aot with
           | NC.Normal (pt, dst), NC.Normal (apt, _) ->
               let ok = fv = ct && act = ct && nst = Int64.of_int fst && pt = bit_t && apt = bit_t in
               check (Printf.sprintf "Post-Quantum LWE (n=4,q=97) enc+dec bit=%d" bit) ok
                 (Printf.sprintf "enc=%Ld st (flat=%.3fs v0=%.3fs aot=%.3fs) dec=%Ld st (v0=%.3fs aot=%.3fs)"
                    nst dt_f dt_v0 dt_aot dst dt_dv0 dt_daot)
           | _ -> check (Printf.sprintf "Post-Quantum LWE bit=%d dec" bit) false "failed")
      | _ -> check (Printf.sprintf "Post-Quantum LWE bit=%d enc" bit) false "failed")
    [ 0; 1 ];

  List.iter (fun p -> try Sys.remove p with _ -> ()) [ bin_ct; bin_ia; bin_mk; bin_me; bin_lw ];

  if !failures > 0 then begin
    Printf.eprintf "FAILED: %d Pillar 3/4 checks failed\n" !failures;
    exit 1
  end;
  Printf.printf "all Pillar 3 (Intensional Analysis) & Pillar 4 (AOT Crypto) checks passed\n"
