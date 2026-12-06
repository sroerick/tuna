(* fast_lwe_tests.ml — Differential tests, totality certificate, and full
   Post-Quantum Regev LWE encrypt/decrypt roundtrips for:
     scripts/dialect/fast-lwe.sabra

   Parameters: prime modulus q = 97, dimension n = 4, m = 6 noisy LWE samples
   `b = (A * s + e) mod 97` with secret `s = [13; 42; 71; 29]` and non-zero
   small noise `e = [1; -1; 1; 0; -1; 1]`. *)

module F = Tuna_interp.Flat
module T = Tuna.Tree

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

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let run ?(fuel = 20_000_000) ?(cap = 2_000_000) prog args =
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let rec encode_mag k =
  if k = 0 then T.Leaf
  else
    let b = if k land 1 = 1 then T.Stem T.Leaf else T.Leaf in
    T.Fork (b, encode_mag (k lsr 1))

let rec decode_mag = function
  | T.Leaf -> 0
  | T.Fork (b, rest) ->
      let bit = if b = T.Stem T.Leaf then 1 else 0 in
      bit + 2 * decode_mag rest
  | T.Stem _ -> failwith "bad mag"

let encode_list f xs =
  List.fold_right (fun x acc -> T.Fork (f x, acc)) xs T.Leaf

let encode_bit b = if b = 1 then T.Stem T.Leaf else T.Leaf

let rec decode_vec = function
  | T.Leaf -> []
  | T.Fork (x, rest) -> decode_mag x :: decode_vec rest
  | T.Stem _ -> failwith "bad vec"

let q = 97
let mod_q x = ((x mod q) + q) mod q

(* Public matrix A (m=6 rows x n=4 cols) in Z_97 *)
let mat_a = [
  [ 12; 55; 81;  7 ];
  [ 43; 19; 64; 90 ];
  [ 77; 31;  5; 28 ];
  [  9; 84; 52; 16 ];
  [ 61; 47; 23; 73 ];
  [ 35; 68; 14; 59 ];
]

(* Secret key vector s in Z_97^4 and non-zero small LWE noise e in {-1,0,+1}^6 *)
let sk_s = [ 13; 42; 71; 29 ]
let err_e = [ 1; -1; 1; 0; -1; 1 ]

(* Public vector b_i = (A_i · s + e_i) mod 97 *)
let vec_b =
  List.map2 (fun row ei ->
    let dot = List.fold_left2 (fun acc a s -> acc + a * s) 0 row sk_s in
    mod_q (dot + ei)
  ) mat_a err_e

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-48s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let compile dict path =
    Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)
  in

  let pr_art = compile stdlib "../scripts/dialect/para-run.sabra" in
  let dict1 = ("para-run", pr_art.tree) :: stdlib in
  let eq_art = compile dict1 "../scripts/dialect/eq-para.sabra" in
  let dict2 = ("eq-para", eq_art.tree) :: dict1 in
  let chk_art = compile dict2 "../scripts/dialect/check-total.sabra" in
  let lwe_art = compile dict1 "../scripts/dialect/fast-lwe.sabra" in

  let fast_lwe = lwe_art.tree in
  let fast_lwe_opt = Tuna_compiler.Superopt.optimize fast_lwe in

  Printf.printf "fast-lwe (Regev PQC mod 97): size=%d hash=%s\n%!"
    (T.size fast_lwe) lwe_art.hash_hex;

  (* 1. Totality certificate *)
  (match run ~fuel:15_000_000 chk_art.tree [ fast_lwe ] with
   | Some v, st ->
       check "check-total @ fast-lwe == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ fast-lwe == true" false (Printf.sprintf "no nf at %d" st));

  let enc_mat_a = encode_list (encode_list encode_mag) mat_a in
  let enc_vec_b = encode_list encode_mag vec_b in
  let enc_pk = T.Fork (enc_mat_a, enc_vec_b) in
  let enc_sk = encode_list encode_mag sk_s in

  let enc_req r bit =
    T.Fork (T.Leaf, T.Fork (enc_pk, T.Fork (encode_list encode_bit r, encode_bit bit)))
  in
  let dec_req ct = T.Fork (T.Stem T.Leaf, T.Fork (enc_sk, ct)) in

  (* 2. Exhaustive LWE roundtrips across diverse subset vectors r and both bits 0/1 *)
  let subsets = [
    [ 1; 0; 1; 0; 1; 0 ];
    [ 0; 1; 0; 1; 0; 1 ];
    [ 1; 1; 1; 0; 0; 0 ];
    [ 0; 0; 1; 1; 1; 1 ];
    [ 1; 1; 1; 1; 1; 1 ]; (* max-weight subset: noise sum = 1-1+1+0-1+1 = +1 *)
    [ 1; 0; 1; 0; 0; 1 ]; (* max positive noise: 1+1+1 = +3 *)
    [ 0; 1; 0; 0; 1; 0 ]; (* max negative noise: -1-1 = -2 *)
    [ 1; 0; 0; 1; 1; 0 ];
  ] in
  let all_ok = ref true in
  let enc_tot = ref 0 and dec_tot = ref 0 in
  List.iter (fun r ->
    List.iter (fun bit ->
      match run fast_lwe_opt [ enc_req r bit ] with
      | Some ct, s_enc ->
          enc_tot := !enc_tot + s_enc;
          (match run fast_lwe_opt [ dec_req ct ] with
           | Some res, s_dec ->
               dec_tot := !dec_tot + s_dec;
               if res <> encode_bit bit then begin
                 Printf.printf "  LWE MISMATCH on bit=%d\n%!" bit;
                 all_ok := false
               end
           | None, _ -> all_ok := false)
      | None, _ -> all_ok := false
    ) [ 0; 1 ]
  ) subsets;
  check "16 LWE encrypt/decrypt roundtrips (q=97,n=4,m=6)" !all_ok
    (Printf.sprintf "avg enc=%d st  avg dec=%d st" (!enc_tot / 16) (!dec_tot / 16));

  (* 3. Full 8-bit ASCII byte 'T' (0x54) roundtrip under Post-Quantum LWE! *)
  let msg_char = Char.code 'T' in
  let recovered = ref 0 in
  let byte_enc_st = ref 0 and byte_dec_st = ref 0 in
  for i = 0 to 7 do
    let bit = (msg_char lsr i) land 1 in
    let r = List.nth subsets i in
    match run fast_lwe_opt [ enc_req r bit ] with
    | Some ct, se ->
        byte_enc_st := !byte_enc_st + se;
        (match run fast_lwe_opt [ dec_req ct ] with
         | Some v, sd ->
             byte_dec_st := !byte_dec_st + sd;
             if v = T.Stem T.Leaf then recovered := !recovered lor (1 lsl i)
         | None, _ -> ())
    | None, _ -> ()
  done;
  check "LWE full byte roundtrip 'T' (0x54)" (!recovered = msg_char)
    (Printf.sprintf "decoded='%c' (0x%02x)  enc=%d st  dec=%d st"
       (Char.chr !recovered) !recovered !byte_enc_st !byte_dec_st);

  (* 4. Single spotlight ciphertext check (r=[1;0;1;0;0;1], noise=+3, bit=1) *)
  let r_spot = [ 1; 0; 1; 0; 0; 1 ] in
  let ct1, st_e1 = match run fast_lwe_opt [ enc_req r_spot 1 ] with
    | Some ct, s -> (ct, s) | None, _ -> failwith "spot enc" in
  let dec1, st_d1 = match run fast_lwe_opt [ dec_req ct1 ] with
    | Some v, s -> (v, s) | None, _ -> failwith "spot dec" in
  (match ct1 with
   | T.Fork (u_t, v_t) ->
       let u_str = String.concat "," (List.map string_of_int (decode_vec u_t)) in
       check "LWE spotlight bit=1 (max noise e·r=+3)" (dec1 = T.Stem T.Leaf)
         (Printf.sprintf "ct=([%s], %d) enc=%d st -> dec=1 (%d st)"
            u_str (decode_mag v_t) st_e1 st_d1)
   | _ -> check "LWE spotlight bit=1" false "bad ct");

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     write "fast_lwe.tern" fast_lwe;
     write "fast_lwe_opt.tern" fast_lwe_opt;
     write "lwe_enc_bit1.tern" (enc_req r_spot 1);
     write "lwe_dec_bit1.tern" (dec_req ct1);
     exit 0
   end);

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all fast-lwe Post-Quantum checks passed\n%!"
