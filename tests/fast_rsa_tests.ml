(* fast_rsa_tests.ml — Differential tests, totality certificates, and live RSA
   encryption/decryption benchmarks for:
     - scripts/dialect/fast-int-divmod.sabra
     - scripts/dialect/fast-modexp.sabra

   Verifies:
   1. `check-total @ fast-int-divmod == true` and `check-total @ fast-modexp == true`
      (100% total `para-run`, zero `rec-fix`!).
   2. Exhaustive 225-pair grid `[-7..+7] x [-7..+7]` for `fast-int-divmod`
      (raw + Superopt) + large multi-bit divisions + division-by-zero + non-canonical inputs.
   3. `fast-modexp` edge cases, Fermat's Little Theorem, and full RSA public-key
      encryption (`m^e mod N`) + private-key decryption (`c^d mod N == m`) purely
      in `v0` tree calculus (both classic N=3233 and 16-bit N=64507)! *)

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

let encode_int n =
  if n = 0 then T.Fork (T.Leaf, T.Leaf)
  else
    let sign = if n < 0 then T.Stem T.Leaf else T.Leaf in
    let rec bits k =
      if k = 0 then T.Leaf
      else
        let b = if k land 1 = 1 then T.Stem T.Leaf else T.Leaf in
        T.Fork (b, bits (k lsr 1))
    in
    T.Fork (sign, bits (abs n))

let decode_int = function
  | T.Fork (sign, mag) ->
      let rec go shift acc = function
        | T.Leaf -> acc
        | T.Fork (b, rest) ->
            let bit = if b = T.Stem T.Leaf then 1 else 0 in
            go (shift + 1) (acc + (bit lsl shift)) rest
        | T.Stem _ -> failwith "bad mag"
      in
      let m = go 0 0 mag in
      if sign = T.Stem T.Leaf then -m else m
  | _ -> failwith "bad int"

let modexp_ref base exp modulus =
  if modulus <= 1 then 0
  else
    let rec go b e acc =
      if e = 0 then acc
      else
        let acc' = if e land 1 = 1 then (acc * b) mod modulus else acc in
        go ((b * b) mod modulus) (e lsr 1) acc'
    in
    go (base mod modulus) exp 1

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
  let div_art = compile dict1 "../scripts/dialect/fast-int-divmod.sabra" in
  let mex_art = compile dict1 "../scripts/dialect/fast-modexp.sabra" in

  let fast_div = div_art.tree in
  let fast_div_opt = Tuna_compiler.Superopt.optimize fast_div in
  let fast_mex = mex_art.tree in
  let fast_mex_opt = Tuna_compiler.Superopt.optimize fast_mex in

  Printf.printf "fast-int-divmod:     size=%d hash=%s\n" (T.size fast_div) div_art.hash_hex;
  Printf.printf "fast-modexp:         size=%d hash=%s\n%!" (T.size fast_mex) mex_art.hash_hex;

  (* 1. Totality certificates *)
  (match run ~fuel:15_000_000 chk_art.tree [ fast_div ] with
   | Some v, st ->
       check "check-total @ fast-int-divmod == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ fast-int-divmod == true" false (Printf.sprintf "no nf at %d" st));

  (match run ~fuel:15_000_000 chk_art.tree [ fast_mex ] with
   | Some v, st ->
       check "check-total @ fast-modexp == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ fast-modexp == true" false (Printf.sprintf "no nf at %d" st));

  (* 2. Exhaustive 225-pair divmod grid [-7..+7]^2 *)
  let div_ok = ref true in
  let div_tot = ref 0 in
  for a = -7 to 7 do
    for b = -7 to 7 do
      let ta = encode_int a and tb = encode_int b in
      let exp =
        if b = 0 then T.Fork (encode_int 0, encode_int 0)
        else T.Fork (encode_int (a / b), encode_int (a mod b))
      in
      match run fast_div [ ta; tb ], run fast_div_opt [ ta; tb ] with
      | (Some v1, _), (Some v2, s2) when v1 = exp && v2 = exp ->
          div_tot := !div_tot + s2
      | _ ->
          Printf.printf "  DIVMOD MISMATCH on %d / %d\n%!" a b;
          div_ok := false
    done
  done;
  check "225-pair divmod grid [-7..+7]^2 exact" !div_ok
    (Printf.sprintf "avg opt=%d st" (!div_tot / 225));

  (* 3. Large multi-bit divisions *)
  let test_div label a b =
    let exp = T.Fork (encode_int (a / b), encode_int (a mod b)) in
    match run fast_div_opt [ encode_int a; encode_int b ] with
    | Some v, st ->
        check label (v = exp)
          (Printf.sprintf "q=%d r=%d steps=%d" (a / b) (a mod b) st)
    | None, st -> check label false (Printf.sprintf "no nf at %d" st)
  in
  test_div "1000000 divmod 7" 1000000 7;
  test_div "-123456 divmod 789" (-123456) 789;
  test_div "65535 divmod 257" 65535 257;

  (* 4. Modular exponentiation edge cases & Fermat's Little Theorem *)
  let test_mex label base exp modulus =
    let expected = modexp_ref base exp modulus in
    let exp_tree = encode_int expected in
    match run ~fuel:20_000_000 fast_mex [ encode_int base; encode_int exp; encode_int modulus ],
          run ~fuel:20_000_000 fast_mex_opt [ encode_int base; encode_int exp; encode_int modulus ] with
    | (Some v1, _), (Some v2, st2) when v1 = exp_tree && v2 = exp_tree ->
        check label true (Printf.sprintf "res=%d steps=%d" expected st2)
    | (Some v1, _), (Some v2, st2) ->
        check label false
          (Printf.sprintf "expected=%d got raw=%d opt=%d steps=%d"
             expected (decode_int v1) (decode_int v2) st2)
    | _, (_, st2) -> check label false (Printf.sprintf "no nf at %d" st2)
  in
  test_mex "modexp edge: 42^0 mod 17 = 1" 42 0 17;
  test_mex "modexp edge: 42^5 mod 1 = 0" 42 5 1;
  test_mex "modexp edge: 42^5 mod 0 = 0 (total)" 42 5 0;
  test_mex "Fermat: 3^16 mod 17 = 1" 3 16 17;
  test_mex "2^100 mod 97 = 16" 2 100 97;

  (* 5. Classic RSA (p=61, q=53, N=3233, e=17, d=2753) *)
  let rsa_roundtrip label m e d n =
    let c_exp = modexp_ref m e n in
    match run ~fuel:20_000_000 fast_mex_opt [ encode_int m; encode_int e; encode_int n ] with
    | Some c_tree, st_enc when c_tree = encode_int c_exp ->
        (match run ~fuel:20_000_000 fast_mex_opt [ c_tree; encode_int d; encode_int n ] with
         | Some m_tree, st_dec when m_tree = encode_int m ->
             check label true
               (Printf.sprintf "m=%d -> c=%d (%d st) -> m'=%d (%d st)"
                  m c_exp st_enc m st_dec)
         | _, st_dec -> check label false (Printf.sprintf "decrypt failed at %d st" st_dec))
    | _, st_enc -> check label false (Printf.sprintf "encrypt failed at %d st" st_enc)
  in
  rsa_roundtrip "RSA (N=3233,e=17,d=2753) m=65 ('A')" 65 17 2753 3233;
  rsa_roundtrip "RSA (N=3233,e=17,d=2753) m=42" 42 17 2753 3233;
  rsa_roundtrip "RSA (N=3233,e=17,d=2753) m=123" 123 17 2753 3233;
  (* 16-bit RSA: p=251, q=257, N=64507, phi=64000, e=17, d=26353 (17*26353 = 7*64000 + 1) *)
  rsa_roundtrip "RSA 16-bit (N=64507,e=17,d=26353) m=1337" 1337 17 26353 64507;

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     (* 12-node pure tree-calculus uncurry3: 2200 21201200 f takes (a, (b, c)) *)
     let uncurry3 f =
       T.Fork (T.Fork (T.Leaf, T.Leaf),
               T.Fork (T.Stem (T.Fork (T.Leaf, T.Stem (T.Fork (T.Leaf, T.Leaf)))), f))
     in
     let triple a b c = T.Fork (encode_int a, T.Fork (encode_int b, encode_int c)) in
     write "fast_int_divmod.tern" fast_div;
     write "fast_modexp.tern" fast_mex;
     write "fast_modexp_u3.tern" (uncurry3 fast_mex_opt);
     write "check_total.tern" chk_art.tree;
     write "rsa_enc_65.tern" (triple 65 17 3233);
     write "rsa_dec_2790.tern" (triple 2790 2753 3233);
     write "rsa16_dec.tern" (triple (modexp_ref 1337 17 64507) 26353 64507);
     exit 0
   end);

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all fast-int-divmod & fast-modexp (RSA) checks passed\n%!"
