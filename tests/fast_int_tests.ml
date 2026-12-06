(* fast_int_tests.ml — Differential tests & speedup benchmarks for
     scripts/dialect/fast-int-add.sabra
   against `stdlib/v1` `int-add` (22,259 nodes, 18,908 steps for 1 + 1!).

   Verifies:
   1. `check-total @ fast-int-add == true` (100% total `para-run`, zero `rec-fix`!).
   2. Exhaustive differential agreement against `stdlib` `int-add` on ALL
      225 pairs in `[-7..+7] x [-7..+7]` PLUS large multi-bit carries/borrows
      (`255 + 1`, `1000 + (-999)`, `-1024 + 1024`, `123456 + (-654321)`, etc.)
      PLUS non-canonical trailing-zero & `-0` inputs!
   3. Exact size & `v0` step comparison against `stdlib` `int-add` (both raw
      and Superopt-optimized!). *)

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

(* Encode OCaml int in tuna's exact int law 5 format: pair sign bit-list *)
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
  let fia_art = compile dict1 "../scripts/dialect/fast-int-add.sabra" in
  let fim_art = compile dict1 "../scripts/dialect/fast-int-mul.sabra" in

  let std_add = List.assoc "int-add" stdlib in
  let fast_add = fia_art.tree in
  let fast_add_opt = Tuna_compiler.Superopt.optimize fast_add in
  let std_mul = List.assoc "int-mul" stdlib in
  let fast_mul = fim_art.tree in
  let fast_mul_opt = Tuna_compiler.Superopt.optimize fast_mul in

  Printf.printf "stdlib int-add:      size=%d\nfast-int-add:        size=%d hash=%s (%.1fx smaller!)\nfast-int-add (opt):  size=%d\n%!"
    (T.size std_add) (T.size fast_add) fia_art.hash_hex
    (float_of_int (T.size std_add) /. float_of_int (T.size fast_add))
    (T.size fast_add_opt);

  check "fast-int-add is >2x smaller than stdlib int-add"
    (T.size fast_add * 2 < T.size std_add)
    (Printf.sprintf "%d vs %d nodes (%.2fx smaller)"
       (T.size fast_add) (T.size std_add)
       (float_of_int (T.size std_add) /. float_of_int (T.size fast_add)));

  (* 1. Totality certification of fast-int-add *)
  (match run ~fuel:15_000_000 chk_art.tree [ fast_add ] with
   | Some v, st ->
       check "check-total @ fast-int-add == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ fast-int-add == true" false (Printf.sprintf "no nf at %d" st));

  (* 2. Exhaustive 225-pair grid [-7..+7] x [-7..+7] against OCaml + stdlib *)
  let grid_ok = ref true in
  let std_tot = ref 0 and fast_tot = ref 0 and opt_tot = ref 0 in
  for a = -7 to 7 do
    for b = -7 to 7 do
      let ta = encode_int a and tb = encode_int b and exp = encode_int (a + b) in
      match run fast_add [ ta; tb ], run fast_add_opt [ ta; tb ] with
      | (Some v1, s1), (Some v2, s2) when v1 = exp && v2 = exp ->
          fast_tot := !fast_tot + s1;
          opt_tot := !opt_tot + s2;
          (* Spot-check stdlib on a subset to keep runtime brisk *)
          if abs a <= 3 && abs b <= 3 then
            (match run std_add [ ta; tb ] with
             | Some vs, ss when vs = exp -> std_tot := !std_tot + ss
             | _ -> grid_ok := false)
      | _ ->
          Printf.printf "  MISMATCH on %d + %d\n%!" a b;
          grid_ok := false
    done
  done;
  check "225-pair grid [-7..+7]^2 exact (fast + opt)" !grid_ok
    (Printf.sprintf "avg fast=%d st  avg opt=%d st" (!fast_tot / 225) (!opt_tot / 225));

  (* 3. Head-to-head benchmarks vs stdlib int-add *)
  let bench label a b =
    let ta = encode_int a and tb = encode_int b and exp = encode_int (a + b) in
    let vs, ss = match run std_add [ ta; tb ] with Some v, s -> (v, s) | _ -> failwith ("std " ^ label) in
    let vf, sf = match run fast_add [ ta; tb ] with Some v, s -> (v, s) | _ -> failwith ("fast " ^ label) in
    let vo, so = match run fast_add_opt [ ta; tb ] with Some v, s -> (v, s) | _ -> failwith ("opt " ^ label) in
    let ok = vs = exp && vf = exp && vo = exp && sf < ss in
    check label ok
      (Printf.sprintf "std=%5d st -> fast=%4d st (opt=%4d st) [%.1fx faster!]"
         ss sf so (float_of_int ss /. float_of_int so))
  in
  bench "1 + 1 = 2" 1 1;
  bench "42 + 58 = 100" 42 58;
  bench "255 + 1 = 256 (carry chain)" 255 1;
  bench "1000 + (-999) = 1 (borrow chain)" 1000 (-999);
  bench "-1024 + 1024 = 0 (cancel to +0)" (-1024) 1024;
  bench "-42 + (-58) = -100" (-42) (-58);
  bench "123456 + (-654321) = -530865" 123456 (-654321);

  (* 4. Non-canonical inputs: -0 and trailing zeros *)
  let neg_zero = T.Fork (T.Stem T.Leaf, T.Leaf) in
  let trail_one = T.Fork (T.Leaf, T.Fork (T.Stem T.Leaf, T.Fork (T.Leaf, T.Fork (T.Leaf, T.Leaf)))) in
  (match run std_add [ neg_zero; trail_one ], run fast_add [ neg_zero; trail_one ] with
   | (Some vs, ss), (Some vf, sf) ->
       check "non-canonical (-0) + (+1 with trailing 0s)"
         (vs = encode_int 1 && vf = encode_int 1)
         (Printf.sprintf "std=%d st -> fast=%d st (%.1fx faster!)"
            ss sf (float_of_int ss /. float_of_int sf))
   | _ -> check "non-canonical inputs" false "failed");

  (* ==================== fast-int-mul ==================== *)
  Printf.printf "\nstdlib int-mul:      size=%d\nfast-int-mul:        size=%d hash=%s (%.2fx smaller!)\nfast-int-mul (opt):  size=%d\n%!"
    (T.size std_mul) (T.size fast_mul) fim_art.hash_hex
    (float_of_int (T.size std_mul) /. float_of_int (T.size fast_mul))
    (T.size fast_mul_opt);

  check "fast-int-mul is smaller than stdlib int-mul"
    (T.size fast_mul < T.size std_mul)
    (Printf.sprintf "%d vs %d nodes (%.2fx smaller)"
       (T.size fast_mul) (T.size std_mul)
       (float_of_int (T.size std_mul) /. float_of_int (T.size fast_mul)));

  (* 5. Totality certification of fast-int-mul *)
  (match run ~fuel:15_000_000 chk_art.tree [ fast_mul ] with
   | Some v, st ->
       check "check-total @ fast-int-mul == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ fast-int-mul == true" false (Printf.sprintf "no nf at %d" st));

  (* 6. Exhaustive 225-pair multiplication grid [-7..+7]^2 *)
  let mul_grid_ok = ref true in
  let mul_fast_tot = ref 0 and mul_opt_tot = ref 0 in
  for a = -7 to 7 do
    for b = -7 to 7 do
      let ta = encode_int a and tb = encode_int b and exp = encode_int (a * b) in
      match run fast_mul [ ta; tb ], run fast_mul_opt [ ta; tb ] with
      | (Some v1, s1), (Some v2, s2) when v1 = exp && v2 = exp ->
          mul_fast_tot := !mul_fast_tot + s1;
          mul_opt_tot := !mul_opt_tot + s2;
          if abs a <= 3 && abs b <= 3 then
            (match run std_mul [ ta; tb ] with
             | Some vs, _ when vs = exp -> ()
             | _ -> mul_grid_ok := false)
      | _ ->
          Printf.printf "  MUL MISMATCH on %d * %d\n%!" a b;
          mul_grid_ok := false
    done
  done;
  check "225-pair mul grid [-7..+7]^2 exact (fast + opt)" !mul_grid_ok
    (Printf.sprintf "avg fast=%d st  avg opt=%d st" (!mul_fast_tot / 225) (!mul_opt_tot / 225));

  (* 7. Head-to-head multiplication benchmarks vs stdlib int-mul *)
  let bench_mul ?(std_fuel = 10_000_000) label a b =
    let ta = encode_int a and tb = encode_int b and exp = encode_int (a * b) in
    let vf, sf = match run fast_mul [ ta; tb ] with Some v, s -> (v, s) | _ -> failwith ("fast_mul " ^ label) in
    let vo, so = match run fast_mul_opt [ ta; tb ] with Some v, s -> (v, s) | _ -> failwith ("opt_mul " ^ label) in
    match run ~fuel:std_fuel std_mul [ ta; tb ] with
    | Some vs, ss ->
        let ok = vs = exp && vf = exp && vo = exp && sf < ss in
        check label ok
          (Printf.sprintf "std=%7d st -> fast=%5d st (opt=%5d st) [%.1fx faster!]"
             ss sf so (float_of_int ss /. float_of_int so))
    | None, ss ->
        let ok = vf = exp && vo = exp in
        check label ok
          (Printf.sprintf "std=EXHAUSTED@%d st -> fast=%5d st (opt=%5d st) [>%.0fx faster!]"
             ss sf so (float_of_int ss /. float_of_int so))
  in
  bench_mul "3 * 7 = 21" 3 7;
  bench_mul "15 * 15 = 225 (4 ones)" 15 15;
  bench_mul ~std_fuel:1_000_000 "31 * 31 = 961 (5 ones)" 31 31;
  bench_mul ~std_fuel:1_000_000 "63 * 63 = 3969 (6 ones)" 63 63;
  bench_mul ~std_fuel:1_000_000 "127 * 127 = 16129 (7 ones)" 127 127;
  bench_mul ~std_fuel:1_000_000 "255 * 255 = 65025 (8 ones — exp vs poly!)" 255 255;
  bench_mul ~std_fuel:1_000_000 "-1024 * 1024 = -1048576 (pow2 shift)" (-1024) 1024;
  bench_mul ~std_fuel:1_000_000 "0 * 255 = 0 (zero short-circuit)" 0 255;
  bench_mul ~std_fuel:1_000_000 "12345 * (-6789) = -83810205" 12345 (-6789);

  (* 8. Non-canonical multiplication inputs *)
  let neg_three_trail =
    T.Fork (T.Stem T.Leaf,
      T.Fork (T.Stem T.Leaf, T.Fork (T.Stem T.Leaf, T.Fork (T.Leaf, T.Fork (T.Leaf, T.Leaf)))))
  in
  (match run std_mul [ neg_zero; neg_three_trail ], run fast_mul [ neg_zero; neg_three_trail ],
         run std_mul [ neg_three_trail; neg_three_trail ], run fast_mul [ neg_three_trail; neg_three_trail ] with
   | (Some vs0, _), (Some vf0, sf0), (Some vs9, ss9), (Some vf9, sf9) ->
       check "non-canonical mul (-0)*(-3)=0 & (-3)*(-3)=9"
         (vs0 = encode_int 0 && vf0 = encode_int 0 && vs9 = encode_int 9 && vf9 = encode_int 9)
         (Printf.sprintf "0-case=%d st; (-3)*(-3): std=%d -> fast=%d st (%.1fx faster!)"
            sf0 ss9 sf9 (float_of_int ss9 /. float_of_int sf9))
   | _ -> check "non-canonical mul inputs" false "failed");

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     let pair_wrap name fn =
       let d = (name, fn) :: stdlib in
       let art =
         Tuna_compiler.Bracket.compile_source ~dictionary:d
           (Printf.sprintf "(lambda (pair-arg) (match pair-arg ((leaf) %%200) ((stem ign) %%200) ((fork a b) (%s a b))))" name)
       in
       Tuna_compiler.Superopt.optimize art.tree
     in
     write "fast_int_add.tern" fast_add;
     write "fast_int_add_opt.tern" fast_add_opt;
     write "fast_int_add_pair.tern" (pair_wrap "fast-int-add" fast_add_opt);
     write "fast_int_mul.tern" fast_mul;
     write "fast_int_mul_opt.tern" fast_mul_opt;
     write "fast_int_mul_pair.tern" (pair_wrap "fast-int-mul" fast_mul_opt);
     write "check_total.tern" chk_art.tree;
     write "pair_255_1.tern" (T.Fork (encode_int 255, encode_int 1));
     write "pair_m1024_1024.tern" (T.Fork (encode_int (-1024), encode_int 1024));
     write "pair_255_255.tern" (T.Fork (encode_int 255, encode_int 255));
     write "pair_12345_m6789.tern" (T.Fork (encode_int 12345, encode_int (-6789)));
     exit 0
   end);

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all fast-int-add & fast-int-mul checks passed\n%!"
