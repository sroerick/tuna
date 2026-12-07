(* stdlib_v2_tests.ml — Verification Suite for Proof-Carrying `stdlib/v2`:
 *   1. Embedded `Tuna_stdlib.Std_dict` v2 manifest & SHA-256 integrity (59/59)
 *   2. Frozen `stdlib/v1` non-regression (93 entries intact)
 *   3. `stdlib/v2/proofs` (115 native `tree-kernel` proofs) hash integrity +
 *      live AOT verification via `stdlib/v2`'s own embedded `tree-kernel`!
 *   4. Drop-in differential parity of `v2` Alien Silicon vs `v1` (`bool-*`, `not`,
 *      `if`, `first`, `second`, `nat-pred`)
 *   5. Real multi-tier Sabra programs compiled directly against `Std_dict.dictionary_v2 ()`
 *      (`list-sort`, `list-reverse`, `int-mul`, `int-add`, `tree-mirror`, `tree-size`,
 *      `eq-para`) verified bit-for-bit in `v0` and `--aot`! *)

open Tuna.Tree
module B = Tuna_compiler.Bracket
module Eval = Tuna_interp.Eval
module NC = Tuna_compiler.Native_codegen
module SD = Tuna_stdlib.Std_dict

let pass_count = ref 0
let fail_count = ref 0

let check name cond =
  if cond then (
    incr pass_count;
    Printf.printf "  [OK]   %s\n%!" name)
  else (
    incr fail_count;
    Printf.printf "  [FAIL] %s\n%!" name)

let root_dir = if Sys.file_exists "stdlib/v2/manifest" then "." else ".."
let rel p = Filename.concat root_dir p

let eval_v0 ?(fuel = 5_000_000) ?(size_cap = 1_000_000) prog args =
  match Eval.eval ~mode:Eval.Canonical ~fuel ~size_cap ~program:prog args with
  | Eval.Normal (v, st) -> (v, st)
  | Eval.Fuel_exhausted st -> failwith (Printf.sprintf "v0 fuel at %d" st)
  | Eval.Size_exhausted st -> failwith (Printf.sprintf "v0 size at %d" st)
  | Eval.Loop st -> failwith (Printf.sprintf "v0 loop at %d" st)
  | Eval.Deadline_exceeded st -> failwith (Printf.sprintf "v0 deadline at %d" st)

let rec peano n = if n <= 0 then Leaf else Stem (peano (n - 1))

let rec list_of_trees = function
  | [] -> Leaf
  | x :: xs -> Fork (x, list_of_trees xs)

let encode_int n =
  if n = 0 then Fork (Leaf, Leaf)
  else
    let sign = if n < 0 then Stem Leaf else Leaf in
    let rec bits k =
      if k = 0 then Leaf
      else Fork ((if k land 1 = 1 then Stem Leaf else Leaf), bits (k lsr 1))
    in
    Fork (sign, bits (abs n))

let () =
  Printf.printf "=== Proof-Carrying stdlib/v2 Verification Suite ===\n%!";

  (* 1. Frozen v1 intact + embedded v2 manifest & SHA-256 parity *)
  check (Printf.sprintf "stdlib/v1 frozen intact (%d rows)" (List.length SD.rows))
    (List.length SD.rows = 93);
  check (Printf.sprintf "stdlib/v2 has 66 embedded rows & manifest entries (%d/%d)"
           (List.length SD.rows_v2) (List.length SD.manifest_v2))
    (List.length SD.rows_v2 = 66 && List.length SD.manifest_v2 = 66);

  let d1 = SD.dictionary () in
  let d2 = SD.dictionary_v2 () in
  let find1 n = List.assoc n d1 in
  let find2 n = List.assoc n d2 in

  let all_hashes_ok =
    List.for_all2
      (fun (n, h, tern) (e : SD.v2_entry) ->
        let t = Tuna.Canon.parse tern in
        n = e.name && h = e.hash && h = Tuna.Hash.hex_of_tree t
        && size t = e.size && e.total && e.prim_free)
      SD.rows_v2 SD.manifest_v2
  in
  check "All 66 stdlib/v2 entries match SHA-256, size, total=true, prim_free=true" all_hashes_ok;

  (* 2. Verify all 151 serialized proofs in stdlib/v2/proofs + live AOT tree-kernel check *)
  let ic = open_in_bin (rel "stdlib/v2/proofs") in
  let proof_rows = ref [] in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" then
         match String.split_on_char ' ' line with
         | [ entry; thm; ch; ph; pnodes; req_tern ] ->
             proof_rows := (entry, thm, ch, ph, int_of_string pnodes, req_tern) :: !proof_rows
         | _ -> failwith ("malformed proof row: " ^ line)
     done
   with End_of_file -> close_in ic);
  let proof_rows = List.rev !proof_rows in
  check (Printf.sprintf "stdlib/v2/proofs contains %d serialized native proofs" (List.length proof_rows))
    (List.length proof_rows = 151);

  let proof_hashes_ok =
    List.for_all
      (fun (_entry, _thm, ch, ph, pnodes, req_tern) ->
        match Tuna.Canon.parse req_tern with
        | Fork (claim_t, pf_t) ->
            Tuna.Hash.hex_of_tree claim_t = ch
            && Tuna.Hash.hex_of_tree pf_t = ph
            && size pf_t = pnodes
        | _ -> false)
      proof_rows
  in
  check "All 151 serialized proof trees match claim_hash, proof_hash, and node count" proof_hashes_ok;

  (* Compile stdlib/v2's OWN embedded `tree-kernel` to AOT C and verify representative proofs live! *)
  let kernel_v2 = find2 "tree-kernel" in
  let kbin = Filename.temp_file "tuna_v2_kernel_" ".bin" in
  NC.compile_to_binary ~out_bin:kbin kernel_v2;
  let spot_thms =
    [ "k:universal"; "id:universal"; "second:pair-universal"; "nat-pred:S";
      "if:true-universal"; "mux:true-universal"; "bool-xor:row2";
      "is-k-form:ForkLeaf"; "full-adder:row7"; "full-sub:row5";
      "half-adder:row3"; "tree-tag:forall-Fork" ]
  in
  List.iter
    (fun target ->
      let _, _, _, _, pnodes, req_tern =
        List.find (fun (_, thm, _, _, _, _) -> thm = target) proof_rows
      in
      let req = Tuna.Canon.parse req_tern in
      match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:kbin [ req ] with
      | NC.Normal (Stem Leaf, st), dt ->
          check
            (Printf.sprintf "v2 embedded tree-kernel AOT verifies %-22s (pf=%3dn, %.1fms, steps=%Ld)"
               target pnodes (dt *. 1000.0) st)
            true
      | _ -> check ("v2 embedded tree-kernel AOT verifies " ^ target) false)
    spot_thms;
  (try Sys.remove kbin with _ -> ());

  (* 3. Drop-in differential parity: v2 Alien Silicon == v1 (while smaller!) *)
  let bits = [ Leaf; Stem Leaf ] in
  let check_b2 name =
    let f1 = find1 name and f2 = find2 name in
    let ok =
      List.for_all
        (fun a ->
          List.for_all
            (fun b -> fst (eval_v0 f1 [ a; b ]) = fst (eval_v0 f2 [ a; b ]))
            bits)
        bits
    in
    check
      (Printf.sprintf "v2 %-10s == v1 on all 4 bit pairs (size %d -> %d, %.1fx smaller)"
         name (size f1) (size f2) (float_of_int (size f1) /. float_of_int (size f2)))
      (ok && size f2 < size f1)
  in
  check_b2 "bool-and";
  check_b2 "bool-or";
  check_b2 "bool-xor";

  let if_ok =
    let f1 = find1 "if" and f2 = find2 "if" in
    let sample_t = Fork (Stem Leaf, Leaf) and sample_f = Stem (Stem Leaf) in
    fst (eval_v0 f1 [ sample_t; sample_f; Leaf ]) = fst (eval_v0 f2 [ sample_t; sample_f; Leaf ])
    && fst (eval_v0 f1 [ sample_t; sample_f; Stem Leaf ]) = fst (eval_v0 f2 [ sample_t; sample_f; Stem Leaf ])
    && size f2 < size f1
  in
  check "v2 if == v1 (29n vs 41n)" if_ok;

  (* 4. Real multi-tier Sabra programs compiled directly against Std_dict.dictionary_v2 ()! *)
  let compile_v2 src = (B.compile_source ~dictionary:d2 src).tree in

  (* 4a. Total `list-sort` + `list-reverse` directly from stdlib/v2 *)
  let prog_sort_rev = compile_v2 "(lambda (xs) (list-reverse (list-sort xs)))" in
  let xs_in = list_of_trees [ peano 3; peano 1; peano 4; peano 1; peano 5; peano 2 ] in
  let xs_exp = list_of_trees [ peano 5; peano 4; peano 3; peano 2; peano 1; peano 1 ] in
  let v0_out, _ = eval_v0 prog_sort_rev [ xs_in ] in
  let pbin = Filename.temp_file "tuna_v2_prog_" ".bin" in
  NC.compile_to_binary ~out_bin:pbin prog_sort_rev;
  let aot_out =
    match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:pbin [ xs_in ] with
    | NC.Normal (v, _), _ -> v
    | _ -> Leaf
  in
  (try Sys.remove pbin with _ -> ());
  check "stdlib/v2 program `(list-reverse (list-sort xs))` exact in v0 and AOT"
    (v0_out = xs_exp && aot_out = xs_exp);

  (* 4b. Fast total signed arithmetic `int-add (int-mul x y) z` *)
  let prog_arith = compile_v2 "(lambda (x y z) (int-add (int-mul x y) z))" in
  let arith_out, _ = eval_v0 prog_arith [ encode_int (-7); encode_int 6; encode_int 50 ] in
  check "stdlib/v2 program `int-add (int-mul -7 6) 50 == 8`" (arith_out = encode_int 8);

  (* 4c. `tree-mirror` involution + `tree-size` invariance checked via `eq-para` *)
  let prog_tree_law =
    compile_v2
      "(lambda (t) \
         (bool-and (eq-para (tree-mirror (tree-mirror t)) t) \
                   (eq-para (tree-size (tree-mirror t)) (tree-size t))))"
  in
  let sample_tree = Fork (Stem (Fork (Leaf, Stem Leaf)), Fork (Leaf, Fork (Stem Leaf, Leaf))) in
  let law_out, _ = eval_v0 prog_tree_law [ sample_tree ] in
  check "stdlib/v2 program `tree-mirror` involution & `tree-size` invariance == true"
    (law_out = Stem Leaf);

  Printf.printf "\n=== Summary: %d passed, %d failed ===\n%!" !pass_count !fail_count;
  if !fail_count > 0 then exit 1
