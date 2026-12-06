(* proof_check_tests.ml — "Mathematics as trees":
     scripts/dialect/check-proof.sabra   (total para-run EvalCost proof kernel)
     scripts/dialect/prove-eval.sabra    (proof-producing v0 evaluator)

   Verifies inside pure v0 tree calculus:
   1. `check-total @ check-proof == true` (the proof kernel itself is total!).
   2. `prove-eval` synthesizes valid derivation trees covering all 7 `EvalCost`
      rules (P_Leaf, P_Stem, P_K, P_TriLeaf, P_TriStem, P_TriFork, P_S) plus
      recursive `nat-sum @ 2 ==[58]==> 3`, and `check-proof` verifies every
      single one with exact step counts!
   3. Adversarial forgery tests: tampering with intermediate values, swapping
      sub-proofs in P_TriFork / P_S, corrupting rule tags, or feeding garbage
      trees are ALL rejected (`%0` = None).
   4. META-PROOF: `prove-eval` synthesizes a derivation tree `pf_meta` proving
      that `check-base` accepts `P_Leaf(Leaf)` and emits its claim, and THEN
      `check-proof @ pf_meta` independently verifies THAT proof inside v0! *)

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

let run ?(sharing = false) ?(fuel = 30_000_000) ?(cap = 2_000_000) prog args =
  let mode = if sharing then F.Sharing else F.Canonical in
  let m = F.start ~mode ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let rec decode_bin = function
  | T.Leaf -> 0
  | T.Stem n -> 2 * decode_bin n
  | T.Fork (T.Leaf, n) -> 2 * decode_bin n + 1
  | _ -> failwith "non-canonical binary"

let decode_claim = function
  | T.Stem (T.Fork (fn, T.Fork (arg, T.Fork (k_bin, v)))) ->
      Some (fn, arg, decode_bin k_bin, v)
  | T.Leaf -> None
  | other -> failwith ("unexpected check-proof result: " ^ Tuna.Canon.encode other)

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
  let cp_art = compile dict2 "../scripts/dialect/check-proof.sabra" in
  let pe_art = compile dict1 "../scripts/dialect/prove-eval.sabra" in

  let cp = cp_art.tree and pe = pe_art.tree in
  Printf.printf "check-proof: size=%d hash=%s\nprove-eval:  size=%d hash=%s\n%!"
    (T.size cp) cp_art.hash_hex (T.size pe) pe_art.hash_hex;

  let not_tree = List.assoc "not" stdlib in
  let id_tree = Tuna.Canon.parse "21100" in

  (* Synthesize a proof with prove-eval and check it with check-proof *)
  let prove_and_check ?(sharing = false) ?(fuel = 20_000_000) ?(cap = 10_000_000) label fn arg =
    let host_v, host_k =
      match run ~fuel fn [ arg ] with
      | Some v, st -> (v, st)
      | None, st -> failwith (Printf.sprintf "host %s failed at %d" label st)
    in
    let pf =
      match run ~sharing ~fuel ~cap pe [ T.Fork (fn, arg) ] with
      | Some (T.Fork (pv, pf)), _ when pv = host_v -> pf
      | _, st -> failwith (Printf.sprintf "prove-eval failed on %s at %d" label st)
    in
    match run ~sharing ~fuel ~cap cp [ pf ] with
    | Some res, st -> (
        match decode_claim res with
        | Some (cf, ca, ck, cv) ->
            let ok = cf = fn && ca = arg && ck = host_k && cv = host_v in
            check label ok
              (Printf.sprintf "verified steps=%d (host=%d) pf_size=%d chk_steps=%d (%s)"
                 ck host_k (T.size pf) st (if sharing then "v1" else "v0"));
            pf
        | None ->
            check label false (Printf.sprintf "rejected valid proof at %d" st);
            pf)
    | None, st ->
        check label false (Printf.sprintf "check-proof no normal form at %d" st);
        pf
  in

  (* 1. Totality of check-proof itself *)
  (match run ~fuel:10_000_000 chk_art.tree [ cp ] with
   | Some v, st ->
       check "check-total @ check-proof == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ check-proof == true" false
         (Printf.sprintf "no normal form at %d" st));

  (* 2. Synthesize & verify derivations covering ALL 7 EvalCost rules *)
  let tri_fn =
    (Tuna_compiler.Bracket.compile_source ~dictionary:stdlib
       "(lambda (x) (match x ((leaf) %10) ((stem u) u) ((fork a b) (pair b a))))")
      .tree
  in
  let _ = prove_and_check "proof (P_Leaf):    Leaf @ Leaf ==[0]==> Stem Leaf" T.Leaf T.Leaf in
  let _ = prove_and_check "proof (P_Stem):    Stem Leaf @ Leaf ==[0]==> Fork(0,0)" (T.Stem T.Leaf) T.Leaf in
  let _ = prove_and_check "proof (P_K):       K Leaf @ true ==[1]==> Leaf" (T.Fork (T.Leaf, T.Leaf)) (T.Stem T.Leaf) in
  let _ = prove_and_check "proof (P_TriLeaf): tri_fn @ Leaf ==[1]==> true" tri_fn T.Leaf in
  let pf_not = prove_and_check "proof (P_TriStem): not @ true ==[2]==> false" not_tree (T.Stem T.Leaf) in
  let pf_tri_fork =
    prove_and_check "proof (P_TriFork): tri_fn @ (0, 10) ==> (10, 0)"
      tri_fn (T.Fork (T.Leaf, T.Stem T.Leaf))
  in
  let pf_id = prove_and_check "proof (P_S):       I @ true ==[2]==> true" id_tree (T.Stem T.Leaf) in

  (* 3. Forged / tampered proofs MUST be rejected (%0) *)
  let check_reject label bad_pf =
    match run cp [ bad_pf ] with
    | Some T.Leaf, st ->
        check label true (Printf.sprintf "REJECTED cleanly (steps=%d)" st)
    | Some other, st ->
        check label false
          (Printf.sprintf "ACCEPTED FORGERY! steps=%d res=%s" st (Tuna.Canon.encode other))
    | None, st ->
        check label false (Printf.sprintf "no normal form at %d" st)
  in
  check_reject "reject forgery: Leaf (not a proof)" T.Leaf;
  check_reject "reject forgery: Stem Leaf (bad base tag)" (T.Stem T.Leaf);
  (* Tamper with pf_not: replace its sub-proof with invalid proof Leaf *)
  let forged_not =
    match pf_not with
    | T.Fork (meta, _) -> T.Fork (meta, T.Leaf)
    | _ -> failwith "expected recursive pf_not"
  in
  check_reject "reject forgery: invalid sub-proof in P_TriStem" forged_not;
  (* Tamper with pf_tri_fork: swap d1 and d2 so premise f2 <> l *)
  let forged_tri_fork =
    match pf_tri_fork with
    | T.Fork (meta, T.Fork (d1, d2)) -> T.Fork (meta, T.Fork (d2, d1))
    | _ -> failwith "expected P_TriFork pf_tri_fork"
  in
  check_reject "reject forgery: swapped premises in P_TriFork" forged_tri_fork;
  (* Tamper with pf_id (P_S): swap d1 and d2 *)
  let forged_id =
    match pf_id with
    | T.Fork (meta, T.Fork (d1, T.Fork (d2, d3))) ->
        T.Fork (meta, T.Fork (d2, T.Fork (d1, d3)))
    | _ -> failwith "expected P_S pf_id"
  in
  check_reject "reject forgery: swapped premises in P_S" forged_id;

  (* 4. Recursive program proof + meta-proof of check-base — ALL on pure v0! *)
  let nat_sum = List.assoc "nat-sum" stdlib in
  let pf_nat_sum2 =
    prove_and_check ~fuel:20_000_000 ~cap:2_000_000
      "proof: nat-sum @ 2 ==[58]==> 3 (recursive!)"
      nat_sum (T.Stem (T.Stem T.Leaf))
  in

  let check_base_src = {|
    (let ((mk-claim (lambda (fn arg steps val)
            (%0 (pair fn (pair arg (pair steps val)))))))
      (lambda (payload)
        (match payload
          ((leaf) %0)
          ((stem ign) %0)
          ((fork tag right)
           (match tag
             ((leaf) (mk-claim %0 right %0 (%0 right)))
             ((stem a) (mk-claim (%0 a) right %0 (pair a right)))
             ((fork sub-tag sub-val)
              (match sub-tag
                ((leaf) (mk-claim (pair %0 sub-val) right (pair %0 %0) sub-val))
                ((stem a) (mk-claim (pair (pair a sub-val) right) %0 (pair %0 %0) a))
                ((fork ign-l ign-r) %0))))))))
  |} in
  let check_base = (Tuna_compiler.Bracket.compile_source ~dictionary:stdlib check_base_src).tree in
  let pf_meta =
    prove_and_check ~fuel:20_000_000 ~cap:2_000_000
      "META-PROOF: check-proof verifies check-base(P_Leaf)"
      check_base (T.Fork (T.Leaf, T.Leaf))
  in

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     write "check_total.tern" chk_art.tree;
     write "check_proof.tern" cp;
     write "pf_not.tern" pf_not;
     write "pf_nat_sum2.tern" pf_nat_sum2;
     write "forged_id.tern" forged_id;
     write "pf_meta.tern" pf_meta;
     exit 0
   end);

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all mathematics-as-trees (check-proof + meta-proof) checks passed\n%!"
