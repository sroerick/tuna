(* certified_track3_tests.ml — Verifies Track 3's executable Sabra certifiers:
   1. `scripts/dialect/certify-bounds.sabra` (static `v0` step-bound certifier,
      proved sound axiom-free in `proofs/StepBounds.v`):
      - Certified total by `check-total`
      - Certifies exact constant-time bounds on `Leaf` (0), `K Leaf` (1),
        `id_22000` (1), `id_21100` (2), `first` (2), `is-leaf` (3),
        `second` (4), `B is-leaf second` (9)
      - Rejects unbounded combinators `omega` (`S I I`) and `ho-loop` (`%0`)
      - Empirically verifies actual `v0` steps <= certified bound across inputs!
   2. `scripts/dialect/check-opt-proof.sabra` (proof-carrying optimization
      certificate kernel, proved sound axiom-free in `proofs/EGraphSound.v`):
      - Certified total by `check-total`
      - Accepts valid multi-step `Trans` + `CongB` + `Rule1..11` certificates
        (including Theorem 65 `20 -> 3` and `B`-associativity cascade `24 -> 16`!)
      - Rejects forged certificates (bogus equivalence, non-total `omega` under
        Rule 9 / Rule 10, mismatched `Trans` midpoint)! *)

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

let decode_opt_bound = function
  | T.Leaf -> None
  | T.Stem p -> int_of_peano p
  | T.Fork _ -> None

let k x = T.Fork (T.Leaf, x)
let s a b = T.Fork (T.Stem a, b)
let b f g = s (k f) g
let id21 = T.Fork (T.Stem (T.Stem T.Leaf), T.Leaf)
let id22 = T.Fork (T.Fork (T.Leaf, T.Leaf), T.Leaf)
let omega = s id21 id21
let ho_loop = s (s id21 T.Leaf) id21

(* Certificate constructors matching `scripts/dialect/check-opt-proof.sabra` *)
let oc_refl = T.Leaf
let oc_rule n = T.Stem (peano_of_int n) (* 0=Rule1 .. 10=Rule11 *)
let oc_sym c = T.Fork (T.Leaf, c)
let oc_cong_s ca cb = T.Fork (T.Stem T.Leaf, T.Fork (ca, cb))
let oc_cong_b cf cg = T.Fork (T.Stem (T.Stem T.Leaf), T.Fork (cf, cg))
let oc_cong_tri cb cc = T.Fork (T.Stem (peano_of_int 2), T.Fork (cb, cc))
let oc_cong_tri_k cb cc1 = T.Fork (T.Stem (peano_of_int 3), T.Fork (cb, cc1))
let oc_trans mid c1 c2 = T.Fork (T.Fork (T.Leaf, mid), T.Fork (c1, c2))

let run_bin ~mode prog args =
  let bin = Filename.temp_file "tuna_t3_" ".bin" in
  NC.compile_to_binary ~out_bin:bin prog;
  let res, dt = NC.run_binary ~mode ~fuel:200_000_000L ~bin args in
  (try Sys.remove bin with _ -> ());
  (res, dt)

let () =
  let stdlib = load_stdlib () in
  let para_run = compile stdlib "../scripts/dialect/para-run.sabra" in
  let d1 = ("para-run", para_run) :: stdlib in
  let eq_para = compile d1 "../scripts/dialect/eq-para.sabra" in
  let d2 = ("eq-para", eq_para) :: d1 in
  let check_total = compile d2 "../scripts/dialect/check-total.sabra" in
  let certify_bounds = compile d2 "../scripts/dialect/certify-bounds.sabra" in
  let check_opt_proof = compile d2 "../scripts/dialect/check-opt-proof.sabra" in

  Printf.printf "sizes: certify-bounds=%d check-opt-proof=%d\n%!"
    (T.size certify_bounds) (T.size check_opt_proof);

  (* 1. Totality certification of both Track 3 certifiers *)
  let bin_ct = Filename.temp_file "tuna_t3_ct_" ".bin" in
  NC.compile_to_binary ~out_bin:bin_ct check_total;
  (match NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_ct [ certify_bounds ] with
   | NC.Normal (v, st), dt ->
       check "check-total @ certify-bounds == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%Ld time=%.3fs" st dt)
   | _ -> check "check-total @ certify-bounds == true" false "failed");
  (match NC.run_binary ~mode:NC.Canonical ~fuel:200_000_000L ~bin:bin_ct [ check_opt_proof ] with
   | NC.Normal (v, st), dt ->
       check "check-total @ check-opt-proof == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%Ld time=%.3fs" st dt)
   | _ -> check "check-total @ check-opt-proof == true" false "failed");
  (try Sys.remove bin_ct with _ -> ());

  (* 2. Static v0 step-bound certification (`certify-bounds.sabra`) *)
  let bin_cb = Filename.temp_file "tuna_t3_cb_" ".bin" in
  NC.compile_to_binary ~out_bin:bin_cb certify_bounds;

  let std_first = List.assoc "first" stdlib in
  let std_second = List.assoc "second" stdlib in
  let std_is_leaf = List.assoc "is-leaf" stdlib in
  let sample_inputs = [ T.Leaf; T.Stem T.Leaf; T.Fork (T.Leaf, T.Stem T.Leaf); std_second ] in

  let test_bound label fn expected =
    match NC.run_binary ~mode:NC.Canonical ~fuel:10_000_000L ~bin:bin_cb [ fn ] with
    | NC.Normal (v, st), _ ->
        let got = decode_opt_bound v in
        let empirical_ok =
          match got with
          | None -> true
          | Some bound ->
              let bin_fn = Filename.temp_file "tuna_t3_fn_" ".bin" in
              NC.compile_to_binary ~out_bin:bin_fn fn;
              let ok =
                List.for_all
                  (fun inp ->
                    match NC.run_binary ~mode:NC.Canonical ~fuel:1000L ~bin:bin_fn [ inp ] with
                    | NC.Normal (_, actual_st), _ -> Int64.to_int actual_st <= bound
                    | _ -> false)
                  sample_inputs
              in
              (try Sys.remove bin_fn with _ -> ());
              ok
        in
        let fmt = function None -> "None" | Some n -> Printf.sprintf "Some %d" n in
        check (Printf.sprintf "certify-bounds(%s) == %s" label (fmt expected))
          (got = expected && empirical_ok)
          (Printf.sprintf "got=%s empirical_le=%b steps=%Ld" (fmt got) empirical_ok st)
    | _ -> check (Printf.sprintf "certify-bounds(%s)" label) false "non-normal"
  in

  test_bound "Leaf" T.Leaf (Some 0);
  test_bound "K Leaf" (k T.Leaf) (Some 1);
  test_bound "id_22000" id22 (Some 1);
  test_bound "id_21100" id21 (Some 2);
  test_bound "first" std_first (Some 2);
  test_bound "is-leaf" std_is_leaf (Some 3);
  test_bound "second" std_second (Some 4);
  test_bound "B is-leaf second" (b std_is_leaf std_second) (Some 9);
  test_bound "omega (S I I)" omega None;
  test_bound "ho_loop (S (S I Leaf) I)" ho_loop None;
  (try Sys.remove bin_cb with _ -> ());

  (* 3. Proof-Carrying Optimization Certificate Verifier (`check-opt-proof.sabra`) *)
  let bin_cop = Filename.temp_file "tuna_t3_cop_" ".bin" in
  NC.compile_to_binary ~out_bin:bin_cop check_opt_proof;

  let test_cert label cert t1 t2 expected =
    let req = T.Fork (cert, T.Fork (t1, t2)) in
    match NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_cop [ req ] with
    | NC.Normal (v, st), _ ->
        let actual = (v = T.Stem T.Leaf) in
        check label (actual = expected)
          (Printf.sprintf "accepted=%b steps=%Ld" actual st)
    | _ -> check label false "non-normal"
  in

  (* Valid multi-step Theorem 65 proof:
     t0 = B id21 (Triage Leaf (K Leaf) (K (K Leaf))) [20 nodes]
     t1 = B id22 (K Leaf)                           [via CongB Rule1 Rule6]
     t2 = K Leaf                                    [via Rule5] *)
  let thm65_t0 = b id21 (T.Fork (T.Fork (T.Leaf, k T.Leaf), k (k T.Leaf))) in
  let thm65_t1 = b id22 (k T.Leaf) in
  let thm65_t2 = k T.Leaf in
  let cert_thm65 = oc_trans thm65_t1 (oc_cong_b (oc_rule 0) (oc_rule 5)) (oc_rule 4) in
  test_cert "check-opt-proof accepts Theorem 65 (20 -> 3)" cert_thm65 thm65_t0 thm65_t2 true;

  (* Valid B-associativity + K-cancel proof:
     t0 = B (B opaque_f (K Leaf)) (K (Stem Leaf))   [24 nodes]
     t1 = B opaque_f (B (K Leaf) (K (Stem Leaf)))   [via Rule11 (B-assoc)]
     t2 = B opaque_f (K Leaf)                       [via CongB Refl Rule9] *)
  let opaque_f = s (T.Stem T.Leaf) (T.Fork (T.Stem T.Leaf, T.Stem T.Leaf)) in
  let assoc_t0 = b (b opaque_f (k T.Leaf)) (k (T.Stem T.Leaf)) in
  let assoc_t1 = b opaque_f (b (k T.Leaf) (k (T.Stem T.Leaf))) in
  let assoc_t2 = b opaque_f (k T.Leaf) in
  let cert_assoc = oc_trans assoc_t1 (oc_rule 10) (oc_cong_b oc_refl (oc_rule 8)) in
  test_cert "check-opt-proof accepts B-assoc cascade (24 -> 16)" cert_assoc assoc_t0 assoc_t2 true;

  (* Valid Rule 10 (S K (K Leaf) -> id_22000) + Sym *)
  let sk_t0 = s (T.Stem T.Leaf) (k T.Leaf) in
  test_cert "check-opt-proof accepts Sym(Rule10) (id22 == S K (K 0))"
    (oc_sym (oc_rule 9)) id22 sk_t0 true;

  (* Valid CongTriK: rewrite c1 inside Triage a b (K c1) while keeping data a untouched *)
  let tri_t0 = T.Fork (T.Fork (T.Stem T.Leaf, id21), k (b id22 (k T.Leaf))) in
  let tri_t1 = T.Fork (T.Fork (T.Stem T.Leaf, id22), k (k T.Leaf)) in
  test_cert "check-opt-proof accepts CongTriK" (oc_cong_tri_k (oc_rule 0) (oc_rule 4)) tri_t0 tri_t1 true;

  (* Forged certificates MUST be rejected! *)
  test_cert "check-opt-proof REJECTS forged Refl (Leaf == Stem Leaf)"
    oc_refl T.Leaf (T.Stem T.Leaf) false;
  test_cert "check-opt-proof REJECTS Rule9 with diverging omega"
    (oc_rule 8) (s (k (k T.Leaf)) omega) (k T.Leaf) false;
  test_cert "check-opt-proof REJECTS Rule10 with diverging ho_loop"
    (oc_rule 9) (s (T.Stem T.Leaf) ho_loop) id22 false;
  test_cert "check-opt-proof REJECTS CongTriK mutating data branch a"
    (oc_cong_tri_k oc_refl oc_refl)
    (T.Fork (T.Fork (T.Leaf, id22), k id22))
    (T.Fork (T.Fork (T.Stem T.Leaf, id22), k id22)) false;

  (try Sys.remove bin_cop with _ -> ());

  let _ = oc_cong_s and _ = oc_cong_tri and _ = run_bin in
  if !failures > 0 then begin
    Printf.eprintf "FAILED: %d Track 3 certified checks failed\n" !failures;
    exit 1
  end;
  Printf.printf "all Track 3 certified step-bound & proof-carrying opt checks passed\n"
