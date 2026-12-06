(* translation_val_tests.ml — End-to-End In-Calculus Translation Validation:
     scripts/dialect/superopt.sabra      (total para-run in-calculus superoptimizer)
     scripts/dialect/validate-opt.sabra  (total para-run proof-checking validator)

   Verifies purely inside v0 tree calculus:
   1. `check-total @ superopt == true` and `check-total @ validate-opt == true`.
   2. `superopt` rewrites stdlib `bool-xor`, `bool-or`, `bool-and`, `if`,
      `second`, `nat-pred`, and `I` (`21100` -> `22000`) purely as a tree.
   3. End-to-end Translation Validation:
        - `opt_prog = superopt @ orig_prog` inside v0
        - `pf_orig  = prove-eval @ (orig_prog, true)`
        - `pf_opt   = prove-eval @ (opt_prog,  true)`
        - `validate-opt @ (pf_orig, pf_opt)` verifies BOTH proof trees via
          `check-proof`, confirms identical input & output via `eq-para`, and
          certifies strict speedup `k2 < k1` — ZERO OCaml/Rocq in the loop!
   4. Adversarial rejection tests: reversed speedup (`k2 > k1`), non-speedup
      (`k1 == k1`), and forged proof (`Leaf`) are ALL rejected cleanly (`%0`). *)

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

let run ?(fuel = 30_000_000) ?(cap = 2_000_000) prog args =
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:cap ~program:prog ~args () in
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

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-48s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let get name = List.assoc name stdlib in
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
  let so_art = compile dict2 "../scripts/dialect/superopt.sabra" in
  let vo_art = compile (("check-proof", cp_art.tree) :: dict2) "../scripts/dialect/validate-opt.sabra" in

  let so = so_art.tree and vo = vo_art.tree and pe = pe_art.tree in
  Printf.printf "superopt.sabra:     size=%d hash=%s\nvalidate-opt.sabra: size=%d hash=%s\n%!"
    (T.size so) so_art.hash_hex (T.size vo) vo_art.hash_hex;

  (* 1. Totality certification of both superopt and validate-opt *)
  (match run ~fuel:15_000_000 chk_art.tree [ so ] with
   | Some v, st ->
       check "check-total @ superopt == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st -> check "check-total @ superopt == true" false (Printf.sprintf "no nf at %d" st));

  (match run ~fuel:15_000_000 chk_art.tree [ vo ] with
   | Some v, st ->
       check "check-total @ validate-opt == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st -> check "check-total @ validate-opt == true" false (Printf.sprintf "no nf at %d" st));

  (* 2. In-calculus superopt rewrites stdlib primitives purely as trees *)
  let check_rewrite label inp expected_tern =
    match run ~fuel:5_000_000 so [ inp ] with
    | Some v, st ->
        let got = Tuna.Canon.encode v in
        check label (got = expected_tern)
          (Printf.sprintf "steps=%d size %d -> %d" st (T.size inp) (T.size v))
    | None, st -> check label false (Printf.sprintf "no nf at %d" st)
  in
  check_rewrite "superopt @ 21100 -> 22000" (Tuna.Canon.parse "21100") "22000";
  check_rewrite "superopt @ bool-and -> 2220012000" (get "bool-and") "2220012000";
  check_rewrite "superopt @ bool-or  -> 2222000121000" (get "bool-or") "2222000121000";
  check_rewrite "superopt @ bool-xor -> 222200012102000" (get "bool-xor") "222200012102000";
  check_rewrite "superopt @ if       -> 29-node alien" (get "if") "21201120210200212011021201010";
  check_rewrite "superopt @ second   -> 2202002022000" (get "second") "2202002022000";
  check_rewrite "superopt @ nat-pred -> 2202200010" (get "nat-pred") "2202200010";

  (* 3. Full End-to-End In-Calculus Translation Validation!
        orig = `(lambda (x) (bool-and x %10))` (or `bool-xor @ true` partially applied!)
        Wait: `orig = (bool-xor @ true)` or `orig = (lambda (x) (bool-xor x %10))`!
        Let's optimize `orig = (lambda (x) (bool-xor x %10))` purely inside tuna! *)
  let orig_prog =
    (Tuna_compiler.Bracket.compile_source ~dictionary:stdlib
       "(lambda (x) (bool-xor x %10))").tree
  in
  let opt_prog, so_steps =
    match run ~fuel:5_000_000 so [ orig_prog ] with
    | Some v, st -> (v, st)
    | None, st -> failwith (Printf.sprintf "superopt failed on orig_prog at %d" st)
  in
  check "superopt shrinks (lambda (x) (bool-xor x true))"
    (T.size opt_prog < T.size orig_prog)
    (Printf.sprintf "size %d -> %d (superopt steps=%d)" (T.size orig_prog) (T.size opt_prog) so_steps);

  let inp = T.Stem T.Leaf in (* true *)
  let orig_val, orig_k = match run orig_prog [ inp ] with Some v, st -> (v, st) | _ -> failwith "orig" in
  let opt_val,  opt_k  = match run opt_prog  [ inp ] with Some v, st -> (v, st) | _ -> failwith "opt"  in
  check "host confirms exact agreement + speedup"
    (orig_val = opt_val && opt_k < orig_k)
    (Printf.sprintf "val=%s steps %d -> %d" (Tuna.Canon.encode orig_val) orig_k opt_k);

  let pf_orig =
    match run ~fuel:20_000_000 pe [ T.Fork (orig_prog, inp) ] with
    | Some (T.Fork (v, pf)), _ when v = orig_val -> pf
    | _, st -> failwith (Printf.sprintf "prove-eval orig failed at %d" st)
  in
  let pf_opt =
    match run ~fuel:20_000_000 pe [ T.Fork (opt_prog, inp) ] with
    | Some (T.Fork (v, pf)), _ when v = opt_val -> pf
    | _, st -> failwith (Printf.sprintf "prove-eval opt failed at %d" st)
  in

  (match run ~fuel:20_000_000 vo [ T.Fork (pf_orig, pf_opt) ] with
   | Some (T.Stem (T.Fork (k1_b, k2_b))), st ->
       let k1 = decode_bin k1_b and k2 = decode_bin k2_b in
       check "validate-opt CERTIFIES speedup inside v0!"
         (k1 = orig_k && k2 = opt_k && k2 < k1)
         (Printf.sprintf "certified %d -> %d steps! (validator steps=%d)" k1 k2 st)
   | other, st ->
       check "validate-opt CERTIFIES speedup inside v0!" false
         (Printf.sprintf "failed at %d (%s)" st
            (match other with None -> "no nf" | Some t -> Tuna.Canon.encode t)));

  (* 4. Adversarial checks: reversed speedup, equal steps, forged proof MUST be rejected (%0)! *)
  let check_reject label pair_pf =
    match run ~fuel:20_000_000 vo [ pair_pf ] with
    | Some T.Leaf, st -> check label true (Printf.sprintf "REJECTED cleanly (steps=%d)" st)
    | other, st ->
        check label false
          (Printf.sprintf "ACCEPTED BAD PAIR at %d (%s)" st
             (match other with None -> "no nf" | Some t -> Tuna.Canon.encode t))
  in
  check_reject "validate-opt rejects slowdown (pf_opt, pf_orig)" (T.Fork (pf_opt, pf_orig));
  check_reject "validate-opt rejects equal steps (pf_opt, pf_opt)" (T.Fork (pf_opt, pf_opt));
  check_reject "validate-opt rejects forged proof (pf_orig, Leaf)" (T.Fork (pf_orig, T.Leaf));

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     write "superopt.tern" so;
     write "validate_opt.tern" vo;
     write "bool_xor_std.tern" (get "bool-xor");
     write "proof_pair.tern" (T.Fork (pf_orig, pf_opt));
     exit 0
   end);

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all in-calculus translation validation checks passed\n%!"
