(* self_host_tests.ml — Level 2B + Level 3 self-hosting compiler tests:
     scripts/dialect/bracket-compile.sabra

   Verifies:
   1. check-total @ bracket-compile ==> true (the self-hosting compiler is
      itself certified total in the para-run subset!).
   2. Bit-for-bit parity with OCaml Tuna_compiler.Bracket on unit terms
      (I, K, S, eta-reduction, prim-gate no-eta) and real Sabra programs
      (para-run, eq-para, check-total, compile-total).
   3. Stage 1 == Stage 2 self-hosting:
        Stage 1: B1 = OCaml Bracket.compile (bracket-compile.sabra)
        Stage 2: B2 = B1 @ (encode_ir B_ir)   [evaluated on pure v0!]
        Assert:  B2 = B1 bit-for-bit (identical tree & SHA-256 hash). *)

module F = Tuna_interp.Flat
module T = Tuna.Tree
module Ir = Tuna_compiler.Ir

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
  let m = F.start ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let rec peano n =
  if n <= 0 then T.Leaf else T.Stem (peano (n - 1))

(* Encode Sabra IR into bracket-compile's 4-constructor Fork AST:
     Lit tree        = Fork (Leaf, tree)
     Var level       = Fork (Stem Leaf, peano level)
     Lam (lvl, body) = Fork (Stem (Stem (peano lvl)), body)
     App (fn, arg)   = Fork (fn, arg)
   Uses De Bruijn levels (nesting depth) so variable IDs stay tiny. *)
let encode_ir (ir : Ir.t) : T.t =
  let rec go depth env = function
    | Ir.Leaf_lit _ -> T.Fork (T.Leaf, T.Leaf)
    | Ir.Tree_lit { tree; _ } -> T.Fork (T.Leaf, tree)
    | Ir.Var { name; _ } ->
        let lvl =
          match List.assoc_opt name env with
          | Some d -> d
          | None -> failwith ("unbound var in encode_ir: " ^ name)
        in
        T.Fork (T.Stem T.Leaf, peano lvl)
    | Ir.Lam { param; body; _ } ->
        let body_t = go (depth + 1) ((param, depth) :: env) body in
        T.Fork (T.Stem (T.Stem (peano depth)), body_t)
    | Ir.App { fn; arg; _ } ->
        T.Fork (go depth env fn, go depth env arg)
    | Ir.Prim { name; _ } ->
        failwith ("prim not supported in pure self-host encode_ir: " ^ name)
  in
  go 0 [] ir

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-44s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let compile dict path =
    let src = read_file path in
    Tuna_compiler.Bracket.compile_source ~dictionary:dict src
  in

  let pr_art = compile stdlib "../scripts/dialect/para-run.sabra" in
  let dict1 = ("para-run", pr_art.tree) :: stdlib in
  let eq_art = compile dict1 "../scripts/dialect/eq-para.sabra" in
  let dict2 = ("eq-para", eq_art.tree) :: dict1 in
  let chk_art = compile dict2 "../scripts/dialect/check-total.sabra" in
  let cmp_art = compile dict1 "../scripts/dialect/compile-total.sabra" in
  let bc_art = compile dict1 "../scripts/dialect/bracket-compile.sabra" in
  let b1 = bc_art.tree in
  let b_ast = encode_ir bc_art.ir in

  Printf.printf "bracket-compile (Stage 1): size=%d hash=%s ast_size=%d\n%!"
    (T.size b1) bc_art.hash_hex (T.size b_ast);

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     write "check_total.tern" chk_art.tree;
     write "bracket_compile.tern" b1;
     write "bracket_ast.tern" b_ast;
     exit 0
   end);

  (* 1. Certified total by check-total *)
  (match run ~fuel:10_000_000 chk_art.tree [ b1 ] with
   | Some v, st ->
       check "check-total @ bracket-compile == true"
         (v = T.Stem T.Leaf && st = 1732551)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ bracket-compile == true" false
         (Printf.sprintf "no normal form at %d" st));

  (* 2. Unit parity with OCaml bracket.ml *)
  let check_src ?(fuel = 20_000_000) dict label src =
    let art = Tuna_compiler.Bracket.compile_source ~dictionary:dict src in
    let ast = encode_ir art.ir in
    match run ~fuel b1 [ ast ] with
    | Some got, st ->
        let ok = got = art.tree in
        check label ok
          (Printf.sprintf "steps=%d size=%d/%d hash=%s"
             st (T.size got) (T.size art.tree)
             (String.sub (Tuna.Hash.hex_of_tree got) 0 12))
    | None, st ->
        check label false (Printf.sprintf "no normal form at %d" st)
  in
  check_src stdlib "unit: I = (lambda (x) x)" "(lambda (x) x)";
  check_src stdlib "unit: K = (lambda (x y) x)" "(lambda (x y) x)";
  check_src stdlib "unit: S = (lambda (x y z) ((x z) (y z)))" "(lambda (x y z) ((x z) (y z)))";
  check_src stdlib "unit: eta (lambda (x) (not x)) == not" "(lambda (x) (not x))";
  check_src stdlib "unit: shadowing (lambda (x) (lambda (x) x))" "(lambda (x) (lambda (x) x))";
  check_src stdlib "unit: match + let"
    "(lambda (t) (let ((id (lambda (z) z))) (match t ((leaf) %10) ((stem u) (id u)) ((fork l r) (pair r l)))))";
  (* Prim gate literal must NOT be eta-reduced *)
  check_src stdlib "unit: prim gate no-eta"
    "(lambda (x) (%2111100 x))";

  (* 3. Full Sabra programs compiled by bracket-compile == OCaml bracket.ml *)
  let check_art ?(fuel = 40_000_000) label (art : Tuna_compiler.Bracket.artifact) =
    let ast = encode_ir art.ir in
    match run ~fuel b1 [ ast ] with
    | Some got, st ->
        let ok = got = art.tree in
        check label ok
          (Printf.sprintf "steps=%d size=%d/%d match=%b"
             st (T.size got) (T.size art.tree) ok)
    | None, st ->
        check label false (Printf.sprintf "no normal form at %d" st)
  in
  check_art "self-compile: para-run.sabra" pr_art;
  check_art "self-compile: eq-para.sabra" eq_art;
  check_art "self-compile: check-total.sabra" chk_art;
  check_art "self-compile: compile-total.sabra" cmp_art;

  (* 4. STAGE 1 == STAGE 2 SELF-HOSTING: B1 @ B_ast == B1 *)
  (match run ~fuel:60_000_000 b1 [ b_ast ] with
   | Some b2, st ->
       let ok = b2 = b1 && st = 10208893 in
       check "STAGE 1 == STAGE 2 (B1 @ B_ast == B1)" ok
         (Printf.sprintf "steps=%d size=%d/%d hash=%s"
            st (T.size b2) (T.size b1) (Tuna.Hash.hex_of_tree b2))
   | None, st ->
       check "STAGE 1 == STAGE 2 (B1 @ B_ast == B1)" false
         (Printf.sprintf "no normal form at %d" st));

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all self-hosting (Stage 1 == Stage 2) checks passed\n%!"
