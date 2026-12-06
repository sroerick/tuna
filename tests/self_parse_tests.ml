(* self_parse_tests.ml — Verifies `scripts/dialect/sexp-parse.sabra`
   (Milestone 5: 100% total `para-run` self-hosting Sabra parser & compiler).

   Demonstrates:
   1. `check-total @ sexp-parse == true` (`%10`) — zero `rec-fix`, strictly total `para-run`.
   2. Composing `sabra-compile = (lambda (req) (bracket-compile (sexp-parse req)))`
      inside `v0` compiles real Sabra programs (ternary literals, `not`, `let` + `pair`,
      stdlib dictionary lookups, and `para-run` programs) bit-for-bit identically to
      the OCaml host compiler `Tuna_compiler.Bracket.compile_source`. *)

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

let run ?(fuel = 20_000_000) ?(cap = 16_000_000) prog args =
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n ->
      Printf.eprintf "FAIL: Loop (steps=%d)\n%!" n;
      (None, n)
  | Tuna_interp.Prim_eval.Fuel_exhausted n ->
      Printf.eprintf "FAIL: Fuel_exhausted (steps=%d)\n%!" n;
      (None, n)
  | Tuna_interp.Prim_eval.Size_exhausted n ->
      Printf.eprintf "FAIL: Size_exhausted (steps=%d)\n%!" n;
      (None, n)
  | Tuna_interp.Prim_eval.Deadline_exceeded n ->
      Printf.eprintf "FAIL: Deadline_exceeded (steps=%d)\n%!" n;
      (None, n)

let is_true v = v = T.Stem T.Leaf

let encode_byte (c : char) : T.t =
  let code = Char.code c in
  let rec bits i =
    if i = 8 then T.Leaf
    else
      let b = if ((code lsr i) land 1) = 1 then T.Stem T.Leaf else T.Leaf in
      T.Fork (b, bits (i + 1))
  in
  bits 0

let encode_bytes (s : string) : T.t =
  let rec go i =
    if i = String.length s then T.Leaf
    else T.Fork (encode_byte s.[i], go (i + 1))
  in
  go 0

let encode_dict (entries : (string * T.t) list) : T.t =
  List.fold_right
    (fun (k, v) acc -> T.Fork (T.Fork (encode_bytes k, v), acc))
    entries T.Leaf

let () =
  let stdlib = load_stdlib () in
  let lookup name = List.assoc name stdlib in
  let compile_file dict path =
    (Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)).tree
  in
  let para_run = compile_file stdlib "../scripts/dialect/para-run.sabra" in
  let dict = ("para-run", para_run) :: stdlib in
  let eq_para = compile_file dict "../scripts/dialect/eq-para.sabra" in
  let dict = ("eq-para", eq_para) :: dict in
  let check_total = compile_file dict "../scripts/dialect/check-total.sabra" in
  let bracket_compile = compile_file dict "../scripts/dialect/bracket-compile.sabra" in
  let sexp_parse = compile_file dict "../scripts/dialect/sexp-parse.sabra" in
  let sabra_compile =
    (Tuna_compiler.Bracket.compile_source
       ~dictionary:[ ("sexp-parse", sexp_parse); ("bracket-compile", bracket_compile) ]
       "(lambda (req) (bracket-compile (sexp-parse req)))").tree
  in

  let small_dict_entries =
    [ ("pair", T.Leaf);
      ("bool-and", lookup "bool-and");
      ("para-run", para_run) ]
  in
  let encoded_small_dict = encode_dict small_dict_entries in
  let compile_dict = small_dict_entries @ stdlib in

  let not_src = "(lambda (x) (match x ((leaf) %10) ((stem u) %0) ((fork l r) %0)))" in
  let not_req = T.Fork (encoded_small_dict, encode_bytes not_src) in

  if Array.length Sys.argv >= 3 && Sys.argv.(1) = "--dump" then begin
    let dir = Sys.argv.(2) in
    let write_tern name t =
      let oc = open_out_bin (Filename.concat dir (name ^ ".tern")) in
      output_string oc (Tuna.Canon.encode t);
      close_out oc
    in
    write_tern "sexp_parse" sexp_parse;
    write_tern "sabra_compile" sabra_compile;
    write_tern "not_req" not_req;
    write_tern "not_expected"
      (Tuna_compiler.Bracket.compile_source ~dictionary:compile_dict not_src).tree;
    Printf.printf "Dumped sexp_parse, sabra_compile, not_req, not_expected to %s\n" dir;
    exit 0
  end;

  Printf.printf "sizes: sexp_parse=%d bracket_compile=%d sabra_compile=%d\n%!"
    (T.size sexp_parse) (T.size bracket_compile) (T.size sabra_compile);

  (* 1. Self-certification: `check-total @ sexp-parse == %10` *)
  (match run ~fuel:200_000_000 check_total [ sexp_parse ] with
  | Some v, steps when is_true v ->
      Printf.printf "PASS: check-total @ sexp-parse == true (%d steps)\n%!" steps
  | _ ->
      Printf.eprintf "FAIL: check-total rejected sexp-parse!\n";
      exit 1);

  (* 2. Bit-for-bit compiler equivalence on 6 real Sabra programs *)
  let cases =
    [ ("ternary-true", "%10");
      ("id", "(lambda (x) x)");
      ("not", not_src);
      ("let-pair", "(let ((k %10)) (pair k %0))");
      ("bool-and-app", "(lambda (x) (bool-and x %10))");
      ("para-wait",
       "(let ((spec (pair (pair %0 (lambda (v r) (%0 v))) (lambda (l r rl rr) %0)))) (pair (%0 (pair (%0 (pair %0 (%0 (%0 para-run)))) %10)) (pair %0 spec)))") ]
  in
  List.iter
    (fun (label, src) ->
      let expected = Tuna_compiler.Bracket.compile_source ~dictionary:compile_dict src in
      let req = T.Fork (encoded_small_dict, encode_bytes src) in
      match run sabra_compile [ req ] with
      | Some actual, steps ->
          if actual = expected.tree then
            Printf.printf "PASS: sabra-compile(%s) matches OCaml bit-for-bit (%s, %d steps)\n%!"
              label (String.sub expected.hash_hex 0 12) steps
          else begin
            Printf.eprintf "FAIL: sabra-compile(%s) mismatch (%d steps)! expected=%s actual=%s\n"
              label steps expected.hash_hex (Tuna.Canon.encode actual);
            (match run sexp_parse [ req ] with
             | Some ast, st2 -> Printf.eprintf "  sexp-parse(%s) (%d steps) = %s\n" label st2 (Tuna.Canon.encode ast)
             | None, _ -> Printf.eprintf "  sexp-parse(%s) failed\n" label);
            (match run sexp_parse [ T.Fork (T.Leaf, encode_bytes "%10") ] with
             | Some ast, st3 -> Printf.eprintf "  sexp-parse(empty-dict, %%10) (%d steps) = %s\n" st3 (Tuna.Canon.encode ast)
             | None, _ -> Printf.eprintf "  sexp-parse(empty-dict, %%10) failed\n");
            exit 1
          end
      | None, _ ->
          Printf.eprintf "FAIL: sabra-compile(%s) did not terminate\n" label;
          exit 1)
    cases
