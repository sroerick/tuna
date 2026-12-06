(* extracted_eval_tests.ml — Differential tests comparing the Rocq-extracted
 * certified evaluator (`Extracted_eval.eval_steps`, extracted from
 * `proofs/ExtractEval.v`) against `Tuna_interp.Flat` (`v0`) across:
 *   1. Every entry in `scripts/diff-corpus/*.corpus`
 *   2. `stdlib/v1` primitives, lists, and integer arithmetic vectors
 *   3. `fast-int-add.sabra` & `fast-int-mul.sabra` vectors
 *   4. Diverging `omega` (`S I I @ S I I`) fuel-exhaustion safety
 *
 * Verifies BOTH exact normal-form tree equality AND exact `v0` step-count
 * parity. *)

module F = Tuna_interp.Flat
module T = Tuna.Tree
module E = Extracted_eval

let rec of_tuna = function
  | T.Leaf -> E.Leaf
  | T.Stem a -> E.Stem (of_tuna a)
  | T.Fork (a, b) -> E.Fork (of_tuna a, of_tuna b)

let rec to_tuna = function
  | E.Leaf -> T.Leaf
  | E.Stem a -> T.Stem (to_tuna a)
  | E.Fork (a, b) -> T.Fork (to_tuna a, to_tuna b)

let read_file path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

type corpus = {
  c_name : string
; c_program : string
; c_args : string list
; c_fuel : int
; c_size_cap : int
; c_expect_status : string
}

let read_corpus path =
  let name = ref ""
  and program = ref ""
  and args = ref []
  and fuel = ref 1000
  and cap = ref 1000
  and expect_status = ref "" in
  let ic = open_in path in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then
         match String.index_opt line ' ' with
         | None -> ()
         | Some sp ->
             let key = String.sub line 0 sp in
             let v =
               String.trim
                 (String.sub line (sp + 1) (String.length line - sp - 1))
             in
             (match key with
              | "name" -> name := v
              | "program" -> program := v
              | "arg" -> args := v :: !args
              | "fuel" -> fuel := int_of_string v
              | "size_cap" -> cap := int_of_string v
              | "expect_status" -> expect_status := v
              | _ -> ())
     done
   with End_of_file -> close_in ic);
  { c_name = !name
  ; c_program = !program
  ; c_args = List.rev !args
  ; c_fuel = !fuel
  ; c_size_cap = !cap
  ; c_expect_status = !expect_status }

let resolve_path rel =
  let up = Filename.concat ".." rel in
  if Sys.file_exists up then up else rel

let corpus_files () =
  let dir = resolve_path "scripts/diff-corpus" in
  Sys.readdir dir |> Array.to_list
  |> List.filter (fun f -> Filename.check_suffix f ".corpus")
  |> List.sort compare
  |> List.map (fun f -> Filename.concat dir f)

let load_stdlib () =
  let acc = ref [] in
  let ic = open_in_bin (resolve_path "stdlib/v1/trees") in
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

let flat_run ~fuel ~size_cap ~program ~args =
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap ~program ~args () in
  F.run ~host m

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

let encode_list xs =
  List.fold_right (fun x acc -> T.Fork (x, acc)) xs T.Leaf

let assert_parity label ~fuel prog args =
  let flat_res = flat_run ~fuel ~size_cap:5_000_000 ~program:prog ~args in
  let ext_res = E.eval_steps fuel (of_tuna prog) (List.map of_tuna args) in
  match flat_res, ext_res with
  | Tuna_interp.Prim_eval.Normal (fv, fst), Some (ev, est) ->
      let ev_t = to_tuna ev in
      Alcotest.(check string) (label ^ " tree")
        (Tuna.Canon.encode fv) (Tuna.Canon.encode ev_t);
      Alcotest.(check int) (label ^ " steps") fst est
  | Tuna_interp.Prim_eval.Fuel_exhausted _, None -> ()
  | Tuna_interp.Prim_eval.Normal (_, fst), None ->
      Alcotest.failf "%s: Flat normal (%d steps) vs Extracted None" label fst
  | _, Some (_, est) ->
      Alcotest.failf "%s: Flat non-normal vs Extracted (%d steps)" label est
  | _, None ->
      Alcotest.failf "%s: unexpected Flat non-normal status" label

let test_diff_corpus () =
  List.iter
    (fun path ->
      let c = read_corpus path in
      let prog = Tuna.Canon.parse c.c_program in
      let args = List.map Tuna.Canon.parse c.c_args in
      if c.c_expect_status = "normal" then
        (match flat_run ~fuel:c.c_fuel ~size_cap:c.c_size_cap ~program:prog ~args with
         | Tuna_interp.Prim_eval.Normal _ -> ()
         | _ -> Alcotest.failf "%s expected normal within size_cap=%d" c.c_name c.c_size_cap);
      (* Evaluate uncapped against Flat so size_cap-only corpus tests
         (e.g. grower_cap8) still compare v0 semantics cleanly. *)
      assert_parity ("corpus:" ^ c.c_name) ~fuel:c.c_fuel prog args;
      if c.c_expect_status = "fuel_exhausted" then
        match E.eval_steps c.c_fuel (of_tuna prog) (List.map of_tuna args) with
        | None -> ()
        | Some _ -> Alcotest.failf "%s expected fuel_exhausted" c.c_name)
    (corpus_files ())

let test_stdlib_vectors () =
  let stdlib = load_stdlib () in
  let get name = List.assoc name stdlib in
  let t_true = T.Stem T.Leaf and t_false = T.Leaf in
  assert_parity "stdlib:not(true)" ~fuel:100 (get "not") [ t_true ];
  assert_parity "stdlib:not(false)" ~fuel:100 (get "not") [ t_false ];
  assert_parity "stdlib:bool-and(T,F)" ~fuel:100 (get "bool-and") [ t_true; t_false ];
  assert_parity "stdlib:bool-xor(T,T)" ~fuel:100 (get "bool-xor") [ t_true; t_true ];
  assert_parity "stdlib:int-add(13,-5)" ~fuel:200_000 (get "int-add") [ encode_int 13; encode_int (-5) ];
  assert_parity "stdlib:int-sub(42,19)" ~fuel:200_000 (get "int-sub") [ encode_int 42; encode_int 19 ];
  assert_parity "stdlib:int-mul(-7,6)" ~fuel:200_000 (get "int-mul") [ encode_int (-7); encode_int 6 ];
  assert_parity "stdlib:int-cmp(12,-3)" ~fuel:200_000 (get "int-cmp") [ encode_int 12; encode_int (-3) ];
  let xs = encode_list [ t_true; t_false; t_true ] in
  assert_parity "stdlib:list-map(not,[T,F,T])" ~fuel:50_000 (get "list-map") [ get "not"; xs ];
  assert_parity "stdlib:tree-eq(int-add,int-add)" ~fuel:500_000 (get "tree-eq")
    [ get "bool-xor"; get "bool-xor" ]

let test_fast_int_vectors () =
  let stdlib = load_stdlib () in
  let compile dict path =
    (Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file (resolve_path path))).tree
  in
  let pr = compile stdlib "scripts/dialect/para-run.sabra" in
  let dict1 = ("para-run", pr) :: stdlib in
  let fast_add = compile dict1 "scripts/dialect/fast-int-add.sabra" in
  let fast_mul = compile dict1 "scripts/dialect/fast-int-mul.sabra" in
  let add_pairs = [ (0, 0); (1, 1); (42, 58); (255, 1); (1000, -999); (-1024, 1024); (-42, -58) ] in
  List.iter
    (fun (a, b) ->
      assert_parity (Printf.sprintf "fast-int-add(%d,%d)" a b)
        ~fuel:200_000 fast_add [ encode_int a; encode_int b ])
    add_pairs;
  let mul_pairs = [ (0, 5); (1, -9); (7, 6); (-12, 11); (-15, -17); (123, 45) ] in
  List.iter
    (fun (a, b) ->
      assert_parity (Printf.sprintf "fast-int-mul(%d,%d)" a b)
        ~fuel:1_000_000 fast_mul [ encode_int a; encode_int b ])
    mul_pairs

let test_omega_none () =
  let s_i_i = Tuna.Canon.parse "212110021100" in
  List.iter
    (fun fuel ->
      match E.eval_steps fuel (of_tuna s_i_i) [ of_tuna s_i_i ] with
      | None -> ()
      | Some _ -> Alcotest.failf "omega unexpectedly terminated at fuel=%d" fuel)
    [ 0; 1; 10; 100; 1000 ]

let () =
  Alcotest.run "extracted_eval"
    [ ("differential",
       [ Alcotest.test_case "diff-corpus parity" `Quick test_diff_corpus
       ; Alcotest.test_case "stdlib/v1 vectors parity" `Quick test_stdlib_vectors
       ; Alcotest.test_case "fast-int vectors parity" `Quick test_fast_int_vectors
       ; Alcotest.test_case "omega fuel exhaustion" `Quick test_omega_none
       ])
    ]
