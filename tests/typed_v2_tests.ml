(* typed_v2_tests.ml — Jay-Typed `stdlib/v2` + `is_concrete` (`borg/typing.borg` TY1/TY2/TY5).
 *
 * Verifies:
 *   1. TY1 Concreteness audit (`is_concrete == K` under BOTH `v0` and `fast3`) across:
 *        - Total runtime & machine (`para-run`, `eq-para`, `check-total`, `step-arbor`, `run-arbor`)
 *        - Fast arithmetic & crypto (`fast-int-add`, `fast-int-mul`, `fast-int-divmod`,
 *          `fast-modexp`, `fast-lwe`)
 *        - All MCSP alien silicon (`id`, `bool-*`, `if_29`, `mux_8`, `maj_25`, `xor3_32`,
 *          `borrow3_25`, `cmp_bits_17`, `full_adder_51`, `full_sub_53`)
 *        - `typed-bin.sabra` (`typed-add`)
 *      Plus negative checks confirming `TyBin` tagged values (`42 : Int`, `bzero : Bin`)
 *      are non-concrete (`is_concrete == KI`).
 *   2. Jay-typed binary arithmetic (`scripts/dialect/typed-bin.sabra`) over `TyBin`:
 *        - `check-total @ typed-add == true`
 *        - `infer[O_bin] @ int(42) == Sm Int` (under `v0` and `fast3`, vs v1 singleton)
 *        - `infer[O_bin] @ bin(42) == Sm Bin` (under `v0` and `fast3`)
 *        - `infer[O_bin] @ typed-add == Sm typed-add` (under `v0` and `fast3`)
 *        - Signed arithmetic `(0+0, 42+0, 13+29, 42+(-17), -100+100, 255+1, -42+(-58), ...)`
 *          returning exact `TyBin.int_of` trees that type as `Sm Int` under `v0` & `fast3`!
 *   3. Exported Jay `paper_ontology` vectors (Options, Sums, Queries) from
 *      `reference/jay-typing-rules/paper-vectors` under BOTH `v0` and `fast3`! *)

module F = Tuna_interp.Flat
module T = Tuna.Tree
module A = Tuna_interp.Accel
module JV = Tuna_codec.Jay_values
module JC = Tuna_codec.Json_codec

let resolve_path rel =
  let up = Filename.concat ".." rel in
  if Sys.file_exists up then up else rel

let read_file path =
  let ic = open_in_bin (resolve_path path) in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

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

let load_tree_map file =
  let h = Hashtbl.create 64 in
  read_file file |> String.split_on_char '\n'
  |> List.iter (fun l ->
         if l <> "" then
           match String.index_opt l ' ' with
           | Some i ->
               Hashtbl.replace h (String.sub l 0 i)
                 (Tuna.Canon.parse (String.sub l (i + 1) (String.length l - i - 1)))
           | None -> ());
  h

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let eval ?accel ?(fuel = 100_000_000) ?(cap = 50_000_000) prog args =
  let m = F.start ~mode:F.Canonical ?accel ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let encode_v1_int n =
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

let () =
  let stdlib = load_stdlib () in
  let compile dict path =
    (Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)).tree
  in
  let pr = compile stdlib "scripts/dialect/para-run.sabra" in
  let dict1 = ("para-run", pr) :: stdlib in
  let eq = compile dict1 "scripts/dialect/eq-para.sabra" in
  let dict2 = ("eq-para", eq) :: dict1 in
  let chk = compile dict2 "scripts/dialect/check-total.sabra" in
  let step_arbor = compile dict1 "scripts/dialect/step-arbor.sabra" in
  let run_arbor = compile (("step-arbor", step_arbor) :: dict1) "scripts/dialect/run-arbor.sabra" in
  let fia = compile dict1 "scripts/dialect/fast-int-add.sabra" in
  let fim = compile dict1 "scripts/dialect/fast-int-mul.sabra" in
  let fid = compile dict1 "scripts/dialect/fast-int-divmod.sabra" in
  let fme = compile (("fast-int-divmod", fid) :: ("fast-int-mul", fim) :: dict1) "scripts/dialect/fast-modexp.sabra" in
  let flwe =
    compile
      (("fast-int-divmod", fid) :: ("fast-int-mul", fim) :: ("fast-int-add", fia) :: dict1)
      "scripts/dialect/fast-lwe.sabra"
  in
  let typed_add = compile dict1 "scripts/dialect/typed-bin.sabra" in

  let jay_trees = load_tree_map "reference/jay-typing-rules/trees" in
  let jay_tree id = Hashtbl.find jay_trees id in
  let is_concrete =
    read_file "reference/jay-typing-rules/vectors"
    |> String.split_on_char '\n'
    |> List.find_map (fun l ->
           match String.split_on_char ' ' l with
           | [ "concrete"; _; p; _; _ ] -> Some (jay_tree p)
           | _ -> None)
    |> Option.get
  in
  let infer_obin = Tuna.Canon.parse (Lazy.force JV.checker_ternary) in
  let fast3 = Option.get (A.registry_of_semantics "fast3") in
  let j_k = T.Stem T.Leaf in
  let j_ki = T.Fork (T.Leaf, JV.i) in

  let test_concrete name tree =
    Alcotest.test_case (name ^ " is_concrete (v0 + fast3)") `Quick (fun () ->
        (match eval is_concrete [ tree ] with
         | Some v, _ -> Alcotest.(check bool) (name ^ " v0 == K") true (v = j_k)
         | None, _ -> Alcotest.fail (name ^ " v0 stalled"));
        match eval ~accel:fast3 is_concrete [ tree ] with
        | Some v, _ -> Alcotest.(check bool) (name ^ " fast3 == K") true (v = j_k)
        | None, _ -> Alcotest.fail (name ^ " fast3 stalled"))
  in

  let concrete_programs =
    [ ("para-run", pr)
    ; ("eq-para", eq)
    ; ("check-total", chk)
    ; ("step-arbor", step_arbor)
    ; ("run-arbor", run_arbor)
    ; ("fast-int-add", fia)
    ; ("fast-int-mul", fim)
    ; ("fast-int-divmod", fid)
    ; ("fast-modexp", fme)
    ; ("fast-lwe", flwe)
    ; ("typed-add", typed_add)
    ; ("mcsp:id_1step", Tuna.Canon.parse "22000")
    ; ("mcsp:bool_and_fast", Tuna.Canon.parse "2220012000")
    ; ("mcsp:bool_or_fast", Tuna.Canon.parse "2222000121000")
    ; ("mcsp:bool_or_10n", Tuna.Canon.parse "2121110010")
    ; ("mcsp:bool_xor_fast", Tuna.Canon.parse "222200012102000")
    ; ("mcsp:bool_xor_14n", Tuna.Canon.parse "21110210220100")
    ; ("mcsp:if_29n", Tuna.Canon.parse "21201120210200212011021201010")
    ; ("mcsp:second_fast", Tuna.Canon.parse "2202002022000")
    ; ("mcsp:nat_pred_fast", Tuna.Canon.parse "2202200010")
    ; ("mcsp:swap_fast", Tuna.Canon.parse "2200212011010")
    ; ("mcsp:mux_8n", Tuna.Canon.parse "22120000")
    ; ("mcsp:nand_14n", Tuna.Canon.parse "22201012102000")
    ; ("mcsp:nor_13n", Tuna.Canon.parse "2222102000100")
    ; ("mcsp:iff_15n", Tuna.Canon.parse "222210200012000")
    ; ("mcsp:maj_25n", Tuna.Canon.parse "2222200120001222000121000")
    ; ("mcsp:xor3_32n", Tuna.Canon.parse "22222200012102000122210200012000")
    ; ("mcsp:borrow3_25n", Tuna.Canon.parse "2222220001210001220012000")
    ; ("mcsp:cmp_bits_17n", Tuna.Canon.parse "22221020001211000")
    ; ("mcsp:full_adder_51n", Tuna.Canon.parse "222222200110012210021000122221002100012201020210100")
    ; ("mcsp:full_sub_53n", Tuna.Canon.parse "22222220020210100122101021000122221001001220020210100")
    ]
  in

  let nonconcrete_values =
    Alcotest.test_case "tagged TyBin Int & Bin are non-concrete (KI)" `Quick (fun () ->
        let i42 = Option.get (JV.int_tree 42) in
        let b42 = JV.bin 42 in
        List.iter
          (fun (lbl, v) ->
            match eval is_concrete [ v ], eval ~accel:fast3 is_concrete [ v ] with
            | (Some r0, _), (Some r3, _) ->
                Alcotest.(check bool) (lbl ^ " v0 == KI") true (r0 = j_ki);
                Alcotest.(check bool) (lbl ^ " fast3 == KI") true (r3 = j_ki)
            | _ -> Alcotest.fail (lbl ^ " stalled"))
          [ ("Int(42)", i42); ("Bin(42)", b42); ("label[bin_nm]", JV.label JV.bin_nm) ])
  in

  let int_ty_tree = JV.type_tree JV.Int in
  let bin_ty_tree = JV.label JV.bin_nm in

  let typed_bin_tests =
    [ Alcotest.test_case "check-total @ typed-add == true" `Quick (fun () ->
          match eval chk [ typed_add ] with
          | Some v, _ -> Alcotest.(check bool) "total" true (v = T.Stem T.Leaf)
          | None, _ -> Alcotest.fail "check-total stalled")
    ; Alcotest.test_case "42 types as Int (not singleton 42 : 42) under v0 and fast3" `Quick (fun () ->
          let i42 = Option.get (JV.int_tree 42) in
          let b42 = JV.bin 42 in
          let v1_42 = encode_v1_int 42 in
          (* v1 untyped 42 types as singleton 42 : 42 *)
          (match eval ~accel:fast3 infer_obin [ v1_42 ] with
           | Some (T.Stem got), _ -> Alcotest.(check bool) "v1 42 is singleton" true (got = v1_42)
           | _ -> Alcotest.fail "v1 infer failed");
          (* TyBin 42 types as Int under BOTH v0 and fast3 *)
          (match eval infer_obin [ i42 ], eval ~accel:fast3 infer_obin [ i42 ] with
           | (Some (T.Stem t0), _), (Some (T.Stem t3), _) ->
               Alcotest.(check bool) "v0 42 : Int" true (t0 = int_ty_tree);
               Alcotest.(check bool) "fast3 42 : Int" true (t3 = int_ty_tree)
           | _ -> Alcotest.fail "TyBin Int(42) infer failed");
          (* TyBin Bin(42) types as Bin under BOTH v0 and fast3 *)
          match eval infer_obin [ b42 ], eval ~accel:fast3 infer_obin [ b42 ] with
          | (Some (T.Stem t0), _), (Some (T.Stem t3), _) ->
              Alcotest.(check bool) "v0 Bin(42) : Bin" true (t0 = bin_ty_tree);
              Alcotest.(check bool) "fast3 Bin(42) : Bin" true (t3 = bin_ty_tree)
          | _ -> Alcotest.fail "TyBin Bin(42) infer failed")
    ; Alcotest.test_case "typed-add types cleanly under infer[O_bin] (v0 + fast3)" `Quick (fun () ->
          match eval infer_obin [ typed_add ], eval ~accel:fast3 infer_obin [ typed_add ] with
          | (Some (T.Stem t0), s0), (Some (T.Stem t3), s3) ->
              Alcotest.(check bool) "v0 infer @ typed-add" true (t0 = typed_add);
              Alcotest.(check bool) "fast3 infer @ typed-add" true (t3 = typed_add);
              Printf.printf "  [typed-add] size=%d infer_v0=%d st infer_fast3=%d st\n%!"
                (T.size typed_add) s0 s3
          | _ -> Alcotest.fail "typed-add infer failed")
    ; Alcotest.test_case "typed-add arithmetic + output Int type + Json_codec" `Quick (fun () ->
          let jint_ty =
            match JC.ty_of_json (`Assoc [ ("jay", `String "int") ]) with
            | Ok ty -> ty
            | Error e -> Alcotest.fail e
          in
          let pairs =
            [ (0, 0); (42, 0); (13, 29); (42, -17); (-100, 100); (255, 1); (-42, -58); (1_048_579, 1); (-1_048_579, 5) ]
          in
          List.iter
            (fun (a, b) ->
              let ia = match JC.encode jint_ty (`Int a) with Ok t -> t | Error e -> Alcotest.fail e in
              let ib = match JC.encode jint_ty (`Int b) with Ok t -> t | Error e -> Alcotest.fail e in
              let exp = Option.get (JV.int_tree (a + b)) in
              match eval typed_add [ ia; ib ] with
              | Some res, st ->
                  Alcotest.(check bool) (Printf.sprintf "typed-add(%d,%d) == int(%d)" a b (a + b)) true (res = exp);
                  (match JC.decode jint_ty res with
                   | Ok (`Int dec) -> Alcotest.(check int) "codec decode" (a + b) dec
                   | _ -> Alcotest.fail "codec decode failed");
                  (match eval infer_obin [ res ], eval ~accel:fast3 infer_obin [ res ] with
                   | (Some (T.Stem t0), _), (Some (T.Stem t3), _) ->
                       Alcotest.(check bool) "res v0 : Int" true (t0 = int_ty_tree);
                       Alcotest.(check bool) "res fast3 : Int" true (t3 = int_ty_tree)
                   | _ -> Alcotest.fail "res infer failed");
                  Printf.printf "  [typed-add] %d + %d = %d (%d v0 steps)\n%!" a b (a + b) st
              | None, st ->
                  Alcotest.failf "typed-add(%d,%d) stalled at %d" a b st)
            pairs)
    ]
  in

  (* 3. Exported Jay paper_ontology vectors (Options, Sums, Queries) *)
  let paper_trees = load_tree_map "reference/jay-typing-rules/paper-trees" in
  let ptree id = Hashtbl.find paper_trees id in
  let paper_cases =
    read_file "reference/jay-typing-rules/paper-vectors"
    |> String.split_on_char '\n'
    |> List.filter_map (fun l ->
           match String.split_on_char ' ' l with
           | [ suite; label; p; args; want ] ->
               let args = if args = "-" then [] else List.map ptree (String.split_on_char ',' args) in
               let prog = ptree p and expected = ptree want in
               Some
                 (Alcotest.test_case (suite ^ ":" ^ label ^ " (v0 + fast3)") `Quick (fun () ->
                      (match eval ~fuel:5_000_000_000 prog args with
                       | Some got, _ -> Alcotest.(check bool) (label ^ " v0") true (got = expected)
                       | None, _ -> Alcotest.fail (label ^ " v0 stalled"));
                      match eval ~accel:fast3 ~fuel:5_000_000_000 prog args with
                      | Some got, _ -> Alcotest.(check bool) (label ^ " fast3") true (got = expected)
                      | None, _ -> Alcotest.fail (label ^ " fast3 stalled")))
           | _ -> None)
  in

  Alcotest.run "typed_v2"
    [ ("ty1-concreteness", nonconcrete_values :: List.map (fun (n, t) -> test_concrete n t) concrete_programs)
    ; ("ty2-typed-bin", typed_bin_tests)
    ; ("paper-ontology", paper_cases)
    ]
