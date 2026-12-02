(* TY4/TY5: first real non-identity concrete Jay-typed Sabra JSON tool.

   tuna/scripts/typing/jsign2.sabra takes a Jay-typed Int (TyBin.v int_of)
   and returns a Jay-typed Bool (booleans.v tt = negative, ff = nonnegative).
   Compiled against frozen stdlib v1 names only, checked concrete by Barry
   Jay's own is_concrete program under both v0 and fast3, and round-tripped
   through Tuna_server.Json_codec ({"jay":"int"} -> {"jay":"bool"}). *)

module T = Tuna.Tree
module Bracket = Tuna_compiler.Bracket
module C = Tuna_server.Json_codec
module A = Tuna_interp.Accel
module F = Tuna_interp.Flat

let read_all path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let stdlib_dictionary =
  lazy
    (read_all "../stdlib/v1/core.defs"
    |> String.split_on_char '\n'
    |> List.filter_map (fun line ->
           match String.index_opt line ' ' with
           | Some 3 when String.sub line 0 4 = "def " ->
               let rest = String.sub line 4 (String.length line - 4) in
               let sp = String.index rest ' ' in
               Some
                 ( String.sub rest 0 sp,
                   String.sub rest (sp + 1) (String.length rest - sp - 1) )
           | _ -> None)
    |> List.fold_left
         (fun dict (name, src) ->
           let art = Bracket.compile_source ~dictionary:dict src in
           (name, art.Bracket.tree) :: dict)
         [])

let jsign =
  lazy
    (Bracket.compile_source
       ~dictionary:(Lazy.force stdlib_dictionary)
       (read_all "../scripts/typing/jsign2.sabra"))

let jay_trees =
  lazy
    (let h = Hashtbl.create 64 in
     List.iter
       (fun l ->
         if l <> "" then
           match String.index_opt l ' ' with
           | Some i ->
               Hashtbl.replace h (String.sub l 0 i)
                 (Tuna.Canon.parse (String.sub l (i + 1) (String.length l - i - 1)))
           | None -> ())
       (String.split_on_char '\n' (read_all "../reference/jay-typing-rules/trees"));
     h)

let jay_tree name =
  match Hashtbl.find_opt (Lazy.force jay_trees) name with
  | Some t -> t
  | None -> Alcotest.fail ("missing Jay tree: " ^ name)

let is_concrete_tree =
  lazy
    (match
       List.find_map
         (fun l ->
           match String.split_on_char ' ' l with
           | [ "concrete"; _; p; _; _ ] -> Some (jay_tree p)
           | _ -> None)
         (String.split_on_char '\n' (read_all "../reference/jay-typing-rules/vectors"))
     with
    | Some t -> t
    | None -> Alcotest.fail "no concrete suite in vectors")

let eval_mode ?accel ~fuel program args =
  let host ~site:_ ~name ~args:_ = `Error ("jsign called prim " ^ name) in
  let st =
    F.start ~mode:F.Canonical ?accel ~fuel ~size_cap:10_000_000 ~program ~args ()
  in
  F.run st ~host

let must_ok msg = function Ok v -> v | Error e -> Alcotest.fail (msg ^ ": " ^ e)

let () =
  let prog = Lazy.force jsign in
  let int_ty = must_ok "int_ty" (C.ty_of_json (`Assoc [ ("jay", `String "int") ])) in
  let bool_ty = must_ok "bool_ty" (C.ty_of_json (`Assoc [ ("jay", `String "bool") ])) in
  let fast3 = Lazy.force A.fast3 in
  Alcotest.run "jsign2: first concrete Jay-typed Sabra JSON tool"
    [
      ( "tool",
        [
          Alcotest.test_case "compiles against frozen stdlib v1, non-identity" `Quick (fun () ->
              Alcotest.(check bool) "non-identity (>100 nodes)" true (T.size prog.Bracket.tree > 100);
              Alcotest.(check int) "exact compiled tree size (360 nodes)" 360
                (T.size prog.Bracket.tree));
          Alcotest.test_case "passes Barry Jay's is_concrete under v0 and fast3" `Quick (fun () ->
              let is_conc = Lazy.force is_concrete_tree in
              let r0 = eval_mode ~fuel:50_000_000 is_conc [ prog.Bracket.tree ] in
              let r3 = eval_mode ~accel:fast3 ~fuel:50_000_000 is_conc [ prog.Bracket.tree ] in
              (match r0 with
               | Tuna_interp.Prim_eval.Normal (T.Stem T.Leaf, _) -> ()
               | _ -> Alcotest.fail "is_concrete (v0) did not return K");
              match r3 with
              | Tuna_interp.Prim_eval.Normal (T.Stem T.Leaf, _) -> ()
              | _ -> Alcotest.fail "is_concrete (fast3) did not return K");
        ] );
      ( "json codec roundtrip",
        [
          Alcotest.test_case "classifies positive, zero, and negative Jay Ints identically (v0 = fast3)"
            `Quick (fun () ->
              let cases =
                [
                  (0, false, 117);
                  (1, false, 117);
                  (5, false, 117);
                  (1_048_579, false, 117);
                  (-1, true, 116);
                  (-6, true, 116);
                  (-1_048_579, true, 116);
                ]
              in
              List.iter
                (fun (n, want_neg, want_steps) ->
                  let arg = must_ok "encode" (C.encode int_ty (`Int n)) in
                  let r0 = eval_mode ~fuel:100_000 prog.Bracket.tree [ arg ] in
                  let r3 = eval_mode ~accel:fast3 ~fuel:100_000 prog.Bracket.tree [ arg ] in
                  match (r0, r3) with
                  | ( Tuna_interp.Prim_eval.Normal (t0, s0),
                      Tuna_interp.Prim_eval.Normal (t3, _) ) ->
                      Alcotest.(check bool) (Printf.sprintf "v0=fast3 for %d" n) true (t0 = t3);
                      Alcotest.(check int) (Printf.sprintf "v0 steps for %d" n) want_steps s0;
                      let decoded = must_ok "decode" (C.decode bool_ty t0) in
                      Alcotest.(check bool) (Printf.sprintf "jsign2(%d)" n) want_neg
                        (match decoded with `Bool b -> b | _ -> Alcotest.fail "not bool")
                  | _ -> Alcotest.fail (Printf.sprintf "jsign2(%d) did not terminate" n))
                cases);
        ] );
    ]
