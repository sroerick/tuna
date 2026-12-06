(* sort_algo_tests.ml — Live "Algorithms as meaning" demonstration:
     scripts/dialect/bubblesort.sabra   (O(n^2) worst / O(n) sorted)
     scripts/dialect/mergesort.sabra    (O(n log n) always)
     scripts/dialect/pick-faster.sabra  (measures both via cost-eval, returns faster fn!)

   Demonstrates inside pure v0 tree calculus:
   1. Extensional identity: bubblesort and mergesort return identical sorted
      lists across empty, singleton, sorted, unsorted, and reversed inputs.
   2. Intensional distinction (impossible in lambda calculus):
        - eq-para @ bubblesort @ mergesort == false
        - cost-static reports their distinct (nodes, S-copies, triages) profiles
        - host & in-calculus cost-eval show O(n^2) vs O(n log n) step scaling
   3. Algorithm selection as a tree function:
        - pick-faster @ bubblesort @ mergesort @ [8..1]     ==> mergesort!
        - pick-faster @ bubblesort @ mergesort @ [1,2,3,4]  ==> bubblesort! *)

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
  let m = F.start ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let rec peano n = if n <= 0 then T.Leaf else T.Stem (peano (n - 1))

let rec of_peano = function
  | T.Leaf -> 0
  | T.Stem u -> 1 + of_peano u
  | _ -> failwith "not a peano nat"

let rec enc_list = function
  | [] -> T.Leaf
  | x :: xs -> T.Fork (peano x, enc_list xs)

let rec dec_list = function
  | T.Leaf -> []
  | T.Fork (hd, tl) -> of_peano hd :: dec_list tl
  | _ -> failwith "not a cons list"

let rec decode_bin = function
  | T.Leaf -> 0
  | T.Stem n -> 2 * decode_bin n
  | T.Fork (T.Leaf, n) -> 2 * decode_bin n + 1
  | _ -> failwith "non-canonical binary"

let decode_profile = function
  | T.Fork (bn, T.Fork (bs, btr)) -> (decode_bin bn, decode_bin bs, decode_bin btr)
  | _ -> failwith "malformed profile"

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-46s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let compile dict path =
    Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)
  in

  let pr_art = compile stdlib "../scripts/dialect/para-run.sabra" in
  let dict1 = ("para-run", pr_art.tree) :: stdlib in
  let eq_art = compile dict1 "../scripts/dialect/eq-para.sabra" in
  let cs_art = compile dict1 "../scripts/dialect/cost-static.sabra" in
  let ce_art = compile dict1 "../scripts/dialect/cost-eval.sabra" in
  let dict_ce = ("cost-eval", ce_art.tree) :: dict1 in
  let bs_art = compile dict1 "../scripts/dialect/bubblesort.sabra" in
  let ms_art = compile dict1 "../scripts/dialect/mergesort.sabra" in
  let pf_art = compile dict_ce "../scripts/dialect/pick-faster.sabra" in

  let bs = bs_art.tree and ms = ms_art.tree and pf = pf_art.tree in
  Printf.printf "bubblesort:  size=%d hash=%s\nmergesort:   size=%d hash=%s\npick-faster: size=%d hash=%s\n%!"
    (T.size bs) bs_art.hash_hex (T.size ms) ms_art.hash_hex (T.size pf) pf_art.hash_hex;

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     write "bubblesort.tern" bs;
     write "mergesort.tern" ms;
     write "pick_faster.tern" pf;
     write "unsorted4.tern" (enc_list [ 4; 1; 3; 2 ]);
     write "sorted4.tern" (enc_list [ 1; 2; 3; 4 ]);
     exit 0
   end);

  (* 1. Extensional identity + v0 step scaling comparison *)
  let cases =
    [
      ("empty []", []);
      ("singleton [3]", [ 3 ]);
      ("already sorted [1..4]", [ 1; 2; 3; 4 ]);
      ("unsorted [4,1,3,2]", [ 4; 1; 3; 2 ]);
      ("reversed [8..1]", [ 8; 7; 6; 5; 4; 3; 2; 1 ]);
      ("reversed [12..1]", [ 12; 11; 10; 9; 8; 7; 6; 5; 4; 3; 2; 1 ]);
    ]
  in
  List.iter
    (fun (label, xs) ->
      let inp = enc_list xs in
      let want = List.sort compare xs in
      match (run bs [ inp ], run ms [ inp ]) with
      | (Some vb, sb), (Some vm, sm) ->
          let ok = vb = vm && dec_list vb = want in
          check ("extensional eq: " ^ label) ok
            (Printf.sprintf "bubble=%d steps  merge=%d steps" sb sm)
      | _ -> check ("extensional eq: " ^ label) false "no normal form")
    cases;

  (* 2. Intensional distinction via eq-para and cost-static *)
  (match run eq_art.tree [ bs; ms ] with
   | Some v, st ->
       check "eq-para @ bubblesort @ mergesort == false" (v = T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st -> check "eq-para @ bubblesort @ mergesort == false" false (Printf.sprintf "failed at %d" st));

  let show_prof label prog =
    match run cs_art.tree [ prog ] with
    | Some p, st ->
        let n, s, tr = decode_profile p in
        check ("cost-static @ " ^ label) (n = T.size prog)
          (Printf.sprintf "nodes=%d s=%d tri=%d (steps=%d)" n s tr st)
    | None, st -> check ("cost-static @ " ^ label) false (Printf.sprintf "failed at %d" st)
  in
  show_prof "bubblesort" bs;
  show_prof "mergesort" ms;

  (* 3. pick-faster chooses the faster algorithm dynamically inside v0! *)
  (match run ~fuel:30_000_000 pf [ bs; ms; enc_list [ 4; 1; 3; 2 ] ] with
   | Some winner, st ->
       check "pick-faster on [4,1,3,2] ==> mergesort" (winner = ms)
         (Printf.sprintf "steps=%d winner_hash=%s" st
            (String.sub (Tuna.Hash.hex_of_tree winner) 0 12))
   | None, st -> check "pick-faster on [4,1,3,2] ==> mergesort" false (Printf.sprintf "failed at %d" st));

  (match run ~fuel:20_000_000 pf [ bs; ms; enc_list [ 1; 2; 3; 4 ] ] with
   | Some winner, st ->
       check "pick-faster on [1,2,3,4] ==> bubblesort" (winner = bs)
         (Printf.sprintf "steps=%d winner_hash=%s" st
            (String.sub (Tuna.Hash.hex_of_tree winner) 0 12))
   | None, st -> check "pick-faster on [1,2,3,4] ==> bubblesort" false (Printf.sprintf "failed at %d" st));

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all algorithms-as-meaning (bubblesort vs mergesort) checks passed\n%!"
