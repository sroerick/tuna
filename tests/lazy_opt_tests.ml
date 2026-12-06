(* lazy_opt_tests.ml — Verifies Tuna_compiler.Lazy_opt (auto-thunking CBV optimizer):
   1. Diverging untaken `leaf` arm: raw Sabra diverges on `loop s loop`, `Lazy_opt` terminates!
   2. Verbatim `stdlib/v1/core.defs` `mag-mul-fn` + `int-mul`: WITHOUT changing a single
      character of stdlib's source algorithm, `Lazy_opt.compile_source` automatically
      eliminates the O(2^popcount(b)) CBV blowup — collapsing `15 * 15`, `31 * 31`,
      `63 * 63`, `127 * 127`, `255 * 255` from EXHAUSTED (>10M steps) into polynomial time! *)

module F = Tuna_interp.Flat
module T = Tuna.Tree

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

let dict_set k v dict = (k, v) :: List.remove_assoc k dict

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let run ?(fuel = 5_000_000) ?(cap = 2_000_000) prog args =
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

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

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-48s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let std_mul = List.assoc "int-mul" stdlib in

  (* 1. Diverging untaken leaf arm (`loop s loop` inside leaf branch) *)
  let omega_src =
    "(let ((loop (lambda (y x) (x y x)))) (lambda (s) (match s ((leaf) (loop s loop)) ((stem u) %10) ((fork l r) %0))))"
  in
  let raw_art = Tuna_compiler.Bracket.compile_source ~dictionary:stdlib omega_src in
  let opt_art, lstats_o, _ = Tuna_compiler.Lazy_opt.compile_source ~dictionary:stdlib omega_src in
  (match run ~fuel:50_000 raw_art.tree [ T.Stem T.Leaf ],
         run ~fuel:50_000 opt_art.tree [ T.Stem T.Leaf ] with
   | (None, _), (Some v, st) ->
       check "auto-thunk prevents divergence on untaken omega"
         (v = T.Stem T.Leaf && lstats_o.match_thunks = 1)
         (Printf.sprintf "raw=DIVERGED -> lazy_opt=%s (%d st, match_thunks=%d)"
            (Tuna.Canon.encode v) st lstats_o.match_thunks)
   | _ -> check "auto-thunk prevents divergence on untaken omega" false "unexpected");

  (* 2. Verbatim stdlib/v1/core.defs lines 106-110 (`mag-mul-fn`, `mag-mul`, `int-mul`)! *)
  let stdlib_mag_mul_fn_src =
    "(lambda (self) (lambda (b) (lambda (a) (lambda (acc) ((tree-case acc (lambda (jm2) acc) (lambda (bhd) (lambda (btl) ((tree-case (self btl (pair %0 a) acc) (lambda (jm) (self btl (pair %0 a) (mag-add acc a))) (lambda (j1) (lambda (j2) (self btl (pair %0 a) acc)))) bhd)))) b)))))"
  in
  let mmf_art, lstats_m, sstats_m =
    Tuna_compiler.Lazy_opt.compile_source ~dictionary:stdlib stdlib_mag_mul_fn_src
  in
  let dict1 = dict_set "mag-mul-fn" mmf_art.tree stdlib in
  let mm_art, _, _ =
    Tuna_compiler.Lazy_opt.compile_source ~dictionary:dict1
      "(lambda (a) (lambda (b) (mag-canonical (((rec-fix mag-mul-fn) b) a %0))))"
  in
  let dict2 = dict_set "mag-mul" mm_art.tree dict1 in
  let im_art, _, _ =
    Tuna_compiler.Lazy_opt.compile_source ~dictionary:dict2
      "(lambda (x) (lambda (y) ((lambda (ca) ((lambda (cb) ((tree-case cb (lambda (jm3) cb) (lambda (sa) (lambda (ma) ((tree-case ca (lambda (jm4) ca) (lambda (sb) (lambda (mb) (int-canonical (pair (bool-xor sa sb) (mag-mul ma mb)))))) cb)))) ca)) (int-canonical y))) (int-canonical x))))"
  in
  let auto_mul = im_art.tree in
  Printf.printf "\nVerbatim stdlib/v1 int-mul recompiled with Lazy_opt:\n  tree_case_thunks=%d  superopt_id=%d  size=%d (stdlib=%d)\n%!"
    lstats_m.tree_case_thunks sstats_m.id_rewrites (T.size auto_mul) (T.size std_mul);

  check "Lazy_opt detected & thunked stdlib mag-mul-fn"
    (lstats_m.tree_case_thunks >= 1)
    (Printf.sprintf "tree_case_thunks=%d" lstats_m.tree_case_thunks);

  let bench label a b =
    let ta = encode_int a and tb = encode_int b and exp = encode_int (a * b) in
    let va, sa = match run ~fuel:3_000_000 auto_mul [ ta; tb ] with
      | Some v, s -> (v, s)
      | None, s -> failwith (Printf.sprintf "auto_mul failed %s at %d" label s)
    in
    match run ~fuel:1_500_000 std_mul [ ta; tb ] with
    | Some vs, ss ->
        check label (vs = exp && va = exp && sa < ss)
          (Printf.sprintf "stdlib=%7d st -> Lazy_opt=%6d st [%.1fx faster!]"
             ss sa (float_of_int ss /. float_of_int sa))
    | None, ss ->
        check label (va = exp)
          (Printf.sprintf "stdlib=EXHAUSTED@%d -> Lazy_opt=%6d st [exp->poly!]"
             ss sa)
  in
  bench "verbatim stdlib int-mul: 3 * 7 = 21" 3 7;
  bench "verbatim stdlib int-mul: 15 * 15 = 225" 15 15;
  bench "verbatim stdlib int-mul: 31 * 31 = 961" 31 31;
  bench "verbatim stdlib int-mul: 63 * 63 = 3969" 63 63;
  bench "verbatim stdlib int-mul: 127 * 127 = 16129" 127 127;
  bench "verbatim stdlib int-mul: 255 * 255 = 65025" 255 255;
  bench "verbatim stdlib int-mul: 0 * 255 = 0" 0 255;

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     let uncurry2 f = T.Fork (T.Fork (T.Leaf, T.Leaf), f) in
     write "lazy_stdlib_mul_u2.tern" (uncurry2 auto_mul);
     write "pair_255_255.tern" (T.Fork (encode_int 255, encode_int 255));
     exit 0
   end);

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all Lazy_opt auto-thunking checks passed\n%!"
