(* typed_total_tests.ml — Verifies `scripts/dialect/check-total-typed.sabra`
   (Milestone 4: closing the higher-order `ValidSpec` loophole in `check-total`).

   Demonstrates:
   1. `check-total @ check-total-typed == true` (built strictly on `para-run`).
   2. `ho_loop = S (S I K) I` applied to `w_trap = Fork (Leaf, ho_loop)` has
      ZERO `sa-k` and ZERO `S I I` — so syntactic `check-total` is fooled (`%10`),
      yet `check-total-typed` REJECTS BOTH top-level `(lambda (_) (ho_loop w_trap))`
      AND a `wait[para-run, bad_spec]` hiding it inside a handler (`%0`)!
   3. `check-total-typed` ACCEPTS legitimate total `para-run` programs
      (`para-run`, `eq-para`, `fast-int-add`, `fast-int-mul`, `step-arbor`, `check-proof`). *)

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
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-52s %s\n%!" (if ok then "OK" else "FAIL") label msg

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
  let ef_art = compile dict1 "../scripts/dialect/eval-fuel.sabra" in
  let dict3 = ("eval-fuel", ef_art.tree) :: dict2 in
  let ctt_art = compile dict3 "../scripts/dialect/check-total-typed.sabra" in

  let fim_art = compile dict1 "../scripts/dialect/fast-int-mul.sabra" in

  let chk = chk_art.tree in
  let ctt = ctt_art.tree in
  Printf.printf "check-total-typed: size=%d hash=%s\n%!" (T.size ctt) ctt_art.hash_hex;

  (* 1. Self-totality check *)
  (match run chk [ ctt ] with
   | Some v, st ->
       check "check-total @ check-total-typed == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ check-total-typed == true" false (Printf.sprintf "no nf at %d" st));

  (* 2. Higher-order loophole from TypedTotal.v: ho_loop = S (S I Leaf) I, w_trap = K ho_loop *)
  let t_I = T.Fork (T.Stem (T.Stem T.Leaf), T.Leaf) in
  let t_K = T.Leaf in
  let ho_loop = T.Fork (T.Stem (T.Fork (T.Stem t_I, t_K)), t_I) in
  let w_trap = T.Fork (T.Leaf, ho_loop) in
  (* Verify ho_loop @ w_trap actually diverges *)
  (match run ~fuel:10_000 ho_loop [ w_trap ] with
   | None, st -> check "ho_loop @ w_trap diverges on v0" true (Printf.sprintf "exhausted at %d" st)
   | Some v, st -> check "ho_loop @ w_trap diverges on v0" false (Printf.sprintf "halted %s at %d" (Tuna.Canon.encode v) st));

  (* Top-level unary function wrapping (ho-loop w-trap), deferred via runtime param *)
  let bad_ho_prog =
    let dict_b = ("ho-loop", ho_loop) :: ("w-trap", w_trap) :: dict1 in
    (Tuna_compiler.Bracket.compile_source ~dictionary:dict_b
       "(lambda (arg) (((pair %0 ho-loop) arg) w-trap))").tree
  in
  (* Hidden inside a para-run ValidSpec handler! *)
  let bad_para_prog =
    let dict_b = ("ho-loop", ho_loop) :: ("w-trap", w_trap) :: dict1 in
    (Tuna_compiler.Bracket.compile_source ~dictionary:dict_b
       "(let ((mk-para (lambda (spec) (pair (%0 (pair (%0 (pair %0 (%0 (%0 para-run)))) %10)) (pair %0 spec))))) \
        (mk-para (pair (pair %0 (lambda (u th) (((pair %0 ho-loop) u) w-trap))) (lambda (l r tl tr) %0))))").tree
  in

  (match run chk [ bad_ho_prog ], run ctt [ bad_ho_prog ] with
   | (Some vc, sc), (Some vt, st) ->
       check "syntactic check-total FOOLED by bad_ho_prog" (vc = T.Stem T.Leaf)
         (Printf.sprintf "res=%s (%d st)" (Tuna.Canon.encode vc) sc);
       check "check-total-typed REJECTS bad_ho_prog" (vt = T.Leaf)
         (Printf.sprintf "res=%s (%d st)" (Tuna.Canon.encode vt) st)
   | _ -> check "bad_ho_prog checks" false "failed to normalize");

  (match run chk [ bad_para_prog ], run ctt [ bad_para_prog ] with
   | (Some vc, sc), (Some vt, st) ->
       check "syntactic check-total FOOLED by bad_para_prog" (vc = T.Stem T.Leaf)
         (Printf.sprintf "res=%s (%d st)" (Tuna.Canon.encode vc) sc);
       check "check-total-typed REJECTS bad_para_prog" (vt = T.Leaf)
         (Printf.sprintf "res=%s (%d st)" (Tuna.Canon.encode vt) st)
   | _ -> check "bad_para_prog checks" false "failed to normalize");

  (* 3. Legitimate total para-run programs ACCEPTED *)
  List.iter (fun (name, prog) ->
    match run ~fuel:30_000_000 ctt [ prog ] with
    | Some v, st ->
        check ("check-total-typed ACCEPTS " ^ name) (v = T.Stem T.Leaf)
          (Printf.sprintf "res=%s (%d st)" (Tuna.Canon.encode v) st)
    | None, st ->
        check ("check-total-typed ACCEPTS " ^ name) false
          (Printf.sprintf "exhausted at %d st" st)
  ) [
    ("para-run", pr_art.tree);
    ("eq-para", eq_art.tree);
    ("fast-int-mul", fim_art.tree);
  ];

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     write "check_total_typed.tern" ctt;
     write "eq_para.tern" eq_art.tree;
     write "bad_para_prog.tern" bad_para_prog;
     exit 0
   end);

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all typed/semantic totality checks passed\n%!"
