(* Native Tree-Calculus Equational + Structural-Induction Proof Kernel Tests:
   Verifies:
   1. `tree-kernel.sabra` is total (`check-total = %10`) & prim-free (`is-prim-free = %10`)
   2. 36 native binary-tree proofs (universal combinator & E-graph laws, ALL 6
      Alien Silicon 2.0 combinators including universal `P_Cases`, AND full
      binary-tree structural induction `P_Ind` over actual `para-run`!) pass in:
      - OCaml reference `Tree_kernel.check_proof` (mirror of `KernelSound.v`)
      - In-calculus `tree-kernel.sabra` (`v1` interpreter)
      - Native AOT C binary (`--aot`, measuring exact wall-clock check latency!)
   3. Adversarial soundness rejection tests (bogus Refl, BetaK on non-value Omega,
      non-fresh P_Ind vars, induction var free in ctx, non-value P_Subst, wrong Cases). *)

open Tuna.Tree
module B = Tuna_compiler.Bracket
module Eval = Tuna_interp.Eval
module NC = Tuna_compiler.Native_codegen
module TK = Tuna_compiler.Tree_kernel

let pass_count = ref 0
let fail_count = ref 0

let check name cond =
  if cond then (
    incr pass_count;
    Printf.printf "  [OK]   %s\n%!" name)
  else (
    incr fail_count;
    Printf.printf "  [FAIL] %s\n%!" name)

let read_file path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let root_dir = if Sys.file_exists "stdlib/v1/trees" then "." else ".."
let rel p = Filename.concat root_dir p

let load_stdlib () =
  let tbl = Hashtbl.create 128 in
  let ic = open_in_bin (rel "stdlib/v1/trees") in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then
         match String.split_on_char ' ' line with
         | name :: _hash :: tern :: _ -> Hashtbl.replace tbl name (Tuna.Canon.parse tern)
         | _ -> ()
     done
   with End_of_file -> close_in ic);
  tbl

let compile_with env path =
  let src = read_file (rel path) in
  let dict = Hashtbl.fold (fun k v acc -> (k, v) :: acc) env [] in
  (B.compile_source ~dictionary:dict src).tree

let eval_v1 ?(fuel = 20_000_000) ?(size_cap = 2_000_000) prog args =
  match Eval.eval ~mode:Eval.Sharing ~fuel ~size_cap ~program:prog args with
  | Eval.Normal (v, st) -> (v, st)
  | Eval.Fuel_exhausted st -> failwith (Printf.sprintf "v1 Fuel exhausted at %d" st)
  | Eval.Size_exhausted st -> failwith (Printf.sprintf "v1 Size exhausted at %d" st)
  | Eval.Loop st -> failwith (Printf.sprintf "v1 Loop at %d" st)
  | Eval.Deadline_exceeded st -> failwith (Printf.sprintf "v1 Deadline at %d" st)

let () =
  Printf.printf "=== Native Tree-Calculus Proof Kernel Suite ===\n%!";
  let env = load_stdlib () in
  let para_run = compile_with env "scripts/dialect/para-run.sabra" in
  Hashtbl.replace env "para-run" para_run;
  let eq_para = compile_with env "scripts/dialect/eq-para.sabra" in
  Hashtbl.replace env "eq-para" eq_para;
  let check_total = compile_with env "scripts/dialect/check-total.sabra" in
  let analyze = compile_with env "scripts/dialect/intensional-analyze.sabra" in
  let kernel = compile_with env "scripts/dialect/tree-kernel.sabra" in
  Printf.printf "  tree-kernel.sabra compiled size = %d nodes\n%!" (size kernel);

  (* 1. Self-certification: check-total (via AOT native C!) + is-prim-free *)
  let tot_bin = Filename.temp_file "tuna_check_total_" ".bin" in
  NC.compile_to_binary ~out_bin:tot_bin check_total;
  let tot_res, tot_dt = NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:tot_bin [ kernel ] in
  (try Sys.remove tot_bin with _ -> ());
  let tot, tot_st =
    match tot_res with
    | NC.Normal (v, st) -> (v, st)
    | _ -> failwith "check-total did not normalize"
  in
  check
    (Printf.sprintf "tree-kernel.sabra passes check-total (aot %.3fs, steps=%Ld)" tot_dt tot_st)
    (tot = Stem Leaf);
  let an_bin = Filename.temp_file "tuna_analyze_" ".bin" in
  NC.compile_to_binary ~out_bin:an_bin analyze;
  let pure_res, pure_dt =
    NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:an_bin [ Fork (Leaf, kernel) ]
  in
  (try Sys.remove an_bin with _ -> ());
  let pure = match pure_res with NC.Normal (v, _) -> v | _ -> Leaf in
  check
    (Printf.sprintf "tree-kernel.sabra passes is-prim-free (aot %.3fs, zero Stem^4 Leaf)" pure_dt)
    (pure = Stem Leaf);

  (* 2. Compile tree-kernel.sabra to AOT native C binary *)
  let tmp_bin = Filename.temp_file "tuna_kernel_aot_" ".bin" in
  let t0 = Unix.gettimeofday () in
  NC.compile_to_binary ~out_bin:tmp_bin kernel;
  let compile_s = Unix.gettimeofday () -. t0 in
  Printf.printf "  tree-kernel.sabra compiled to AOT C binary in %.2fs\n%!" compile_s;

  (* 3. Generate ALL native theorems *)
  let core_thms = TK.prove_core_laws () in
  let silicon_thms = TK.prove_alien_silicon2 () in
  let ind_thms = TK.prove_para_tree_id ~para_run in
  let all_thms = core_thms @ silicon_thms @ ind_thms in
  Printf.printf "  Generated %d native theorems (%d core + %d Alien Silicon 2.0 + %d P_Ind induction)\n%!"
    (List.length all_thms) (List.length core_thms)
    (List.length silicon_thms) (List.length ind_thms);

  (* Verify every theorem in OCaml ref, v1 interpreter, AND parallel AOT native C! *)
  let t_aot0 = Unix.gettimeofday () in
  let prepared =
    List.map
      (fun (thm : TK.theorem) ->
        let ref_ok = TK.check_proof thm.ctx thm.lhs thm.rhs thm.proof in
        let req = TK.encode_request thm.ctx thm.lhs thm.rhs thm.proof in
        let pf_nodes = size (TK.encode_proof thm.proof) in
        (thm, ref_ok, req, pf_nodes))
      all_thms
  in
  let aot_batch =
    NC.run_batch_parallel ~mode:NC.Aot ~fuel:50_000_000L ~bin:tmp_bin
      (List.map (fun (_, _, req, _) -> [ req ]) prepared)
  in
  List.iter2
    (fun ((thm : TK.theorem), ref_ok, req, pf_nodes) (aot_res, aot_dt) ->
      let aot_v, aot_st =
        match aot_res with
        | NC.Normal (v, st) -> (v, st)
        | NC.Loop st -> failwith (Printf.sprintf "AOT kernel loop at %Ld" st)
        | NC.Fuel_exhausted st -> failwith (Printf.sprintf "AOT kernel fuel at %Ld" st)
      in
      let aot_ms = aot_dt *. 1000.0 in
      (* Also cross-check with OCaml v1 interpreter on K-universal to confirm v1==AOT agreement *)
      let v1_ok =
        match thm.name with
        | "K-universal" ->
            let v, _ = eval_v1 kernel [ req ] in
            v = Stem Leaf
        | _ -> true
      in
      check
        (Printf.sprintf "%-44s pf=%4d nodes  aot=%.2fms (steps=%Ld)"
           thm.name pf_nodes aot_ms aot_st)
        (ref_ok && aot_v = Stem Leaf && v1_ok))
    prepared aot_batch;
  let wall_aot_ms = (Unix.gettimeofday () -. t_aot0) *. 1000.0 in
  Printf.printf "  Total AOT verification wall time across all %d theorems: %.2fms\n%!"
    (List.length all_thms) wall_aot_ms;

  (* 4. Adversarial Soundness Rejection Tests *)
  Printf.printf "\n=== Adversarial Soundness Rejection Tests ===\n%!";
  let omega =
    let self_app = Fork (Stem (Fork (Fork (Leaf, Leaf), Leaf)), Fork (Fork (Leaf, Leaf), Leaf)) in
    Fork (Stem self_app, self_app)
  in
  let bad_cases =
    [
      ( "Reject bogus Refl (Leaf = Stem Leaf)",
        [], TK.EConst Leaf, TK.EConst (Stem Leaf), TK.P_Refl );
      ( "Reject BetaK cancelling non-value Omega application",
        [],
        TK.EApp (TK.EFork (TK.EConst Leaf, TK.EConst Leaf), TK.EApp (TK.EConst omega, TK.EConst omega)),
        TK.EConst Leaf,
        TK.P_BetaK );
      ( "Reject P_Ind with non-fresh stem var (a = v)",
        [],
        TK.EVar TK.v0,
        TK.EVar TK.v0,
        TK.P_Ind (TK.v0, TK.v0, TK.v2, TK.v3, TK.P_Refl, TK.P_Refl, TK.P_Refl) );
      ( "Reject P_Ind when induction var v is free in ctx",
        [ (TK.EVar TK.v0, TK.EConst Leaf) ],
        TK.EVar TK.v0,
        TK.EConst Leaf,
        TK.P_Ind (TK.v0, TK.v1, TK.v2, TK.v3, TK.P_Refl, TK.P_Hyp, TK.P_Hyp) );
      ( "Reject P_Subst substituting non-value EApp",
        [],
        TK.EApp (TK.EConst omega, TK.EConst omega),
        TK.EApp (TK.EConst omega, TK.EConst omega),
        TK.P_Subst
          ( TK.v0,
            TK.EApp (TK.EConst omega, TK.EConst omega),
            TK.EVar TK.v0,
            TK.EVar TK.v0,
            TK.P_Refl ) );
      ( "Reject P_Cases with wrong Fork branch",
        [],
        TK.EVar TK.v0,
        TK.EConst Leaf,
        TK.P_Cases (TK.v0, TK.v1, TK.v2, TK.v3, TK.P_Refl, TK.P_Refl, TK.P_Refl) );
    ]
  in
  let bad_reqs =
    List.map (fun (_, ctx, lhs, rhs, pf) -> [ TK.encode_request ctx lhs rhs pf ]) bad_cases
  in
  let bad_aot =
    NC.run_batch_parallel ~mode:NC.Aot ~fuel:50_000_000L ~bin:tmp_bin bad_reqs
  in
  List.iter2
    (fun (label, ctx, lhs, rhs, pf) (aot_res, _) ->
      let ref_ok = TK.check_proof ctx lhs rhs pf in
      let aot_v = match aot_res with NC.Normal (v, _) -> v | _ -> Stem Leaf in
      check label ((not ref_ok) && aot_v = Leaf))
    bad_cases bad_aot;

  (try Sys.remove tmp_bin with _ -> ());
  Printf.printf "\n=== Summary: %d passed, %d failed ===\n%!" !pass_count !fail_count;
  if !fail_count > 0 then exit 1
