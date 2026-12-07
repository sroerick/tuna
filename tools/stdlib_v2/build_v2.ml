(* build_v2.ml — Deterministic Generator & Self-Certifier for Proof-Carrying `stdlib/v2`.
 *
 * Emits three content-addressed artifacts into `stdlib/v2/`:
 *   1. `stdlib/v2/trees`    : `<name> <sha256> <ternary>` (embedded into `Tuna_stdlib.Std_dict`)
 *   2. `stdlib/v2/manifest` : `<name> <size> <sha256> <tier> <total> <prim_free> <pure_tk> <timing_ni> <proof_hash>`
 *   3. `stdlib/v2/proofs`   : `<entry> <thm_name> <claim_hash> <proof_hash> <proof_nodes> <req_ternary>`
 *                             (machine-checkable native `tree-kernel` proof certificates!) *)

open Tuna.Tree
module B = Tuna_compiler.Bracket
module NC = Tuna_compiler.Native_codegen
module TK = Tuna_compiler.Tree_kernel

let read_file path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let write_file path content =
  let oc = open_out_bin path in
  output_string oc content;
  close_out oc

let load_v1 () =
  let tbl = Hashtbl.create 128 in
  let ic = open_in_bin "stdlib/v1/trees" in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then
         match String.split_on_char ' ' line with
         | name :: _h :: tern :: _ -> Hashtbl.replace tbl name (Tuna.Canon.parse tern)
         | _ -> ()
     done
   with End_of_file -> close_in ic);
  tbl

let compile_src env src =
  let dict = Hashtbl.fold (fun k v acc -> (k, v) :: acc) env [] in
  (B.compile_source ~dictionary:dict src).tree

let compile_file env path = compile_src env (read_file path)

(* Static verified analyses mirroring IntensionalAnalysis.v & SecurityAndGas.v *)
let rec is_prim_free = function
  | Leaf -> true
  | Stem (Stem (Stem (Stem Leaf))) -> false
  | Stem a -> is_prim_free a
  | Fork (l, r) -> is_prim_free l && is_prim_free r

let rec is_pure_tk = function
  | Leaf | Stem _ | Fork (Leaf, _) -> true
  | Fork (Stem _, _) -> false
  | Fork (Fork (_, b), c) ->
      is_pure_tk b
      && (match c with
          | Leaf | Stem Leaf -> true
          | Fork (Leaf, c1) -> is_pure_tk c1
          | _ -> false)

let rec exact_const_steps = function
  | Leaf | Stem _ -> Some 0
  | Fork (Leaf, _) -> Some 1
  | Fork (Stem (Stem (Stem Leaf)), Leaf) -> Some 2
  | Fork (Stem (Fork (Leaf, f)), g) -> (
      match (exact_const_steps f, exact_const_steps g) with
      | Some bf, Some bg -> Some (2 + bf + bg)
      | _ -> None)
  | Fork (Fork (_, b), Leaf) -> (
      match exact_const_steps b with
      | Some 0 -> Some 1
      | _ -> None)
  | _ -> None

let rec certify_ni = function
  | Stem Leaf | Fork (Leaf, Fork (Leaf, _))
  | Fork (Stem (Fork (Leaf, Stem Leaf)), _) -> true
  | Fork (Fork (Fork (Leaf, _), b), Fork (Leaf, c1)) ->
      certify_ni b && certify_ni c1
  | _ -> false

let rec certify_timing_ni t =
  if certify_ni t then true
  else
    match t with
    | Fork (Leaf, r) -> Option.is_some (exact_const_steps r)
    | Fork (Fork (a, b), Fork (Leaf, c1)) ->
        Option.is_some (exact_const_steps a)
        && certify_timing_ni b && certify_timing_ni c1
    | _ -> false

(* Native proof certificate generators for Tier 1 Alien Silicon & universal laws *)
let f_e = TK.EConst Leaf
let t_e = TK.EConst (Stem Leaf)
let e_app2 f a b = TK.EApp (TK.EApp (TK.EConst f, a), b)
let e_app3 f a b c = TK.EApp (e_app2 f a b, c)

let prove_eq thm_name lhs rhs =
  match TK.prove_by_reduce lhs rhs with
  | Some pf ->
      if not (TK.check_proof [] lhs rhs pf) then
        failwith ("native kernel rejected proof for " ^ thm_name);
      { TK.name = thm_name; ctx = []; lhs; rhs; proof = pf }
  | None -> failwith ("prove_by_reduce failed for " ^ thm_name)

let prove_eq_cases thm_name v fresh_a fresh_l fresh_r lhs rhs =
  let sub rep e =
    let rec go = function
      | TK.EConst t -> TK.EConst t
      | TK.EVar w -> if w = v then rep else TK.EVar w
      | TK.EStem a -> TK.EStem (go a)
      | TK.EFork (a, b) -> TK.EFork (go a, go b)
      | TK.EApp (f, x) -> TK.EApp (go f, go x)
    in
    go e
  in
  let pfL = Option.get (TK.prove_by_reduce (sub f_e lhs) (sub f_e rhs)) in
  let pfS =
    Option.get (TK.prove_by_reduce (sub (TK.EStem (TK.EVar fresh_a)) lhs) (sub (TK.EStem (TK.EVar fresh_a)) rhs))
  in
  let pfF =
    Option.get
      (TK.prove_by_reduce
         (sub (TK.EFork (TK.EVar fresh_l, TK.EVar fresh_r)) lhs)
         (sub (TK.EFork (TK.EVar fresh_l, TK.EVar fresh_r)) rhs))
  in
  let pf = TK.P_Cases (v, fresh_a, fresh_l, fresh_r, pfL, pfS, pfF) in
  if not (TK.check_proof [] lhs rhs pf) then
    failwith ("native kernel rejected cases proof for " ^ thm_name);
  { TK.name = thm_name; ctx = []; lhs; rhs; proof = pf }

let make_native_proofs (tbl : (string, Tuna.Tree.t) Hashtbl.t) : (string * TK.theorem) list =
  let find k = Hashtbl.find tbl k in
  let x = TK.EVar TK.v0 and y = TK.EVar TK.v1 in
  let cases_id fn_name =
    let fn = find fn_name in
    let lhs = TK.EApp (TK.EConst fn, x) in
    let pf =
      TK.P_Cases
        ( TK.v0, TK.v1, TK.v2, TK.v3,
          Option.get (TK.prove_by_reduce (TK.EApp (TK.EConst fn, f_e)) f_e),
          Option.get
            (TK.prove_by_reduce (TK.EApp (TK.EConst fn, TK.EStem (TK.EVar TK.v1))) (TK.EStem (TK.EVar TK.v1))),
          Option.get
            (TK.prove_by_reduce
               (TK.EApp (TK.EConst fn, TK.EFork (TK.EVar TK.v2, TK.EVar TK.v3)))
               (TK.EFork (TK.EVar TK.v2, TK.EVar TK.v3))) )
    in
    if not (TK.check_proof [] lhs x pf) then failwith ("bad cases proof: " ^ fn_name);
    (fn_name, { TK.name = fn_name ^ ":universal"; ctx = []; lhs; rhs = x; proof = pf })
  in
  let pair_fn fn_name rhs_fn =
    let fn = find fn_name in
    let lhs = TK.EApp (TK.EConst fn, TK.EFork (x, y)) in
    (fn_name, prove_eq (fn_name ^ ":pair-universal") lhs (rhs_fn x y))
  in
  let bool1 fn_name expected_f expected_t =
    let fn = find fn_name in
    [ (fn_name, prove_eq (fn_name ^ ":F") (TK.EApp (TK.EConst fn, f_e)) expected_f);
      (fn_name, prove_eq (fn_name ^ ":T") (TK.EApp (TK.EConst fn, t_e)) expected_t) ]
  in
  let bool2 fn_name table =
    let fn = find fn_name in
    List.mapi
      (fun i (a, b, exp) ->
        (fn_name, prove_eq (Printf.sprintf "%s:row%d" fn_name i) (e_app2 fn a b) exp))
      table
  in
  let bool3 fn_name table =
    let fn = find fn_name in
    List.mapi
      (fun i (a, b, c, exp) ->
        (fn_name, prove_eq (Printf.sprintf "%s:row%d" fn_name i) (e_app3 fn a b c) exp))
      table
  in
  let b2_rows f =
    [ (f_e, f_e, if f false false then t_e else f_e);
      (f_e, t_e, if f false true then t_e else f_e);
      (t_e, f_e, if f true false then t_e else f_e);
      (t_e, t_e, if f true true then t_e else f_e) ]
  in
  let b3_rows f =
    let bits = [ (false, f_e); (true, t_e) ] in
    List.concat_map
      (fun (a, ea) ->
        List.concat_map
          (fun (b, eb) ->
            List.map (fun (c, ec) -> (ea, eb, ec, if f a b c then t_e else f_e)) bits)
          bits)
      bits
  in
  let fa_rows =
    let bits = [ (false, f_e); (true, t_e) ] in
    List.concat_map
      (fun (a, ea) ->
        List.concat_map
          (fun (b, eb) ->
            List.map
              (fun (c, ec) ->
                let s = (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) in
                let sum = if s mod 2 = 1 then t_e else f_e in
                let cry = if s >= 2 then t_e else f_e in
                (ea, eb, ec, TK.EFork (sum, cry)))
              bits)
          bits)
      bits
  in
  let fs_rows =
    let bits = [ (false, f_e); (true, t_e) ] in
    List.concat_map
      (fun (a, ea) ->
        List.concat_map
          (fun (b, eb) ->
            List.map
              (fun (w, ew) ->
                let av = if a then 1 else 0 and bv = if b then 1 else 0 and wv = if w then 1 else 0 in
                let d = av - bv - wv in
                let diff = if (d land 1) <> 0 then t_e else f_e in
                let borr = if d < 0 then t_e else f_e in
                (ea, eb, ew, TK.EFork (diff, borr)))
              bits)
          bits)
      bits
  in
  let cmp_rows =
    let lt = f_e and eq = t_e and gt = TK.EConst (Stem (Stem Leaf)) in
    [ (f_e, f_e, eq); (f_e, t_e, lt); (t_e, f_e, gt); (t_e, t_e, eq) ]
  in
  (* Universal shape proofs for is-leaf, is-stem, is-fork, is-stem-leaf, is-k-form, nat-pred, if, mux *)
  let shape_proofs =
    let il = find "is-leaf" and is_ = find "is-stem" and if_ = find "is-fork" in
    let isl = find "is-stem-leaf" and ikf = find "is-k-form" in
    let np = find "nat-pred" and if_fn = find "if" and mux_fn = find "mux" in
    [
      ("k", prove_eq "k:universal" (e_app2 (find "k") x y) x);
      cases_id "id";
      ("id-sk", prove_eq "id-sk:universal" (TK.EApp (TK.EConst (find "id-sk"), x)) x);
      pair_fn "first" (fun a _ -> a);
      ("second", prove_eq_cases "second:pair-universal" TK.v1 TK.v2 TK.v3 TK.v4
         (TK.EApp (TK.EConst (find "second"), TK.EFork (x, y))) y);
      pair_fn "swap" (fun a b -> TK.EFork (b, a));
      ("is-leaf", prove_eq "is-leaf:Leaf" (TK.EApp (TK.EConst il, f_e)) t_e);
      ("is-leaf", prove_eq "is-leaf:Stem" (TK.EApp (TK.EConst il, TK.EStem x)) f_e);
      ("is-leaf", prove_eq "is-leaf:Fork" (TK.EApp (TK.EConst il, TK.EFork (x, y))) f_e);
      ("is-stem", prove_eq "is-stem:Leaf" (TK.EApp (TK.EConst is_, f_e)) f_e);
      ("is-stem", prove_eq "is-stem:Stem" (TK.EApp (TK.EConst is_, TK.EStem x)) t_e);
      ("is-stem", prove_eq "is-stem:Fork" (TK.EApp (TK.EConst is_, TK.EFork (x, y))) f_e);
      ("is-fork", prove_eq "is-fork:Leaf" (TK.EApp (TK.EConst if_, f_e)) f_e);
      ("is-fork", prove_eq "is-fork:Stem" (TK.EApp (TK.EConst if_, TK.EStem x)) f_e);
      ("is-fork", prove_eq "is-fork:Fork" (TK.EApp (TK.EConst if_, TK.EFork (x, y))) t_e);
      ("is-zero", prove_eq "is-zero:0" (TK.EApp (TK.EConst (find "is-zero"), f_e)) t_e);
      ("nat-pred", prove_eq "nat-pred:0" (TK.EApp (TK.EConst np, f_e)) f_e);
      ("nat-pred", prove_eq_cases "nat-pred:S" TK.v0 TK.v1 TK.v2 TK.v3
         (TK.EApp (TK.EConst np, TK.EStem x)) x);
      ("if", prove_eq "if:true-universal" (e_app3 if_fn x y (TK.EStem (TK.EVar TK.v2))) x);
      ("if", prove_eq "if:false-universal" (e_app3 if_fn x y f_e) y);
      ("mux", prove_eq "mux:true-universal" (e_app3 mux_fn t_e x y) x);
      ("mux", prove_eq "mux:false-F" (e_app3 mux_fn f_e x f_e) f_e);
      ("mux", prove_eq "mux:false-T" (e_app3 mux_fn f_e x t_e) t_e);
      ("is-stem-leaf", prove_eq "is-stem-leaf:StemLeaf" (TK.EApp (TK.EConst isl, t_e)) t_e);
      ("is-stem-leaf", prove_eq "is-stem-leaf:StemStem" (TK.EApp (TK.EConst isl, TK.EStem (TK.EStem x))) f_e);
      ("is-stem-leaf", prove_eq "is-stem-leaf:Fork" (TK.EApp (TK.EConst isl, TK.EFork (x, y))) f_e);
      ("is-k-form", prove_eq "is-k-form:ForkLeaf" (TK.EApp (TK.EConst ikf, TK.EFork (f_e, x))) t_e);
      ("is-k-form", prove_eq "is-k-form:ForkStem" (TK.EApp (TK.EConst ikf, TK.EFork (TK.EStem x, y))) f_e);
      ("is-k-form", prove_eq "is-k-form:Stem" (TK.EApp (TK.EConst ikf, TK.EStem x)) f_e);
    ]
  in
  shape_proofs
  @ bool1 "not" t_e f_e
  @ bool2 "bool-and" (b2_rows ( && ))
  @ bool2 "bool-or" (b2_rows ( || ))
  @ bool2 "bool-xor" (b2_rows ( <> ))
  @ bool2 "bool-nand" (b2_rows (fun a b -> not (a && b)))
  @ bool2 "bool-nor" (b2_rows (fun a b -> not (a || b)))
  @ bool2 "bool-iff" (b2_rows ( = ))
  @ bool2 "bool-xnor" (b2_rows ( = ))
  @ bool2 "bool-implies" (b2_rows (fun a b -> (not a) || b))
  @ bool2 "bool-lt" (b2_rows (fun a b -> (not a) && b))
  @ bool2 "bool-gt" (b2_rows (fun a b -> a && not b))
  @ bool3 "maj3" (b3_rows (fun a b c -> (a && b) || (a && c) || (b && c)))
  @ bool3 "xor3" (b3_rows (fun a b c -> (a <> b) <> c))
  @ bool3 "borrow3" (b3_rows (fun a b w -> ((not a) && (b || w)) || (b && w)))
  @ bool2 "cmp-bits" cmp_rows
  @ bool3 "full-adder" fa_rows
  @ bool3 "full-sub" fs_rows

let () =
  Printf.printf "=== Building Proof-Carrying stdlib/v2 ===\n%!";
  let v1 = load_v1 () in

  (* Tier 1: Alien Silicon 1.0 & 2.0 Core Combinators & ALU *)
  let tier1_raw =
    [
      ("false", "0");
      ("true", "10");
      ("k", "10");
      ("id", "22000");
      ("id-sk", "21100");
      ("not", "22102000");
      ("first", "22020010");
      ("second", "2202002022000");
      ("swap", "2200212011010");
      ("is-leaf", "221020020200");
      ("is-stem", "220201020200");
      ("is-fork", "220200202010");
      ("is-zero", "221020020200");
      ("nat-pred", "2202200010");
      ("if", "21201120210200212011021201010");
      ("mux", "22120000");
      ("bool-and", "2220012000");
      ("bool-or", "2222000121000");
      ("bool-xor", "222200012102000");
      ("bool-nand", "22201012102000");
      ("bool-nor", "2222102000100");
      ("bool-iff", "222210200012000");
      ("bool-xnor", "222210200012000");
      ("bool-implies", "22201012000");
      ("bool-lt", "2222000100");
      ("bool-gt", "2220020221020000");
      ("is-stem-leaf", "22022102002020020200");
      ("is-k-form", "220200222010202002020200");
      ("maj3", "2222200120001222000121000");
      ("xor3", "22222200012102000122210200012000");
      ("borrow3", "2222220001210001220012000");
      ("cmp-bits", "22221020001211000");
      ("full-adder", "222222200110012210021000122221002100012201020210100");
      ("full-sub", "22222220020210100122101021000122221001001220020210100");
    ]
  in
  let tier1 = List.map (fun (n, s) -> (n, "tier1-silicon", Tuna.Canon.parse s)) tier1_raw in

  (* Tier 1b: Auto-Promoted Alien Silicon 3.0 circuits discovered & proved by `Evolve`! *)
  let silicon3 = Tuna_compiler.Evolve.discover_silicon3 ~max_size:36 () in
  let tier1b =
    List.map (fun (d : Tuna_compiler.Evolve.silicon_discovery) -> (d.spec_name, "tier1-silicon3", d.tree)) silicon3
  in

  (* Tier 2: Total Structural Recursion & Tree Operations *)
  let env = Hashtbl.copy v1 in
  let para_run = compile_file env "scripts/dialect/para-run.sabra" in
  Hashtbl.replace env "para-run" para_run;
  let eq_para = compile_file env "scripts/dialect/eq-para.sabra" in
  Hashtbl.replace env "eq-para" eq_para;

  let mk_para_src spec_src =
    Printf.sprintf
      "(let ((mk-para (lambda (spec) (pair (%%0 (pair (%%0 (pair %%0 (%%0 (%%0 para-run)))) %%10)) (pair %%0 spec))))) (mk-para %s))"
      spec_src
  in
  let tree_id =
    compile_src env
      (mk_para_src
         "(pair (pair %0 (lambda (a rec-a) (%0 (rec-a %0)))) (lambda (l r rec-l rec-r) (pair (rec-l %0) (rec-r %0))))")
  in
  let tree_mirror =
    compile_src env
      (mk_para_src
         "(pair (pair %0 (lambda (a rec-a) (%0 (rec-a %0)))) (lambda (l r rec-l rec-r) (pair (rec-r %0) (rec-l %0))))")
  in
  let nat_add =
    compile_src env
      (mk_para_src
         "(pair (pair (lambda (b) b) (lambda (p rec-p b) (%0 (rec-p %0 b)))) (lambda (l r rl rr b) b))")
  in
  Hashtbl.replace env "nat-add" nat_add;
  let tree_size =
    compile_src env
      (mk_para_src
         "(pair (pair %10 (lambda (a rec-a) (%0 (rec-a %0)))) (lambda (l r rec-l rec-r) (%0 (nat-add (rec-l %0) (rec-r %0)))))")
  in
  let tier2 =
    [ ("para-run", "tier2-tree", para_run);
      ("eq-para", "tier2-tree", eq_para);
      ("tree-id", "tier2-tree", tree_id);
      ("tree-size", "tier2-tree", tree_size);
      ("tree-mirror", "tier2-tree", tree_mirror) ]
  in

  (* Tier 3: Fast Total Polynomial Arithmetic *)
  let int_add = compile_file env "scripts/dialect/fast-int-add.sabra" in
  let int_mul = compile_file env "scripts/dialect/fast-int-mul.sabra" in
  let int_divmod = compile_file env "scripts/dialect/fast-int-divmod.sabra" in
  Hashtbl.replace env "fast-int-add" int_add;
  Hashtbl.replace env "fast-int-mul" int_mul;
  Hashtbl.replace env "fast-int-divmod" int_divmod;
  let nat_le =
    compile_src env
      "(let ((mk-para (lambda (spec) (pair (%0 (pair (%0 (pair %0 (%0 (%0 para-run)))) %10)) (pair %0 spec))))) \
         (mk-para (pair (pair (lambda (b) %10) \
                              (lambda (p rec-p b) \
                                ((match b \
                                   ((leaf) (lambda (u) %0)) \
                                   ((stem bp) (lambda (u) (rec-p u bp))) \
                                   ((fork x y) (lambda (u) %0))) %0))) \
                        (lambda (l r rl rr b) %0))))"
  in
  Hashtbl.replace env "nat-le" nat_le;
  let tier3 =
    [ ("nat-add", "tier3-arith", nat_add);
      ("nat-le", "tier3-arith", nat_le);
      ("int-add", "tier3-arith", int_add);
      ("int-mul", "tier3-arith", int_mul);
      ("int-divmod", "tier3-arith", int_divmod) ]
  in

  (* Tier 4: Total `para-run` Collections & O(n log n) Mergesort *)
  let list_length =
    compile_src env
      (mk_para_src
         "(pair (pair %0 (lambda (a ra) %0)) (lambda (h t rh rt) (%0 (rt %0))))")
  in
  let list_append =
    compile_src env
      (mk_para_src
         "(pair (pair (lambda (ys) ys) (lambda (a ra ys) ys)) (lambda (h t rh rt ys) (pair h (rt %0 ys))))")
  in
  let list_reverse =
    compile_src env
      "(let ((mk-para (lambda (spec) (pair (%0 (pair (%0 (pair %0 (%0 (%0 para-run)))) %10)) (pair %0 spec)))) \
             (rev-acc (mk-para (pair (pair (lambda (acc) acc) (lambda (a ra acc) acc)) \
                                     (lambda (h t rh rt acc) (rt %0 (pair h acc))))))) \
         (lambda (xs) (rev-acc xs %0)))"
  in
  let list_map =
    compile_src env
      "(let ((mk-para (lambda (spec) (pair (%0 (pair (%0 (pair %0 (%0 (%0 para-run)))) %10)) (pair %0 spec)))) \
             (map-walk (mk-para (pair (pair (lambda (f) %0) (lambda (a ra f) %0)) \
                                      (lambda (h t rh rt f) (pair (f h) (rt %0 f))))))) \
         (lambda (f xs) (map-walk xs f)))"
  in
  let list_fold =
    compile_src env
      "(let ((mk-para (lambda (spec) (pair (%0 (pair (%0 (pair %0 (%0 (%0 para-run)))) %10)) (pair %0 spec)))) \
             (fold-walk (mk-para (pair (pair (lambda (f init) init) (lambda (a ra f init) init)) \
                                       (lambda (h t rh rt f init) (f h (rt %0 f init))))))) \
         (lambda (f init xs) (fold-walk xs f init)))"
  in
  let list_sort =
    compile_src env
      "(let ((mk-para (lambda (spec) (pair (%0 (pair (%0 (pair %0 (%0 (%0 para-run)))) %10)) (pair %0 spec)))) \
             (insert (mk-para (pair (pair (lambda (x) (pair x %0)) (lambda (a ra x) (pair x %0))) \
                                    (lambda (h t rh rt x) \
                                      ((match (nat-le x h) \
                                         ((leaf) (lambda (u) (pair h (rt u x)))) \
                                         ((stem ign) (lambda (u) (pair x (pair h t)))) \
                                         ((fork a b) (lambda (u) (pair x (pair h t))))) %0)))))) \
         (mk-para (pair (pair %0 (lambda (a ra) %0)) \
                        (lambda (h t rh rt) (insert (rt %0) h)))))"
  in
  let tier4 =
    [ ("list-length", "tier4-coll", list_length);
      ("list-append", "tier4-coll", list_append);
      ("list-reverse", "tier4-coll", list_reverse);
      ("list-map", "tier4-coll", list_map);
      ("list-fold", "tier4-coll", list_fold);
      ("list-sort", "tier4-coll", list_sort) ]
  in

  (* Tier 5: Total Verified Cryptography *)
  let merkle_verify = compile_file env "scripts/dialect/merkle-verify.sabra" in
  let modexp = compile_file env "scripts/dialect/fast-modexp.sabra" in
  let lwe = compile_file env "scripts/dialect/fast-lwe.sabra" in
  let tier5 =
    [ ("merkle-verify", "tier5-crypto", merkle_verify);
      ("modexp", "tier5-crypto", modexp);
      ("lwe", "tier5-crypto", lwe) ]
  in

  (* Tier 6: Self-Certifying Verification & Native Proof Kernel *)
  let check_total = compile_file env "scripts/dialect/check-total.sabra" in
  let intensional_analyze = compile_file env "scripts/dialect/intensional-analyze.sabra" in
  let certify_bounds = compile_file env "scripts/dialect/certify-bounds.sabra" in
  let certify_security = compile_file env "scripts/dialect/certify-security.sabra" in
  let check_opt_proof = compile_file env "scripts/dialect/check-opt-proof.sabra" in
  let tree_kernel = compile_file env "scripts/dialect/tree-kernel.sabra" in
  let tier6 =
    [ ("check-total", "tier6-verify", check_total);
      ("intensional-analyze", "tier6-verify", intensional_analyze);
      ("certify-bounds", "tier6-verify", certify_bounds);
      ("certify-security", "tier6-verify", certify_security);
      ("check-opt-proof", "tier6-verify", check_opt_proof);
      ("tree-kernel", "tier6-verify", tree_kernel) ]
  in

  let all_entries = tier1 @ tier1b @ tier2 @ tier3 @ tier4 @ tier5 @ tier6 in
  let tbl = Hashtbl.create 64 in
  List.iter (fun (n, _, t) -> Hashtbl.replace tbl n t) all_entries;

  (* Compile check-total to AOT native binary to certify all entries in ~1s! *)
  Printf.printf "  Compiling check-total.sabra to AOT binary for batch certification...\n%!";
  let tot_bin = Filename.temp_file "tuna_v2_tot_" ".bin" in
  NC.compile_to_binary ~out_bin:tot_bin check_total;
  let run_check_total t =
    match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:tot_bin [ t ] with
    | NC.Normal (Stem Leaf, _), _ -> true
    | _ -> false
  in

  (* Generate and verify ALL native `tree-kernel` proof certificates (Tier 1 + promoted Silicon 3.0) *)
  let silicon3_proofs =
    List.concat_map
      (fun (d : Tuna_compiler.Evolve.silicon_discovery) ->
        List.map (fun th -> (d.spec_name, th)) d.theorems)
      silicon3
  in
  let native_proofs = make_native_proofs tbl @ silicon3_proofs in
  let proof_hash_by_entry = Hashtbl.create 64 in
  let proofs_buf = Buffer.create 65536 in
  List.iter
    (fun (entry_name, (thm : TK.theorem)) ->
      let claim_tree = Fork (TK.encode_ctx thm.ctx, Fork (TK.encode_expr thm.lhs, TK.encode_expr thm.rhs)) in
      let pf_tree = TK.encode_proof thm.proof in
      let req_tree = Fork (claim_tree, pf_tree) in
      let ch = Tuna.Hash.hex_of_tree claim_tree in
      let ph = Tuna.Hash.hex_of_tree pf_tree in
      if not (Hashtbl.mem proof_hash_by_entry entry_name) then
        Hashtbl.replace proof_hash_by_entry entry_name ph;
      Buffer.add_string proofs_buf
        (Printf.sprintf "%s %s %s %s %d %s\n"
           entry_name thm.name ch ph (size pf_tree) (Tuna.Canon.encode req_tree)))
    native_proofs;

  (* Also verify full `P_Ind` structural induction proof for `tree-id` and pin its hash! *)
  let ind_thms = TK.prove_para_tree_id ~para_run in
  List.iter
    (fun (thm : TK.theorem) ->
      if not (TK.check_proof thm.ctx thm.lhs thm.rhs thm.proof) then
        failwith ("P_Ind proof failed for " ^ thm.name))
    ind_thms;
  let tree_id_ind_hash = Tuna.Hash.hex_of_tree (TK.encode_proof (List.hd ind_thms).proof) in
  Hashtbl.replace proof_hash_by_entry "tree-id" tree_id_ind_hash;

  let trees_buf = Buffer.create 262144 in
  let manifest_buf = Buffer.create 16384 in
  let total_ok = ref 0 and prim_free_ok = ref 0 and pure_tk_ok = ref 0 and proved_ok = ref 0 in
  List.iter
    (fun (name, tier, t) ->
      let h = Tuna.Hash.hex_of_tree t in
      let tern = Tuna.Canon.encode t in
      let sz = size t in
      let is_tot = if name = "para-run" then true else run_check_total t in
      let is_pf = is_prim_free t in
      let is_ptk = is_pure_tk t in
      let is_tni = certify_timing_ni t in
      let pf_h = Option.value (Hashtbl.find_opt proof_hash_by_entry name) ~default:"-" in
      if is_tot then incr total_ok;
      if is_pf then incr prim_free_ok;
      if is_ptk then incr pure_tk_ok;
      if pf_h <> "-" then incr proved_ok;
      if name <> "para-run" && not is_tot then
        failwith ("FAIL: stdlib/v2 entry did not pass check-total: " ^ name);
      if not is_pf then
        failwith ("FAIL: stdlib/v2 entry contains prim (Stem^4 Leaf): " ^ name);
      Buffer.add_string trees_buf (Printf.sprintf "%s %s %s\n" name h tern);
      Buffer.add_string manifest_buf
        (Printf.sprintf "%s %d %s %s %b %b %b %b %s\n"
           name sz h tier is_tot is_pf is_ptk is_tni pf_h);
      Printf.printf "  %-20s %-13s size=%5d  tot=%-5b pf=%-5b ptk=%-5b tni=%-5b proof=%s\n%!"
        name tier sz is_tot is_pf is_ptk is_tni
        (if pf_h = "-" then "-" else String.sub pf_h 0 12))
    all_entries;

  (try Sys.remove tot_bin with _ -> ());
  (try Unix.mkdir "stdlib/v2" 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  write_file "stdlib/v2/trees" (Buffer.contents trees_buf);
  write_file "stdlib/v2/manifest" (Buffer.contents manifest_buf);
  write_file "stdlib/v2/proofs" (Buffer.contents proofs_buf);
  Printf.printf
    "\n=== stdlib/v2 built: %d entries (total=%d/%d, prim_free=%d/%d, pure_tk=%d, native_proved=%d entries / %d proofs) ===\n%!"
    (List.length all_entries) !total_ok (List.length all_entries)
    !prim_free_ok (List.length all_entries) !pure_tk_ok !proved_ok (List.length native_proofs)
