(* superopt_sweep.ml — Exhaustive Tree-Calculus Superoptimizer over all
   binary trees up to size MAX_SIZE (Motzkin enumeration), searching for
   strictly smaller OR strictly faster (exact v0 step count) alien trees
   matching tuna's stdlib/v1/trees and bracket.ml combinators! *)

module F = Tuna_interp.Flat
module T = Tuna.Tree

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let eval ?(fuel = 200) prog args =
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:200_000 ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> Some (v, F.steps m)
  | _ -> None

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

(* Generate all binary trees of sizes 1 .. max_size *)
let gen_trees max_size =
  let buckets = Array.make (max_size + 1) [||] in
  buckets.(1) <- [| T.Leaf |];
  for s = 2 to max_size do
    let acc = ref [] in
    (* Stem of size s-1 *)
    Array.iter (fun u -> acc := T.Stem u :: !acc) buckets.(s - 1);
    (* Fork of a + b = s - 1 *)
    for a = 1 to s - 2 do
      let b = s - 1 - a in
      let ls = buckets.(a) and rs = buckets.(b) in
      Array.iter (fun l ->
        Array.iter (fun r -> acc := T.Fork (l, r) :: !acc) rs
      ) ls
    done;
    buckets.(s) <- Array.of_list (List.rev !acc)
  done;
  buckets

type target = {
  name : string;
  baseline : T.t;
  cases : (T.t list * T.t) list; (* (args, expected) *)
  mutable best_size : (T.t * int * int) option;  (* tree, size, total_steps *)
  mutable best_fast : (T.t * int * int) option;  (* tree, size, total_steps *)
}

let eval_total tree cases =
  let rec loop acc = function
    | [] -> Some acc
    | (args, expected) :: rest ->
        match eval ~fuel:120 tree args with
        | Some (v, st) when v = expected -> loop (acc + st) rest
        | _ -> None
  in
  loop 0 cases

let () =
  let max_size =
    if Array.length Sys.argv >= 2 then int_of_string Sys.argv.(1) else 11
  in
  let stdlib = load_stdlib () in
  let get name = List.assoc name stdlib in

  let t_f = T.Leaf in
  let t_t = T.Stem T.Leaf in
  (* Distinct sentinel trees (Leaf, Stem, Fork, nested) to prevent accidental aliasing! *)
  let s_a = T.Stem (T.Stem T.Leaf) in
  let s_b = T.Fork (T.Leaf, T.Stem T.Leaf) in
  let s_c = T.Fork (T.Stem T.Leaf, T.Fork (T.Leaf, T.Leaf)) in
  let s_d = T.Stem (T.Fork (T.Stem T.Leaf, T.Leaf)) in
  let s_e = T.Fork (T.Fork (T.Leaf, T.Leaf), T.Stem T.Leaf) in

  let all_samples = [ t_f; t_t; s_a; s_b; s_c; s_d; s_e ] in

  let make_target_from_baseline name baseline arg_lists =
    let cases =
      List.map (fun args ->
        match eval ~fuel:5000 baseline args with
        | Some (v, _) -> (args, v)
        | None -> failwith ("baseline failed on " ^ name)
      ) arg_lists
    in
    { name; baseline; cases; best_size = None; best_fast = None }
  in

  let id_base = Tuna.Canon.parse "21100" in
  let self_apply = T.Fork (T.Stem id_base, id_base) in
  let bool_pairs = [ [t_f; t_f]; [t_f; t_t]; [t_t; t_f]; [t_t; t_t] ] in
  let if_triples = [
    [s_a; s_b; t_f]; [s_a; s_b; t_t];
    [s_c; s_d; t_f]; [s_c; s_d; t_t];
    [t_f; t_t; t_f]; [t_f; t_t; t_t];
  ] in
  (* Include Fork(self_apply, self_apply) so no candidate can cheat by evaluating (u @ v)! *)
  let swap_pairs = [
    [T.Fork (s_a, s_b)]; [T.Fork (t_f, s_c)]; [T.Fork (s_d, t_t)];
    [T.Fork (s_c, s_e)]; [T.Fork (self_apply, self_apply)];
  ] in
  let all_samples_safe = all_samples @ [ T.Fork (self_apply, self_apply) ] in
  let swap_base =
    (Tuna_compiler.Bracket.compile_source ~dictionary:stdlib
       "(lambda (p) (pair (second p) (first p)))").tree
  in
  let b_comp_base =
    (Tuna_compiler.Bracket.compile_source ~dictionary:stdlib
       "(lambda (f g x) (f (g x)))").tree
  in
  let c_flip_base =
    (Tuna_compiler.Bracket.compile_source ~dictionary:stdlib
       "(lambda (f x y) (f y x))").tree
  in

  let targets = [
    make_target_from_baseline "I (bracket.ml)" id_base (List.map (fun x -> [x]) all_samples);
    make_target_from_baseline "not (bool)" (get "not") [ [t_f]; [t_t] ];
    make_target_from_baseline "not (all trees)" (get "not") (List.map (fun x -> [x]) all_samples);
    make_target_from_baseline "is-leaf" (get "is-leaf") (List.map (fun x -> [x]) all_samples);
    make_target_from_baseline "is-stem" (get "is-stem") (List.map (fun x -> [x]) all_samples);
    make_target_from_baseline "is-fork" (get "is-fork") (List.map (fun x -> [x]) all_samples);
    make_target_from_baseline "bool-and" (get "bool-and") bool_pairs;
    make_target_from_baseline "bool-or" (get "bool-or") bool_pairs;
    make_target_from_baseline "bool-xor" (get "bool-xor") bool_pairs;
    make_target_from_baseline "if (t e cond)" (get "if") if_triples;
    make_target_from_baseline "first (pairs)" (get "first") swap_pairs;
    make_target_from_baseline "first (all trees)" (get "first") (List.map (fun x -> [x]) all_samples_safe);
    make_target_from_baseline "second (pairs)" (get "second") swap_pairs;
    make_target_from_baseline "second (all trees)" (get "second") (List.map (fun x -> [x]) all_samples_safe);
    make_target_from_baseline "nat-pred (all)" (get "nat-pred") (List.map (fun x -> [x]) all_samples_safe);
    make_target_from_baseline "swap (pairs)" swap_base swap_pairs;
    make_target_from_baseline "B (compose)" b_comp_base [
      [T.Leaf; T.Leaf; s_a];
      [T.Stem s_a; T.Leaf; s_b];
      [get "not"; get "is-leaf"; t_f];
      [get "not"; get "is-leaf"; t_t];
      [get "first"; T.Stem s_a; s_b];
    ];
    make_target_from_baseline "C (flip)" c_flip_base [
      [T.Leaf; s_a; s_b];
      [T.Stem s_a; s_b; s_c];
      [get "first"; s_a; T.Fork (s_b, s_c)];
    ];
  ] in

  let buckets = gen_trees max_size in
  let total_trees = ref 0 in
  for s = 1 to max_size do
    total_trees := !total_trees + Array.length buckets.(s)
  done;
  Printf.printf "Sweeping ALL %d binary trees of sizes 1..%d against %d targets...\n\n%!"
    !total_trees max_size (List.length targets);

  for s = 1 to max_size do
    let arr = buckets.(s) in
    for i = 0 to Array.length arr - 1 do
      let t = arr.(i) in
      List.iter (fun tgt ->
        match eval_total t tgt.cases with
        | None -> ()
        | Some steps ->
            (match tgt.best_size with
             | None -> tgt.best_size <- Some (t, s, steps)
             | Some (_, bs, bst) when s < bs || (s = bs && steps < bst) ->
                 tgt.best_size <- Some (t, s, steps)
             | _ -> ());
            (match tgt.best_fast with
             | None -> tgt.best_fast <- Some (t, s, steps)
             | Some (_, bs, bst) when steps < bst || (steps = bst && s < bs) ->
                 tgt.best_fast <- Some (t, s, steps)
             | _ -> ())
      ) targets
    done
  done;

  Printf.printf "%-20s | %-18s | %-28s | %-28s\n"
    "TARGET" "STDLIB (sz / st)" "SMALLEST FOUND (sz / st)" "FASTEST FOUND (sz / st)";
  Printf.printf "%s\n" (String.make 104 '-');
  List.iter (fun tgt ->
    let b_sz = T.size tgt.baseline in
    let b_st = match eval_total tgt.baseline tgt.cases with Some x -> x | None -> -1 in
    let fmt = function
      | None -> "(none <= " ^ string_of_int max_size ^ ")"
      | Some (t, s, st) ->
          let tag =
            if s < b_sz && st < b_st then " **BOTH!**"
            else if s < b_sz then " *SMALLER*"
            else if st < b_st then " *FASTER*"
            else ""
          in
          Printf.sprintf "%s (%d/%d)%s" (Tuna.Canon.encode t) s st tag
    in
    Printf.printf "%-20s | %3d nodes / %3d st | %-28s | %-28s\n%!"
      tgt.name b_sz b_st (fmt tgt.best_size) (fmt tgt.best_fast)
  ) targets;

  (* Regression assertions: verify the 7 strict improvements proved in proofs/Superopt.v *)
  if max_size >= 13 then begin
    let must name exp_tern =
      let tgt = List.find (fun t -> t.name = name) targets in
      match tgt.best_fast with
      | Some (t, _, _) when Tuna.Canon.encode t = exp_tern -> ()
      | Some (t, s, st) ->
          failwith (Printf.sprintf "superopt %s: expected %s, got %s (%d/%d)"
                      name exp_tern (Tuna.Canon.encode t) s st)
      | None -> failwith ("superopt " ^ name ^ ": no match found")
    in
    must "I (bracket.ml)"     "22000";
    must "bool-and"           "2220012000";
    must "bool-or"            "2222000121000";
    must "second (all trees)" "2202002022000";
    must "nat-pred (all)"     "2202200010";
    must "swap (pairs)"       "2200212011010";

    (* End-to-end verification of `Tuna_compiler.Superopt.optimize_with_stats` *)
    let check_opt label prog args =
      let opt_prog, st = Tuna_compiler.Superopt.optimize_with_stats prog in
      let v1, s1 = match eval ~fuel:500_000 prog args with Some x -> x | None -> failwith ("orig " ^ label) in
      let v2, s2 = match eval ~fuel:500_000 opt_prog args with Some x -> x | None -> failwith ("opt " ^ label) in
      if v1 <> v2 then failwith ("Superopt MISMATCH on " ^ label);
      if s2 >= s1 then failwith (Printf.sprintf "Superopt did not speed up %s (%d -> %d)" label s1 s2);
      Printf.printf "  [SUPEROPT] %-18s nodes %4d -> %4d | steps %6d -> %6d (id=%d and=%d or=%d xor=%d if=%d sec=%d pred=%d)\n%!"
        label st.nodes_before st.nodes_after s1 s2
        st.id_rewrites st.and_rewrites st.or_rewrites st.xor_rewrites st.if_rewrites st.second_rewrites st.nat_pred_rewrites
    in
    Printf.printf "\nVerifying Tuna_compiler.Superopt pass on real programs:\n%!";
    check_opt "I @ big" id_base [ s_c ];
    check_opt "bool-and (T, T)" (get "bool-and") [ t_t; t_t ];
    check_opt "bool-or (T, F)" (get "bool-or") [ t_t; t_f ];
    check_opt "bool-xor (T, T)" (get "bool-xor") [ t_t; t_t ];
    check_opt "if (a, b, true)" (get "if") [ s_a; s_b; t_t ];
    check_opt "second (a, b)" (get "second") [ T.Fork (s_a, s_b) ];
    check_opt "nat-pred 2" (get "nat-pred") [ s_a ];
    check_opt "nat-sum @ 3" (get "nat-sum") [ T.Stem (T.Stem (T.Stem T.Leaf)) ];
    check_opt "int-add (1, 1)" (get "int-add") [ get "int-one"; get "int-one" ];
    let read_file p =
      let ic = open_in_bin p in
      let s = really_input_string ic (in_channel_length ic) in
      close_in ic; s
    in
    let pr = (Tuna_compiler.Bracket.compile_source ~dictionary:stdlib (read_file "../scripts/dialect/para-run.sabra")).tree in
    let dict1 = ("para-run", pr) :: stdlib in
    let bs = (Tuna_compiler.Bracket.compile_source ~dictionary:dict1 (read_file "../scripts/dialect/bubblesort.sabra")).tree in
    let ms = (Tuna_compiler.Bracket.compile_source ~dictionary:dict1 (read_file "../scripts/dialect/mergesort.sabra")).tree in
    let rec peano n = if n <= 0 then T.Leaf else T.Stem (peano (n - 1)) in
    let mk_list xs = List.fold_right (fun n acc -> T.Fork (peano n, acc)) xs T.Leaf in
    check_opt "bubblesort [4..1]" bs [ mk_list [4; 3; 2; 1] ];
    check_opt "mergesort  [4..1]" ms [ mk_list [4; 3; 2; 1] ];

    Printf.printf "\nall 6 Rocq-verified superoptimizer shortcuts + Tuna_compiler.Superopt pass confirmed\n%!"
  end
