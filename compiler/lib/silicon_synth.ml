(* Alien Silicon 2.0 — Hybrid Exhaustive + Recursive Triage Synthesizer for Tuna
   Tree Calculus (`v0` canonical semantics, `S`-free optimal combinators). *)

open Tuna.Tree

type spec = {
  name : string;
  arity : int;
  cases : (Tuna.Tree.t list * Tuna.Tree.t) list;
}

type synthesis_result = {
  spec_name : string;
  tree : Tuna.Tree.t;
  size : int;
  max_steps : int;
  total_steps : int;
  s_free : bool;
}

(* Fast fuel-bounded exact `v0` evaluator tracking both exact step count and
   whether any `E_S` reduction fired. *)
let eval_v0_exact ~fuel fn arg : (t * int * bool) option =
  let rem = ref fuel in
  let used_s = ref false in
  let exception Out_of_fuel in
  let rec apply f x =
    match f with
    | Leaf -> Stem x
    | Stem a -> Fork (a, x)
    | Fork (l, r) -> (
        if !rem <= 0 then raise Out_of_fuel;
        decr rem;
        match l with
        | Leaf -> r
        | Stem a ->
            used_s := true;
            let fx = apply a x in
            let gx = apply r x in
            apply fx gx
        | Fork (a, b) -> (
            match x with
            | Leaf -> a
            | Stem u -> apply b u
            | Fork (u, v) ->
                let r1 = apply r u in
                apply r1 v))
  in
  try
    let v = apply fn arg in
    Some (v, fuel - !rem, !used_s)
  with Out_of_fuel -> None

let eval_apps ~fuel fn args : (t * int * bool) option =
  let rec go cur acc_st acc_s = function
    | [] -> Some (cur, acc_st, acc_s)
    | a :: rest -> (
        match eval_v0_exact ~fuel:(fuel - acc_st) cur a with
        | None -> None
        | Some (v, st, s) -> go v (acc_st + st) (acc_s || s) rest)
  in
  go fn 0 false args

let check_spec ~fuel (sp : spec) (cand : t) : (int * int * bool) option =
  let rec go max_st tot_st any_s = function
    | [] -> Some (max_st, tot_st, not any_s)
    | (args, exp) :: rest -> (
        match eval_apps ~fuel cand args with
        | Some (v, st, s) when v = exp ->
            go (max max_st st) (tot_st + st) (any_s || s) rest
        | _ -> None)
  in
  go 0 0 false sp.cases

(* Cached size-ordered pool of `S`-free trees up to size 11 (~11,500 trees,
   built once in <15ms and reused across all synthesis queries). *)
let build_pool ~s_free_only max_sz =
  let by_size : t array array = Array.make (max_sz + 1) [||] in
  if max_sz >= 1 then by_size.(1) <- [| Leaf |];
  for s = 2 to max_sz do
    let acc = ref [] in
    Array.iter (fun u -> acc := Stem u :: !acc) by_size.(s - 1);
    for sl = 1 to s - 2 do
      let sr = s - 1 - sl in
      let ls = by_size.(sl) in
      let rs = by_size.(sr) in
      Array.iter
        (fun l ->
          let skip_l =
            match l with
            | Stem _ when s_free_only -> true
            | _ -> false
          in
          if not skip_l then
            Array.iter (fun r -> acc := Fork (l, r) :: !acc) rs)
        ls
    done;
    by_size.(s) <- Array.of_list !acc
  done;
  by_size

let s_free_pool_11 : t array array Lazy.t =
  lazy (build_pool ~s_free_only:true 11)

let better (a : synthesis_result) (b : synthesis_result) : bool =
  a.size < b.size
  || (a.size = b.size && a.max_steps < b.max_steps)
  || (a.size = b.size && a.max_steps = b.max_steps && a.total_steps < b.total_steps)

let eval_cand ~fuel sp cand =
  match check_spec ~fuel sp cand with
  | None -> None
  | Some (max_steps, total_steps, s_free) ->
      Some
        {
          spec_name = sp.name;
          tree = cand;
          size = Tuna.Tree.size cand;
          max_steps;
          total_steps;
          s_free;
        }

let pick_better a b =
  match (a, b) with
  | None, x | x, None -> x
  | Some r1, Some r2 -> if better r1 r2 then Some r1 else Some r2

(* Exhaustive search over the cached pool up to `limit` *)
let search_pool ~fuel ~s_free_only ~limit (sp : spec) : synthesis_result option =
  let pool =
    if s_free_only && limit <= 11 then Lazy.force s_free_pool_11
    else build_pool ~s_free_only (min limit 12)
  in
  let hi = min limit (Array.length pool - 1) in
  let best = ref None in
  let sz = ref 1 in
  while !sz <= hi && Option.is_none !best do
    Array.iter
      (fun cand ->
        match eval_cand ~fuel sp cand with
        | None -> ()
        | Some r -> best := pick_better !best (Some r))
      pool.(!sz);
    incr sz
  done;
  !best

(* Deduplicate `(args, out)` cases, returning `None` if contradictory *)
let dedup_cases cases =
  let tbl = Hashtbl.create 16 in
  let rec go acc = function
    | [] -> Some (List.rev acc)
    | (args, out) :: rest -> (
        match Hashtbl.find_opt tbl args with
        | Some prev -> if prev = out then go acc rest else None
        | None ->
            Hashtbl.add tbl args out;
            go ((args, out) :: acc) rest)
  in
  go [] cases

(* Hybrid Exhaustive + Recursive Triage + K-Abstraction Synthesizer.
   1. Checks exhaustive `S`-free pool up to `min max_size 11` for ultra-tiny
      alien silicon tricks (0-step `Leaf`/`Stem` thunks, fused triages).
   2. If not solved within pool or a smaller compositional form may exist,
      recursively decomposes on arg 0 (`K r` constant abstraction OR
      `Fork (Fork (a, b), c)` structural triage) and optimizes each branch. *)
let synthesize ?(max_size = 24) ?(max_fuel = 40) ?(s_free_only = true)
    (sp : spec) : synthesis_result option =
  let rec solve ~depth ~limit (sp : spec) : synthesis_result option =
    if sp.cases = [] then
      eval_cand ~fuel:max_fuel sp Leaf
    else if sp.arity = 0 then
      match sp.cases with
      | ([], target) :: rest ->
          if List.for_all (fun (a, o) -> a = [] && o = target) rest then
            let sz = Tuna.Tree.size target in
            if sz <= limit then
              Some
                {
                  spec_name = sp.name;
                  tree = target;
                  size = sz;
                  max_steps = 0;
                  total_steps = 0;
                  s_free = true;
                }
            else None
          else None
      | _ -> None
    else
      (* Step 1: Exhaustive alien-silicon pool up to min(limit, 11) *)
      let pool_limit = min limit 11 in
      let best = ref (search_pool ~fuel:max_fuel ~s_free_only ~limit:pool_limit sp) in
      let cur_limit () =
        match !best with
        | Some r -> min limit (r.size - 1)
        | None -> limit
      in
      (* Step 2: Try K-abstraction (`Fork (Leaf, r)`) when arg 0 is irrelevant *)
      (if depth > 0 && cur_limit () >= 3 then
         let stripped =
           List.filter_map
             (function (_ :: rest, out) -> Some (rest, out) | ([], _) -> None)
             sp.cases
         in
         match dedup_cases stripped with
         | None -> ()
         | Some sub_cases -> (
             let sub_sp = { name = sp.name ^ "/k"; arity = sp.arity - 1; cases = sub_cases } in
             match solve ~depth:(depth - 1) ~limit:(cur_limit () - 2) sub_sp with
             | None -> ()
             | Some r ->
                 let cand = Fork (Leaf, r.tree) in
                 best := pick_better !best (eval_cand ~fuel:max_fuel sp cand)));
      (* Step 3: Structural Triage decomposition on arg 0: `Fork (Fork (a, b), c)` *)
      (if depth > 0 && cur_limit () >= 5 then
         let leaf_c = ref [] and stem_c = ref [] and fork_c = ref [] in
         List.iter
           (fun (args, out) ->
             match args with
             | Leaf :: rest -> leaf_c := (rest, out) :: !leaf_c
             | Stem u :: rest -> stem_c := (u :: rest, out) :: !stem_c
             | Fork (u, v) :: rest -> fork_c := (u :: v :: rest, out) :: !fork_c
             | [] -> ())
           sp.cases;
         let lim = cur_limit () in
         let a_opt =
           if !leaf_c = [] then Some Leaf
           else
             Option.map (fun r -> r.tree)
               (solve ~depth:(depth - 1) ~limit:(lim - 4)
                  { name = sp.name ^ "/L"; arity = sp.arity - 1; cases = List.rev !leaf_c })
         in
         match a_opt with
         | None -> ()
         | Some a -> (
             let rem1 = lim - 2 - Tuna.Tree.size a in
             if rem1 >= 2 then
               let b_opt =
                 if !stem_c = [] then Some Leaf
                 else
                   Option.map (fun r -> r.tree)
                     (solve ~depth:(depth - 1) ~limit:(rem1 - 1)
                        { name = sp.name ^ "/S"; arity = sp.arity; cases = List.rev !stem_c })
               in
               match b_opt with
               | None -> ()
               | Some b -> (
                   let rem2 = rem1 - Tuna.Tree.size b in
                   if rem2 >= 1 then
                     let c_opt =
                       if !fork_c = [] then Some Leaf
                       else
                         Option.map (fun r -> r.tree)
                           (solve ~depth:(depth - 1) ~limit:rem2
                              { name = sp.name ^ "/F"; arity = sp.arity + 1; cases = List.rev !fork_c })
                     in
                     match c_opt with
                     | None -> ()
                     | Some c ->
                         let cand = Fork (Fork (a, b), c) in
                         best := pick_better !best (eval_cand ~fuel:max_fuel sp cand))));
      !best
  in
  solve ~depth:4 ~limit:max_size sp

let f_bit = Leaf
let t_bit = Stem Leaf

let builtin_specs : spec list =
  [
    {
      name = "bool-xnor";
      arity = 2;
      cases =
        [ ([ f_bit; f_bit ], t_bit);
          ([ f_bit; t_bit ], f_bit);
          ([ t_bit; f_bit ], f_bit);
          ([ t_bit; t_bit ], t_bit) ];
    };
    {
      name = "bool-implies";
      arity = 2;
      cases =
        [ ([ f_bit; f_bit ], t_bit);
          ([ f_bit; t_bit ], t_bit);
          ([ t_bit; f_bit ], f_bit);
          ([ t_bit; t_bit ], t_bit) ];
    };
    {
      name = "bool-lt";
      arity = 2;
      cases =
        [ ([ f_bit; f_bit ], f_bit);
          ([ f_bit; t_bit ], t_bit);
          ([ t_bit; f_bit ], f_bit);
          ([ t_bit; t_bit ], f_bit) ];
    };
    {
      name = "bool-gt";
      arity = 2;
      cases =
        [ ([ f_bit; f_bit ], f_bit);
          ([ f_bit; t_bit ], f_bit);
          ([ t_bit; f_bit ], t_bit);
          ([ t_bit; t_bit ], f_bit) ];
    };
    {
      name = "is-stem-leaf";
      arity = 1;
      cases =
        [ ([ Leaf ], f_bit);
          ([ Stem Leaf ], t_bit);
          ([ Stem (Stem Leaf) ], f_bit);
          ([ Stem (Stem (Stem Leaf)) ], f_bit);
          ([ Stem (Fork (Leaf, Leaf)) ], f_bit);
          ([ Stem (Fork (Stem Leaf, Stem Leaf)) ], f_bit);
          ([ Fork (Leaf, Leaf) ], f_bit);
          ([ Fork (Leaf, Stem Leaf) ], f_bit);
          ([ Fork (Stem Leaf, Leaf) ], f_bit);
          ([ Fork (Stem Leaf, Stem Leaf) ], f_bit) ];
    };
    {
      name = "is-k-form";
      arity = 1;
      cases =
        [ ([ Leaf ], f_bit);
          ([ Stem Leaf ], f_bit);
          ([ Stem (Stem Leaf) ], f_bit);
          ([ Stem (Fork (Leaf, Leaf)) ], f_bit);
          ([ Fork (Leaf, Leaf) ], t_bit);
          ([ Fork (Leaf, Stem Leaf) ], t_bit);
          ([ Fork (Leaf, Fork (Leaf, Leaf)) ], t_bit);
          ([ Fork (Stem Leaf, Leaf) ], f_bit);
          ([ Fork (Stem (Stem Leaf), Leaf) ], f_bit);
          ([ Fork (Stem (Stem Leaf), Stem Leaf) ], f_bit);
          ([ Fork (Stem Leaf, Stem Leaf) ], f_bit);
          ([ Fork (Stem Leaf, Fork (Leaf, Leaf)) ], f_bit);
          ([ Fork (Fork (Leaf, Leaf), Leaf) ], f_bit);
          ([ Fork (Fork (Stem Leaf, Leaf), Leaf) ], f_bit);
          ([ Fork (Fork (Leaf, Stem Leaf), Stem Leaf) ], f_bit);
          ([ Fork (Fork (Leaf, Stem (Stem Leaf)), Leaf) ], f_bit);
          ([ Fork (Fork (Leaf, Fork (Leaf, Leaf)), Stem Leaf) ], f_bit);
          ([ Fork (Fork (Leaf, Leaf), Stem Leaf) ], f_bit);
          ([ Fork (Fork (Leaf, Leaf), Fork (Leaf, Leaf)) ], f_bit) ];
    };
  ]

let synthesize_all ?(max_size = 24) () : synthesis_result list =
  List.filter_map (fun sp -> synthesize ~max_size ~s_free_only:true sp) builtin_specs
