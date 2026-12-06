
(** val sub : int -> int -> int **)

let rec sub = fun n m -> Stdlib.max 0 (n-m)

type tree =
| Leaf
| Stem of tree
| Fork of tree * tree

(** val eval_table : int -> int -> tree -> tree -> (tree * int) option **)

let rec eval_table bound fuel fn arg =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ ->
    match fn with
    | Leaf -> Some ((Stem arg), fuel)
    | Stem a -> Some ((Fork (a, arg)), fuel)
    | Fork (_, _) -> None)
    (fun b ->
    match fn with
    | Leaf -> Some ((Stem arg), fuel)
    | Stem a -> Some ((Fork (a, arg)), fuel)
    | Fork (lhs, rhs) ->
      ((fun fO fS n -> if n=0 then fO () else fS (n-1))
         (fun _ -> None)
         (fun rem ->
         let rec0 = eval_table b in
         (match lhs with
          | Leaf -> Some (rhs, rem)
          | Stem a ->
            (match rec0 rem a arg with
             | Some p ->
               let (vl, rem1) = p in
               (match rec0 rem1 rhs arg with
                | Some p0 -> let (vr, rem2) = p0 in rec0 rem2 vl vr
                | None -> None)
             | None -> None)
          | Fork (a, b0) ->
            (match arg with
             | Leaf -> Some (a, rem)
             | Stem u -> rec0 rem b0 u
             | Fork (u, v) ->
               (match rec0 rem rhs u with
                | Some p -> let (vl, rem1) = p in rec0 rem1 vl v
                | None -> None))))
         fuel))
    bound

(** val eval_fuel : int -> tree -> tree -> (tree * int) option **)

let eval_fuel fuel fn arg =
  eval_table fuel fuel fn arg

(** val eval_apps_fuel : int -> tree -> tree list -> (tree * int) option **)

let rec eval_apps_fuel fuel prog = function
| [] -> Some (prog, fuel)
| a :: rest ->
  (match eval_fuel fuel prog a with
   | Some p -> let (p1, rem) = p in eval_apps_fuel rem p1 rest
   | None -> None)

(** val eval_steps : int -> tree -> tree list -> (tree * int) option **)

let eval_steps fuel prog args =
  match eval_apps_fuel fuel prog args with
  | Some p -> let (val0, rem) = p in Some (val0, (sub fuel rem))
  | None -> None
