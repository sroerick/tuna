
val sub : int -> int -> int

type tree =
| Leaf
| Stem of tree
| Fork of tree * tree

val eval_table : int -> int -> tree -> tree -> (tree * int) option

val eval_fuel : int -> tree -> tree -> (tree * int) option

val eval_apps_fuel : int -> tree -> tree list -> (tree * int) option

val eval_steps : int -> tree -> tree list -> (tree * int) option
