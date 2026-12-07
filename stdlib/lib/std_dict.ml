(* Tuna_stdlib.Std_dict: the frozen stdlib v1 (and proof-carrying stdlib v2)
   as the reader's dictionary (borg/local.borg L1).  Offline front ends pass
   [dictionary ()] (v1, default) or [dictionary_v2 ()] (v2, certified total
   Alien-Silicon + crypto + proof-kernel stdlib) to Sexp.parse /
   Bracket.compile_source. *)

let rows = Std_trees.rows
let rows_v2 = Std_trees_v2.rows

type v2_entry = Std_manifest_v2.entry = {
  name : string;
  size : int;
  hash : string;
  tier : string;
  total : bool;
  prim_free : bool;
  pure_tk : bool;
  timing_ni : bool;
  proof_hash : string;
}

let manifest_v2 = Std_manifest_v2.entries

let parse_row (name, _hash, ternary) =
  match Tuna.Canon.of_string ternary with
  | Ok t -> (name, t)
  | Error (off, msg) ->
      failwith
        (Printf.sprintf "stdlib row %s: bad ternary at %d: %s" name off msg)

let dict = lazy (List.map parse_row rows)
let dictionary () = Lazy.force dict

let dict_v2 = lazy (List.map parse_row rows_v2)
let dictionary_v2 () = Lazy.force dict_v2
