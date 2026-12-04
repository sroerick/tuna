(* Tuna_server.Outline: pure hierarchical outline ADT & structural-edit algebra,
   ported from Pricklypear's outline/lib.pp (pp/borge/notes.borg) onto Tuna.

   Stored as JSON envelope `{"format":"outline-v1","root":{...}}` inside
   Midden's content-addressed byte store (sha256:<hex>), and transparently
   converts plain markdown notes (# / ## / ### headings and - / * bullets)
   into foldable outline trees on first open. *)

module J = Yojson.Basic

type node = {
  id : string;
  title : string;
  body : string;
  todo : string; (* "" | "TODO" | "DONE" | "ARCHIVED" *)
  collapsed : bool;
  kids : node list;
}

let fresh_id () =
  let ic = open_in_bin "/dev/urandom" in
  let raw = really_input_string ic 5 in
  close_in ic;
  let b = Buffer.create 12 in
  Buffer.add_string b "n-";
  String.iter (fun c -> Buffer.add_string b (Printf.sprintf "%02x" (Char.code c))) raw;
  Buffer.contents b

let make ?(id = "") ?(body = "") ?(todo = "") ?(collapsed = false) ?(kids = [])
    title =
  let id = if id = "" then fresh_id () else id in
  { id; title; body; todo; collapsed; kids }

let empty ~title =
  { id = "root"; title; body = ""; todo = ""; collapsed = false; kids = [] }

(* -- JSON serialization ------------------------------------------------ *)

let rec node_to_json (n : node) : J.t =
  `Assoc
    [
      ("id", `String n.id);
      ("title", `String n.title);
      ("body", `String n.body);
      ("todo", `String n.todo);
      ("collapsed", `Bool n.collapsed);
      ("kids", `List (List.map node_to_json n.kids));
    ]

let rec node_of_json (j : J.t) : node option =
  match j with
  | `Assoc _ ->
      let str k d =
        match J.Util.member k j with `String s -> s | _ -> d
      in
      let bool k d =
        match J.Util.member k j with `Bool b -> b | _ -> d
      in
      let kids =
        match J.Util.member "kids" j with
        | `List xs -> List.filter_map node_of_json xs
        | _ -> []
      in
      let id = str "id" "" in
      Some
        {
          id = (if id = "" then fresh_id () else id);
          title = str "title" "";
          body = str "body" "";
          todo = str "todo" "";
          collapsed = bool "collapsed" false;
          kids;
        }
  | _ -> None

let encode_envelope (root : node) : string =
  J.to_string
    (`Assoc [ ("format", `String "outline-v1"); ("root", node_to_json root) ])

let decode_envelope (raw : string) : node option =
  let trimmed = String.trim raw in
  if trimmed = "" || trimmed.[0] <> '{' then None
  else
    try
      let j = J.from_string trimmed in
      match J.Util.member "format" j with
      | `String "outline-v1" -> node_of_json (J.Util.member "root" j)
      | _ -> None
    with _ -> None

(* -- Markdown -> Outline conversion (zero-friction migration) ---------- *)

let strip_cr s =
  let n = String.length s in
  if n > 0 && s.[n - 1] = '\r' then String.sub s 0 (n - 1) else s

let heading_level s =
  let n = String.length s in
  let rec count i =
    if i < n && s.[i] = '#' then count (i + 1) else i
  in
  let h = count 0 in
  if h >= 1 && h <= 6 && h < n && s.[h] = ' ' then
    Some (h, String.trim (String.sub s (h + 1) (n - h - 1)))
  else None

let bullet_info s =
  let n = String.length s in
  let rec spaces i = if i < n && s.[i] = ' ' then spaces (i + 1) else i in
  let ind = spaces 0 in
  if ind + 2 <= n && (s.[ind] = '-' || s.[ind] = '*') && s.[ind + 1] = ' ' then
    Some (ind / 2, String.trim (String.sub s (ind + 2) (n - ind - 2)))
  else None

let parse_todo_prefix text =
  let t = String.trim text in
  if String.length t >= 6 && String.sub t 0 6 = "[ ] " then
    ("TODO", String.trim (String.sub t 6 (String.length t - 6)))
  else if String.length t >= 4 && String.sub t 0 4 = "[ ] " then
    ("TODO", String.trim (String.sub t 4 (String.length t - 4)))
  else if String.length t >= 4 && (String.sub t 0 4 = "[x] " || String.sub t 0 4 = "[X] ") then
    ("DONE", String.trim (String.sub t 4 (String.length t - 4)))
  else if String.length t >= 5 && String.sub t 0 5 = "TODO " then
    ("TODO", String.trim (String.sub t 5 (String.length t - 5)))
  else if String.length t >= 5 && String.sub t 0 5 = "DONE " then
    ("DONE", String.trim (String.sub t 5 (String.length t - 5)))
  else ("", t)

(* Convert plain markdown into a hierarchical outline tree.
   Headings become branch nodes at depth = heading_level; bullets become
   child items under the current heading; prose lines attach to the active
   node's body. *)
let of_markdown ~title (md : string) : node =
  let lines = String.split_on_char '\n' md |> List.map strip_cr in
  let idx = ref 0 in
  let next_id () =
    incr idx;
    Printf.sprintf "n-%04d" !idx
  in
  (* Mutable builder tree for clean single-pass nesting *)
  let module M = struct
    type t = {
      id : string;
      title : string;
      mutable body_lines : string list;
      todo : string;
      mutable kids : t list;
    }

    let create ?(todo = "") id title =
      { id; title; body_lines = []; todo; kids = [] }

    let rec freeze (m : t) : node =
      let body =
        m.body_lines |> List.rev |> String.concat "\n" |> String.trim
      in
      {
        id = m.id;
        title = m.title;
        body;
        todo = m.todo;
        collapsed = false;
        kids = List.map freeze (List.rev m.kids);
      }
  end in
  let root = M.create "root" title in
  (* Stack of (depth, builder_node); root is at depth 0 *)
  let stack : (int * M.t) list ref = ref [ (0, root) ] in
  let in_code = ref false in
  let rec pop_to depth =
    match !stack with
    | (d, _) :: rest when d >= depth && rest <> [] ->
        stack := rest;
        pop_to depth
    | _ -> ()
  in
  let current () = snd (List.hd !stack) in
  List.iter
    (fun ln ->
      let trimmed = String.trim ln in
      if String.length trimmed >= 3 && String.sub trimmed 0 3 = "```" then (
        in_code := not !in_code;
        let cur = current () in
        cur.M.body_lines <- ln :: cur.M.body_lines)
      else if !in_code then (
        let cur = current () in
        cur.M.body_lines <- ln :: cur.M.body_lines)
      else
        match heading_level ln with
        | Some (lvl, htitle) ->
            let todo, clean_t = parse_todo_prefix htitle in
            let depth = max 1 lvl in
            pop_to depth;
            let parent = current () in
            let child = M.create ~todo (next_id ()) clean_t in
            parent.M.kids <- child :: parent.M.kids;
            stack := (depth, child) :: !stack
        | None -> (
            match bullet_info ln with
            | Some (bindent, btext) ->
                (* Bullets sit at base heading depth + 1 + indent *)
                let base_depth =
                  let rec find_h = function
                    | [] -> 0
                    | (d, _) :: _ when d < 10 -> d
                    | _ :: rest -> find_h rest
                  in
                  find_h !stack
                in
                let depth = 10 + base_depth + bindent in
                pop_to depth;
                let parent = current () in
                let todo, clean_t = parse_todo_prefix btext in
                let child = M.create ~todo (next_id ()) clean_t in
                parent.M.kids <- child :: parent.M.kids;
                stack := (depth, child) :: !stack
            | None ->
                if trimmed = "" then (
                  let cur = current () in
                  if cur.M.body_lines <> [] then
                    cur.M.body_lines <- "" :: cur.M.body_lines)
                else if trimmed = "---" then ()
                else (
                  (* Pop back to heading level if currently on a bullet and line is unindented prose *)
                  (if fst (List.hd !stack) >= 10 && not (String.length ln > 0 && ln.[0] = ' ') then
                     pop_to 10);
                  let cur = current () in
                  cur.M.body_lines <- ln :: cur.M.body_lines)))
    lines;
  M.freeze root

let decode_or_parse ~title (raw : string) : node =
  match decode_envelope raw with
  | Some r ->
      (* Keep root title aligned with note title *)
      { r with id = "root"; title = (if title <> "" then title else r.title) }
  | None ->
      if String.trim raw = "" then empty ~title
      else of_markdown ~title raw

(* -- Markdown export & text walk --------------------------------------- *)

let to_markdown (root : node) : string =
  let buf = Buffer.create 512 in
  let add s = Buffer.add_string buf s in
  let todo_prefix = function
    | "TODO" -> "TODO "
    | "DONE" -> "DONE "
    | "ARCHIVED" -> "[ARCHIVED] "
    | _ -> ""
  in
  if String.trim root.body <> "" then (
    add (String.trim root.body);
    add "\n\n");
  let rec render depth (n : node) =
    if n.kids <> [] && depth <= 3 then (
      add (String.make (depth + 1) '#');
      add " ";
      add (todo_prefix n.todo);
      add n.title;
      add "\n";
      if String.trim n.body <> "" then (
        add (String.trim n.body);
        add "\n\n");
      List.iter (render (depth + 1)) n.kids;
      add "\n")
    else (
      let indent = String.make (max 0 (depth - 1) * 2) ' ' in
      add indent;
      add "- ";
      add (todo_prefix n.todo);
      add n.title;
      add "\n";
      if String.trim n.body <> "" then (
        List.iter
          (fun ln ->
            add indent;
            add "  ";
            add ln;
            add "\n")
          (String.split_on_char '\n' (String.trim n.body)));
      List.iter (render (depth + 1)) n.kids)
  in
  List.iter (render 1) root.kids;
  String.trim (Buffer.contents buf)

let collect_text (root : node) : string =
  let buf = Buffer.create 512 in
  let rec go (n : node) =
    if n.title <> "" then (
      Buffer.add_string buf n.title;
      Buffer.add_char buf '\n');
    if n.body <> "" then (
      Buffer.add_string buf n.body;
      Buffer.add_char buf '\n');
    List.iter go n.kids
  in
  go root;
  Buffer.contents buf

let rec count_nodes (n : node) =
  1 + List.fold_left (fun acc k -> acc + count_nodes k) 0 n.kids

let open_todos (root : node) : node list =
  let rec go acc (n : node) =
    let acc = if n.todo = "TODO" then n :: acc else acc in
    List.fold_left go acc n.kids
  in
  List.rev (go [] root)

(* -- Pure tree surgery operations -------------------------------------- *)

let rec find ~id (n : node) : node option =
  if n.id = id then Some n
  else List.find_map (find ~id) n.kids

let rec map_node ~id f (n : node) : node =
  if n.id = id then f n
  else { n with kids = List.map (map_node ~id f) n.kids }

let add_child ~parent_id ~title ?(body = "") ?(todo = "") (root : node) :
    string * node =
  let nid = fresh_id () in
  let child = make ~id:nid ~body ~todo title in
  let updated =
    map_node ~id:parent_id
      (fun p -> { p with collapsed = false; kids = p.kids @ [ child ] })
      root
  in
  (nid, updated)

let add_sibling ~target_id ~title ?(body = "") ?(todo = "") (root : node) :
    string * node =
  if target_id = root.id then add_child ~parent_id:root.id ~title ~body ~todo root
  else
    let nid = fresh_id () in
    let sib = make ~id:nid ~body ~todo title in
    let rec insert_in_kids = function
      | [] -> []
      | k :: rest when k.id = target_id -> k :: sib :: rest
      | k :: rest -> { k with kids = insert_in_kids k.kids } :: insert_in_kids rest
    in
    (nid, { root with kids = insert_in_kids root.kids })

let update ~id ?title ?body (root : node) : node =
  map_node ~id
    (fun n ->
      {
        n with
        title = Option.value ~default:n.title title;
        body = Option.value ~default:n.body body;
      })
    root

let toggle_collapse ~id (root : node) : node =
  map_node ~id (fun n -> { n with collapsed = not n.collapsed }) root

let next_todo = function
  | "" -> "TODO"
  | "TODO" -> "DONE"
  | "DONE" -> ""
  | "ARCHIVED" -> "TODO"
  | _ -> "TODO"

let cycle_todo ~id (root : node) : node =
  map_node ~id (fun n -> { n with todo = next_todo n.todo }) root

let archive ~id (root : node) : node =
  if id = root.id then root
  else map_node ~id (fun n -> { n with todo = "ARCHIVED" }) root

let unarchive ~id (root : node) : node =
  map_node ~id
    (fun n -> { n with todo = (if n.todo = "ARCHIVED" then "" else n.todo) })
    root

let rec delete_in_kids ~id = function
  | [] -> []
  | k :: rest when k.id = id -> rest
  | k :: rest -> { k with kids = delete_in_kids ~id k.kids } :: delete_in_kids ~id rest

let delete ~id (root : node) : node =
  if id = root.id then root
  else { root with kids = delete_in_kids ~id root.kids }

let rec swap_up ~id = function
  | a :: b :: rest when b.id = id -> b :: a :: rest
  | a :: rest -> { a with kids = swap_up ~id a.kids } :: swap_up ~id rest
  | [] -> []

let move_up ~id (root : node) : node =
  if id = root.id then root else { root with kids = swap_up ~id root.kids }

let rec swap_down ~id = function
  | a :: b :: rest when a.id = id -> b :: a :: rest
  | a :: rest -> { a with kids = swap_down ~id a.kids } :: swap_down ~id rest
  | [] -> []

let move_down ~id (root : node) : node =
  if id = root.id then root else { root with kids = swap_down ~id root.kids }

(* Demote (indent): make `id` the last child of its immediately preceding sibling. *)
let rec demote_kids ~id = function
  | prev :: curr :: rest when curr.id = id ->
      { prev with collapsed = false; kids = prev.kids @ [ curr ] } :: rest
  | a :: rest -> { a with kids = demote_kids ~id a.kids } :: demote_kids ~id rest
  | [] -> []

let demote ~id (root : node) : node =
  if id = root.id then root else { root with kids = demote_kids ~id root.kids }

(* Promote (outdent): if `id` is a direct child of `parent` (where `parent` is
   a child in the current sibling list), remove `id` from `parent.kids` and
   insert `id` immediately after `parent`. *)
let rec extract_direct ~id = function
  | [] -> None
  | k :: rest when k.id = id -> Some (k, rest)
  | k :: rest -> (
      match extract_direct ~id rest with
      | None -> None
      | Some (found, rest') -> Some (found, k :: rest'))

let rec promote_kids ~id = function
  | [] -> []
  | parent :: rest -> (
      match extract_direct ~id parent.kids with
      | Some (lifted, remaining_kids) ->
          { parent with kids = remaining_kids } :: lifted :: rest
      | None ->
          { parent with kids = promote_kids ~id parent.kids }
          :: promote_kids ~id rest)

let promote ~id (root : node) : node =
  if id = root.id then root else { root with kids = promote_kids ~id root.kids }
