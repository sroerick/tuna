(* Tuna_server.Pages.Notes: Tuna Notes v0 — rim-only OCaml over
   Midden-backed Sabra programs (notes-list, notes-get, notes-put,
   notes-del, notes-links-of, notes-link-put, notes-link-del).

   Every read and write runs inside a Sabra program calling
   `midden/{get,put,delete,query}` with per-request structurally-scoped
   grants (scope_schema = "note" or "note_link"), revoked at request end.
   Both the browser UI (/notes) and the Bearer JSON API (/api/notes) share
   the exact same Midden-backed Sabra operations. *)

open Tuna_store.Direct
module Tree = Tuna.Tree
module S = Tuna_store.Store
module MC = Tuna_codec.Midden_codec
module L = Layout
module J = Yojson.Basic

let note_schema = "note"
let link_schema = "note_link"
let page_size = 24
let run_fuel = 10_000_000
let run_size_cap = 200_000

(* -- pure helpers (slug normalization, [[wiki-links]], rendering) ------ *)

let normalize_slug s =
  let s = String.lowercase_ascii (String.trim s) in
  let buf = Buffer.create (String.length s) in
  let prev_dash = ref true in
  String.iter
    (fun c ->
      match c with
      | 'a' .. 'z' | '0' .. '9' | '_' ->
          Buffer.add_char buf c;
          prev_dash := false
      | '-' | ' ' | '/' | '.' ->
          if not !prev_dash then (
            Buffer.add_char buf '-';
            prev_dash := true)
      | _ -> ())
    s;
  let out = Buffer.contents buf in
  let len = String.length out in
  let rec trim_end n =
    if n > 0 && out.[n - 1] = '-' then trim_end (n - 1) else n
  in
  String.sub out 0 (trim_end len)

let normalize_folder s =
  let f = normalize_slug s in
  if f = "" then "general" else f

let note_entity_id slug =
  Midden.Entity_id.of_key ~namespace:"note" (normalize_slug slug)

let link_entity_id ~from_slug ~to_slug =
  Midden.Entity_id.of_key ~namespace:"note_link"
    (normalize_slug from_slug ^ "\x00" ^ normalize_slug to_slug)

let today_daily_slug () =
  let tm = Unix.gmtime (Unix.time ()) in
  Printf.sprintf "daily-%04d-%02d-%02d"
    (tm.Unix.tm_year + 1900) (tm.Unix.tm_mon + 1) tm.Unix.tm_mday

let iso_of_epoch (t : int64) =
  let tm = Unix.gmtime (Int64.to_float t) in
  Printf.sprintf "%04d-%02d-%02dT%02d:%02d:%02dZ"
    (tm.Unix.tm_year + 1900) (tm.Unix.tm_mon + 1) tm.Unix.tm_mday
    tm.Unix.tm_hour tm.Unix.tm_min tm.Unix.tm_sec

(* Parse all [[slug]] or [[slug|label]] tokens in body; returns deduplicated
   normalized target slugs in order of appearance. *)
let extract_wikilinks (body : string) : string list =
  let len = String.length body in
  let seen = Hashtbl.create 16 in
  let acc = ref [] in
  let rec scan i =
    if i + 3 >= len then List.rev !acc
    else if body.[i] = '[' && body.[i + 1] = '[' then
      let rec find_close j =
        if j + 1 >= len then None
        else if body.[j] = ']' && body.[j + 1] = ']' then Some j
        else if body.[j] = '\n' || body.[j] = '[' then None
        else find_close (j + 1)
      in
      match find_close (i + 2) with
      | None -> scan (i + 2)
      | Some close ->
          let inner = String.sub body (i + 2) (close - (i + 2)) in
          let raw_target =
            match String.index_opt inner '|' with
            | Some pipe -> String.sub inner 0 pipe
            | None -> inner
          in
          let slug = normalize_slug raw_target in
          if slug <> "" && not (Hashtbl.mem seen slug) then (
            Hashtbl.add seen slug ();
            acc := slug :: !acc);
          scan (close + 2)
    else scan (i + 1)
  in
  scan 0

(* Render note body to safe HTML with clickable [[slug]] / [[slug|label]]
   wiki-links and basic markdown headings/bullets. *)
let render_inline_html (line : string) : string =
  let len = String.length line in
  let buf = Buffer.create (len + 32) in
  let rec go i =
    if i >= len then Buffer.contents buf
    else if i + 3 < len && line.[i] = '[' && line.[i + 1] = '[' then
      let rec find_close j =
        if j + 1 >= len then None
        else if line.[j] = ']' && line.[j + 1] = ']' then Some j
        else if line.[j] = '[' then None
        else find_close (j + 1)
      in
      match find_close (i + 2) with
      | None ->
          Buffer.add_string buf "[[";
          go (i + 2)
      | Some close ->
          let inner = String.sub line (i + 2) (close - (i + 2)) in
          let raw_target, label =
            match String.index_opt inner '|' with
            | Some pipe ->
                ( String.sub inner 0 pipe,
                  String.sub inner (pipe + 1) (String.length inner - pipe - 1) )
            | None -> (inner, inner)
          in
          let slug = normalize_slug raw_target in
          if slug = "" then
            Buffer.add_string buf (L.esc (String.sub line i (close + 2 - i)))
          else
            Buffer.add_string buf
              (Printf.sprintf {|<a class="wikilink" href="/notes/%s">[[%s]]</a>|}
                 (L.esc slug) (L.esc (String.trim label)));
          go (close + 2)
    else (
      Buffer.add_string buf (L.esc (String.make 1 line.[i]));
      go (i + 1))
  in
  go 0

let render_body_html (body : string) : string =
  let lines = String.split_on_char '\n' body in
  let render_line ln =
    let s =
      if String.length ln > 0 && ln.[String.length ln - 1] = '\r' then
        String.sub ln 0 (String.length ln - 1)
      else ln
    in
    if String.length s >= 4 && String.sub s 0 4 = "### " then
      Printf.sprintf "<h4>%s</h4>"
        (render_inline_html (String.sub s 4 (String.length s - 4)))
    else if String.length s >= 3 && String.sub s 0 3 = "## " then
      Printf.sprintf "<h3>%s</h3>"
        (render_inline_html (String.sub s 3 (String.length s - 3)))
    else if String.length s >= 2 && String.sub s 0 2 = "# " then
      Printf.sprintf "<h2>%s</h2>"
        (render_inline_html (String.sub s 2 (String.length s - 2)))
    else if String.length s >= 2 && (String.sub s 0 2 = "- " || String.sub s 0 2 = "* ") then
      Printf.sprintf "<div>&bull; %s</div>"
        (render_inline_html (String.sub s 2 (String.length s - 2)))
    else if String.trim s = "" then "<div style=\"height:.6rem\"></div>"
    else Printf.sprintf "<div>%s</div>" (render_inline_html s)
  in
  String.concat "\n" (List.map render_line lines)

(* -- result-tree decoding (draw only) ---------------------------------- *)

let rec nat_of = function
  | Tree.Leaf -> Some 0
  | Tree.Stem t -> Option.map succ (nat_of t)
  | Tree.Fork _ -> None

let tagged_fields (recd : Tree.t) : (int * Tree.t) list =
  let rec go acc = function
    | Tree.Fork (Tree.Fork (k, Tree.Fork (v, Tree.Leaf)), rest) -> (
        match nat_of k with
        | Some tag -> go ((tag, v) :: acc) rest
        | None -> go acc rest)
    | _ -> List.rev acc
  in
  go [] recd

let str_of_tag fields tag ~default =
  match List.assoc_opt tag fields with
  | Some v -> Option.value (Tuna.Cstr.decode v) ~default
  | None -> default

let int64_of_tag fields tag ~default =
  match List.assoc_opt tag fields with
  | Some v -> Option.value (MC.int64_of_tree v) ~default
  | None -> default

type note_item = {
  slug : string;
  title : string;
  folder : string;
  who : string;
  updated : int64;
  body : string;
  head : string;
}

type folder_count = {
  folder : string;
  count : int64;
}

type backlink_item = {
  from_slug : string;
  from_title : string;
  to_slug : string;
  updated : int64;
}

(* note_index columns (1..6):
   1=entity, 2=slug, 3=title, 4=folder, 5=who, 6=updated
   note_folders columns (1..2):
   1=folder, 2=count *)
let list_of_tree t =
  match t with
  | Tree.Fork (rows_t, folders_t) ->
      let rows =
        Prims.list_of_tree rows_t
        |> List.filter_map (fun rt ->
               let fs = tagged_fields rt in
               let slug = str_of_tag fs 2 ~default:"" in
               if slug = "" then None
               else
                 Some
                   {
                     slug;
                     title = str_of_tag fs 3 ~default:slug;
                     folder = str_of_tag fs 4 ~default:"general";
                     who = str_of_tag fs 5 ~default:"?";
                     updated = int64_of_tag fs 6 ~default:0L;
                     body = "";
                     head = "";
                   })
      in
      let folders =
        Prims.list_of_tree folders_t
        |> List.filter_map (fun ft ->
               let fs = tagged_fields ft in
               let folder = str_of_tag fs 1 ~default:"" in
               let count = int64_of_tag fs 2 ~default:0L in
               if folder = "" then None else Some { folder; count })
      in
      Some (rows, folders)
  | _ -> None

(* note_backlinks columns (1..5):
   1=entity, 2=to-slug, 3=from-slug, 4=from-title, 5=updated *)
let backlinks_of_tree t =
  Prims.list_of_tree t
  |> List.filter_map (fun rt ->
         let fs = tagged_fields rt in
         let to_slug = str_of_tag fs 2 ~default:"" in
         let from_slug = str_of_tag fs 3 ~default:"" in
         if from_slug = "" || to_slug = "" then None
         else
           Some
             {
               to_slug;
               from_slug;
               from_title = str_of_tag fs 4 ~default:from_slug;
               updated = int64_of_tag fs 5 ~default:0L;
             })

(* midden/get "note" returns Leaf or Fork(head, doc) where doc tags are
   alphabetical schema order: 1=body, 2=folder, 3=slug, 4=title, 5=updated, 6=who *)
let note_of_get_tree t =
  match t with
  | Tree.Leaf -> Ok None
  | Tree.Fork (head_t, doc_t) -> (
      match Tuna.Cstr.decode head_t with
      | None -> Error "note head was not a string tree"
      | Some head ->
          let fs = tagged_fields doc_t in
          let slug = str_of_tag fs 3 ~default:"" in
          Ok
            (Some
               {
                 head;
                 body = str_of_tag fs 1 ~default:"";
                 folder = str_of_tag fs 2 ~default:"general";
                 slug;
                 title = str_of_tag fs 4 ~default:slug;
                 updated = int64_of_tag fs 5 ~default:0L;
                 who = str_of_tag fs 6 ~default:"?";
               }))
  | _ -> Error "unexpected note get tree shape"

let get_of_tree t =
  match t with
  | Tree.Fork (note_t, bl_t) -> (
      match note_of_get_tree note_t with
      | Error e -> Error e
      | Ok note_opt -> Ok (note_opt, backlinks_of_tree bl_t))
  | _ -> Error "unexpected notes-get result shape"

(* -- rim run (narrow structural Midden grants, revoked after request) -- *)

let tree_str s = Tuna.Cstr.encode s

let mint_run pool ~caller_id ~name ~inputs ~(grants : (string * string) list) :
    (S.run * S.journal list, string) result =
  let rec mints acc = function
    | [] -> return (List.rev acc)
    | (prim, schema) :: rest ->
        S.mint_grant pool ~prim ~args_attenuation:"null"
          ~scope_schema:(Some schema) ~scope_namespace:(Some "local")
          ~caller:caller_id ~minted_by:(Some caller_id) ()
        >>= fun g -> mints (g.S.g_id :: acc) rest
  in
  mints [] grants >>= fun gids ->
  Notes_seed.program_hash pool ~name >>= function
  | Error m ->
      List.iter (S.revoke_grant pool) gids;
      return (Error m)
  | Ok ph ->
      let r =
        Run.execute_run pool ~caller:caller_id ~program_hash:ph
          ~input_trees:inputs ~grant_ids:gids ~fuel:run_fuel
          ~size_cap:run_size_cap ()
      in
      List.iter (S.revoke_grant pool) gids;
      match r with
      | Ok x -> return (Ok x)
      | Error (_, m) -> return (Error m)

let first_journal_error (journal : S.journal list) : string option =
  List.find_map (fun j -> j.S.j_error) journal

let contains_ci ~needle haystack =
  let n = String.lowercase_ascii needle in
  let h = String.lowercase_ascii haystack in
  let nlen = String.length n and hlen = String.length h in
  let rec loop i =
    if i + nlen > hlen then false
    else if String.sub h i nlen = n then true
    else loop (i + 1)
  in
  nlen = 0 || loop 0

let parse_run_result (row : S.run) (journal : S.journal list) :
    (Tree.t, [ `Conflict of string | `Error of string ]) result =
  match first_journal_error journal with
  | Some err ->
      if contains_ci ~needle:"conflict" err then Error (`Conflict err)
      else Error (`Error err)
  | None -> (
      match row.S.r_status with
      | S.Run_status.Normal -> (
          match row.S.r_result_ternary with
          | None -> Error (`Error "run produced no result")
          | Some tern -> (
              match Tuna.Canon.of_string tern with
              | Error (off, msg) ->
                  Error
                    (`Error
                       (Printf.sprintf "result unparseable at %d: %s" off msg))
              | Ok t -> Ok t))
      | st ->
          Error
            (`Error
               (Printf.sprintf "run %s ended %s" row.S.r_id
                  (S.Run_status.to_string st))))

(* -- CAS body storage (out-of-band Midden byte_values, <= 1 MiB) ------- *)

let body_ref_prefix = "sha256:"

let is_hex_64 s =
  String.length s = 64
  &&
  let ok = ref true in
  String.iter
    (fun c ->
      match c with
      | '0' .. '9' | 'a' .. 'f' -> ()
      | _ -> ok := false)
    s;
  !ok

let store_body_ref pool (body : string) : (string, string) result =
  let cap = S.value_max_bytes () in
  if String.length body > cap then
    Error
      (Printf.sprintf "note body of %d bytes exceeds the cap of %d bytes"
         (String.length body) cap)
  else
    let hash = S.byte_hash body in
    S.byte_value_put pool ~hash ~bytes:body;
    Ok (body_ref_prefix ^ hash)

let resolve_body pool (raw : string) : string =
  let plen = String.length body_ref_prefix in
  if String.length raw = plen + 64 && String.sub raw 0 plen = body_ref_prefix
  then
    let h = String.sub raw plen 64 in
    if is_hex_64 h then
      match S.byte_value_fetch pool h with Some b -> b | None -> raw
    else raw
  else raw

(* -- core Midden/Sabra note operations (shared by UI + JSON API) ------- *)

let list_notes pool ~caller_id ?(folder = "") ?(offset = 0) () =
  let filter_arg =
    let f = normalize_slug folder in
    if f = "" then "" else "folder=" ^ f
  in
  let cursor_arg = if offset <= 0 then "" else string_of_int offset in
  mint_run pool ~caller_id ~name:"notes-list"
    ~inputs:[ tree_str filter_arg; tree_str cursor_arg; tree_str "100" ]
    ~grants:[ ("midden/query", note_schema) ]
  >>= function
  | Error m -> return (Error m)
  | Ok (row, journal) -> (
      match parse_run_result row journal with
      | Error (`Conflict m | `Error m) -> return (Error m)
      | Ok t -> (
          match list_of_tree t with
          | None -> return (Error "notes-list answered a wrong shape")
          | Some (rows, folders) -> return (Ok (row, rows, folders))))

let get_note pool ~caller_id ~slug =
  let slug = normalize_slug slug in
  if slug = "" then return (Error "slug is required")
  else
    let entity = note_entity_id slug in
    let bl_filter = "to-slug=" ^ slug in
    mint_run pool ~caller_id ~name:"notes-get"
      ~inputs:[ tree_str entity; tree_str bl_filter ]
      ~grants:
        [ ("midden/get", note_schema); ("midden/query", link_schema) ]
    >>= function
    | Error m -> return (Error m)
    | Ok (row, journal) -> (
        match parse_run_result row journal with
        | Error (`Conflict m | `Error m) -> return (Error m)
        | Ok t -> (
            match get_of_tree t with
            | Error m -> return (Error m)
            | Ok (note_opt, backlinks) ->
                let resolved =
                  Option.map
                    (fun (n : note_item) ->
                      { n with body = resolve_body pool n.body })
                    note_opt
                in
                return (Ok (row, resolved, backlinks))))

let sync_links pool ~caller_id ~from_slug ~from_title ~new_targets ~now =
  let from_slug = normalize_slug from_slug in
  let from_filter = "from-slug=" ^ from_slug in
  mint_run pool ~caller_id ~name:"notes-links-of"
    ~inputs:[ tree_str from_filter ]
    ~grants:[ ("midden/query", link_schema) ]
  >>= function
  | Error _ -> return ()
  | Ok (row, journal) -> (
      match parse_run_result row journal with
      | Error _ -> return ()
      | Ok t ->
          let existing = backlinks_of_tree t in
          let old_targets = List.map (fun b -> b.to_slug) existing in
          let desired =
            List.filter (fun s -> s <> "" && s <> from_slug) new_targets
          in
          (* Delete links that are no longer referenced, or whose title changed *)
          let to_del =
            List.filter
              (fun b ->
                (not (List.mem b.to_slug desired))
                || b.from_title <> from_title)
              existing
          in
          List.iter
            (fun b ->
              let eid = link_entity_id ~from_slug ~to_slug:b.to_slug in
              ignore
                (mint_run pool ~caller_id ~name:"notes-link-del"
                   ~inputs:[ tree_str eid ]
                   ~grants:
                     [
                       ("midden/get", link_schema);
                       ("midden/delete", link_schema);
                     ]))
            to_del;
          let remaining =
            List.filter
              (fun s ->
                not (List.exists (fun b -> b.to_slug = s) to_del))
              old_targets
          in
          let to_add =
            List.filter (fun s -> not (List.mem s remaining)) desired
          in
          let now_t = MC.int64_to_tree now in
          List.iter
            (fun to_slug ->
              let eid = link_entity_id ~from_slug ~to_slug in
              ignore
                (mint_run pool ~caller_id ~name:"notes-link-put"
                   ~inputs:
                     [
                       tree_str eid;
                       tree_str "";
                       tree_str from_slug;
                       tree_str from_title;
                       tree_str to_slug;
                       now_t;
                     ]
                   ~grants:[ ("midden/put", link_schema) ]))
            to_add;
          return ())

let save_note pool ~caller_id ~caller_name ~slug ~title ?(folder = "general")
    ~body ?(prev_head = "") () :
    (S.run * string * string list, [ `Bad_input of string | `Conflict of string | `Error of string ]) result =
  let slug = normalize_slug slug in
  let title = String.trim title in
  let folder = normalize_folder folder in
  if slug = "" then return (Error (`Bad_input "a valid slug is required"))
  else if title = "" then return (Error (`Bad_input "a title is required"))
  else
    match store_body_ref pool body with
    | Error m -> return (Error (`Bad_input m))
    | Ok body_ref ->
        let entity = note_entity_id slug in
        let now = Int64.of_float (Unix.time ()) in
        let now_t = MC.int64_to_tree now in
        mint_run pool ~caller_id ~name:"notes-put"
          ~inputs:
            [
              tree_str entity;
              tree_str (String.trim prev_head);
              tree_str body_ref;
              tree_str folder;
              tree_str slug;
              tree_str title;
              now_t;
              tree_str caller_name;
            ]
          ~grants:[ ("midden/put", note_schema) ]
        >>= function
        | Error m -> return (Error (`Error m))
        | Ok (row, journal) -> (
            match parse_run_result row journal with
            | Error (`Conflict m) -> return (Error (`Conflict m))
            | Error (`Error m) -> return (Error (`Error m))
            | Ok res_t -> (
                match Tuna.Cstr.decode res_t with
                | None -> return (Error (`Error "notes-put returned non-string head"))
                | Some new_head ->
                    let links = extract_wikilinks body in
                    sync_links pool ~caller_id ~from_slug:slug ~from_title:title
                      ~new_targets:links ~now
                    >>= fun () -> return (Ok (row, new_head, links))))

let capture_note pool ~caller_id ~caller_name ?(target_slug = "inbox") ~text () =
  let text = String.trim text in
  if text = "" then return (Error (`Bad_input "capture text is required"))
  else
    let slug =
      let s = normalize_slug target_slug in
      if s = "" then "inbox" else s
    in
    get_note pool ~caller_id ~slug >>= function
    | Error m -> return (Error (`Error m))
    | Ok (_, existing_opt, _) ->
        let stamp = iso_of_epoch (Int64.of_float (Unix.time ())) in
        let entry = Printf.sprintf "- [%s] (%s) %s" stamp caller_name text in
        let title, folder, body, prev_head =
          match existing_opt with
          | None ->
              let t =
                if slug = "inbox" then "Inbox"
                else if String.length slug >= 6 && String.sub slug 0 6 = "daily-"
                then "Daily " ^ String.sub slug 6 (String.length slug - 6)
                else slug
              in
              let f =
                if slug = "inbox" then "inbox"
                else if String.length slug >= 6 && String.sub slug 0 6 = "daily-"
                then "daily"
                else "general"
              in
              (t, f, entry, "")
          | Some n ->
              let b =
                if String.trim n.body = "" then entry
                else n.body ^ "\n" ^ entry
              in
              (n.title, n.folder, b, n.head)
        in
        save_note pool ~caller_id ~caller_name ~slug ~title ~folder ~body
          ~prev_head ()
        >>= function
        | Ok (row, new_head, links) -> return (Ok (slug, row, new_head, links))
        | Error e -> return (Error e)

let delete_note pool ~caller_id ~slug =
  let slug = normalize_slug slug in
  if slug = "" then return (Error "invalid slug")
  else
    let entity = note_entity_id slug in
    mint_run pool ~caller_id ~name:"notes-del" ~inputs:[ tree_str entity ]
      ~grants:[ ("midden/get", note_schema); ("midden/delete", note_schema) ]
    >>= function
    | Error m -> return (Error m)
    | Ok (row, journal) -> (
        match parse_run_result row journal with
        | Error (`Conflict m | `Error m) -> return (Error m)
        | Ok _ ->
            sync_links pool ~caller_id ~from_slug:slug ~from_title:""
              ~new_targets:[] ~now:(Int64.of_float (Unix.time ()))
            >>= fun () -> return (Ok row))

(* -- HTML handlers (/notes) -------------------------------------------- *)

let banner pool req =
  match Web.query req "run" with
  | None | Some "" -> ""
  | Some run_id -> (
      S.fetch_run_resolved pool run_id >>= function
      | None -> {|<p class="err">no such run</p>|}
      | Some (_, row) ->
          let denials = row.S.r_denial_count in
          let verdict =
            match row.S.r_verify_status with Some v -> v | None -> "unverified"
          in
          let cls =
            match verdict with "verified" -> "ok" | "unverified" -> "" | _ -> "warn"
          in
          Printf.sprintf
            {|<p class="muted">last change: run %s %s (%d denial%s)</p>|}
            (L.link_run run_id) (L.badge cls verdict) denials
            (if denials = 1 then "" else "s"))

let view_index pool user req =
  let folder = Option.value ~default:"" (Web.query req "folder") in
  let q = String.trim (Option.value ~default:"" (Web.query req "q")) in
  let offset =
    match Web.query req "offset" with
    | Some s -> ( match int_of_string_opt s with Some n when n >= 0 -> n | _ -> 0)
    | None -> 0
  in
  let banner_html = banner pool req in
  list_notes pool ~caller_id:user.S.i_id ~folder ~offset () >>= function
  | Error m -> L.err_page ~user m
  | Ok (_row, rows, folders) ->
      let filtered_rows =
        if q = "" then rows
        else
          List.filter
            (fun (n : note_item) ->
              contains_ci ~needle:q n.title
              || contains_ci ~needle:q n.slug
              || contains_ci ~needle:q n.body)
            rows
      in
      let total =
        List.fold_left (fun acc (f : folder_count) -> Int64.add acc f.count) 0L folders
      in
      let folder_links =
        let all_link =
          Printf.sprintf {|<a href="/notes">all (%Ld)</a>|} total
        in
        let rest =
          List.map
            (fun (f : folder_count) ->
              Printf.sprintf {|<a href="/notes?folder=%s">%s (%Ld)</a>|}
                (L.esc f.folder) (L.esc f.folder) f.count)
            folders
        in
        String.concat " &middot; " (all_link :: rest)
      in
      let render_row (n : note_item) =
        Printf.sprintf
          {|<tr><td><a href="/notes/%s"><strong>%s</strong></a> <span class="muted">/%s</span></td><td><span class="badge muted">%s</span></td><td><code>%s</code></td><td class="muted">%s</td></tr>|}
          (L.esc n.slug) (L.esc n.title) (L.esc n.slug) (L.esc n.folder)
          (L.esc n.who) (L.esc (iso_of_epoch n.updated))
      in
      let table =
        if filtered_rows = [] then
          {|<p class="muted">no notes yet</p>|}
        else
          Printf.sprintf
            {|<table><tr><th>note</th><th>folder</th><th>by</th><th>updated</th></tr>%s</table>|}
            (String.concat "" (List.map render_row filtered_rows))
      in
      let pager =
        if List.length rows >= page_size then
          let qs =
            if folder = "" then "" else "folder=" ^ L.esc folder ^ "&"
          in
          Printf.sprintf
            {|<p class="muted"><a href="/notes?%soffset=%d">older notes&hellip;</a></p>|}
            qs (offset + page_size)
        else ""
      in
      let daily_slug = today_daily_slug () in
      L.page ~user ~title:"notes"
        (Printf.sprintf
           {|<h2>notes</h2>
<p class="muted">every read and write on /notes is a sabra program run over journaled, grant-gated Midden prims (notes v0). <a href="/notes/daily">today's daily (%s)</a> &middot; <a href="/notes/inbox">inbox</a></p>
%s
<p class="muted">folders: %s</p>
<section>
<form method="get" action="/notes" style="margin-bottom:.6rem">
  <input name="q" value="%s" placeholder="filter notes on page" style="width:32ch">
  <input type="hidden" name="folder" value="%s">
  <button type="submit">filter</button>
</form>
<form method="post" action="/notes/capture" style="margin-bottom:.8rem">
  <input name="text" placeholder="quick capture to inbox (supports [[wiki-links]])" style="width:52ch" required>
  <select name="slug"><option value="inbox">inbox</option><option value="%s">daily (%s)</option></select>
  <button type="submit">capture</button>
</form>
</section>
%s
%s
<section>
<h3>new note</h3>
<form method="post" action="/notes/save">
  <div style="margin-bottom:.4rem">
    <input name="slug" placeholder="slug (e.g. illinois-landscape)" style="width:28ch" required>
    <input name="title" placeholder="title" style="width:34ch" required>
    <input name="folder" placeholder="folder (default: general)" value="%s" style="width:20ch">
  </div>
  <div style="margin-bottom:.4rem">
    <textarea name="body" rows="8" style="width:100%%" placeholder="Write outline or markdown notes. Link other notes with [[slug]] or [[slug|label]]."></textarea>
  </div>
  <button type="submit">create note</button>
</form>
</section>|}
           (L.esc daily_slug) banner_html folder_links (L.esc q) (L.esc folder)
           (L.esc daily_slug) (L.esc daily_slug) table pager (L.esc folder))

let view_note pool user req =
  let raw_slug = Web.param req "slug" in
  let slug = normalize_slug raw_slug in
  if slug = "" then L.not_found ~user "invalid note slug"
  else
    let banner_html = banner pool req in
    get_note pool ~caller_id:user.S.i_id ~slug >>= function
    | Error m -> L.err_page ~user m
    | Ok (_row, note_opt, backlinks) ->
        let backlinks_html =
          if backlinks = [] then
            {|<p class="muted">no backlinks yet</p>|}
          else
            let items =
              List.map
                (fun (b : backlink_item) ->
                  Printf.sprintf
                    {|<li><a href="/notes/%s">%s</a> <span class="muted">/%s</span></li>|}
                    (L.esc b.from_slug) (L.esc b.from_title) (L.esc b.from_slug))
                backlinks
            in
            Printf.sprintf "<ul>%s</ul>" (String.concat "" items)
        in
        let title, folder, body, prev_head, meta_html, rendered_html, del_html =
          match note_opt with
          | None ->
              ( slug,
                (if slug = "inbox" then "inbox"
                 else if String.length slug >= 6 && String.sub slug 0 6 = "daily-"
                 then "daily"
                 else "general"),
                "",
                "",
                {|<p class="muted">this note does not exist yet — save below to create it.</p>|},
                "",
                "" )
          | Some n ->
              ( n.title,
                n.folder,
                n.body,
                n.head,
                Printf.sprintf
                  {|<p class="muted">slug: <code>%s</code> &middot; folder: <a href="/notes?folder=%s">%s</a> &middot; updated %s by <code>%s</code> &middot; head <code>%s</code></p>|}
                  (L.esc n.slug) (L.esc n.folder) (L.esc n.folder)
                  (L.esc (iso_of_epoch n.updated)) (L.esc n.who)
                  (L.esc (L.short_hash n.head)),
                Printf.sprintf
                  {|<section style="border:1px solid #333;padding:.8rem;background:#161616">%s</section>|}
                  (render_body_html n.body),
                Printf.sprintf
                  {|<form method="post" action="/notes/%s/del" style="margin-top:.8rem"><button type="submit">delete note</button></form>|}
                  (L.esc n.slug) )
        in
        L.page ~user ~title:("note: " ^ title)
          (Printf.sprintf
             {|<p class="muted"><a href="/notes">&larr; all notes</a></p>
<h2>%s</h2>
%s
%s
%s
<section>
<h3>edit</h3>
<form method="post" action="/notes/save">
  <input type="hidden" name="slug" value="%s">
  <input type="hidden" name="prev_head" value="%s">
  <div style="margin-bottom:.4rem">
    <input name="title" value="%s" style="width:42ch" required>
    <input name="folder" value="%s" style="width:20ch">
  </div>
  <div style="margin-bottom:.4rem">
    <textarea name="body" rows="14" style="width:100%%">%s</textarea>
  </div>
  <button type="submit">save</button>
</form>
%s
</section>
<section>
<h3>backlinks (%d)</h3>
%s
</section>|}
             (L.esc title) meta_html banner_html rendered_html (L.esc slug)
             (L.esc prev_head) (L.esc title) (L.esc folder) (L.esc body)
             del_html (List.length backlinks) backlinks_html)

let daily_redirect _pool _user req =
  Web.redirect req ("/notes/" ^ today_daily_slug ())

let save_post pool user req =
  Web.form ~csrf:false req >>= function
  | `Wrong_content_type -> L.err_page ~user "bad form submission"
  | `Ok fields ->
      let get k = Option.value ~default:"" (List.assoc_opt k fields) in
      let slug = get "slug" in
      let title = get "title" in
      let folder = get "folder" in
      let body = get "body" in
      let prev_head = get "prev_head" in
      save_note pool ~caller_id:user.S.i_id ~caller_name:user.S.i_name ~slug
        ~title ~folder ~body ~prev_head ()
      >>= function
      | Ok (row, _head, _links) ->
          Web.redirect req
            (Printf.sprintf "/notes/%s?run=%s" (normalize_slug slug) row.S.r_id)
      | Error (`Bad_input m) -> L.err_page ~code:400 ~user m
      | Error (`Conflict m) ->
          L.err_page ~code:409 ~user
            ("conflict: another edit landed first — reload the note and retry (" ^ m ^ ")")
      | Error (`Error m) -> L.err_page ~user m

let capture_post pool user req =
  Web.form ~csrf:false req >>= function
  | `Wrong_content_type -> L.err_page ~user "bad form submission"
  | `Ok fields ->
      let text = Option.value ~default:"" (List.assoc_opt "text" fields) in
      let target_slug =
        Option.value ~default:"inbox" (List.assoc_opt "slug" fields)
      in
      capture_note pool ~caller_id:user.S.i_id ~caller_name:user.S.i_name
        ~target_slug ~text ()
      >>= function
      | Ok (slug, row, _head, _links) ->
          Web.redirect req (Printf.sprintf "/notes/%s?run=%s" slug row.S.r_id)
      | Error (`Bad_input m) -> L.err_page ~code:400 ~user m
      | Error (`Conflict m) -> L.err_page ~code:409 ~user m
      | Error (`Error m) -> L.err_page ~user m

let del_post pool user req =
  let slug = Web.param req "slug" in
  delete_note pool ~caller_id:user.S.i_id ~slug >>= function
  | Error m -> L.err_page ~user m
  | Ok row -> Web.redirect req (Printf.sprintf "/notes?run=%s" row.S.r_id)

(* -- JSON API helpers (/api/notes, Bearer auth for agents) ------------- *)

let note_to_json ?(include_body = true) (n : note_item) =
  let base =
    [
      ("slug", `String n.slug);
      ("title", `String n.title);
      ("folder", `String n.folder);
      ("who", `String n.who);
      ("updated", `Int (Int64.to_int n.updated));
      ("updated_iso", `String (iso_of_epoch n.updated));
    ]
  in
  let with_head =
    if n.head = "" then base else ("head", `String n.head) :: base
  in
  let with_body =
    if include_body then
      with_head
      @ [
          ("body", `String n.body);
          ("links", `List (List.map (fun s -> `String s) (extract_wikilinks n.body)));
        ]
    else with_head
  in
  `Assoc with_body

let backlink_to_json (b : backlink_item) =
  `Assoc
    [
      ("from_slug", `String b.from_slug);
      ("from_title", `String b.from_title);
      ("to_slug", `String b.to_slug);
      ("updated", `Int (Int64.to_int b.updated));
    ]

let folder_to_json (f : folder_count) =
  `Assoc [ ("folder", `String f.folder); ("count", `Int (Int64.to_int f.count)) ]

let api_list pool ~caller_id req =
  let folder = Option.value ~default:"" (Web.query req "folder") in
  let offset =
    match Web.query req "offset" with
    | Some s -> ( match int_of_string_opt s with Some n when n >= 0 -> n | _ -> 0)
    | None -> 0
  in
  list_notes pool ~caller_id ~folder ~offset () >>= function
  | Error m -> return (500, `Assoc [ ("error", `String m) ])
  | Ok (row, rows, folders) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("notes", `List (List.map (note_to_json ~include_body:false) rows));
              ("folders", `List (List.map folder_to_json folders));
            ] )

let api_get pool ~caller_id ~slug =
  get_note pool ~caller_id ~slug >>= function
  | Error m -> return (400, `Assoc [ ("error", `String m) ])
  | Ok (row, None, backlinks) ->
      return
        ( 404,
          `Assoc
            [
              ("error", `String ("note not found: " ^ normalize_slug slug));
              ("run_id", `String row.S.r_id);
              ("backlinks", `List (List.map backlink_to_json backlinks));
            ] )
  | Ok (row, Some note, backlinks) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("note", note_to_json ~include_body:true note);
              ("backlinks", `List (List.map backlink_to_json backlinks));
            ] )

let api_put pool ~caller_id ~caller_name ~slug (j : J.t) =
  let str_opt k =
    match J.Util.member k j with `String s -> Some s | _ -> None
  in
  let title = Option.value ~default:slug (str_opt "title") in
  let folder = Option.value ~default:"general" (str_opt "folder") in
  let body = Option.value ~default:"" (str_opt "body") in
  let prev_head = Option.value ~default:"" (str_opt "prev_head") in
  save_note pool ~caller_id ~caller_name ~slug ~title ~folder ~body ~prev_head ()
  >>= function
  | Ok (row, new_head, links) ->
      let code = if String.trim prev_head = "" then 201 else 200 in
      return
        ( code,
          `Assoc
            [
              ("slug", `String (normalize_slug slug));
              ("head", `String new_head);
              ("run_id", `String row.S.r_id);
              ("links", `List (List.map (fun s -> `String s) links));
            ] )
  | Error (`Bad_input m) -> return (400, `Assoc [ ("error", `String m) ])
  | Error (`Conflict m) -> return (409, `Assoc [ ("error", `String m) ])
  | Error (`Error m) -> return (500, `Assoc [ ("error", `String m) ])

let api_capture pool ~caller_id ~caller_name (j : J.t) =
  let str_opt k =
    match J.Util.member k j with `String s -> Some s | _ -> None
  in
  let text = Option.value ~default:"" (str_opt "text") in
  let target_slug = Option.value ~default:"inbox" (str_opt "slug") in
  capture_note pool ~caller_id ~caller_name ~target_slug ~text () >>= function
  | Ok (slug, row, new_head, links) ->
      return
        ( 200,
          `Assoc
            [
              ("slug", `String slug);
              ("head", `String new_head);
              ("run_id", `String row.S.r_id);
              ("links", `List (List.map (fun s -> `String s) links));
            ] )
  | Error (`Bad_input m) -> return (400, `Assoc [ ("error", `String m) ])
  | Error (`Conflict m) -> return (409, `Assoc [ ("error", `String m) ])
  | Error (`Error m) -> return (500, `Assoc [ ("error", `String m) ])

let api_delete pool ~caller_id ~slug =
  delete_note pool ~caller_id ~slug >>= function
  | Error m -> return (400, `Assoc [ ("error", `String m) ])
  | Ok row ->
      return
        ( 200,
          `Assoc
            [
              ("deleted", `Bool true);
              ("slug", `String (normalize_slug slug));
              ("run_id", `String row.S.r_id);
            ] )
