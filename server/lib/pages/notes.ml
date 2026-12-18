(* Tuna_server.Pages.Notes: Tuna Notes — hierarchical Tree Outline Notes on
   Midden + Sabra (borg/notes.borg).

   Every read and write runs inside a Sabra program calling
   `midden/{get,put,delete,query}` with per-request structurally-scoped
   grants (scope_schema = "note" or "note_link"), revoked at request end.
   Note bodies live out-of-band in Midden CAS (sha256:<hex>, <= 1 MiB) as
   `outline-v1` JSON trees (or legacy markdown, auto-parsed into foldable
   outlines on view).  Both the human browser UI (/notes) and the Bearer
   JSON API (/api/notes) share the exact same operations. *)

open Tuna_store.Direct
module Tree = Tuna.Tree
module S = Tuna_store.Store
module MC = Tuna_codec.Midden_codec
module L = Layout
module O = Outline
module J = Yojson.Basic

let note_schema = "note"
let link_schema = "note_link"
let public_folder = "public"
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

let extract_wikilinks_raw (text : string) : string list =
  let len = String.length text in
  let seen = Hashtbl.create 16 in
  let acc = ref [] in
  let rec scan i =
    if i + 3 >= len then List.rev !acc
    else if text.[i] = '[' && text.[i + 1] = '[' then
      let rec find_close j =
        if j + 1 >= len then None
        else if text.[j] = ']' && text.[j + 1] = ']' then Some j
        else if text.[j] = '\n' || text.[j] = '[' then None
        else find_close (j + 1)
      in
      match find_close (i + 2) with
      | None -> scan (i + 2)
      | Some close ->
          let inner = String.sub text (i + 2) (close - (i + 2)) in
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

(* Extract deduplicated [[slug]] links from either an outline-v1 JSON envelope
   or plain markdown/text. *)
let extract_wikilinks (body : string) : string list =
  match O.decode_envelope body with
  | Some root -> extract_wikilinks_raw (O.collect_text root)
  | None -> extract_wikilinks_raw body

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
              (Printf.sprintf {|<a class="wikilink" href="/notes/%s">%s</a>|}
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
    else if String.trim s = "" then "<div style=\"height:.5rem\"></div>"
    else Printf.sprintf "<div>%s</div>" (render_inline_html s)
  in
  String.concat "\n" (List.map render_line lines)

(* Clean read-only markdown renderer for public notes (/p/:slug).
   Supports headings, fenced code blocks, tables, bullet/numbered lists,
   inline code, **bold**, *italic*, [label](url), bare https:// URLs, and
   [[wikilinks]] (pointing to /p/:slug). All text is HTML-escaped. *)
let is_safe_href (u : string) : bool =
  let u = String.trim u in
  let starts pre =
    let n = String.length pre in
    String.length u >= n && String.sub u 0 n = pre
  in
  starts "https://" || starts "http://" || starts "/"

let render_public_inline (line : string) : string =
  let len = String.length line in
  let buf = Buffer.create (len + 32) in
  let starts_at i pre =
    let n = String.length pre in
    i + n <= len && String.sub line i n = pre
  in
  let rec find_char c j =
    if j >= len then None else if line.[j] = c then Some j else find_char c (j + 1)
  in
  let rec find_str sub j =
    let n = String.length sub in
    if j + n > len then None
    else if String.sub line j n = sub then Some j
    else find_str sub (j + 1)
  in
  let is_url_char = function
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9'
    | '-' | '_' | '.' | '~' | ':' | '/' | '?' | '#' | '@' | '!' | '$' | '&'
    | '+' | ';' | '=' | '%' -> true
    | _ -> false
  in
  let rec go i =
    if i >= len then Buffer.contents buf
    else if line.[i] = '`' then
      match find_char '`' (i + 1) with
      | Some close ->
          let inner = String.sub line (i + 1) (close - i - 1) in
          Buffer.add_string buf (Printf.sprintf "<code>%s</code>" (L.esc inner));
          go (close + 1)
      | None ->
          Buffer.add_char buf '`';
          go (i + 1)
    else if starts_at i "**" then
      match find_str "**" (i + 2) with
      | Some close when close > i + 2 ->
          let inner = String.sub line (i + 2) (close - i - 2) in
          Buffer.add_string buf (Printf.sprintf "<strong>%s</strong>" (L.esc inner));
          go (close + 2)
      | _ ->
          Buffer.add_string buf "**";
          go (i + 2)
    else if line.[i] = '*' && (i + 1 < len && line.[i + 1] <> ' ') then
      match find_char '*' (i + 1) with
      | Some close when close > i + 1 ->
          let inner = String.sub line (i + 1) (close - i - 1) in
          Buffer.add_string buf (Printf.sprintf "<em>%s</em>" (L.esc inner));
          go (close + 1)
      | _ ->
          Buffer.add_char buf '*';
          go (i + 1)
    else if starts_at i "[[" then
      match find_str "]]" (i + 2) with
      | Some close ->
          let inner = String.sub line (i + 2) (close - i - 2) in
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
              (Printf.sprintf {|<a href="/p/%s">%s</a>|}
                 (L.esc slug) (L.esc (String.trim label)));
          go (close + 2)
      | None ->
          Buffer.add_string buf "[[";
          go (i + 2)
    else if line.[i] = '[' then
      match find_char ']' (i + 1) with
      | Some rb when rb + 1 < len && line.[rb + 1] = '(' -> (
          match find_char ')' (rb + 2) with
          | Some rp ->
              let label = String.sub line (i + 1) (rb - i - 1) in
              let href = String.trim (String.sub line (rb + 2) (rp - rb - 2)) in
              if is_safe_href href then
                Buffer.add_string buf
                  (Printf.sprintf {|<a href="%s">%s</a>|} (L.esc href) (L.esc label))
              else Buffer.add_string buf (L.esc label);
              go (rp + 1)
          | None ->
              Buffer.add_char buf '[';
              go (i + 1))
      | _ ->
          Buffer.add_char buf '[';
          go (i + 1)
    else if starts_at i "https://" || starts_at i "http://" then
      let rec scan_end j =
        if j < len && is_url_char line.[j] then scan_end (j + 1) else j
      in
      let j0 = scan_end i in
      let j =
        let rec trim_punct k =
          if k > i && (line.[k - 1] = '.' || line.[k - 1] = ',' || line.[k - 1] = ';' || line.[k - 1] = ':')
          then trim_punct (k - 1)
          else k
        in
        trim_punct j0
      in
      let url = String.sub line i (j - i) in
      Buffer.add_string buf
        (Printf.sprintf {|<a href="%s">%s</a>|} (L.esc url) (L.esc url));
      go j
    else (
      Buffer.add_string buf (L.esc (String.make 1 line.[i]));
      go (i + 1))
  in
  go 0

let render_public_markdown (body : string) : string =
  let md =
    match O.decode_envelope body with
    | Some root -> O.to_markdown root
    | None -> body
  in
  let strip_cr s =
    let n = String.length s in
    if n > 0 && s.[n - 1] = '\r' then String.sub s 0 (n - 1) else s
  in
  let lines = List.map strip_cr (String.split_on_char '\n' md) in
  let buf = Buffer.create (String.length md + 256) in
  let is_fence s =
    let t = String.trim s in
    String.length t >= 3 && String.sub t 0 3 = "```"
  in
  let is_hr s =
    let t = String.trim s in
    t = "---" || t = "***"
  in
  let is_table_row s =
    let t = String.trim s in
    String.length t >= 2 && t.[0] = '|' && String.contains_from t 1 '|'
  in
  let split_cells s =
    let t = String.trim s in
    let inner =
      let a = if String.length t > 0 && t.[0] = '|' then 1 else 0 in
      let b =
        if String.length t > a && t.[String.length t - 1] = '|' then
          String.length t - 1
        else String.length t
      in
      String.sub t a (b - a)
    in
    List.map String.trim (String.split_on_char '|' inner)
  in
  let is_table_sep s =
    is_table_row s
    && List.for_all
         (fun c ->
           String.length c >= 3
           && String.for_all (fun ch -> ch = '-' || ch = ':' || ch = ' ') c)
         (split_cells s)
  in
  let is_ul s =
    let t = String.trim s in
    String.length t >= 2 && (String.sub t 0 2 = "- " || String.sub t 0 2 = "* ")
  in
  let ul_text s =
    let t = String.trim s in
    String.sub t 2 (String.length t - 2)
  in
  let ol_split s =
    let t = String.trim s in
    let n = String.length t in
    let rec digits i =
      if i < n && t.[i] >= '0' && t.[i] <= '9' then digits (i + 1) else i
    in
    let d = digits 0 in
    if d > 0 && d + 1 < n && t.[d] = '.' && t.[d + 1] = ' ' then
      Some (String.sub t (d + 2) (n - d - 2))
    else None
  in
  let rec loop = function
    | [] -> Buffer.contents buf
    | ln :: rest when String.trim ln = "" -> loop rest
    | ln :: rest when is_fence ln ->
        let rec take_code acc = function
          | [] -> (List.rev acc, [])
          | x :: xs when is_fence x -> (List.rev acc, xs)
          | x :: xs -> take_code (x :: acc) xs
        in
        let code_lines, rem = take_code [] rest in
        Buffer.add_string buf
          (Printf.sprintf "<pre class=\"code\">%s</pre>\n"
             (L.esc (String.concat "\n" code_lines)));
        loop rem
    | ln :: rest when is_hr ln ->
        Buffer.add_string buf "<hr style=\"border:0;border-top:1px solid #333;margin:1.25rem 0\">\n";
        loop rest
    | ln :: rest when String.length ln >= 5 && String.sub ln 0 5 = "#### " ->
        Buffer.add_string buf
          (Printf.sprintf "<h5>%s</h5>\n"
             (render_public_inline (String.sub ln 5 (String.length ln - 5))));
        loop rest
    | ln :: rest when String.length ln >= 4 && String.sub ln 0 4 = "### " ->
        Buffer.add_string buf
          (Printf.sprintf "<h4>%s</h4>\n"
             (render_public_inline (String.sub ln 4 (String.length ln - 4))));
        loop rest
    | ln :: rest when String.length ln >= 3 && String.sub ln 0 3 = "## " ->
        Buffer.add_string buf
          (Printf.sprintf "<h3 style=\"margin-top:1.4rem\">%s</h3>\n"
             (render_public_inline (String.sub ln 3 (String.length ln - 3))));
        loop rest
    | ln :: rest when String.length ln >= 2 && String.sub ln 0 2 = "# " ->
        Buffer.add_string buf
          (Printf.sprintf "<h2>%s</h2>\n"
             (render_public_inline (String.sub ln 2 (String.length ln - 2))));
        loop rest
    | hdr :: sep :: rest when is_table_row hdr && is_table_sep sep ->
        let rec take_rows acc = function
          | r :: xs when is_table_row r -> take_rows (split_cells r :: acc) xs
          | xs -> (List.rev acc, xs)
        in
        let rows, rem = take_rows [] rest in
        let ths =
          String.concat ""
            (List.map (fun c -> Printf.sprintf "<th>%s</th>" (render_public_inline c)) (split_cells hdr))
        in
        let trs =
          String.concat "\n"
            (List.map
               (fun cols ->
                 Printf.sprintf "<tr>%s</tr>"
                   (String.concat ""
                      (List.map (fun c -> Printf.sprintf "<td>%s</td>" (render_public_inline c)) cols)))
               rows)
        in
        Buffer.add_string buf
          (Printf.sprintf "<table><thead><tr>%s</tr></thead><tbody>%s</tbody></table>\n" ths trs);
        loop rem
    | ln :: rest when is_ul ln ->
        let rec take_ul acc = function
          | x :: xs when is_ul x -> take_ul (ul_text x :: acc) xs
          | xs -> (List.rev acc, xs)
        in
        let items, rem = take_ul [ ul_text ln ] rest in
        Buffer.add_string buf "<ul style=\"padding-left:1.35rem\">\n";
        List.iter
          (fun it -> Buffer.add_string buf (Printf.sprintf "<li>%s</li>\n" (render_public_inline it)))
          items;
        Buffer.add_string buf "</ul>\n";
        loop rem
    | ln :: rest when ol_split ln <> None ->
        let rec take_ol acc = function
          | x :: xs -> (
              match ol_split x with
              | Some t -> take_ol (t :: acc) xs
              | None -> (List.rev acc, x :: xs))
          | [] -> (List.rev acc, [])
        in
        let first_t = Option.get (ol_split ln) in
        let items, rem = take_ol [ first_t ] rest in
        Buffer.add_string buf "<ol style=\"padding-left:1.35rem\">\n";
        List.iter
          (fun it -> Buffer.add_string buf (Printf.sprintf "<li>%s</li>\n" (render_public_inline it)))
          items;
        Buffer.add_string buf "</ol>\n";
        loop rem
    | ln :: rest ->
        let is_block_start x =
          String.trim x = "" || is_fence x || is_hr x || is_ul x || is_table_row x
          || ol_split x <> None
          || (String.length x >= 2 && x.[0] = '#')
        in
        let rec take_para acc = function
          | x :: xs when not (is_block_start x) -> take_para (x :: acc) xs
          | xs -> (List.rev acc, xs)
        in
        let para_lines, rem = take_para [ ln ] rest in
        Buffer.add_string buf
          (Printf.sprintf "<p>%s</p>\n"
             (render_public_inline (String.concat " " (List.map String.trim para_lines))));
        loop rem
  in
  loop lines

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

let outline_of_note (n : note_item) : O.node =
  O.decode_or_parse ~title:n.title n.body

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
  let rec attempt lim =
    mint_run pool ~caller_id ~name:"notes-list"
      ~inputs:[ tree_str filter_arg; tree_str cursor_arg; tree_str (string_of_int lim) ]
      ~grants:[ ("midden/query", note_schema) ]
    >>= function
    | Error m -> return (Error m)
    | Ok (row, journal) -> (
        match parse_run_result row journal with
        | Error (`Conflict m | `Error m)
          when lim > 5 && contains_ci ~needle:"journal payload cap" m ->
            attempt (max 5 (lim / 2))
        | Error (`Conflict m | `Error m) -> return (Error m)
        | Ok t -> (
            match list_of_tree t with
            | None -> return (Error "notes-list answered a wrong shape")
            | Some (rows, folders) -> return (Ok (row, rows, folders))))
  in
  attempt page_size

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
              (fun s -> not (List.exists (fun b -> b.to_slug = s) to_del))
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
    (S.run * string * string list,
     [ `Bad_input of string | `Conflict of string | `Error of string ]) result =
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

let default_meta_for_slug slug =
  if slug = "inbox" then ("Inbox", "inbox")
  else if String.length slug >= 6 && String.sub slug 0 6 = "daily-" then
    ("Daily " ^ String.sub slug 6 (String.length slug - 6), "daily")
  else (slug, "general")

(* Apply one structural outline operation to a note and commit via Midden CAS. *)
let apply_outline_op pool ~caller_id ~caller_name ~slug ~op ?(node_id = "root")
    ?title ?body ?prev_head () :
    (S.run * string * string * O.node * string list,
     [ `Bad_input of string | `Conflict of string | `Error of string ]) result =
  let slug = normalize_slug slug in
  if slug = "" then return (Error (`Bad_input "slug is required"))
  else
    get_note pool ~caller_id ~slug >>= function
    | Error m -> return (Error (`Error m))
    | Ok (_, existing_opt, _) -> (
        let note_title, folder, cur_root, actual_head =
          match existing_opt with
          | Some n -> (n.title, n.folder, outline_of_note n, n.head)
          | None ->
              let t, f = default_meta_for_slug slug in
              (t, f, O.empty ~title:t, "")
        in
        let expected_prev =
          match prev_head with
          | Some ph when String.trim ph <> "" -> String.trim ph
          | _ -> actual_head
        in
        let nid = if String.trim node_id = "" then "root" else String.trim node_id in
        let apply () =
          match op with
          | "add-child" ->
              let t = String.trim (Option.value ~default:"New item" title) in
              let t = if t = "" then "New item" else t in
              let b = Option.value ~default:"" body in
              let new_id, r = O.add_child ~parent_id:nid ~title:t ~body:b cur_root in
              Ok (new_id, r)
          | "add-sibling" ->
              let t = String.trim (Option.value ~default:"New item" title) in
              let t = if t = "" then "New item" else t in
              let b = Option.value ~default:"" body in
              let new_id, r = O.add_sibling ~target_id:nid ~title:t ~body:b cur_root in
              Ok (new_id, r)
          | "update" ->
              let t_opt = Option.map String.trim title in
              Ok (nid, O.update ~id:nid ?title:t_opt ?body cur_root)
          | "toggle-collapse" -> Ok (nid, O.toggle_collapse ~id:nid cur_root)
          | "cycle-todo" -> Ok (nid, O.cycle_todo ~id:nid cur_root)
          | "archive" -> Ok (nid, O.archive ~id:nid cur_root)
          | "unarchive" -> Ok (nid, O.unarchive ~id:nid cur_root)
          | "promote" -> Ok (nid, O.promote ~id:nid cur_root)
          | "demote" -> Ok (nid, O.demote ~id:nid cur_root)
          | "move-up" -> Ok (nid, O.move_up ~id:nid cur_root)
          | "move-down" -> Ok (nid, O.move_down ~id:nid cur_root)
          | "delete" -> Ok (nid, O.delete ~id:nid cur_root)
          | other -> Error ("unknown outline op: " ^ other)
        in
        match apply () with
        | Error m -> return (Error (`Bad_input m))
        | Ok (target_id, new_root) ->
            let final_title =
              if String.trim new_root.O.title <> "" then new_root.O.title
              else note_title
            in
            let encoded = O.encode_envelope new_root in
            save_note pool ~caller_id ~caller_name ~slug ~title:final_title
              ~folder ~body:encoded ~prev_head:expected_prev ()
            >>= function
            | Ok (row, new_head, links) ->
                return (Ok (row, new_head, target_id, new_root, links))
            | Error e -> return (Error e))

let capture_note pool ~caller_id ~caller_name ?(target_slug = "inbox") ~text () =
  let text = String.trim text in
  if text = "" then return (Error (`Bad_input "capture text is required"))
  else
    let slug =
      let s = normalize_slug target_slug in
      if s = "" then "inbox" else s
    in
    let stamp = iso_of_epoch (Int64.of_float (Unix.time ())) in
    let item_title = Printf.sprintf "[%s] (%s) %s" stamp caller_name text in
    apply_outline_op pool ~caller_id ~caller_name ~slug ~op:"add-child"
      ~node_id:"root" ~title:item_title ~body:"" ()
    >>= function
    | Ok (row, new_head, _nid, _root, links) ->
        return (Ok (slug, row, new_head, links))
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

(* -- Outline HTML renderer (htmx partial swap on #outline) ------------- *)

let render_todo_badge = function
  | "TODO" -> {|<span class="badge warn">TODO</span>|}
  | "DONE" -> {|<span class="badge ok">DONE</span>|}
  | "ARCHIVED" -> {|<span class="badge muted">ARCHIVED</span>|}
  | _ -> ""

let render_outline_fragment ~slug ~head ~show_archived (root : O.node) : string =
  let esc_slug = L.esc slug in
  let esc_head = L.esc head in
  let show_q = if show_archived then "&show=archived" else "" in
  let op_btn ~nid ~op ~label ~title_attr =
    Printf.sprintf
      {|<button type="button" title="%s" hx-post="/notes/%s/op?op=%s&node_id=%s&prev_head=%s%s" hx-target="#outline" hx-swap="outerHTML">%s</button>|}
      (L.esc title_attr) esc_slug (L.esc op) (L.esc nid) esc_head show_q
      (L.esc label)
  in
  let rec render_node (n : O.node) : string =
    if n.O.todo = "ARCHIVED" && not show_archived then ""
    else
      let has_kids = n.O.kids <> [] in
      let fold_ctrl =
        if has_kids then
          let sym = if n.O.collapsed then "&#9656;" else "&#9662;" in
          Printf.sprintf
            {|<button class="ol-fold" type="button" title="Fold/unfold" hx-post="/notes/%s/op?op=toggle-collapse&node_id=%s&prev_head=%s%s" hx-target="#outline" hx-swap="outerHTML">%s</button>|}
            esc_slug (L.esc n.O.id) esc_head show_q sym
        else {|<span class="ol-dot">&bull;</span>|}
      in
      let title_cls =
        if n.O.todo = "DONE" || n.O.todo = "ARCHIVED" then "ol-title done"
        else "ol-title"
      in
      let todo_html = render_todo_badge n.O.todo in
      let arch_btn =
        if n.O.todo = "ARCHIVED" then
          op_btn ~nid:n.O.id ~op:"unarchive" ~label:"unarch" ~title_attr:"Unarchive"
        else
          op_btn ~nid:n.O.id ~op:"archive" ~label:"arch" ~title_attr:"Archive"
      in
      let controls =
        Printf.sprintf
          {|<span class="ol-controls">%s%s%s%s%s%s%s%s%s</span>|}
          (op_btn ~nid:n.O.id ~op:"cycle-todo" ~label:"todo" ~title_attr:"Cycle TODO")
          (op_btn ~nid:n.O.id ~op:"add-child" ~label:"+kid" ~title_attr:"Add child node")
          (op_btn ~nid:n.O.id ~op:"add-sibling" ~label:"+sib" ~title_attr:"Add sibling node")
          (op_btn ~nid:n.O.id ~op:"move-up" ~label:"↑" ~title_attr:"Move up")
          (op_btn ~nid:n.O.id ~op:"move-down" ~label:"↓" ~title_attr:"Move down")
          (op_btn ~nid:n.O.id ~op:"promote" ~label:"←" ~title_attr:"Outdent (promote)")
          (op_btn ~nid:n.O.id ~op:"demote" ~label:"→" ~title_attr:"Indent (demote)")
          arch_btn
          (op_btn ~nid:n.O.id ~op:"delete" ~label:"×" ~title_attr:"Delete node")
      in
      let body_html =
        if String.trim n.O.body = "" then ""
        else
          Printf.sprintf {|<div class="ol-body">%s</div>|}
            (render_body_html n.O.body)
      in
      let edit_details =
        Printf.sprintf
          {|<details style="display:inline"><summary class="muted" style="cursor:pointer;font-size:.78rem;list-style:none;padding:.1rem .35rem;border-radius:4px">edit</summary><form class="ol-edit-box" hx-post="/notes/%s/op?op=update&node_id=%s&prev_head=%s%s" hx-target="#outline" hx-swap="outerHTML" method="post" action="/notes/%s/op?op=update&node_id=%s&prev_head=%s%s"><div style="margin-bottom:.4rem"><input name="title" value="%s" style="width:100%%" required></div><div style="margin-bottom:.4rem"><textarea name="body" rows="3" style="width:100%%" placeholder="Optional details (supports [[wiki-links]])">%s</textarea></div><button class="primary" type="submit">Save node</button></form></details>|}
          esc_slug (L.esc n.O.id) esc_head show_q esc_slug (L.esc n.O.id)
          esc_head show_q (L.esc n.O.title) (L.esc n.O.body)
      in
      let kids_html =
        if (not has_kids) || n.O.collapsed then ""
        else
          let rendered =
            List.map render_node n.O.kids
            |> List.filter (fun s -> s <> "")
          in
          if rendered = [] then ""
          else Printf.sprintf {|<ul class="ol-kids">%s</ul>|} (String.concat "" rendered)
      in
      let folded_hint =
        if has_kids && n.O.collapsed then
          Printf.sprintf {|<span class="muted" style="font-size:.8em">(%d hidden)</span>|}
            (List.length n.O.kids)
        else ""
      in
      Printf.sprintf
        {|<li class="ol-node" data-id="%s"><div class="ol-row">%s%s<span class="%s">%s</span>%s%s%s</div>%s%s</li>|}
        (L.esc n.O.id) fold_ctrl todo_html title_cls
        (render_inline_html n.O.title) folded_hint edit_details controls
        body_html kids_html
  in
  let root_body_html =
    if String.trim root.O.body = "" then ""
    else
      Printf.sprintf {|<div class="ol-body" style="margin-left:0;margin-bottom:.75rem">%s</div>|}
        (render_body_html root.O.body)
  in
  let rendered_kids =
    List.map render_node root.O.kids |> List.filter (fun s -> s <> "")
  in
  let tree_html =
    if rendered_kids = [] then
      {|<p class="muted">Empty outline — add your first item below.</p>|}
    else
      Printf.sprintf {|<ul class="ol-tree">%s</ul>|}
        (String.concat "" rendered_kids)
  in
  let toggle_arch_link =
    if show_archived then
      Printf.sprintf {|<a class="muted" href="/notes/%s">Hide archived</a>|} esc_slug
    else
      Printf.sprintf {|<a class="muted" href="/notes/%s?show=archived">Show archived</a>|} esc_slug
  in
  Printf.sprintf
    {|<div id="outline" class="ol-wrap" data-id="root" data-head="%s">
<div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:.4rem">
  <span class="muted">%d nodes &middot; %d open TODOs</span>
  %s
</div>
%s
%s
<form class="ol-add-root" hx-post="/notes/%s/op?op=add-child&node_id=root&prev_head=%s%s" hx-target="#outline" hx-swap="outerHTML" method="post" action="/notes/%s/op?op=add-child&node_id=root&prev_head=%s%s">
  <input name="title" placeholder="Add a top-level outline item (supports [[wiki-links]])..." style="flex:1" required>
  <button class="primary" type="submit">+ Add item</button>
</form>
</div>|}
    esc_head (O.count_nodes root - 1) (List.length (O.open_todos root))
    toggle_arch_link root_body_html tree_html esc_slug esc_head show_q esc_slug
    esc_head show_q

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
              || contains_ci ~needle:q n.folder
              || contains_ci ~needle:q n.who)
            rows
      in
      let total =
        List.fold_left (fun acc (f : folder_count) -> Int64.add acc f.count) 0L folders
      in
      let folder_pills =
        let active_all = if folder = "" then " active" else "" in
        let all_pill =
          Printf.sprintf {|<a class="pill%s" href="/notes">All (%Ld)</a>|} active_all total
        in
        let rest =
          List.map
            (fun (f : folder_count) ->
              let act = if normalize_slug folder = f.folder then " active" else "" in
              Printf.sprintf {|<a class="pill%s" href="/notes?folder=%s">%s (%Ld)</a>|}
                act (L.esc f.folder) (L.esc f.folder) f.count)
            folders
        in
        String.concat "" (all_pill :: rest)
      in
      let render_row (n : note_item) =
        Printf.sprintf
          {|<tr><td><a href="/notes/%s"><strong>%s</strong></a> <span class="muted">/%s</span></td><td><span class="badge muted">%s</span></td><td><code>%s</code></td><td class="muted">%s</td></tr>|}
          (L.esc n.slug) (L.esc n.title) (L.esc n.slug) (L.esc n.folder)
          (L.esc n.who) (L.esc (iso_of_epoch n.updated))
      in
      let table =
        if filtered_rows = [] then
          {|<div class="card"><p class="muted" style="margin:0">No notes yet.</p></div>|}
        else
          Printf.sprintf
            {|<table><tr><th>Note</th><th>Folder</th><th>Author</th><th>Updated</th></tr>%s</table>|}
            (String.concat "" (List.map render_row filtered_rows))
      in
      let pager =
        if List.length rows >= page_size then
          let qs =
            if folder = "" then "" else "folder=" ^ L.esc folder ^ "&"
          in
          Printf.sprintf
            {|<p class="muted"><a href="/notes?%soffset=%d">Older notes&hellip;</a></p>|}
            qs (offset + page_size)
        else ""
      in
      let daily_slug = today_daily_slug () in
      let subtitle =
        if L.is_workspace () then
          Printf.sprintf
            {|<p class="muted">Outline notes &amp; research wiki. <a href="/notes/daily">Today's daily (%s)</a> &middot; <a href="/notes/inbox">Inbox</a></p>|}
            (L.esc daily_slug)
        else
          Printf.sprintf
            {|<p class="muted">Midden-backed Tree Outline Notes (notes v1). <a href="/notes/daily">today's daily (%s)</a> &middot; <a href="/notes/inbox">inbox</a></p>|}
            (L.esc daily_slug)
      in
      let audit_footer =
        if banner_html = "" then ""
        else if L.is_workspace () then
          Printf.sprintf {|<details class="treebox"><summary>Audit receipt</summary>%s</details>|} banner_html
        else banner_html
      in
      L.page ~user ~title:"Notes"
        (Printf.sprintf
           {|<h2>Notes</h2>
%s
<div class="pill-bar">%s</div>
<section class="card">
  <form method="post" action="/notes/capture" style="display:flex;flex-wrap:wrap;gap:.5rem;margin-bottom:.7rem">
    <input name="text" placeholder="Quick capture to inbox or today's daily (supports [[wiki-links]])..." style="flex:1;min-width:240px" required>
    <select name="slug"><option value="inbox">Inbox</option><option value="%s">Daily (%s)</option></select>
    <button class="primary" type="submit">Capture</button>
  </form>
  <form method="get" action="/notes" style="display:flex;gap:.5rem">
    <input name="q" value="%s" placeholder="Filter by title, slug, folder, or author..." style="flex:1">
    <input type="hidden" name="folder" value="%s">
    <button type="submit">Filter</button>
  </form>
</section>
%s
%s
<section class="card">
  <h3>New outline note</h3>
  <form method="post" action="/notes/save">
    <div style="display:flex;flex-wrap:wrap;gap:.5rem;margin-bottom:.5rem">
      <input name="slug" placeholder="slug (e.g. lake-county-plan)" style="flex:1;min-width:180px" required>
      <input name="title" placeholder="Title" style="flex:1.5;min-width:220px" required>
      <input name="folder" placeholder="Folder (e.g. illinois)" value="%s" style="width:180px">
    </div>
    <div style="margin-bottom:.5rem">
      <textarea name="body" rows="5" style="width:100%%" placeholder="Optional starter outline or markdown (# headings and - bullets automatically become foldable tree nodes)."></textarea>
    </div>
    <button class="primary" type="submit">Create note</button>
  </form>
</section>
%s|}
           subtitle folder_pills (L.esc daily_slug) (L.esc daily_slug) (L.esc q)
           (L.esc folder) table pager (L.esc folder) audit_footer)

let view_note pool user req =
  let raw_slug = Web.param req "slug" in
  let slug = normalize_slug raw_slug in
  if slug = "" then L.not_found ~user "invalid note slug"
  else
    let show_archived = Web.query req "show" = Some "archived" in
    let banner_html = banner pool req in
    get_note pool ~caller_id:user.S.i_id ~slug >>= function
    | Error m -> L.err_page ~user m
    | Ok (_row, note_opt, backlinks) ->
        let backlinks_html =
          if backlinks = [] then
            {|<p class="muted" style="margin:0">No backlinks yet.</p>|}
          else
            let items =
              List.map
                (fun (b : backlink_item) ->
                  Printf.sprintf
                    {|<li><a href="/notes/%s">%s</a> <span class="muted">/%s</span></li>|}
                    (L.esc b.from_slug) (L.esc b.from_title) (L.esc b.from_slug))
                backlinks
            in
            Printf.sprintf "<ul style=\"margin:.3rem 0 0;padding-left:1.25rem\">%s</ul>"
              (String.concat "" items)
        in
        let title, folder, root, prev_head, meta_html, del_html =
          match note_opt with
          | None ->
              let t, f = default_meta_for_slug slug in
              ( t,
                f,
                O.empty ~title:t,
                "",
                {|<p class="muted">This note does not exist yet — add an outline item below to create it.</p>|},
                "" )
          | Some n ->
              let r = outline_of_note n in
              let pub_badge =
                if n.folder = public_folder then
                  Printf.sprintf
                    {| &middot; <a class="badge ok" href="/p/%s">Public: /p/%s</a>|}
                    (L.esc n.slug) (L.esc n.slug)
                else ""
              in
              let meta =
                if L.is_workspace () then
                  Printf.sprintf
                    {|<p class="muted"><a class="badge muted" href="/notes?folder=%s">%s</a>%s &middot; Updated %s by <strong>%s</strong></p>|}
                    (L.esc n.folder) (L.esc n.folder) pub_badge
                    (L.esc (iso_of_epoch n.updated)) (L.esc n.who)
                else
                  Printf.sprintf
                    {|<p class="muted">slug: <code>%s</code> &middot; folder: <a href="/notes?folder=%s">%s</a>%s &middot; updated %s by <code>%s</code> &middot; head <code>%s</code></p>|}
                    (L.esc n.slug) (L.esc n.folder) (L.esc n.folder) pub_badge
                    (L.esc (iso_of_epoch n.updated)) (L.esc n.who)
                    (L.esc (L.short_hash n.head))
              in
              ( n.title,
                n.folder,
                r,
                n.head,
                meta,
                Printf.sprintf
                  {|<form method="post" action="/notes/%s/del" style="margin-top:.75rem"><button type="submit">Delete note</button></form>|}
                  (L.esc n.slug) )
        in
        let outline_html =
          render_outline_fragment ~slug ~head:prev_head ~show_archived root
        in
        let md_export = O.to_markdown root in
        let audit_footer =
          if banner_html = "" then ""
          else if L.is_workspace () then
            Printf.sprintf {|<details class="treebox"><summary>Audit receipt</summary>%s</details>|} banner_html
          else banner_html
        in
        L.page ~user ~title
          (Printf.sprintf
             {|<p class="muted"><a href="/notes">&larr; All notes</a></p>
<h2>%s <button type="button" class="ask-btn" data-ask-schema="note" data-ask-id="%s" data-ask-label="%s" title="Ask about this note">?</button></h2>
%s
%s
<section class="card">
  <h3>Backlinks (%d)</h3>
  %s
</section>
<details class="card">
  <summary style="cursor:pointer;font-weight:500">Note settings &amp; raw markdown editor</summary>
  <form method="post" action="/notes/save" style="margin-top:.85rem">
    <input type="hidden" name="slug" value="%s">
    <input type="hidden" name="prev_head" value="%s">
    <div style="display:flex;flex-wrap:wrap;gap:.5rem;margin-bottom:.5rem">
      <input name="title" value="%s" style="flex:2;min-width:220px" required>
      <input name="folder" value="%s" style="flex:1;min-width:140px">
    </div>
    <div style="margin-bottom:.5rem">
      <textarea name="body" rows="12" style="width:100%%">%s</textarea>
    </div>
    <button class="primary" type="submit">Save markdown &amp; re-parse outline</button>
  </form>
  %s
</details>
%s|}
             (L.esc title) (L.esc slug) (L.esc title) meta_html outline_html (List.length backlinks)
             backlinks_html (L.esc slug) (L.esc prev_head) (L.esc title)
             (L.esc folder) (L.esc md_export) del_html audit_footer)

let op_post pool user req =
  let slug = normalize_slug (Web.param req "slug") in
  let show_archived = Web.query req "show" = Some "archived" in
  let op_q = Option.value ~default:"" (Web.query req "op") in
  let nid_q = Option.value ~default:"root" (Web.query req "node_id") in
  let ph_q = Option.value ~default:"" (Web.query req "prev_head") in
  let parse_fields () =
    match Web.form ~csrf:false req with
    | `Ok fs -> fs
    | `Wrong_content_type -> []
  in
  let fields = parse_fields () in
  let field k default =
    match List.assoc_opt k fields with
    | Some v when v <> "" -> v
    | _ -> default
  in
  let op = field "op" op_q in
  let node_id = field "node_id" nid_q in
  let prev_head = field "prev_head" ph_q in
  let title = List.assoc_opt "title" fields in
  let body = List.assoc_opt "body" fields in
  apply_outline_op pool ~caller_id:user.S.i_id ~caller_name:user.S.i_name ~slug
    ~op ~node_id ?title ?body ~prev_head ()
  >>= function
  | Ok (row, new_head, _nid, new_root, _links) ->
      if L.is_htmx req then
        Web.html (render_outline_fragment ~slug ~head:new_head ~show_archived new_root)
      else
        Web.redirect req
          (Printf.sprintf "/notes/%s?run=%s%s" slug row.S.r_id
             (if show_archived then "&show=archived" else ""))
  | Error (`Bad_input m) -> L.err_page ~code:400 ~user m
  | Error (`Conflict m) ->
      L.err_page ~code:409 ~user
        ("Conflict: another edit landed first — reload the page and retry (" ^ m ^ ")")
  | Error (`Error m) -> L.err_page ~user m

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
      let raw_body = get "body" in
      let prev_head = get "prev_head" in
      (* Store new/edited notes as canonical outline-v1 JSON so tree structure
         persists immediately *)
      let outline = O.decode_or_parse ~title raw_body in
      let encoded = O.encode_envelope outline in
      save_note pool ~caller_id:user.S.i_id ~caller_name:user.S.i_name ~slug
        ~title ~folder ~body:encoded ~prev_head ()
      >>= function
      | Ok (row, _head, _links) ->
          Web.redirect req
            (Printf.sprintf "/notes/%s?run=%s" (normalize_slug slug) row.S.r_id)
      | Error (`Bad_input m) -> L.err_page ~code:400 ~user m
      | Error (`Conflict m) ->
          L.err_page ~code:409 ~user
            ("Conflict: another edit landed first — reload the note and retry (" ^ m ^ ")")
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
      let outline = outline_of_note n in
      with_head
      @ [
          ("body", `String n.body);
          ("markdown", `String (O.to_markdown outline));
          ("outline", O.node_to_json outline);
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

let api_op pool ~caller_id ~caller_name ~slug (j : J.t) =
  let str_opt k =
    match J.Util.member k j with `String s -> Some s | _ -> None
  in
  match str_opt "op" with
  | None -> return (400, `Assoc [ ("error", `String "missing \"op\"") ])
  | Some op ->
      let node_id = Option.value ~default:"root" (str_opt "node_id") in
      let title = str_opt "title" in
      let body = str_opt "body" in
      let prev_head = str_opt "prev_head" in
      apply_outline_op pool ~caller_id ~caller_name ~slug ~op ~node_id ?title
        ?body ?prev_head ()
      >>= function
      | Ok (row, new_head, nid, new_root, links) ->
          return
            ( 200,
              `Assoc
                [
                  ("slug", `String (normalize_slug slug));
                  ("head", `String new_head);
                  ("node_id", `String nid);
                  ("run_id", `String row.S.r_id);
                  ("links", `List (List.map (fun s -> `String s) links));
                  ("outline", O.node_to_json new_root);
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

(* -- public read-only notes (/p and /p/:slug, folder = "public") ------- *)

let list_public_notes pool ?(offset = 0) () =
  Notes_seed.ensure_identity pool >>= fun ident ->
  list_notes pool ~caller_id:ident.S.i_id ~folder:public_folder ~offset ()

let get_public_note pool ~slug =
  let slug = normalize_slug slug in
  if slug = "" then return (Ok None)
  else
    Notes_seed.ensure_identity pool >>= fun ident ->
    get_note pool ~caller_id:ident.S.i_id ~slug >>= function
    | Error m -> return (Error m)
    | Ok (_row, Some n, _backlinks) when n.folder = public_folder ->
        return (Ok (Some n))
    | Ok _ -> return (Ok None)

let view_public_index pool req =
  let offset =
    match Web.query req "offset" with
    | Some s -> ( match int_of_string_opt s with Some n when n >= 0 -> n | _ -> 0)
    | None -> 0
  in
  list_public_notes pool ~offset () >>= function
  | Error m -> L.err_page ~code:500 m
  | Ok (_row, rows, _folders) ->
      let body =
        if rows = [] then
          {|<p class="muted">No public notes published yet.</p>|}
        else
          let items =
            List.map
              (fun (n : note_item) ->
                Printf.sprintf
                  {|<tr><td><a href="/p/%s"><strong>%s</strong></a></td><td class="muted"><code>%s</code></td><td class="muted">%s</td><td class="muted">%s</td></tr>|}
                  (L.esc n.slug) (L.esc n.title) (L.esc n.slug)
                  (L.esc n.who) (L.esc (iso_of_epoch n.updated)))
              rows
          in
          Printf.sprintf
            {|<table><thead><tr><th>Title</th><th>Slug</th><th>Author</th><th>Updated</th></tr></thead><tbody>%s</tbody></table>|}
            (String.concat "\n" items)
      in
      L.page ~title:"Public notes"
        (Printf.sprintf
           {|<h2>Public notes</h2>
<p class="muted">Read-only notes published in the <code>public</code> folder on tuna.</p>
%s|}
           body)

let view_public_note pool req =
  let slug = normalize_slug (Web.param req "slug") in
  if slug = "" then L.not_found "public note"
  else
    get_public_note pool ~slug >>= function
    | Error m -> L.err_page ~code:500 m
    | Ok None -> L.not_found ("public note " ^ slug)
    | Ok (Some n) ->
        let rendered = render_public_markdown n.body in
        L.page ~title:n.title
          (Printf.sprintf
             {|<p class="muted"><a href="/p">&larr; Public notes</a> &middot; <a href="/claims">Claims</a></p>
<article style="max-width:52rem;line-height:1.55">
<p class="muted">slug: <code>%s</code> &middot; updated %s by <code>%s</code> &middot; head <code>%s</code></p>
%s
</article>|}
             (L.esc n.slug) (L.esc (iso_of_epoch n.updated)) (L.esc n.who)
             (L.esc (L.short_hash n.head)) rendered)
