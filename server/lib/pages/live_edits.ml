(* Tuna_server.Pages.Live_edits: Midden-backed live bugfix overrides & staged
   source patches, with versioned revision history, one-click restore/disable
   rollback, and repo-export (JSON + shell sync script).

   Storage in Midden (zero schema migrations):
     - Content blobs in `byte_values` (sha256)
     - Current manifest per edit at `tree_compat` path `live_edit/<slug>`
     - Revision snapshots also indexed at `live_edit_rev/<slug>/<version>`

   Runtime effect:
     - Enabled `kind = "css"` and `kind = "js"` edits are cached in `Layout`
       (refreshed on boot and on every write/restore) and injected into
       authenticated/workspace HTML shells via `#tuna-live-css` / `#tuna-live-js`.
     - `kind = "patch"` edits stage full file contents for `target_path` so
       operators can review, restore, or sync them back to the git repo. *)

open Tuna_store.Direct

module S = Tuna_store.Store
module L = Layout
module J = Yojson.Basic

let prefix = "live_edit/"
let rev_prefix = "live_edit_rev/"
let max_content_bytes = 262_144
let max_history = 50

type revision = {
  rev_version : int;
  rev_content_hash : string;
  rev_enabled : bool;
  rev_author : string;
  rev_updated_at : int64;
  rev_summary : string;
}

type edit = {
  slug : string;
  kind : string;
  target_path : string;
  fid : string;
  summary : string;
  enabled : bool;
  version : int;
  content_hash : string;
  author : string;
  updated_at : int64;
  history : revision list;
}

let edit_path slug = prefix ^ slug
let rev_path slug ver = Printf.sprintf "%s%s/%d" rev_prefix slug ver

let contains_ci hay needle =
  let h = String.lowercase_ascii hay and n = String.lowercase_ascii needle in
  let hl = String.length h and nl = String.length n in
  let rec scan i =
    if i + nl > hl then false
    else if String.sub h i nl = n then true
    else scan (i + 1)
  in
  nl > 0 && scan 0

let valid_slug s =
  let s = String.trim s in
  let n = String.length s in
  n > 0 && n <= 80
  && (match s.[0] with 'a' .. 'z' | '0' .. '9' -> true | _ -> false)
  && String.for_all
       (function 'a' .. 'z' | '0' .. '9' | '.' | '-' | '_' -> true | _ -> false)
       s

let valid_kind = function "css" | "js" | "patch" -> true | _ -> false

let valid_target_path p =
  let p = String.trim p in
  if p = "" then true
  else
    let n = String.length p in
    n <= 240
    && p.[0] <> '/'
    && p.[0] <> '\\'
    && (not (contains_ci p ".."))
    && (not (String.contains p '\\'))
    && String.for_all (fun c -> let k = Char.code c in k >= 0x20 && k <> 0x7f) p

let validate_content ~kind content =
  if String.length content > max_content_bytes then
    Error "content exceeds 256 KiB cap"
  else if kind = "css" && contains_ci content "</style" then
    Error "CSS override cannot contain </style"
  else if kind = "js" && contains_ci content "</script" then
    Error "JS override cannot contain </script"
  else Ok ()

let j_str k d j =
  match J.Util.member k j with `String s -> s | _ -> d

let j_int k d j =
  match J.Util.member k j with `Int i -> i | _ -> d

let j_int64 k d j =
  match J.Util.member k j with
  | `Int i -> Int64.of_int i
  | _ -> d

let j_bool k d j =
  match J.Util.member k j with `Bool b -> b | _ -> d

let rev_to_json (r : revision) : J.t =
  `Assoc
    [
      ("version", `Int r.rev_version);
      ("content_hash", `String r.rev_content_hash);
      ("enabled", `Bool r.rev_enabled);
      ("author", `String r.rev_author);
      ("updated_at", `Int (Int64.to_int r.rev_updated_at));
      ("summary", `String r.rev_summary);
    ]

let rev_of_json j : revision option =
  let v = j_int "version" 0 j in
  let h = j_str "content_hash" "" j in
  if v <= 0 || h = "" then None
  else
    Some
      {
        rev_version = v;
        rev_content_hash = h;
        rev_enabled = j_bool "enabled" true j;
        rev_author = j_str "author" "?" j;
        rev_updated_at = j_int64 "updated_at" 0L j;
        rev_summary = j_str "summary" "" j;
      }

let edit_to_json ?content (e : edit) : J.t =
  let base =
    [
      ("slug", `String e.slug);
      ("kind", `String e.kind);
      ("target_path", `String e.target_path);
      ("fid", `String e.fid);
      ("summary", `String e.summary);
      ("enabled", `Bool e.enabled);
      ("version", `Int e.version);
      ("content_hash", `String e.content_hash);
      ("author", `String e.author);
      ("updated_at", `Int (Int64.to_int e.updated_at));
      ("history", `List (List.map rev_to_json e.history));
    ]
  in
  let extra = match content with Some c -> [ ("content", `String c) ] | None -> [] in
  `Assoc (base @ extra)

let edit_of_json (j : J.t) : edit option =
  let slug = j_str "slug" "" j in
  let kind = j_str "kind" "" j in
  let ch = j_str "content_hash" "" j in
  let ver = j_int "version" 0 j in
  if not (valid_slug slug && valid_kind kind) || ch = "" || ver <= 0 then None
  else
    let history =
      match J.Util.member "history" j with
      | `List xs -> List.filter_map rev_of_json xs
      | _ -> []
    in
    Some
      {
        slug;
        kind;
        target_path = j_str "target_path" "" j;
        fid = j_str "fid" "" j;
        summary = j_str "summary" "" j;
        enabled = j_bool "enabled" true j;
        version = ver;
        content_hash = ch;
        author = j_str "author" "?" j;
        updated_at = j_int64 "updated_at" 0L j;
        history;
      }

let decode_manifest raw =
  try
    let j = J.from_string raw in
    edit_of_json j
  with _ -> None

let list_edits pool : edit list =
  let entries = S.path_list pool ~limit:1000 ~prefix () in
  entries
  |> List.filter_map (fun (e : S.path_entry) ->
         match S.byte_value_fetch pool e.S.tp_value_hash with
         | Some raw -> decode_manifest raw
         | None -> None)
  |> List.sort (fun a b ->
         let c = Int64.compare b.updated_at a.updated_at in
         if c <> 0 then c else String.compare a.slug b.slug)

let get_edit pool ~slug : (edit * string) option =
  let slug = String.trim slug in
  if not (valid_slug slug) then None
  else
    match S.path_get pool ~path:(edit_path slug) with
    | None -> None
    | Some entry -> (
        match S.byte_value_fetch pool entry.S.tp_value_hash with
        | None -> None
        | Some raw -> (
            match decode_manifest raw with
            | None -> None
            | Some ed ->
                let content = Option.value (S.byte_value_fetch pool ed.content_hash) ~default:"" in
                Some (ed, content)))

let refresh_cache pool : int =
  let edits =
    list_edits pool
    |> List.filter (fun e -> e.enabled && (e.kind = "css" || e.kind = "js"))
    |> List.sort (fun a b -> String.compare a.slug b.slug)
  in
  let css_parts = ref [] in
  let js_parts = ref [] in
  List.iter
    (fun (e : edit) ->
      match S.byte_value_fetch pool e.content_hash with
      | Some content when String.trim content <> "" ->
          if e.kind = "css" && not (contains_ci content "</style") then
            css_parts :=
              Printf.sprintf "/* live-edit: %s v%d */\n%s" e.slug e.version content
              :: !css_parts
          else if e.kind = "js" && not (contains_ci content "</script") then
            js_parts :=
              Printf.sprintf "(function(){\n/* live-edit: %s v%d */\n%s\n})();"
                e.slug e.version content
              :: !js_parts
      | _ -> ())
    edits;
  let css = String.concat "\n" (List.rev !css_parts) in
  let js = String.concat "\n" (List.rev !js_parts) in
  L.set_live_overrides ~css ~js;
  List.length edits

let boot_refresh pool =
  try
    let n = refresh_cache pool in
    Web.log "boot: live-edits cache ready (%d active)" n
  with exn ->
    Web.log "boot: live-edits refresh skipped (%s)" (Printexc.to_string exn)

let write_manifest pool ~actor_name (ed : edit) =
  let raw = J.to_string (edit_to_json ed) in
  let mh = S.byte_hash raw in
  S.byte_value_put pool ~hash:mh ~bytes:raw;
  ignore (S.path_put pool ~path:(rev_path ed.slug ed.version) ~value_hash:mh ~owner:actor_name);
  ignore (S.path_put pool ~path:(edit_path ed.slug) ~value_hash:mh ~owner:actor_name);
  ignore (refresh_cache pool)

let cap_history xs =
  List.filteri (fun i _ -> i < max_history) xs

let rev_of_edit (e : edit) : revision =
  {
    rev_version = e.version;
    rev_content_hash = e.content_hash;
    rev_enabled = e.enabled;
    rev_author = e.author;
    rev_updated_at = e.updated_at;
    rev_summary = e.summary;
  }

let put_edit pool ~actor_name ~slug ~kind ?(target_path = "") ?(fid = "")
    ?(summary = "") ~content ?(enabled = true) () : (edit, string) result =
  let slug = String.trim slug in
  let kind = String.lowercase_ascii (String.trim kind) in
  let target_path = String.trim target_path in
  let fid = String.trim fid in
  let summary = String.trim summary in
  if not (valid_slug slug) then
    Error "invalid slug (use lowercase a-z, 0-9, ., -, _, max 80 chars)"
  else if not (valid_kind kind) then
    Error "invalid kind (expected css, js, or patch)"
  else if not (valid_target_path target_path) then
    Error "invalid target_path (must be repo-relative without '..')"
  else
    match validate_content ~kind content with
    | Error m -> Error m
    | Ok () ->
        let content_hash = S.byte_hash content in
        S.byte_value_put pool ~hash:content_hash ~bytes:content;
        let now = Int64.of_float (Unix.time ()) in
        let version, history =
          match get_edit pool ~slug with
          | None -> (1, [])
          | Some (cur, _) ->
              let h = cap_history (rev_of_edit cur :: cur.history) in
              (cur.version + 1, h)
        in
        let ed =
          {
            slug;
            kind;
            target_path;
            fid;
            summary;
            enabled;
            version;
            content_hash;
            author = actor_name;
            updated_at = now;
            history;
          }
        in
        write_manifest pool ~actor_name ed;
        Ok ed

let restore_edit pool ~actor_name ~slug ?version ?disable () : (edit, string) result =
  let slug = String.trim slug in
  match get_edit pool ~slug with
  | None -> Error ("unknown live edit: " ^ slug)
  | Some (cur, _) -> (
      let now = Int64.of_float (Unix.time ()) in
      let next_ver = cur.version + 1 in
      let next_hist = cap_history (rev_of_edit cur :: cur.history) in
      match disable with
      | Some true ->
          let ed =
            {
              cur with
              enabled = false;
              version = next_ver;
              author = actor_name;
              updated_at = now;
              summary = "Disabled override (restored stock)";
              history = next_hist;
            }
          in
          write_manifest pool ~actor_name ed;
          Ok ed
      | _ -> (
          let target_rev =
            match version with
            | Some v -> List.find_opt (fun r -> r.rev_version = v) cur.history
            | None -> (
                match cur.history with
                | r :: _ -> Some r
                | [] -> None)
          in
          match target_rev with
          | None -> (
              match version with
              | Some v -> Error (Printf.sprintf "revision v%d not found for %s" v slug)
              | None ->
                  (* No prior revision: enable or report nothing to restore *)
                  if not cur.enabled then
                    let ed =
                      {
                        cur with
                        enabled = true;
                        version = next_ver;
                        author = actor_name;
                        updated_at = now;
                        summary = "Re-enabled v" ^ string_of_int cur.version;
                        history = next_hist;
                      }
                    in
                    write_manifest pool ~actor_name ed;
                    Ok ed
                  else Error ("no previous revision to restore for " ^ slug))
          | Some r -> (
              match S.byte_value_fetch pool r.rev_content_hash with
              | None -> Error ("missing CAS content blob for revision v" ^ string_of_int r.rev_version)
              | Some _ ->
                  let ed =
                    {
                      cur with
                      content_hash = r.rev_content_hash;
                      enabled = r.rev_enabled;
                      version = next_ver;
                      author = actor_name;
                      updated_at = now;
                      summary = Printf.sprintf "Restored v%d" r.rev_version;
                      history = next_hist;
                    }
                  in
                  write_manifest pool ~actor_name ed;
                  Ok ed)))

let export_json pool : J.t =
  let edits = list_edits pool in
  let items =
    List.map
      (fun (e : edit) ->
        let content = Option.value (S.byte_value_fetch pool e.content_hash) ~default:"" in
        edit_to_json ~content e)
      edits
  in
  `Assoc
    [
      ("exported_at", `Int (int_of_float (Unix.time ())));
      ("count", `Int (List.length items));
      ("edits", `List items);
    ]

let unique_heredoc_delim content slug =
  let base =
    "__TUNA_LIVE_EDIT_"
    ^ String.map (fun c -> match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' -> c | _ -> '_') slug
  in
  let rec pick n =
    let d = if n = 0 then base ^ "__" else Printf.sprintf "%s_%d__" base n in
    if contains_ci content d then pick (n + 1) else d
  in
  pick 0

let sh_single_quote s =
  let buf = Buffer.create (String.length s + 8) in
  Buffer.add_char buf '\'';
  String.iter
    (fun c ->
      if c = '\'' then Buffer.add_string buf "'\"'\"'" else Buffer.add_char buf c)
    s;
  Buffer.add_char buf '\'';
  Buffer.contents buf

let export_shell_script pool : string =
  let edits = list_edits pool in
  let buf = Buffer.create 2048 in
  Buffer.add_string buf "#!/usr/bin/env sh\n";
  Buffer.add_string buf "# Exported from Tuna Live Edits — run inside your repo root (e.g. wyo/)\n";
  Buffer.add_string buf "set -eu\n\n";
  List.iter
    (fun (e : edit) ->
      let content = Option.value (S.byte_value_fetch pool e.content_hash) ~default:"" in
      let rel =
        if e.kind = "patch" && e.target_path <> "" && valid_target_path e.target_path then
          e.target_path
        else
          let ext = match e.kind with "css" -> "css" | "js" -> "js" | _ -> "txt" in
          Printf.sprintf "tuna/live-overrides/%s.%s" e.slug ext
      in
      let delim = unique_heredoc_delim content e.slug in
      let q_rel = sh_single_quote rel in
      Buffer.add_string buf
        (Printf.sprintf "# %s (kind=%s v%d enabled=%b fid=%s)\n"
           e.slug e.kind e.version e.enabled (if e.fid = "" then "-" else e.fid));
      Buffer.add_string buf (Printf.sprintf "mkdir -p \"$(dirname %s)\"\n" q_rel);
      Buffer.add_string buf (Printf.sprintf "cat <<'%s' > %s\n%s" delim q_rel content);
      if content <> "" && content.[String.length content - 1] <> '\n' then
        Buffer.add_char buf '\n';
      Buffer.add_string buf (Printf.sprintf "%s\n\n" delim))
    edits;
  Buffer.add_string buf "git status --short\n";
  Buffer.contents buf

(* -- Authorization ----------------------------------------------------- *)

let can_write pool ~caller_id ~is_admin =
  is_admin || S.has_covering_grant pool caller_id prefix

(* -- JSON API (/api/live-edits) ---------------------------------------- *)

let api_list pool =
  let edits = list_edits pool in
  return
    ( 200,
      `Assoc
        [
          ("count", `Int (List.length edits));
          ("edits", `List (List.map (fun e -> edit_to_json e) edits));
        ] )

let api_get pool ~slug =
  match get_edit pool ~slug with
  | None -> return (404, `Assoc [ ("error", `String ("live edit not found: " ^ slug)) ])
  | Some (ed, content) ->
      return (200, `Assoc [ ("edit", edit_to_json ~content ed) ])

let api_put pool ~caller_id ~caller_name ~is_admin (j : J.t) =
  if not (can_write pool ~caller_id ~is_admin) then
    return (403, `Assoc [ ("error", `String "admin or live_edit/ grant required") ])
  else
    let slug = j_str "slug" "" j in
    let kind = j_str "kind" "" j in
    let target_path = j_str "target_path" "" j in
    let fid = j_str "fid" "" j in
    let summary = j_str "summary" "" j in
    let content = j_str "content" "" j in
    let enabled = j_bool "enabled" true j in
    match
      put_edit pool ~actor_name:caller_name ~slug ~kind ~target_path ~fid ~summary ~content
        ~enabled ()
    with
    | Error m -> return (400, `Assoc [ ("error", `String m) ])
    | Ok ed ->
        return (200, `Assoc [ ("ok", `Bool true); ("edit", edit_to_json ~content ed) ])

let api_restore pool ~caller_id ~caller_name ~is_admin ~slug (j : J.t) =
  if not (can_write pool ~caller_id ~is_admin) then
    return (403, `Assoc [ ("error", `String "admin or live_edit/ grant required") ])
  else
    let version =
      match J.Util.member "version" j with `Int v -> Some v | _ -> None
    in
    let disable =
      match J.Util.member "disable" j with `Bool b -> Some b | _ -> None
    in
    match restore_edit pool ~actor_name:caller_name ~slug ?version ?disable () with
    | Error m -> return (400, `Assoc [ ("error", `String m) ])
    | Ok ed ->
        let content = Option.value (S.byte_value_fetch pool ed.content_hash) ~default:"" in
        return (200, `Assoc [ ("ok", `Bool true); ("edit", edit_to_json ~content ed) ])

let api_export pool = return (200, export_json pool)

(* -- Browser UI (/feedback/live-edits) -------------------------------- *)

let kind_badge = function
  | "css" -> {|<span class="badge info">CSS</span>|}
  | "js" -> {|<span class="badge warn">JS</span>|}
  | _ -> {|<span class="badge muted">Patch</span>|}

let status_badge (e : edit) =
  if e.kind = "patch" then
    if e.enabled then {|<span class="badge info">Staged</span>|}
    else {|<span class="badge muted">Disabled</span>|}
  else if e.enabled then {|<span class="badge ok">Active</span>|}
  else {|<span class="badge muted">Disabled (Stock)</span>|}

let view_board pool (user : S.identity) (req : Web.req) =
  let edits = list_edits pool in
  let flash =
    match Web.query req "msg" with
    | Some m when String.trim m <> "" ->
        Printf.sprintf {|<p class="okmsg">%s</p>|} (L.esc m)
    | _ -> ""
  in
  let render_row (e : edit) =
    let content = Option.value (S.byte_value_fetch pool e.content_hash) ~default:"" in
    let fid_html =
      if e.fid <> "" then
        Printf.sprintf {|<a href="/feedback/%s"><code>%s</code></a>|}
          (L.esc e.fid) (L.esc e.fid)
      else {|<span class="muted">&mdash;</span>|}
    in
    let target_html =
      if e.target_path <> "" then Printf.sprintf {|<code>%s</code>|} (L.esc e.target_path)
      else {|<span class="muted">&mdash;</span>|}
    in
    let rev_opts =
      if e.history = [] then
        {|<option value="">No prior rev</option>|}
      else
        e.history
        |> List.map (fun (r : revision) ->
               Printf.sprintf {|<option value="%d">v%d (%s &middot; %s)</option>|}
                 r.rev_version r.rev_version (L.esc r.rev_author)
                 (if r.rev_enabled then "active" else "disabled"))
        |> String.concat ""
    in
    let actions =
      if not user.S.i_is_admin then
        {|<span class="muted" style="font-size:.82rem">Admin only</span>|}
      else
        let restore_form =
          if e.history <> [] then
            Printf.sprintf
              {|<form method="post" action="/feedback/live-edits/%s/restore" style="display:inline-flex;gap:.25rem;align-items:center">
  <select name="version" style="padding:.2rem .35rem;font-size:.8rem">%s</select>
  <button type="submit" style="padding:.2rem .5rem;font-size:.8rem">Restore</button>
</form>|}
              (L.esc e.slug) rev_opts
          else ""
        in
        let toggle_form =
          if e.enabled then
            Printf.sprintf
              {|<form method="post" action="/feedback/live-edits/%s/disable" style="display:inline">
  <button type="submit" style="padding:.2rem .5rem;font-size:.8rem">Disable (Stock)</button>
</form>|}
              (L.esc e.slug)
          else
            Printf.sprintf
              {|<form method="post" action="/feedback/live-edits/%s/restore" style="display:inline">
  <button type="submit" style="padding:.2rem .5rem;font-size:.8rem">Re-enable</button>
</form>|}
              (L.esc e.slug)
        in
        Printf.sprintf {|<div style="display:flex;flex-wrap:wrap;gap:.35rem">%s %s</div>|}
          restore_form toggle_form
    in
    Printf.sprintf
      {|<tr>
  <td>
    %s <strong>%s</strong> <span class="muted">v%d</span>
    <div class="muted" style="font-size:.82em">%s &middot; by %s &middot; %s</div>
    <details style="margin-top:.35rem">
      <summary class="muted" style="cursor:pointer;font-size:.8rem">Inspect content (%d bytes)</summary>
      <pre class="code" style="margin:.4rem 0 0 0;max-height:240px;overflow:auto">%s</pre>
    </details>
  </td>
  <td>%s</td>
  <td>%s</td>
  <td>%s</td>
  <td>%s</td>
</tr>|}
      (kind_badge e.kind) (L.esc e.slug) e.version
      (if e.summary = "" then "no summary" else L.esc e.summary)
      (L.esc e.author) (L.esc (Notes.iso_of_epoch e.updated_at))
      (String.length content) (L.esc content)
      (status_badge e) fid_html target_html actions
  in
  let table =
    if edits = [] then
      {|<div class="card"><p class="muted" style="margin:0">No live edits stored yet. Start a Fix Turn from <a href="/feedback">/feedback</a> or add an override below.</p></div>|}
    else
      Printf.sprintf
        {|<table><tr><th>Edit</th><th>State</th><th>Feedback</th><th>Repo Target</th><th>Restore / Rollback</th></tr>%s</table>|}
        (String.concat "" (List.map render_row edits))
  in
  let admin_form =
    if not user.S.i_is_admin then ""
    else
      {|<section class="card">
  <h3>Stage or Apply a Live Edit</h3>
  <form method="post" action="/feedback/live-edits/save">
    <div style="display:flex;flex-wrap:wrap;gap:.5rem;margin-bottom:.5rem">
      <input name="slug" placeholder="Slug (e.g. coverage-table-polish)" style="min-width:220px;flex:1" required>
      <select name="kind" style="width:160px">
        <option value="css">CSS (Live)</option>
        <option value="js">JS (Live)</option>
        <option value="patch">Repo Patch (Staged)</option>
      </select>
      <input name="target_path" placeholder="Repo target path (optional, e.g. tuna/server/lib/pages/feedback.ml)" style="min-width:260px;flex:2">
    </div>
    <div style="display:flex;flex-wrap:wrap;gap:.5rem;margin-bottom:.5rem">
      <input name="fid" placeholder="Feedback ID (optional)" style="width:220px">
      <input name="summary" placeholder="Short summary of this fix" style="flex:1;min-width:220px">
      <label style="display:inline-flex;align-items:center;gap:.35rem;font-size:.9rem"><input type="checkbox" name="enabled" value="1" checked> Active</label>
    </div>
    <div style="margin-bottom:.5rem">
      <textarea name="content" rows="6" style="width:100%;font-family:ui-monospace,monospace;font-size:.86rem" placeholder="CSS, JS, or staged file content..."></textarea>
    </div>
    <button class="primary" type="submit">Save Live Edit</button>
  </form>
</section>|}
  in
  L.page ~user ~title:"Live Edits & Rollback"
    (Printf.sprintf
       {|<p class="muted"><a href="/feedback">&larr; Back to Feedback</a></p>
<div style="display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:.75rem;margin-bottom:.75rem">
  <div>
    <h2 style="margin-bottom:.2rem">Live Edits &amp; Repo Sync</h2>
    <p class="muted" style="margin:0">Midden-backed live CSS/JS overrides and staged patches. Every edit is versioned with instant rollback to prior revisions or stock behavior, and exportable to the git repo.</p>
  </div>
  <div style="display:flex;gap:.5rem;flex-wrap:wrap">
    <a class="pill" href="/feedback/live-edits/export">Export JSON</a>
    <a class="pill active" href="/feedback/live-edits/export?format=sh">Download Repo Sync Script (.sh)</a>
  </div>
</div>
%s
%s
%s
<div class="card">
  <h3>Sync into Git Repo</h3>
  <p class="muted" style="margin-bottom:.4rem">Run the exported shell script inside your <code>wyo/</code> checkout, or use <code>tuna/scripts/sync-live-edits.sh</code> with a bearer token:</p>
  <pre class="code">TUNA_TOKEN=&lt;token&gt; sh tuna/scripts/sync-live-edits.sh https://tomatothrower.com</pre>
</div>|}
       flash table admin_form)

let save_post pool (user : S.identity) (req : Web.req) =
  if not user.S.i_is_admin then
    L.err_page ~code:403 ~user "Only workspace admins may save live edits."
  else
    Web.form ~csrf:false req >>= function
    | `Wrong_content_type -> L.err_page ~code:400 ~user "bad form submission"
    | `Ok fields -> (
        let get k = Option.value ~default:"" (List.assoc_opt k fields) in
        let enabled = List.assoc_opt "enabled" fields = Some "1" in
        match
          put_edit pool ~actor_name:user.S.i_name ~slug:(get "slug") ~kind:(get "kind")
            ~target_path:(get "target_path") ~fid:(get "fid") ~summary:(get "summary")
            ~content:(get "content") ~enabled ()
        with
        | Error m -> L.err_page ~code:400 ~user m
        | Ok ed ->
            Web.redirect req
              ("/feedback/live-edits?msg="
              ^ Web.url_encode (Printf.sprintf "Saved %s v%d" ed.slug ed.version)))

let restore_post pool (user : S.identity) (req : Web.req) =
  if not user.S.i_is_admin then
    L.err_page ~code:403 ~user "Only workspace admins may restore live edits."
  else
    let slug = Web.param req "slug" in
    Web.form ~csrf:false req >>= function
    | `Wrong_content_type -> L.err_page ~code:400 ~user "bad form submission"
    | `Ok fields -> (
        let version =
          match List.assoc_opt "version" fields with
          | Some s -> int_of_string_opt (String.trim s)
          | None -> None
        in
        match restore_edit pool ~actor_name:user.S.i_name ~slug ?version () with
        | Error m -> L.err_page ~code:400 ~user m
        | Ok ed ->
            Web.redirect req
              ("/feedback/live-edits?msg="
              ^ Web.url_encode (Printf.sprintf "Restored %s to v%d" ed.slug ed.version)))

let disable_post pool (user : S.identity) (req : Web.req) =
  if not user.S.i_is_admin then
    L.err_page ~code:403 ~user "Only workspace admins may disable live edits."
  else
    let slug = Web.param req "slug" in
    match restore_edit pool ~actor_name:user.S.i_name ~slug ~disable:true () with
    | Error m -> L.err_page ~code:400 ~user m
    | Ok ed ->
        Web.redirect req
          ("/feedback/live-edits?msg="
          ^ Web.url_encode (Printf.sprintf "Disabled %s (stock restored, v%d)" ed.slug ed.version))

let web_export pool (_user : S.identity) (req : Web.req) =
  match Web.query req "format" with
  | Some "sh" ->
      let script = export_shell_script pool in
      Web.respond ~code:200
        ~headers:
          [
            ("Content-Type", "text/x-shellscript; charset=utf-8");
            ("Content-Disposition", "attachment; filename=\"sync-live-edits.sh\"");
          ]
        script
  | _ ->
      Web.respond ~code:200
        ~headers:
          [
            ("Content-Type", "application/json");
            ("Content-Disposition", "attachment; filename=\"live-edits.json\"");
          ]
        (J.pretty_to_string (export_json pool))
