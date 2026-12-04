(* Tuna_server.Pages.Coverage: Midden-backed Jurisdiction Coverage Board
   (/coverage UI + /api/coverage Bearer JSON parity).

   Every read and write executes through Sabra programs (cov-list, cov-get,
   cov-put) under narrow per-request Midden grants (scope_schema="jurisdiction"),
   with whole-board live scorecard metrics driven by declarative Midden
   projections (`jurisdiction_states`, `jurisdiction_platforms`). *)

open Tuna_store.Direct
module Tree = Tuna.Tree
module S = Tuna_store.Store
module MC = Tuna_codec.Midden_codec
module L = Layout
module J = Yojson.Basic

let schema_name = "jurisdiction"
let page_size = 10
let run_fuel = 10_000_000
let run_size_cap = 200_000

let valid_states =
  [ "seeded"; "portal_mapped"; "harvester_live"; "needs_human"; "broken"; "covered" ]

let state_label = function
  | "seeded" -> "Seeded"
  | "portal_mapped" -> "Portal Mapped"
  | "harvester_live" -> "Harvester Live"
  | "needs_human" -> "Needs Human"
  | "broken" -> "Broken"
  | "covered" -> "Covered"
  | s -> s

let state_badge_class = function
  | "covered" | "harvester_live" -> "ok"
  | "portal_mapped" -> "info"
  | "needs_human" -> "warn"
  | "broken" -> "bad"
  | _ -> "muted"

let type_label = function
  | "county" -> "County"
  | "municipality" -> "Municipality"
  | "school_district" -> "School Dist"
  | "special_district" -> "Special Dist"
  | "township" -> "Township"
  | s -> s

let jid_entity_id jid =
  Midden.Entity_id.of_key ~namespace:"jurisdiction" (Notes.normalize_slug jid)

(* -- tree encode / decode ---------------------------------------------- *)

let rec nat n = if n <= 0 then Tree.Leaf else Tree.Stem (nat (n - 1))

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

let encode_tagged_record (fields : (int * Tree.t) list) : Tree.t =
  List.fold_right
    (fun (tag, v) tl -> Tree.Fork (Tree.Fork (nat tag, Tree.Fork (v, Tree.Leaf)), tl))
    fields Tree.Leaf

type item = {
  jid : string;
  county : string;
  unit_type : string;
  name : string;
  state : string;
  platform : string;
  population : int64;
  enrollment : int64;
  meetings : int64;
  portal_url : string;
  website : string;
  notes : string;
  who : string;
  updated : int64;
  head : string;
}

type bucket = {
  key : string;
  count : int64;
}

(* jurisdiction v1 schema fields in alphabetical order (tags 1..14):
   1=county, 2=enrollment, 3=jid, 4=meetings, 5=name, 6=notes, 7=platform,
   8=population, 9=portal-url, 10=state, 11=unit-type, 12=updated, 13=website, 14=who *)
let doc_tree_of_item (it : item) : Tree.t =
  let s = Tuna.Cstr.encode in
  let i = MC.int64_to_tree in
  encode_tagged_record
    [
      (1, s it.county);
      (2, i it.enrollment);
      (3, s it.jid);
      (4, i it.meetings);
      (5, s it.name);
      (6, s it.notes);
      (7, s it.platform);
      (8, i it.population);
      (9, s it.portal_url);
      (10, s it.state);
      (11, s it.unit_type);
      (12, i it.updated);
      (13, s it.website);
      (14, s it.who);
    ]

let item_of_get_tree t =
  match t with
  | Tree.Leaf -> Ok None
  | Tree.Fork (head_t, doc_t) -> (
      match Tuna.Cstr.decode head_t with
      | None -> Error "jurisdiction head was not a string"
      | Some head ->
          let fs = tagged_fields doc_t in
          Ok
            (Some
               {
                 head;
                 county = str_of_tag fs 1 ~default:"";
                 enrollment = int64_of_tag fs 2 ~default:0L;
                 jid = str_of_tag fs 3 ~default:"";
                 meetings = int64_of_tag fs 4 ~default:0L;
                 name = str_of_tag fs 5 ~default:"";
                 notes = str_of_tag fs 6 ~default:"";
                 platform = str_of_tag fs 7 ~default:"none";
                 population = int64_of_tag fs 8 ~default:0L;
                 portal_url = str_of_tag fs 9 ~default:"";
                 state = str_of_tag fs 10 ~default:"seeded";
                 unit_type = str_of_tag fs 11 ~default:"municipality";
                 updated = int64_of_tag fs 12 ~default:0L;
                 website = str_of_tag fs 13 ~default:"";
                 who = str_of_tag fs 14 ~default:"?";
               }))
  | _ -> Error "unexpected jurisdiction get shape"

(* jurisdiction_index columns (1..13):
   1=entity, 2=jid, 3=county, 4=unit-type, 5=name, 6=state, 7=platform,
   8=population, 9=enrollment, 10=meetings, 11=portal-url, 12=website, 13=updated *)
let list_of_tree t =
  match t with
  | Tree.Fork (rows_t, Tree.Fork (states_t, plats_t)) ->
      let rows =
        Prims.list_of_tree rows_t
        |> List.filter_map (fun rt ->
               let fs = tagged_fields rt in
               let jid = str_of_tag fs 2 ~default:"" in
               if jid = "" then None
               else
                 Some
                   {
                     jid;
                     county = str_of_tag fs 3 ~default:"";
                     unit_type = str_of_tag fs 4 ~default:"";
                     name = str_of_tag fs 5 ~default:jid;
                     state = str_of_tag fs 6 ~default:"seeded";
                     platform = str_of_tag fs 7 ~default:"none";
                     population = int64_of_tag fs 8 ~default:0L;
                     enrollment = int64_of_tag fs 9 ~default:0L;
                     meetings = int64_of_tag fs 10 ~default:0L;
                     portal_url = str_of_tag fs 11 ~default:"";
                     website = str_of_tag fs 12 ~default:"";
                     updated = int64_of_tag fs 13 ~default:0L;
                     notes = "";
                     who = "";
                     head = "";
                   })
      in
      let decode_buckets bt =
        Prims.list_of_tree bt
        |> List.filter_map (fun r ->
               let fs = tagged_fields r in
               let key = str_of_tag fs 1 ~default:"" in
               let count = int64_of_tag fs 2 ~default:0L in
               if key = "" then None else Some { key; count })
      in
      Some (rows, decode_buckets states_t, decode_buckets plats_t)
  | _ -> None

(* -- rim run helpers --------------------------------------------------- *)

let tree_str s = Tuna.Cstr.encode s

let mint_run pool ~caller_id ~name ~inputs ~prims =
  let rec mints acc = function
    | [] -> return (List.rev acc)
    | p :: rest ->
        S.mint_grant pool ~prim:p ~args_attenuation:"null"
          ~scope_schema:(Some schema_name) ~scope_namespace:(Some "local")
          ~caller:caller_id ~minted_by:(Some caller_id) ()
        >>= fun g -> mints (g.S.g_id :: acc) rest
  in
  mints [] prims >>= fun gids ->
  Coverage_seed.program_hash pool ~name >>= function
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

let parse_run_result (row : S.run) (journal : S.journal list) =
  match List.find_map (fun j -> j.S.j_error) journal with
  | Some err -> Error err
  | None -> (
      match row.S.r_status with
      | S.Run_status.Normal -> (
          match row.S.r_result_ternary with
          | None -> Error "run produced no result"
          | Some tern -> (
              match Tuna.Canon.of_string tern with
              | Error (off, msg) ->
                  Error (Printf.sprintf "unparseable at %d: %s" off msg)
              | Ok t -> Ok t))
      | st -> Error (Printf.sprintf "run ended %s" (S.Run_status.to_string st)))

(* -- core Midden/Sabra operations -------------------------------------- *)

let list_items pool ~caller_id ?(county = "") ?(state = "") ?(unit_type = "")
    ?(platform = "") ?(offset = 0) () =
  let add_if k v acc =
    let v = String.trim v in
    if v = "" then acc else (k ^ "=" ^ v) :: acc
  in
  let filter_s =
    []
    |> add_if "county" county
    |> add_if "state" state
    |> add_if "unit-type" unit_type
    |> add_if "platform" platform
    |> List.rev
    |> String.concat "&"
  in
  let cursor_s = if offset <= 0 then "" else string_of_int offset in
  mint_run pool ~caller_id ~name:"cov-list"
    ~inputs:[ tree_str filter_s; tree_str cursor_s; tree_str "100" ]
    ~prims:[ "midden/query" ]
  >>= function
  | Error m -> return (Error m)
  | Ok (row, journal) -> (
      match parse_run_result row journal with
      | Error m -> return (Error m)
      | Ok t -> (
          match list_of_tree t with
          | None -> return (Error "cov-list answered unexpected shape")
          | Some x -> return (Ok (row, x))))

let get_item pool ~caller_id ~jid =
  let jid = Notes.normalize_slug jid in
  if jid = "" then return (Error "jid is required")
  else
    let entity = jid_entity_id jid in
    mint_run pool ~caller_id ~name:"cov-get" ~inputs:[ tree_str entity ]
      ~prims:[ "midden/get" ]
    >>= function
    | Error m -> return (Error m)
    | Ok (row, journal) -> (
        match parse_run_result row journal with
        | Error m -> return (Error m)
        | Ok t -> (
            match item_of_get_tree t with
            | Error m -> return (Error m)
            | Ok opt -> return (Ok (row, opt))))

let put_item pool ~caller_id ~caller_name ~(it : item) ?prev_head () =
  let jid = Notes.normalize_slug it.jid in
  if jid = "" then return (Error "jid is required")
  else if String.trim it.name = "" then return (Error "name is required")
  else
    let resolve_prev () =
      match prev_head with
      | Some ph -> return (Ok (String.trim ph))
      | None -> (
          get_item pool ~caller_id ~jid >>= function
          | Error m -> return (Error m)
          | Ok (_, Some cur) -> return (Ok cur.head)
          | Ok (_, None) -> return (Ok ""))
    in
    resolve_prev () >>= function
    | Error m -> return (Error m)
    | Ok prev ->
        let state =
          let s = String.trim it.state in
          if List.mem s valid_states then s else "seeded"
        in
        let platform =
          let p = String.trim it.platform in
          if p = "" then "none" else p
        in
        let norm_it =
          {
            it with
            jid;
            state;
            platform;
            who = caller_name;
            updated = Int64.of_float (Unix.time ());
          }
        in
        let entity = jid_entity_id jid in
        let doc = doc_tree_of_item norm_it in
        mint_run pool ~caller_id ~name:"cov-put"
          ~inputs:[ tree_str entity; tree_str prev; doc ]
          ~prims:[ "midden/put" ]
        >>= function
        | Error m -> return (Error m)
        | Ok (row, journal) -> (
            match parse_run_result row journal with
            | Error m -> return (Error m)
            | Ok res_t -> (
                match Tuna.Cstr.decode res_t with
                | None -> return (Error "cov-put returned non-string head")
                | Some head -> return (Ok (row, head, norm_it))))

let set_state pool ~caller_id ~caller_name ~jid ~new_state ?notes () =
  if not (List.mem new_state valid_states) then
    return (Error ("invalid state: " ^ new_state))
  else
    get_item pool ~caller_id ~jid >>= function
    | Error m -> return (Error m)
    | Ok (_, None) -> return (Error ("unknown jurisdiction: " ^ jid))
    | Ok (_, Some cur) ->
        let updated =
          {
            cur with
            state = new_state;
            notes = Option.value ~default:cur.notes notes;
          }
        in
        put_item pool ~caller_id ~caller_name ~it:updated ~prev_head:cur.head ()

(* -- HTML Coverage Board (/coverage) ----------------------------------- *)

let fmt_num n =
  if n <= 0L then "&mdash;"
  else
    let s = Int64.to_string n in
    let len = String.length s in
    let buf = Buffer.create (len + 4) in
    String.iteri
      (fun i c ->
        if i > 0 && (len - i) mod 3 = 0 then Buffer.add_char buf ',';
        Buffer.add_char buf c)
      s;
    Buffer.contents buf

let view_board pool user req =
  let county = Option.value ~default:"" (Web.query req "county") in
  let state = Option.value ~default:"" (Web.query req "state") in
  let unit_type = Option.value ~default:"" (Web.query req "type") in
  let platform = Option.value ~default:"" (Web.query req "platform") in
  let offset =
    match Web.query req "offset" with
    | Some s -> ( match int_of_string_opt s with Some n when n >= 0 -> n | _ -> 0)
    | None -> 0
  in
  list_items pool ~caller_id:user.S.i_id ~county ~state ~unit_type ~platform
    ~offset ()
  >>= function
  | Error m -> L.err_page ~user m
  | Ok (_row, (rows, states, plats)) ->
      let count_of k =
        match List.find_opt (fun b -> b.key = k) states with
        | Some b -> b.count
        | None -> 0L
      in
      let total =
        List.fold_left (fun acc b -> Int64.add acc b.count) 0L states
      in
      let mapped =
        Int64.add (count_of "portal_mapped")
          (Int64.add (count_of "harvester_live") (count_of "covered"))
      in
      let live = Int64.add (count_of "harvester_live") (count_of "covered") in
      let needs_human = count_of "needs_human" in
      let triage = Int64.add (count_of "seeded") (count_of "broken") in
      let qs_keep ?(st = state) ?(ut = unit_type) ?(pl = platform) () =
        let parts = [] in
        let add k v acc = if v = "" then acc else (k ^ "=" ^ L.esc v) :: acc in
        let ps =
          parts |> add "county" county |> add "state" st |> add "type" ut
          |> add "platform" pl |> List.rev
        in
        match ps with [] -> "/coverage" | xs -> "/coverage?" ^ String.concat "&" xs
      in
      let state_pills =
        let pill st lbl ct =
          let act = if state = st then " active" else "" in
          Printf.sprintf {|<a class="pill%s" href="%s">%s (%Ld)</a>|} act
            (qs_keep ~st ()) (L.esc lbl) ct
        in
        String.concat ""
          (pill "" "All" total
          :: List.map (fun s -> pill s (state_label s) (count_of s)) valid_states)
      in
      let type_pills =
        let tpill ut lbl =
          let act = if unit_type = ut then " active" else "" in
          Printf.sprintf {|<a class="pill%s" href="%s">%s</a>|} act
            (qs_keep ~ut ()) (L.esc lbl)
        in
        String.concat ""
          [
            tpill "" "All types";
            tpill "county" "County";
            tpill "municipality" "Municipalities";
            tpill "school_district" "School Boards";
          ]
      in
      let plat_pills =
        let active_all = if platform = "" then " active" else "" in
        let all_p =
          Printf.sprintf {|<a class="pill%s" href="%s">All platforms</a>|}
            active_all (qs_keep ~pl:"" ())
        in
        let ps =
          plats
          |> List.filter (fun b -> b.key <> "" && b.key <> "none")
          |> List.sort (fun a b -> compare b.count a.count)
          |> List.map (fun b ->
                 let act = if platform = b.key then " active" else "" in
                 Printf.sprintf {|<a class="pill%s" href="%s">%s (%Ld)</a>|} act
                   (qs_keep ~pl:b.key ()) (L.esc b.key) b.count)
        in
        String.concat "" (all_p :: ps)
      in
      let render_row (it : item) =
        let size_str =
          if it.unit_type = "school_district" then
            if it.enrollment > 0L then fmt_num it.enrollment ^ " students"
            else "&mdash;"
          else if it.population > 0L then fmt_num it.population
          else "&mdash;"
        in
        let link_html =
          if it.portal_url <> "" then
            Printf.sprintf
              {|<a href="%s" target="_blank" rel="noopener"><strong>%s</strong> &#8599;</a>|}
              (L.esc it.portal_url) (L.esc it.platform)
          else if it.website <> "" then
            Printf.sprintf
              {|<a class="muted" href="%s" target="_blank" rel="noopener">website &#8599;</a>|}
              (L.esc it.website)
          else {|<span class="muted">none</span>|}
        in
        let state_opts =
          List.map
            (fun s ->
              let sel = if s = it.state then " selected" else "" in
              Printf.sprintf {|<option value="%s"%s>%s</option>|} (L.esc s) sel
                (L.esc (state_label s)))
            valid_states
          |> String.concat ""
        in
        let note_cta =
          if it.state = "needs_human" then
            Printf.sprintf
              {|<a class="badge warn" href="/notes/%s" style="margin-left:.45rem">Why? Open brief &rarr;</a>|}
              (L.esc it.jid)
          else if it.state = "harvester_live" || it.state = "covered" then
            Printf.sprintf
              {|<a class="badge ok" href="/notes/%s" style="margin-left:.45rem">Meetings &rarr;</a>|}
              (L.esc it.jid)
          else
            Printf.sprintf
              {|<a class="muted" href="/notes/%s" style="margin-left:.45rem;font-size:.85rem">Note &rarr;</a>|}
              (L.esc it.jid)
        in
        Printf.sprintf
          {|<tr>
  <td><strong>%s</strong><button type="button" class="ask-btn" data-ask-schema="jurisdiction" data-ask-id="%s" data-ask-label="%s" title="Ask about this jurisdiction">?</button><div class="muted" style="font-size:.82em">%s &middot; %s</div></td>
  <td><span class="badge muted">%s</span></td>
  <td style="text-align:right;white-space:nowrap">%s</td>
  <td><span class="badge %s">%s</span></td>
  <td>%s</td>
  <td style="text-align:right">%Ld</td>
  <td style="white-space:nowrap">
    <form method="post" action="/coverage/%s/state" style="display:inline-flex;gap:.25rem;align-items:center">
      <select name="state" style="padding:.18rem .35rem;font-size:.82rem">%s</select>
      <button type="submit" style="padding:.18rem .45rem;font-size:.8rem">Save</button>
    </form>
    %s
  </td>
</tr>|}
          (L.esc it.name) (L.esc it.jid) (L.esc it.name) (L.esc it.county)
          (L.esc it.jid) (L.esc (type_label it.unit_type)) size_str
          (state_badge_class it.state) (L.esc (state_label it.state)) link_html
          it.meetings (L.esc it.jid) state_opts note_cta
      in
      let table =
        if rows = [] then
          {|<div class="card"><p class="muted" style="margin:0">No jurisdictions match this filter yet.</p></div>|}
        else
          Printf.sprintf
            {|<table>
<tr><th>Jurisdiction</th><th>Type</th><th style="text-align:right">Pop / Enr</th><th>State</th><th>Portal / Site</th><th style="text-align:right">Mtgs</th><th>Actions</th></tr>
%s
</table>|}
            (String.concat "" (List.map render_row rows))
      in
      let pager =
        let prev_l =
          if offset > 0 then
            let p = max 0 (offset - page_size) in
            let sep = if String.contains (qs_keep ()) '?' then "&" else "?" in
            Printf.sprintf {|<a class="pill" href="%s%soffset=%d">&larr; Previous</a>|}
              (qs_keep ()) sep p
          else ""
        in
        let next_l =
          if List.length rows >= page_size then
            let sep = if String.contains (qs_keep ()) '?' then "&" else "?" in
            Printf.sprintf {|<a class="pill" href="%s%soffset=%d">Next %d &rarr;</a>|}
              (qs_keep ()) sep (offset + page_size) page_size
          else ""
        in
        if prev_l = "" && next_l = "" then ""
        else Printf.sprintf {|<div class="pill-bar">%s%s</div>|} prev_l next_l
      in
      let pct_mapped =
        if total = 0L then 0
        else Int64.to_int (Int64.div (Int64.mul mapped 100L) total)
      in
      L.page ~user ~title:"Coverage"
        (Printf.sprintf
           {|<div style="display:flex;align-items:center;justify-content:space-between;flex-wrap:wrap;gap:.75rem;margin-bottom:.35rem">
  <h2 style="margin:0">Illinois Coverage Board</h2>
  <div class="pill-bar" style="margin:0">
    <a class="pill active" href="/coverage">Table View</a>
    <a class="pill" href="/coverage/map">Map View</a>
  </div>
</div>
<p class="muted">Live acquisition status for every tracked county, municipality, and school board. Click <strong>Note &rarr;</strong> on any body to open its linked outline workspace, or switch to <strong>Map View</strong> for PostGIS boundaries.</p>
<div class="stat-grid">
  <div class="stat-card"><div class="stat-val">%Ld</div><div class="stat-lbl">Total Bodies Tracked</div></div>
  <div class="stat-card"><div class="stat-val">%Ld <span class="muted" style="font-size:.9rem">(%d%%)</span></div><div class="stat-lbl">Portals Mapped</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--ok-fg,#a6d189)">%Ld</div><div class="stat-lbl">Tier 1 Digital Live</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--warn-fg,#dbb65f)">%Ld</div><div class="stat-lbl">Tier 2 Needs Human</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--bad-fg,#e67172)">%Ld</div><div class="stat-lbl">Seeded / Triage / Broken</div></div>
</div>
<div class="pill-bar">%s</div>
<div class="pill-bar">%s</div>
<div class="pill-bar">%s</div>
%s
%s|}
           total mapped pct_mapped live needs_human triage state_pills type_pills
           plat_pills table pager)

let state_post pool user req =
  let jid = Web.param req "jid" in
  Web.form ~csrf:false req >>= function
  | `Wrong_content_type -> L.err_page ~user "bad form submission"
  | `Ok fields ->
      let new_state = Option.value ~default:"" (List.assoc_opt "state" fields) in
      set_state pool ~caller_id:user.S.i_id ~caller_name:user.S.i_name ~jid
        ~new_state ()
      >>= function
      | Error m -> L.err_page ~user m
      | Ok _ -> Web.redirect req "/coverage"

(* -- JSON API (/api/coverage) ------------------------------------------ *)

let item_to_json (it : item) =
  `Assoc
    [
      ("jid", `String it.jid);
      ("county", `String it.county);
      ("unit_type", `String it.unit_type);
      ("name", `String it.name);
      ("state", `String it.state);
      ("platform", `String it.platform);
      ("population", `Int (Int64.to_int it.population));
      ("enrollment", `Int (Int64.to_int it.enrollment));
      ("meetings", `Int (Int64.to_int it.meetings));
      ("portal_url", `String it.portal_url);
      ("website", `String it.website);
      ("notes", `String it.notes);
      ("who", `String it.who);
      ("updated", `Int (Int64.to_int it.updated));
      ("head", `String it.head);
    ]

let bucket_to_json (b : bucket) =
  `Assoc [ ("key", `String b.key); ("count", `Int (Int64.to_int b.count)) ]

let api_list pool ~caller_id req =
  let county = Option.value ~default:"" (Web.query req "county") in
  let state = Option.value ~default:"" (Web.query req "state") in
  let unit_type = Option.value ~default:"" (Web.query req "type") in
  let platform = Option.value ~default:"" (Web.query req "platform") in
  let offset =
    match Web.query req "offset" with
    | Some s -> ( match int_of_string_opt s with Some n when n >= 0 -> n | _ -> 0)
    | None -> 0
  in
  list_items pool ~caller_id ~county ~state ~unit_type ~platform ~offset ()
  >>= function
  | Error m -> return (500, `Assoc [ ("error", `String m) ])
  | Ok (row, (rows, states, plats)) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("items", `List (List.map item_to_json rows));
              ("states", `List (List.map bucket_to_json states));
              ("platforms", `List (List.map bucket_to_json plats));
            ] )

let api_get pool ~caller_id ~jid =
  get_item pool ~caller_id ~jid >>= function
  | Error m -> return (400, `Assoc [ ("error", `String m) ])
  | Ok (row, None) ->
      return
        ( 404,
          `Assoc
            [
              ("error", `String ("jurisdiction not found: " ^ jid));
              ("run_id", `String row.S.r_id);
            ] )
  | Ok (row, Some it) ->
      return
        ( 200,
          `Assoc [ ("run_id", `String row.S.r_id); ("item", item_to_json it) ] )

let api_put pool ~caller_id ~caller_name ~jid (j : J.t) =
  let str k d = match J.Util.member k j with `String s -> s | _ -> d in
  let int64 k d =
    match J.Util.member k j with
    | `Int n -> Int64.of_int n
    | `Float f -> Int64.of_float f
    | _ -> d
  in
  let prev_head =
    match J.Util.member "prev_head" j with `String s -> Some s | _ -> None
  in
  let it =
    {
      jid;
      county = str "county" "";
      unit_type = str "unit_type" "municipality";
      name = str "name" jid;
      state = str "state" "seeded";
      platform = str "platform" "none";
      population = int64 "population" 0L;
      enrollment = int64 "enrollment" 0L;
      meetings = int64 "meetings" 0L;
      portal_url = str "portal_url" "";
      website = str "website" "";
      notes = str "notes" "";
      who = caller_name;
      updated = 0L;
      head = "";
    }
  in
  put_item pool ~caller_id ~caller_name ~it ?prev_head () >>= function
  | Error m -> return (400, `Assoc [ ("error", `String m) ])
  | Ok (row, head, saved) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("head", `String head);
              ("item", item_to_json { saved with head });
            ] )
