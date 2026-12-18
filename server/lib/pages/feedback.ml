(* Tuna_server.Pages.Feedback: Bugs (Fast Factory Lane) & Feature Requests
   (Human Design Review / RFC Lane), backed by Midden `feedback` v1 + Sabra
   programs (fb-list, fb-get, fb-put) with CAS details storage.

   Every submission captures optional page/entity context (`context_url`,
   `context_entity`) so Factory agents can reproduce bugs immediately and
   Feature Requests can graduate into linked Outline RFCs (/notes/rfc-<fid>)
   before any scope-changing code is written. *)

open Tuna_store.Direct
module Tree = Tuna.Tree
module S = Tuna_store.Store
module MC = Tuna_codec.Midden_codec
module L = Layout
module J = Yojson.Basic

let schema_name = "feedback"
let page_size = 12
let run_fuel = 10_000_000
let run_size_cap = 200_000

let valid_kinds = [ "bug"; "feature" ]

let valid_statuses =
  [ "open"; "needs_review"; "approved"; "in_progress"; "fixed"; "declined" ]

let status_label = function
  | "open" -> "Open (Factory)"
  | "needs_review" -> "Needs Review"
  | "approved" -> "Approved"
  | "in_progress" -> "In Progress"
  | "fixed" -> "Done / Fixed"
  | "declined" -> "Declined"
  | s -> s

let status_badge_class = function
  | "fixed" | "approved" -> "ok"
  | "open" -> "bad"
  | "needs_review" | "in_progress" -> "warn"
  | _ -> "muted"

let fresh_fid ~kind =
  let ic = open_in_bin "/dev/urandom" in
  let raw = really_input_string ic 3 in
  close_in ic;
  let hex = Buffer.create 6 in
  String.iter (fun c -> Buffer.add_string hex (Printf.sprintf "%02x" (Char.code c))) raw;
  let prefix = if kind = "feature" then "feat" else "bug" in
  Printf.sprintf "%s-%Ld-%s" prefix (Int64.of_float (Unix.time ())) (Buffer.contents hex)

let fid_entity_id fid =
  Midden.Entity_id.of_key ~namespace:"feedback" (Notes.normalize_slug fid)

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
  fid : string;
  kind : string;
  status : string;
  title : string;
  details : string;
  context_url : string;
  context_entity : string;
  rfc_slug : string;
  who : string;
  created : int64;
  head : string;
}

type bucket = {
  key : string;
  count : int64;
}

(* feedback v1 schema fields in alphabetical order (tags 1..10):
   1=context-entity, 2=context-url, 3=created, 4=details, 5=fid,
   6=kind, 7=rfc-slug, 8=status, 9=title, 10=who *)
let doc_tree_of_item (it : item) ~details_ref : Tree.t =
  let s = Tuna.Cstr.encode in
  let i = MC.int64_to_tree in
  encode_tagged_record
    [
      (1, s it.context_entity);
      (2, s it.context_url);
      (3, i it.created);
      (4, s details_ref);
      (5, s it.fid);
      (6, s it.kind);
      (7, s it.rfc_slug);
      (8, s it.status);
      (9, s it.title);
      (10, s it.who);
    ]

let item_of_get_tree pool t =
  match t with
  | Tree.Leaf -> Ok None
  | Tree.Fork (head_t, doc_t) -> (
      match Tuna.Cstr.decode head_t with
      | None -> Error "feedback head was not a string"
      | Some head ->
          let fs = tagged_fields doc_t in
          let raw_details = str_of_tag fs 4 ~default:"" in
          Ok
            (Some
               {
                 head;
                 context_entity = str_of_tag fs 1 ~default:"";
                 context_url = str_of_tag fs 2 ~default:"";
                 created = int64_of_tag fs 3 ~default:0L;
                 details = Notes.resolve_body pool raw_details;
                 fid = str_of_tag fs 5 ~default:"";
                 kind = str_of_tag fs 6 ~default:"bug";
                 rfc_slug = str_of_tag fs 7 ~default:"";
                 status = str_of_tag fs 8 ~default:"open";
                 title = str_of_tag fs 9 ~default:"";
                 who = str_of_tag fs 10 ~default:"?";
               }))
  | _ -> Error "unexpected feedback get shape"

(* feedback_index columns (1..10):
   1=entity, 2=fid, 3=kind, 4=status, 5=title, 6=context-url,
   7=context-entity, 8=rfc-slug, 9=who, 10=created *)
let list_of_tree t =
  match t with
  | Tree.Fork (rows_t, Tree.Fork (kinds_t, statuses_t)) ->
      let rows =
        Prims.list_of_tree rows_t
        |> List.filter_map (fun rt ->
               let fs = tagged_fields rt in
               let fid = str_of_tag fs 2 ~default:"" in
               if fid = "" then None
               else
                 Some
                   {
                     fid;
                     kind = str_of_tag fs 3 ~default:"bug";
                     status = str_of_tag fs 4 ~default:"open";
                     title = str_of_tag fs 5 ~default:fid;
                     context_url = str_of_tag fs 6 ~default:"";
                     context_entity = str_of_tag fs 7 ~default:"";
                     rfc_slug = str_of_tag fs 8 ~default:"";
                     who = str_of_tag fs 9 ~default:"?";
                     created = int64_of_tag fs 10 ~default:0L;
                     details = "";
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
      Some (rows, decode_buckets kinds_t, decode_buckets statuses_t)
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
  Feedback_seed.program_hash pool ~name >>= function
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

let list_items pool ~caller_id ?(kind = "") ?(status = "") ?(offset = 0) () =
  let add_if k v acc =
    let v = String.trim v in
    if v = "" then acc else (k ^ "=" ^ v) :: acc
  in
  let filter_s =
    [] |> add_if "kind" kind |> add_if "status" status |> List.rev
    |> String.concat "&"
  in
  let cursor_s = if offset <= 0 then "" else string_of_int offset in
  mint_run pool ~caller_id ~name:"fb-list"
    ~inputs:[ tree_str filter_s; tree_str cursor_s; tree_str "50" ]
    ~prims:[ "midden/query" ]
  >>= function
  | Error m -> return (Error m)
  | Ok (row, journal) -> (
      match parse_run_result row journal with
      | Error m -> return (Error m)
      | Ok t -> (
          match list_of_tree t with
          | None -> return (Error "fb-list answered unexpected shape")
          | Some x -> return (Ok (row, x))))

let get_item pool ~caller_id ~fid =
  let fid = Notes.normalize_slug fid in
  if fid = "" then return (Error "fid is required")
  else
    let entity = fid_entity_id fid in
    mint_run pool ~caller_id ~name:"fb-get" ~inputs:[ tree_str entity ]
      ~prims:[ "midden/get" ]
    >>= function
    | Error m -> return (Error m)
    | Ok (row, journal) -> (
        match parse_run_result row journal with
        | Error m -> return (Error m)
        | Ok t -> (
            match item_of_get_tree pool t with
            | Error m -> return (Error m)
            | Ok opt -> return (Ok (row, opt))))

let create_item pool ~caller_id ~caller_name ~kind ~title ?(details = "")
    ?(context_url = "") ?(context_entity = "") () =
  let kind = if kind = "feature" then "feature" else "bug" in
  let title = String.trim title in
  if title = "" then return (Error "a title is required")
  else
    match Notes.store_body_ref pool details with
    | Error m -> return (Error m)
    | Ok details_ref ->
        let fid = fresh_fid ~kind in
        let status = if kind = "feature" then "needs_review" else "open" in
        let rfc_slug = if kind = "feature" then "rfc-" ^ fid else "" in
        let it =
          {
            fid;
            kind;
            status;
            title;
            details;
            context_url = String.trim context_url;
            context_entity = String.trim context_entity;
            rfc_slug;
            who = caller_name;
            created = Int64.of_float (Unix.time ());
            head = "";
          }
        in
        let entity = fid_entity_id fid in
        let doc = doc_tree_of_item it ~details_ref in
        mint_run pool ~caller_id ~name:"fb-put"
          ~inputs:[ tree_str entity; tree_str ""; doc ]
          ~prims:[ "midden/put" ]
        >>= function
        | Error m -> return (Error m)
        | Ok (row, journal) -> (
            match parse_run_result row journal with
            | Error m -> return (Error m)
            | Ok res_t -> (
                match Tuna.Cstr.decode res_t with
                | None -> return (Error "fb-put returned non-string head")
                | Some head ->
                    (* For Feature Requests, auto-seed a linked Outline RFC note
                       so design review happens inside /notes before coding *)
                    (if kind = "feature" && rfc_slug <> "" then
                       let rfc_md =
                         Printf.sprintf
                           "Feature Request `%s` submitted by **%s** (Status: `needs_review`).\n\n\
                            ## Problem / User Request\n\
                            - %s\n\n\
                            ## Context\n\
                            - Submitted from: %s\n\
                            - Linked entity: %s\n\n\
                            ## Design & Spec Impact (Human Review Gate)\n\
                            - TODO Confirm scope fits [[roadmap]] and does not bloat v1\n\
                            - TODO Draft `.borg` chapter / schema changes before opening Factory execution\n\
                            - TODO Approve or decline on `/feedback?kind=feature`"
                           fid caller_name
                           (if String.trim details <> "" then String.trim details else title)
                           (if it.context_url <> "" then it.context_url else "workspace")
                           (if it.context_entity <> "" then "[[" ^ it.context_entity ^ "]]" else "none")
                       in
                       ignore
                         (Notes.save_note pool ~caller_id ~caller_name
                            ~slug:rfc_slug ~title:("RFC: " ^ title)
                            ~folder:"rfcs" ~body:rfc_md ()));
                    return (Ok (row, head, { it with head }))))

let update_status pool ~caller_id ~fid ~new_status =
  if not (List.mem new_status valid_statuses) then
    return (Error ("invalid status: " ^ new_status))
  else
    get_item pool ~caller_id ~fid >>= function
    | Error m -> return (Error m)
    | Ok (_, None) -> return (Error ("unknown feedback item: " ^ fid))
    | Ok (_, Some cur) -> (
        match Notes.store_body_ref pool cur.details with
        | Error m -> return (Error m)
        | Ok details_ref ->
            let updated = { cur with status = new_status } in
            let entity = fid_entity_id cur.fid in
            let doc = doc_tree_of_item updated ~details_ref in
            mint_run pool ~caller_id ~name:"fb-put"
              ~inputs:[ tree_str entity; tree_str cur.head; doc ]
              ~prims:[ "midden/put" ]
            >>= function
            | Error m -> return (Error m)
            | Ok (row, journal) -> (
                match parse_run_result row journal with
                | Error m -> return (Error m)
                | Ok res_t -> (
                    match Tuna.Cstr.decode res_t with
                    | None -> return (Error "fb-put returned non-string head")
                    | Some head -> return (Ok (row, head, { updated with head })))))

(* -- HTML UI (/feedback) ----------------------------------------------- *)

let view_board pool user req =
  let kind =
    match Web.query req "kind" with
    | Some ("bug" as k) | Some ("feature" as k) -> k
    | _ -> ""
  in
  let status = Option.value ~default:"" (Web.query req "status") in
  let from_url = Option.value ~default:"" (Web.query req "from") in
  let from_entity = Option.value ~default:"" (Web.query req "entity") in
  let offset =
    match Web.query req "offset" with
    | Some s -> ( match int_of_string_opt s with Some n when n >= 0 -> n | _ -> 0)
    | None -> 0
  in
  list_items pool ~caller_id:user.S.i_id ~kind ~status ~offset () >>= function
  | Error m -> L.err_page ~user m
  | Ok (_row, (rows, kinds, statuses)) ->
      let count_in xs k =
        match List.find_opt (fun b -> b.key = k) xs with
        | Some b -> b.count
        | None -> 0L
      in
      let bug_ct = count_in kinds "bug" in
      let feat_ct = count_in kinds "feature" in
      let open_bugs = count_in statuses "open" in
      let review_ct = count_in statuses "needs_review" in
      let fixed_ct = count_in statuses "fixed" in
      let tab k lbl ct =
        let act = if kind = k then " active" else "" in
        let href = if k = "" then "/feedback" else "/feedback?kind=" ^ k in
        Printf.sprintf {|<a class="pill%s" href="%s">%s (%Ld)</a>|} act href
          (L.esc lbl) ct
      in
      let tabs =
        String.concat ""
          [
            tab "" "All" (Int64.add bug_ct feat_ct);
            tab "bug" "Bugs (Factory Lane)" bug_ct;
            tab "feature" "Feature Requests (RFC Review)" feat_ct;
            {|<a class="pill" href="/feedback/live-edits">Live Edits &amp; Rollback</a>|};
          ]
      in
      let render_row (it : item) =
        let kind_badge =
          if it.kind = "feature" then {|<span class="badge info">Feature</span>|}
          else {|<span class="badge bad">Bug</span>|}
        in
        let ctx_html =
          let parts = [] in
          let parts =
            if it.context_url <> "" then
              Printf.sprintf {|<code>%s</code>|} (L.esc it.context_url) :: parts
            else parts
          in
          let parts =
            if it.context_entity <> "" then
              Printf.sprintf {|<a href="/notes/%s">%s</a>|}
                (L.esc it.context_entity) (L.esc it.context_entity)
              :: parts
            else parts
          in
          match List.rev parts with
          | [] -> {|<span class="muted">&mdash;</span>|}
          | xs -> String.concat " &middot; " xs
        in
        let rfc_html =
          if it.rfc_slug <> "" then
            Printf.sprintf
              {|<a class="badge info" href="/notes/%s" style="margin-left:.4rem">Open RFC &rarr;</a>|}
              (L.esc it.rfc_slug)
          else ""
        in
        let status_opts =
          List.map
            (fun s ->
              let sel = if s = it.status then " selected" else "" in
              Printf.sprintf {|<option value="%s"%s>%s</option>|} (L.esc s) sel
                (L.esc (status_label s)))
            valid_statuses
          |> String.concat ""
        in
        let fix_btn =
          if user.S.i_is_admin then
            Printf.sprintf
              {|<form method="post" action="/feedback/%s/fix" style="display:inline;margin-left:.35rem">
      <button type="submit" style="padding:.18rem .5rem;font-size:.8rem">Start Fix Turn</button>
    </form>|}
              (L.esc it.fid)
          else ""
        in
        Printf.sprintf
          {|<tr>
  <td>%s <a href="/feedback/%s"><strong>%s</strong></a><button type="button" class="ask-btn" data-ask-schema="feedback" data-ask-id="%s" data-ask-label="%s" title="Ask about this feedback item">?</button><div class="muted" style="font-size:.82em">by %s &middot; %s</div></td>
  <td><span class="badge %s">%s</span></td>
  <td>%s</td>
  <td style="white-space:nowrap">
    <form method="post" action="/feedback/%s/status" style="display:inline-flex;gap:.25rem;align-items:center">
      <select name="status" style="padding:.18rem .35rem;font-size:.82rem">%s</select>
      <button type="submit" style="padding:.18rem .45rem;font-size:.8rem">Save</button>
    </form>
    %s
    %s
  </td>
</tr>|}
          kind_badge (L.esc it.fid) (L.esc it.title) (L.esc it.fid) (L.esc it.title) (L.esc it.who)
          (L.esc (Notes.iso_of_epoch it.created))
          (status_badge_class it.status) (L.esc (status_label it.status))
          ctx_html (L.esc it.fid) status_opts fix_btn rfc_html
      in
      let table =
        if rows = [] then
          {|<div class="card"><p class="muted" style="margin:0">No bugs or feature requests logged yet — submit one above.</p></div>|}
        else
          Printf.sprintf
            {|<table><tr><th>Item</th><th>Status</th><th>Context</th><th>Actions</th></tr>%s</table>|}
            (String.concat "" (List.map render_row rows))
      in
      let sel_bug = if kind <> "feature" then " selected" else "" in
      let sel_feat = if kind = "feature" then " selected" else "" in
      L.page ~user ~title:"Feedback"
        (Printf.sprintf
           {|<h2>Bugs &amp; Feature Requests</h2>
<p class="muted"><strong>Bugs</strong> enter the fast Factory queue (<code>open</code>). <strong>Feature Requests</strong> enter human design review (<code>needs_review</code>) with an auto-created Outline RFC before any scope change ships.</p>
<div class="stat-grid">
  <div class="stat-card"><div class="stat-val" style="color:var(--bad-fg,#e67172)">%Ld</div><div class="stat-lbl">Open Bugs (Factory)</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--warn-fg,#dbb65f)">%Ld</div><div class="stat-lbl">Features Awaiting Review</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--ok-fg,#a6d189)">%Ld</div><div class="stat-lbl">Fixed / Shipped</div></div>
</div>
<div class="pill-bar">%s</div>
<section class="card">
  <h3>Submit a bug report or feature request</h3>
  <form method="post" action="/feedback/add">
    <div style="display:flex;flex-wrap:wrap;gap:.5rem;margin-bottom:.5rem">
      <select name="kind" style="width:210px">
        <option value="bug"%s>Bug Report (Factory)</option>
        <option value="feature"%s>Feature Request (RFC Review)</option>
      </select>
      <input name="title" placeholder="Short summary (e.g. 'Next 10 drops filter' or 'Add email alerts for zoning')" style="flex:1;min-width:260px" required>
    </div>
    <div style="display:flex;flex-wrap:wrap;gap:.5rem;margin-bottom:.5rem">
      <input name="context_url" value="%s" placeholder="Page URL (optional, e.g. /coverage?state=needs_human)" style="flex:1;min-width:200px">
      <input name="context_entity" value="%s" placeholder="Entity / Note slug (optional, e.g. il-municipality-142049)" style="flex:1;min-width:200px">
    </div>
    <div style="margin-bottom:.5rem">
      <textarea name="details" rows="4" style="width:100%%" placeholder="Steps to reproduce (for bugs) or desired workflow &amp; user value (for features)..."></textarea>
    </div>
    <button class="primary" type="submit">Submit</button>
  </form>
</section>
%s|}
           open_bugs review_ct fixed_ct tabs sel_bug sel_feat (L.esc from_url)
           (L.esc from_entity) table)

let view_detail pool user req =
  let fid = Web.param req "fid" in
  get_item pool ~caller_id:user.S.i_id ~fid >>= function
  | Error m -> L.err_page ~user m
  | Ok (_row, None) -> L.not_found ~user ("no feedback item " ^ fid)
  | Ok (_row, Some it) ->
      let rfc_btn =
        if it.rfc_slug <> "" then
          Printf.sprintf
            {|<p><a class="pill active" href="/notes/%s">Open linked Outline RFC (/notes/%s) &rarr;</a></p>|}
            (L.esc it.rfc_slug) (L.esc it.rfc_slug)
        else ""
      in
      let fix_bar =
        if user.S.i_is_admin then
          Printf.sprintf
            {|<div style="display:flex;gap:.5rem;flex-wrap:wrap;margin-bottom:.85rem">
  <form method="post" action="/feedback/%s/fix" style="display:inline">
    <button class="primary" type="submit">Start Fix Turn in Assistant</button>
  </form>
  <a class="pill" href="/feedback/live-edits">Live Edits &amp; Rollback &rarr;</a>
</div>|}
            (L.esc it.fid)
        else ""
      in
      L.page ~user ~title:it.title
        (Printf.sprintf
           {|<p class="muted"><a href="/feedback">&larr; All feedback</a></p>
<h2>%s</h2>
<p class="muted"><span class="badge %s">%s</span> &middot; <code>%s</code> &middot; Submitted by <strong>%s</strong> on %s</p>
%s
%s
<div class="card">
  <h3>Details</h3>
  <div>%s</div>
</div>
<div class="card">
  <h3>Captured Context</h3>
  <p class="muted" style="margin:0">URL: <code>%s</code> &middot; Entity: <code>%s</code></p>
</div>|}
           (L.esc it.title) (status_badge_class it.status)
           (L.esc (status_label it.status)) (L.esc it.fid) (L.esc it.who)
           (L.esc (Notes.iso_of_epoch it.created)) fix_bar rfc_btn
           (if String.trim it.details = "" then "<p class=\"muted\">No extra details provided.</p>"
            else Notes.render_body_html it.details)
           (if it.context_url = "" then "none" else L.esc it.context_url)
           (if it.context_entity = "" then "none" else L.esc it.context_entity))

let add_post pool user req =
  Web.form ~csrf:false req >>= function
  | `Wrong_content_type -> L.err_page ~user "bad form submission"
  | `Ok fields ->
      let get k = Option.value ~default:"" (List.assoc_opt k fields) in
      create_item pool ~caller_id:user.S.i_id ~caller_name:user.S.i_name
        ~kind:(get "kind") ~title:(get "title") ~details:(get "details")
        ~context_url:(get "context_url") ~context_entity:(get "context_entity")
        ()
      >>= function
      | Error m -> L.err_page ~user m
      | Ok (_row, _head, it) ->
          Web.redirect req (Printf.sprintf "/feedback?kind=%s" it.kind)

let status_post pool user req =
  let fid = Web.param req "fid" in
  Web.form ~csrf:false req >>= function
  | `Wrong_content_type -> L.err_page ~user "bad form submission"
  | `Ok fields ->
      let new_status = Option.value ~default:"" (List.assoc_opt "status" fields) in
      update_status pool ~caller_id:user.S.i_id ~fid ~new_status >>= function
      | Error m -> L.err_page ~user m
      | Ok _ -> Web.redirect req "/feedback"

let build_fix_prompt (it : item) =
  let buf = Buffer.create 1024 in
  Buffer.add_string buf
    (Printf.sprintf "Live bugfix turn requested for Feedback item `%s` (%s, status `%s`).\n\n"
       it.fid it.kind it.status);
  Buffer.add_string buf (Printf.sprintf "Title: %s\n" it.title);
  if it.context_url <> "" then
    Buffer.add_string buf (Printf.sprintf "Context URL: %s\n" it.context_url);
  if it.context_entity <> "" then
    Buffer.add_string buf (Printf.sprintf "Context Entity: %s\n" it.context_entity);
  if it.rfc_slug <> "" then
    Buffer.add_string buf (Printf.sprintf "Linked RFC Note: /notes/%s\n" it.rfc_slug);
  if String.trim it.details <> "" then
    Buffer.add_string buf ("\nDetails:\n" ^ String.trim it.details ^ "\n");
  let inspect_calls =
    let xs = ref [ Printf.sprintf "`feedback.get` (`fid=%s`)" it.fid; "`live_edit.list`" ] in
    if String.trim it.rfc_slug <> "" then
      xs := Printf.sprintf "`notes.get` (`slug=%s`)" (String.trim it.rfc_slug) :: !xs;
    if String.trim it.context_entity <> "" then
      xs := Printf.sprintf "`coverage.get` (`jid=%s`)" (String.trim it.context_entity) :: !xs;
    String.concat ", " (List.rev !xs)
  in
  Buffer.add_string buf
    (Printf.sprintf
       "\nInstructions:\n\
        1. Inspect focused live workspace state with %s. Do NOT browse unrelated Notes folders (`strategy`, `digests`, `tooling`, `roadmap`) unless this item or its RFC explicitly references them.\n\
        2. Admin click on Start Fix Turn authorizes applying a reversible hot-fix now (do not stall on boilerplate RFC TODOs). Call `live_edit.put` with `kind='css'` or `kind='js'` and `fid='%s'` — prefer `kind='css'` over `kind='js'` whenever CSS suffices, and target the exact selectors from the Workspace UI & DOM Cheat Sheet in your policy instead of generic SPA heuristics.\n\
        3. For OCaml/backend code changes that require rebuilding the binary, stage the full updated file with `live_edit.put` using `kind='patch'` and `target_path` (repo-relative path, e.g. `tuna/server/lib/pages/...`) so it can be reviewed and exported via `/feedback/live-edits` or `tuna/scripts/sync-live-edits.sh`.\n\
        4. Update feedback status with `feedback.status` when fixed or staged, and cite exact `slug`, version, `target_path`, and `/feedback/live-edits` rollback path."
       inspect_calls it.fid);
  Buffer.contents buf

let start_fix_post pool (user : S.identity) req =
  if not user.S.i_is_admin then
    L.err_page ~code:403 ~user "Only workspace admins may start a live fix turn."
  else
    let fid = Web.param req "fid" in
    get_item pool ~caller_id:user.S.i_id ~fid >>= function
    | Error m -> L.err_page ~user m
    | Ok (_, None) -> L.not_found ~user ("no feedback item " ^ fid)
    | Ok (_, Some it) -> (
        let prompt_item =
          if it.status = "open" || it.status = "approved" || it.status = "needs_review" then (
            ignore (update_status pool ~caller_id:user.S.i_id ~fid:it.fid ~new_status:"in_progress");
            { it with status = "in_progress" })
          else it
        in
        let title = Printf.sprintf "Fix %s: %s" it.fid it.title in
        let prompt = build_fix_prompt prompt_item in
        match Assistant.start_session ~user ~title ~prompt () with
        | Ok (_sid, surl) -> Web.redirect req surl
        | Error m ->
            L.err_page ~code:502 ~user ("Could not start fix turn in Assistant: " ^ m))

(* -- JSON API (/api/feedback, Factory + Agent parity) ------------------ *)

let item_to_json ?(include_details = true) (it : item) =
  let base =
    [
      ("fid", `String it.fid);
      ("kind", `String it.kind);
      ("status", `String it.status);
      ("title", `String it.title);
      ("context_url", `String it.context_url);
      ("context_entity", `String it.context_entity);
      ("rfc_slug", `String it.rfc_slug);
      ("who", `String it.who);
      ("created", `Int (Int64.to_int it.created));
    ]
  in
  let extra =
    if include_details then
      [ ("details", `String it.details); ("head", `String it.head) ]
    else []
  in
  `Assoc (base @ extra)

let bucket_to_json (b : bucket) =
  `Assoc [ ("key", `String b.key); ("count", `Int (Int64.to_int b.count)) ]

let api_list pool ~caller_id req =
  let kind = Option.value ~default:"" (Web.query req "kind") in
  let status = Option.value ~default:"" (Web.query req "status") in
  let offset =
    match Web.query req "offset" with
    | Some s -> ( match int_of_string_opt s with Some n when n >= 0 -> n | _ -> 0)
    | None -> 0
  in
  list_items pool ~caller_id ~kind ~status ~offset () >>= function
  | Error m -> return (500, `Assoc [ ("error", `String m) ])
  | Ok (row, (rows, kinds, statuses)) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("items", `List (List.map (item_to_json ~include_details:false) rows));
              ("kinds", `List (List.map bucket_to_json kinds));
              ("statuses", `List (List.map bucket_to_json statuses));
            ] )

let api_get pool ~caller_id ~fid =
  get_item pool ~caller_id ~fid >>= function
  | Error m -> return (400, `Assoc [ ("error", `String m) ])
  | Ok (row, None) ->
      return
        ( 404,
          `Assoc
            [
              ("error", `String ("feedback not found: " ^ fid));
              ("run_id", `String row.S.r_id);
            ] )
  | Ok (row, Some it) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("item", item_to_json ~include_details:true it);
            ] )

let api_create pool ~caller_id ~caller_name (j : J.t) =
  let str k d = match J.Util.member k j with `String s -> s | _ -> d in
  create_item pool ~caller_id ~caller_name ~kind:(str "kind" "bug")
    ~title:(str "title" "") ~details:(str "details" "")
    ~context_url:(str "context_url" "")
    ~context_entity:(str "context_entity" "") ()
  >>= function
  | Error m -> return (400, `Assoc [ ("error", `String m) ])
  | Ok (row, head, it) ->
      return
        ( 201,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("head", `String head);
              ("item", item_to_json ~include_details:true it);
            ] )

let api_status pool ~caller_id ~fid (j : J.t) =
  match J.Util.member "status" j with
  | `String new_status -> (
      update_status pool ~caller_id ~fid ~new_status >>= function
      | Error m -> return (400, `Assoc [ ("error", `String m) ])
      | Ok (row, head, it) ->
          return
            ( 200,
              `Assoc
                [
                  ("run_id", `String row.S.r_id);
                  ("head", `String head);
                  ("item", item_to_json ~include_details:true it);
                ] ))
  | _ -> return (400, `Assoc [ ("error", `String "missing \"status\"") ])
