(* Tuna_server.Pages.Pipes: Generic Midden-backed Declarative Pipeline Rim
   (/pipes, /pipes/:pipeline, /pipes/:pipeline/:item_id UI +
    /api/pipes/:pipeline Bearer JSON parity).

   Every read and write executes through Sabra programs (pipe-list, pipe-get,
   pipe-put) under narrow per-request Midden grants (scope_schema="pipe_item"),
   with whole-board live scorecard metrics driven by declarative Midden
   projections (`pipe_item_index`, `pipe_pipelines`, `pipe_stages`,
   `pipe_statuses`) and CAS blob storage for payload + receipts JSON. *)

open Tuna_store.Direct
module Tree = Tuna.Tree
module S = Tuna_store.Store
module MC = Tuna_codec.Midden_codec
module L = Layout
module J = Yojson.Basic

let schema_name = "pipe_item"
let page_size = 10
let run_fuel = 10_000_000
let run_size_cap = 200_000

let valid_statuses =
  [ "ready"; "leased"; "waiting_human"; "done"; "failed" ]

let valid_human_verdicts =
  [ "approve"; "revise"; "reject" ]

let status_badge_class = function
  | "done" -> "ok"
  | "waiting_human" | "leased" -> "warn"
  | "failed" -> "bad"
  | "ready" -> "info"
  | _ -> "muted"

let status_label = function
  | "ready" -> "Ready"
  | "leased" -> "Leased"
  | "waiting_human" -> "Waiting Human"
  | "done" -> "Done"
  | "failed" -> "Failed"
  | s -> s

let norm_key s = Notes.normalize_slug s

let pipe_entity_id ~pipeline ~item_id =
  let p = norm_key pipeline in
  let id = norm_key item_id in
  Midden.Entity_id.of_key ~namespace:"pipe_item" (p ^ "/" ^ id)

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
  pipeline : string;
  item_id : string;
  stage : string;
  status : string;
  attempt : int64;
  cost_micros : int64;
  last_verdict : string;
  lease_owner : string;
  lease_until : int64;
  note_slug : string;
  payload_json : string;
  receipts_json : string;
  who : string;
  updated : int64;
  head : string;
}

type bucket = {
  key : string;
  count : int64;
}

(* pipe_item v1 schema fields in alphabetical order (tags 1..14):
   1=attempt, 2=cost-micros, 3=item-id, 4=last-verdict, 5=lease-owner,
   6=lease-until, 7=note-slug, 8=payload, 9=pipeline, 10=receipts,
   11=stage, 12=status, 13=updated, 14=who *)
let doc_tree_of_item (it : item) ~payload_ref ~receipts_ref : Tree.t =
  let s = Tuna.Cstr.encode in
  let i = MC.int64_to_tree in
  encode_tagged_record
    [
      (1, i it.attempt);
      (2, i it.cost_micros);
      (3, s it.item_id);
      (4, s it.last_verdict);
      (5, s it.lease_owner);
      (6, i it.lease_until);
      (7, s it.note_slug);
      (8, s payload_ref);
      (9, s it.pipeline);
      (10, s receipts_ref);
      (11, s it.stage);
      (12, s it.status);
      (13, i it.updated);
      (14, s it.who);
    ]

let item_of_get_tree pool t =
  match t with
  | Tree.Leaf -> Ok None
  | Tree.Fork (head_t, doc_t) -> (
      match Tuna.Cstr.decode head_t with
      | None -> Error "pipe_item head was not a string"
      | Some head ->
          let fs = tagged_fields doc_t in
          let raw_payload = str_of_tag fs 8 ~default:"{}" in
          let raw_receipts = str_of_tag fs 10 ~default:"[]" in
          Ok
            (Some
               {
                 head;
                 attempt = int64_of_tag fs 1 ~default:0L;
                 cost_micros = int64_of_tag fs 2 ~default:0L;
                 item_id = str_of_tag fs 3 ~default:"";
                 last_verdict = str_of_tag fs 4 ~default:"";
                 lease_owner = str_of_tag fs 5 ~default:"";
                 lease_until = int64_of_tag fs 6 ~default:0L;
                 note_slug = str_of_tag fs 7 ~default:"";
                 payload_json = Notes.resolve_body pool raw_payload;
                 pipeline = str_of_tag fs 9 ~default:"";
                 receipts_json = Notes.resolve_body pool raw_receipts;
                 stage = str_of_tag fs 11 ~default:"";
                 status = str_of_tag fs 12 ~default:"ready";
                 updated = int64_of_tag fs 13 ~default:0L;
                 who = str_of_tag fs 14 ~default:"?";
               }))
  | _ -> Error "unexpected pipe_item get shape"

(* pipe_item_index columns (1..13):
   1=entity, 2=pipeline, 3=item-id, 4=stage, 5=status, 6=attempt,
   7=cost-micros, 8=last-verdict, 9=lease-owner, 10=lease-until,
   11=note-slug, 12=who, 13=updated *)
let list_of_tree t =
  match t with
  | Tree.Fork (rows_t, Tree.Fork (stages_t, Tree.Fork (statuses_t, pipes_t))) ->
      let rows =
        Prims.list_of_tree rows_t
        |> List.filter_map (fun rt ->
               let fs = tagged_fields rt in
               let item_id = str_of_tag fs 3 ~default:"" in
               if item_id = "" then None
               else
                 Some
                   {
                     pipeline = str_of_tag fs 2 ~default:"";
                     item_id;
                     stage = str_of_tag fs 4 ~default:"";
                     status = str_of_tag fs 5 ~default:"ready";
                     attempt = int64_of_tag fs 6 ~default:0L;
                     cost_micros = int64_of_tag fs 7 ~default:0L;
                     last_verdict = str_of_tag fs 8 ~default:"";
                     lease_owner = str_of_tag fs 9 ~default:"";
                     lease_until = int64_of_tag fs 10 ~default:0L;
                     note_slug = str_of_tag fs 11 ~default:"";
                     who = str_of_tag fs 12 ~default:"?";
                     updated = int64_of_tag fs 13 ~default:0L;
                     payload_json = "{}";
                     receipts_json = "[]";
                     head = "";
                   })
      in
      let decode_1key bt =
        Prims.list_of_tree bt
        |> List.filter_map (fun r ->
               let fs = tagged_fields r in
               let key = str_of_tag fs 1 ~default:"" in
               let count = int64_of_tag fs 2 ~default:0L in
               if key = "" then None else Some { key; count })
      in
      let decode_2key bt =
        (* Grouped by (pipeline, second_key) -> tag 1=pipeline, 2=second_key, 3=count *)
        let tbl = Hashtbl.create 16 in
        Prims.list_of_tree bt
        |> List.iter (fun r ->
               let fs = tagged_fields r in
               let key = str_of_tag fs 2 ~default:"" in
               let count = int64_of_tag fs 3 ~default:0L in
               if key <> "" then
                 let prev = Option.value (Hashtbl.find_opt tbl key) ~default:0L in
                 Hashtbl.replace tbl key (Int64.add prev count));
        Hashtbl.fold (fun key count acc -> { key; count } :: acc) tbl []
        |> List.sort (fun a b -> String.compare a.key b.key)
      in
      Some (rows, decode_2key stages_t, decode_2key statuses_t, decode_1key pipes_t)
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
  Pipe_seed.program_hash pool ~name >>= function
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

let list_items pool ~caller_id ?(pipeline = "") ?(stage = "") ?(status = "")
    ?(offset = 0) () =
  let add_if k v acc =
    let v = String.trim v in
    if v = "" then acc else (k ^ "=" ^ v) :: acc
  in
  let p = norm_key pipeline in
  let filter_s =
    [] |> add_if "pipeline" p |> add_if "stage" stage |> add_if "status" status
    |> List.rev |> String.concat "&"
  in
  let pipe_filter_s = if p = "" then "" else "pipeline=" ^ p in
  let cursor_s = if offset <= 0 then "" else string_of_int offset in
  mint_run pool ~caller_id ~name:"pipe-list"
    ~inputs:[ tree_str filter_s; tree_str cursor_s; tree_str pipe_filter_s; tree_str "100" ]
    ~prims:[ "midden/query" ]
  >>= function
  | Error m -> return (Error m)
  | Ok (row, journal) -> (
      match parse_run_result row journal with
      | Error m -> return (Error m)
      | Ok t -> (
          match list_of_tree t with
          | None -> return (Error "pipe-list answered unexpected shape")
          | Some x -> return (Ok (row, x))))

let get_item pool ~caller_id ~pipeline ~item_id =
  let p = norm_key pipeline in
  let id = norm_key item_id in
  if p = "" || id = "" then return (Error "pipeline and item_id are required")
  else
    let entity = pipe_entity_id ~pipeline:p ~item_id:id in
    mint_run pool ~caller_id ~name:"pipe-get" ~inputs:[ tree_str entity ]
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

let maybe_seed_waiting_note pool ~caller_id ~caller_name (it : item) =
  if it.status = "waiting_human" && it.note_slug <> "" then
    match Notes.get_note pool ~caller_id ~slug:it.note_slug with
    | Ok (_, Some _, _) -> ()
    | _ ->
        let md =
          Printf.sprintf
            "Pipeline item `%s` in **%s** is waiting for human review at stage `%s`.\n\n\
             ## Review Controls\n\
             - Open board: `/pipes/%s/%s`\n\
             - Current status: `%s`\n\
             - Last actor: **%s**\n\n\
             ## Payload Snapshot\n\
             ```json\n\
             %s\n\
             ```\n"
            it.item_id it.pipeline it.stage it.pipeline it.item_id it.status
            it.who it.payload_json
        in
        ignore
          (Notes.save_note pool ~caller_id ~caller_name ~slug:it.note_slug
             ~title:(Printf.sprintf "[%s] %s" it.pipeline it.item_id)
             ~folder:("pipe-" ^ it.pipeline) ~body:md ())

let put_item pool ~caller_id ~caller_name ~(it : item) ?prev_head () =
  let p = norm_key it.pipeline in
  let id = norm_key it.item_id in
  if p = "" || id = "" then return (Error "pipeline and item_id are required")
  else if not (List.mem it.status valid_statuses) then
    return (Error ("invalid status: " ^ it.status))
  else
    let note_slug =
      if String.trim it.note_slug <> "" then norm_key it.note_slug
      else norm_key (Printf.sprintf "pipe-%s-%s" p id)
    in
    let it =
      {
        it with
        pipeline = p;
        item_id = id;
        note_slug;
        who = if String.trim it.who <> "" then it.who else caller_name;
        updated = Int64.of_float (Unix.time ());
      }
    in
    let prev_res =
      match prev_head with
      | Some h -> return (Ok h)
      | None -> (
          get_item pool ~caller_id ~pipeline:p ~item_id:id >>= function
          | Ok (_, Some cur) -> return (Ok cur.head)
          | Ok (_, None) -> return (Ok "")
          | Error m -> return (Error m))
    in
    prev_res >>= function
    | Error m -> return (Error m)
    | Ok prev -> (
        match Notes.store_body_ref pool it.payload_json with
        | Error m -> return (Error m)
        | Ok payload_ref -> (
            match Notes.store_body_ref pool it.receipts_json with
            | Error m -> return (Error m)
            | Ok receipts_ref ->
                let entity = pipe_entity_id ~pipeline:p ~item_id:id in
                let doc = doc_tree_of_item it ~payload_ref ~receipts_ref in
                mint_run pool ~caller_id ~name:"pipe-put"
                  ~inputs:[ tree_str entity; tree_str prev; doc ]
                  ~prims:[ "midden/put" ]
                >>= function
                | Error m -> return (Error m)
                | Ok (row, journal) -> (
                    match parse_run_result row journal with
                    | Error m -> return (Error m)
                    | Ok res_t -> (
                        match Tuna.Cstr.decode res_t with
                        | None -> return (Error "pipe-put returned non-string head")
                        | Some head ->
                            let saved = { it with head } in
                            maybe_seed_waiting_note pool ~caller_id ~caller_name saved;
                            return (Ok (row, head, saved))))))

let record_human_verdict pool ~caller_id ~caller_name ~pipeline ~item_id
    ~verdict ?(note = "") () =
  let v = String.lowercase_ascii (String.trim verdict) in
  if not (List.mem v valid_human_verdicts) then
    return (Error ("verdict must be approve | revise | reject, got: " ^ verdict))
  else
    get_item pool ~caller_id ~pipeline ~item_id >>= function
    | Error m -> return (Error m)
    | Ok (_, None) ->
        return (Error (Printf.sprintf "unknown pipe item %s/%s" pipeline item_id))
    | Ok (_, Some cur) ->
        let now_f = Unix.time () in
        let existing_receipts =
          try
            match J.from_string cur.receipts_json with
            | `List xs -> xs
            | _ -> []
          with _ -> []
        in
        let new_receipt =
          `Assoc
            [
              ("stage", `String cur.stage);
              ("attempt", `Int (Int64.to_int cur.attempt + 1));
              ("kind", `String "human");
              ("verdict", `String v);
              ("idempotency_key", `String "");
              ("actor", `String caller_name);
              ("run_id", `String (Printf.sprintf "tuna-human-%Ld" (Int64.of_float now_f)));
              ("tuna_run_hash", `String "");
              ("artifact_hash", `String "");
              ("cost_usd", `Float 0.0);
              ("note", `String (String.trim note));
              ("recorded_at", `Float now_f);
            ]
        in
        let receipts_json = J.to_string (`List (existing_receipts @ [ new_receipt ])) in
        let updated =
          {
            cur with
            last_verdict = v;
            receipts_json;
            who = caller_name;
          }
        in
        put_item pool ~caller_id ~caller_name ~it:updated ~prev_head:cur.head ()

(* -- JSON helpers ------------------------------------------------------ *)

let parse_json_or fallback s =
  try J.from_string s with _ -> fallback

let item_to_json ?(include_blobs = true) (it : item) : J.t =
  let cost_usd = Int64.to_float it.cost_micros /. 1_000_000.0 in
  let base =
    [
      ("pipeline", `String it.pipeline);
      ("item_id", `String it.item_id);
      ("stage", `String it.stage);
      ("status", `String it.status);
      ("attempt", `Int (Int64.to_int it.attempt));
      ("cost_usd", `Float cost_usd);
      ("last_verdict", `String it.last_verdict);
      ("lease_owner", `String it.lease_owner);
      ("lease_until", `Int (Int64.to_int it.lease_until));
      ("note_slug", `String it.note_slug);
      ("who", `String it.who);
      ("updated", `Int (Int64.to_int it.updated));
    ]
  in
  let extra =
    if include_blobs then
      [
        ("payload", parse_json_or (`Assoc []) it.payload_json);
        ("receipts", parse_json_or (`List []) it.receipts_json);
        ("head", `String it.head);
      ]
    else []
  in
  `Assoc (base @ extra)

let bucket_to_json (b : bucket) =
  `Assoc [ ("key", `String b.key); ("count", `Int (Int64.to_int b.count)) ]

(* -- HTML UI (/pipes, /pipes/:pipeline, /pipes/:pipeline/:item_id) ----- *)

let format_usd micros =
  Printf.sprintf "$%.4f" (Int64.to_float micros /. 1_000_000.0)

let view_index pool user _req =
  list_items pool ~caller_id:user.S.i_id () >>= function
  | Error m -> L.err_page ~user m
  | Ok (_row, (_rows, _stages, statuses, pipelines)) ->
      let count_in xs k =
        match List.find_opt (fun b -> b.key = k) xs with
        | Some b -> b.count
        | None -> 0L
      in
      let total_items =
        List.fold_left (fun acc b -> Int64.add acc b.count) 0L pipelines
      in
      let waiting_ct = count_in statuses "waiting_human" in
      let done_ct = count_in statuses "done" in
      let cards =
        if pipelines = [] then
          {|<div class="card"><p class="muted" style="margin:0">No pipelines registered yet. Seed one with <code>pipe seed &lt;spec.sexp&gt; --tuna-url ...</code> or <code>PUT /api/pipes/:pipeline/:item_id</code>.</p></div>|}
        else
          let rows_html =
            List.map
              (fun (b : bucket) ->
                Printf.sprintf
                  {|<tr>
  <td><a href="/pipes/%s"><strong>%s</strong></a></td>
  <td>%Ld items</td>
  <td><a class="pill active" href="/pipes/%s">Open Board &rarr;</a></td>
</tr>|}
                  (L.esc b.key) (L.esc b.key) b.count (L.esc b.key))
              pipelines
            |> String.concat ""
          in
          Printf.sprintf
            {|<table><tr><th>Pipeline</th><th>Items</th><th>Board</th></tr>%s</table>|}
            rows_html
      in
      L.page ~user ~title:"Pipelines"
        (Printf.sprintf
           {|<h2>Factory Pipelines</h2>
<p class="muted">Declarative multi-stage workflows backed by Midden (<code>pipe_item</code>) + Sabra + Erde. Every pipeline shares one board, live stage scorecard, linked Outline Notes, and human approval surface.</p>
<div class="stat-grid">
  <div class="stat-card"><div class="stat-val">%d</div><div class="stat-lbl">Active Pipelines</div></div>
  <div class="stat-card"><div class="stat-val">%Ld</div><div class="stat-lbl">Total Items</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--warn-fg,#dbb65f)">%Ld</div><div class="stat-lbl">Waiting Human</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--ok-fg,#a6d189)">%Ld</div><div class="stat-lbl">Completed</div></div>
</div>
%s|}
           (List.length pipelines) total_items waiting_ct done_ct cards)

let view_board pool user req =
  let pipeline = norm_key (Web.param req "pipeline") in
  let stage = Option.value ~default:"" (Web.query req "stage") in
  let status = Option.value ~default:"" (Web.query req "status") in
  let offset =
    match Web.query req "offset" with
    | Some s -> ( match int_of_string_opt s with Some n when n >= 0 -> n | _ -> 0)
    | None -> 0
  in
  list_items pool ~caller_id:user.S.i_id ~pipeline ~stage ~status ~offset () >>= function
  | Error m -> L.err_page ~user m
  | Ok (_row, (rows, stages, statuses, _pipelines)) ->
      let count_in xs k =
        match List.find_opt (fun b -> b.key = k) xs with
        | Some b -> b.count
        | None -> 0L
      in
      let total = List.fold_left (fun acc b -> Int64.add acc b.count) 0L statuses in
      let ready_ct = count_in statuses "ready" in
      let waiting_ct = count_in statuses "waiting_human" in
      let done_ct = count_in statuses "done" in
      let failed_ct = count_in statuses "failed" in

      let stage_pill s ct =
        let act = if stage = s then " active" else "" in
        let href =
          if s = "" then "/pipes/" ^ pipeline
          else Printf.sprintf "/pipes/%s?stage=%s" pipeline s
        in
        let lbl = if s = "" then "All stages" else s in
        Printf.sprintf {|<a class="pill%s" href="%s">%s (%Ld)</a>|} act
          (L.esc href) (L.esc lbl) ct
      in
      let pills =
        stage_pill "" total
        ^ String.concat "" (List.map (fun b -> stage_pill b.key b.count) stages)
      in

      let render_row (it : item) =
        let note_html =
          if it.note_slug <> "" then
            Printf.sprintf {|<a class="badge info" href="/notes/%s">Note</a>|}
              (L.esc it.note_slug)
          else ""
        in
        let verdict_html =
          if it.status = "waiting_human" then
            Printf.sprintf
              {|<form method="post" action="/pipes/%s/%s/verdict" style="display:inline-flex;gap:.25rem;align-items:center">
  <button type="submit" name="verdict" value="approve" class="primary" style="padding:.16rem .45rem;font-size:.78rem">Approve</button>
  <button type="submit" name="verdict" value="revise" style="padding:.16rem .4rem;font-size:.78rem">Revise</button>
  <button type="submit" name="verdict" value="reject" style="padding:.16rem .4rem;font-size:.78rem">Reject</button>
</form>|}
              (L.esc it.pipeline) (L.esc it.item_id)
          else if it.last_verdict <> "" then
            Printf.sprintf {|<span class="muted">last: <code>%s</code></span>|}
              (L.esc it.last_verdict)
          else {|<span class="muted">&mdash;</span>|}
        in
        Printf.sprintf
          {|<tr>
  <td><a href="/pipes/%s/%s"><strong>%s</strong></a> %s<div class="muted" style="font-size:.82em">attempt %Ld &middot; %s &middot; %s</div></td>
  <td><code>%s</code></td>
  <td><span class="badge %s">%s</span></td>
  <td>%s</td>
  <td style="white-space:nowrap">%s</td>
</tr>|}
          (L.esc it.pipeline) (L.esc it.item_id) (L.esc it.item_id) note_html
          it.attempt (L.esc it.who) (L.esc (Notes.iso_of_epoch it.updated))
          (L.esc it.stage) (status_badge_class it.status)
          (L.esc (status_label it.status)) (format_usd it.cost_micros)
          verdict_html
      in
      let table =
        if rows = [] then
          {|<div class="card"><p class="muted" style="margin:0">No items match this filter.</p></div>|}
        else
          Printf.sprintf
            {|<table><tr><th>Item</th><th>Stage</th><th>Status</th><th>Spend</th><th>Actions</th></tr>%s</table>|}
            (String.concat "" (List.map render_row rows))
      in
      let pager =
        let qs off =
          let parts =
            (if stage <> "" then [ "stage=" ^ stage ] else [])
            @ (if status <> "" then [ "status=" ^ status ] else [])
            @ (if off > 0 then [ "offset=" ^ string_of_int off ] else [])
          in
          match parts with
          | [] -> "/pipes/" ^ pipeline
          | xs -> "/pipes/" ^ pipeline ^ "?" ^ String.concat "&" xs
        in
        let prev_btn =
          if offset > 0 then
            Printf.sprintf {|<a class="pill" href="%s">&larr; Prev %d</a>|}
              (L.esc (qs (max 0 (offset - page_size))))
              page_size
          else ""
        in
        let next_btn =
          if List.length rows >= page_size then
            Printf.sprintf {|<a class="pill" href="%s">Next %d &rarr;</a>|}
              (L.esc (qs (offset + page_size)))
              page_size
          else ""
        in
        if prev_btn = "" && next_btn = "" then ""
        else Printf.sprintf {|<div class="pill-bar">%s %s</div>|} prev_btn next_btn
      in
      L.page ~user ~title:("Pipe: " ^ pipeline)
        (Printf.sprintf
           {|<p class="muted"><a href="/pipes">&larr; All pipelines</a></p>
<h2>Pipeline: <code>%s</code></h2>
<div class="stat-grid">
  <div class="stat-card"><div class="stat-val">%Ld</div><div class="stat-lbl">Total</div></div>
  <div class="stat-card"><div class="stat-val">%Ld</div><div class="stat-lbl">Ready</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--warn-fg,#dbb65f)">%Ld</div><div class="stat-lbl">Waiting Human</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--ok-fg,#a6d189)">%Ld</div><div class="stat-lbl">Done</div></div>
  <div class="stat-card"><div class="stat-val" style="color:var(--bad-fg,#e67172)">%Ld</div><div class="stat-lbl">Failed</div></div>
</div>
<div class="pill-bar">%s</div>
%s
%s|}
           (L.esc pipeline) total ready_ct waiting_ct done_ct failed_ct pills table
           pager)

let view_detail pool user req =
  let pipeline = norm_key (Web.param req "pipeline") in
  let item_id = norm_key (Web.param req "item_id") in
  get_item pool ~caller_id:user.S.i_id ~pipeline ~item_id >>= function
  | Error m -> L.err_page ~user m
  | Ok (_row, None) -> L.not_found ~user (Printf.sprintf "no pipe item %s/%s" pipeline item_id)
  | Ok (_row, Some it) ->
      let note_btn =
        if it.note_slug <> "" then
          Printf.sprintf
            {|<p><a class="pill active" href="/notes/%s">Open linked Outline Note (/notes/%s) &rarr;</a></p>|}
            (L.esc it.note_slug) (L.esc it.note_slug)
        else ""
      in
      let approval_box =
        Printf.sprintf
          {|<section class="card">
  <h3>Human Checkpoint Verdict</h3>
  <form method="post" action="/pipes/%s/%s/verdict">
    <div style="margin-bottom:.5rem">
      <input name="note" placeholder="Optional rationale / approval note..." style="width:100%%">
    </div>
    <div style="display:flex;gap:.5rem">
      <button type="submit" name="verdict" value="approve" class="primary">Approve</button>
      <button type="submit" name="verdict" value="revise">Request Revision</button>
      <button type="submit" name="verdict" value="reject">Reject / Defer</button>
    </div>
  </form>
</section>|}
          (L.esc it.pipeline) (L.esc it.item_id)
      in
      let pretty s =
        try J.pretty_to_string (J.from_string s) with _ -> s
      in
      L.page ~user ~title:(it.pipeline ^ " / " ^ it.item_id)
        (Printf.sprintf
           {|<p class="muted"><a href="/pipes/%s">&larr; Back to %s</a></p>
<h2><code>%s</code></h2>
<p class="muted">Stage: <code>%s</code> &middot; <span class="badge %s">%s</span> &middot; Spend: <strong>%s</strong> &middot; Last actor: <strong>%s</strong> &middot; %s</p>
%s
%s
<div class="card">
  <h3>Payload</h3>
  <pre class="code">%s</pre>
</div>
<div class="card">
  <h3>Receipts (Append-Only Audit Trail)</h3>
  <pre class="code">%s</pre>
</div>|}
           (L.esc it.pipeline) (L.esc it.pipeline) (L.esc it.item_id)
           (L.esc it.stage) (status_badge_class it.status)
           (L.esc (status_label it.status)) (format_usd it.cost_micros)
           (L.esc it.who) (L.esc (Notes.iso_of_epoch it.updated)) note_btn
           approval_box (L.esc (pretty it.payload_json))
           (L.esc (pretty it.receipts_json)))

let verdict_post pool user req =
  let pipeline = norm_key (Web.param req "pipeline") in
  let item_id = norm_key (Web.param req "item_id") in
  Web.form ~csrf:false req >>= function
  | `Wrong_content_type -> L.err_page ~user "bad form submission"
  | `Ok fields ->
      let verdict = Option.value ~default:"" (List.assoc_opt "verdict" fields) in
      let note = Option.value ~default:"" (List.assoc_opt "note" fields) in
      record_human_verdict pool ~caller_id:user.S.i_id ~caller_name:user.S.i_name
        ~pipeline ~item_id ~verdict ~note ()
      >>= function
      | Error m -> L.err_page ~user m
      | Ok _ -> Web.redirect req (Printf.sprintf "/pipes/%s" pipeline)

(* -- JSON API (/api/pipes, /api/pipes/:pipeline, ...) ------------------ *)

let api_list_pipelines pool ~caller_id =
  list_items pool ~caller_id () >>= function
  | Error m -> return (500, `Assoc [ ("error", `String m) ])
  | Ok (row, (_rows, _stages, statuses, pipelines)) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("pipelines", `List (List.map bucket_to_json pipelines));
              ("statuses", `List (List.map bucket_to_json statuses));
            ] )

let api_list pool ~caller_id ~pipeline req =
  let stage = Option.value ~default:"" (Web.query req "stage") in
  let status = Option.value ~default:"" (Web.query req "status") in
  let offset =
    match Web.query req "offset" with
    | Some s -> ( match int_of_string_opt s with Some n when n >= 0 -> n | _ -> 0)
    | None -> 0
  in
  list_items pool ~caller_id ~pipeline ~stage ~status ~offset () >>= function
  | Error m -> return (500, `Assoc [ ("error", `String m) ])
  | Ok (row, (rows, stages, statuses, pipelines)) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("pipeline", `String (norm_key pipeline));
              ("items", `List (List.map (item_to_json ~include_blobs:false) rows));
              ("stages", `List (List.map bucket_to_json stages));
              ("statuses", `List (List.map bucket_to_json statuses));
              ("pipelines", `List (List.map bucket_to_json pipelines));
            ] )

let api_get pool ~caller_id ~pipeline ~item_id =
  get_item pool ~caller_id ~pipeline ~item_id >>= function
  | Error m -> return (400, `Assoc [ ("error", `String m) ])
  | Ok (row, None) ->
      return
        ( 404,
          `Assoc
            [
              ("error", `String (Printf.sprintf "pipe item not found: %s/%s" pipeline item_id));
              ("run_id", `String row.S.r_id);
            ] )
  | Ok (row, Some it) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("item", item_to_json ~include_blobs:true it);
            ] )

let api_put pool ~caller_id ~caller_name ~pipeline ~item_id (j : J.t) =
  let str k d = match J.Util.member k j with `String s -> s | _ -> d in
  let i64 k d =
    match J.Util.member k j with
    | `Int n -> Int64.of_int n
    | `Float f -> Int64.of_float f
    | _ -> d
  in
  let cost_micros =
    match J.Util.member "cost_usd" j with
    | `Float f -> Int64.of_float (Float.round (f *. 1_000_000.0))
    | `Int n -> Int64.mul (Int64.of_int n) 1_000_000L
    | _ -> i64 "cost_micros" 0L
  in
  let payload_json =
    match J.Util.member "payload" j with
    | `Null -> "{}"
    | other -> J.to_string other
  in
  let receipts_json =
    match J.Util.member "receipts" j with
    | `List _ as xs -> J.to_string xs
    | _ -> "[]"
  in
  let it =
    {
      pipeline;
      item_id;
      stage = str "stage" "";
      status = str "status" "ready";
      attempt = i64 "attempt" 0L;
      cost_micros;
      last_verdict = str "last_verdict" "";
      lease_owner = str "lease_owner" "";
      lease_until = i64 "lease_until" 0L;
      note_slug = str "note_slug" "";
      payload_json;
      receipts_json;
      who = str "who" caller_name;
      updated = Int64.of_float (Unix.time ());
      head = "";
    }
  in
  put_item pool ~caller_id ~caller_name ~it () >>= function
  | Error m -> return (400, `Assoc [ ("error", `String m) ])
  | Ok (row, head, saved) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("head", `String head);
              ("item", item_to_json ~include_blobs:true saved);
            ] )

let api_verdict pool ~caller_id ~caller_name ~pipeline ~item_id (j : J.t) =
  let verdict = match J.Util.member "verdict" j with `String s -> s | _ -> "" in
  let note = match J.Util.member "note" j with `String s -> s | _ -> "" in
  record_human_verdict pool ~caller_id ~caller_name ~pipeline ~item_id ~verdict
    ~note ()
  >>= function
  | Error m -> return (400, `Assoc [ ("error", `String m) ])
  | Ok (row, head, saved) ->
      return
        ( 200,
          `Assoc
            [
              ("run_id", `String row.S.r_id);
              ("head", `String head);
              ("item", item_to_json ~include_blobs:true saved);
            ] )
