(* Tuna_server.Pages.Ask — Universal `?` ("Ask about any data element")
   grounded provenance inspector & optional OpenAI-compatible Web Agent Drawer.

   Every `?` click injects `(schema, entity_id)` and assembles a live
   grounded context packet directly from Midden projections, CAS blobs,
   Note backlinks, Feedback items, and PostGIS spatial boundaries.

   - Always works deterministically with zero external API keys (`mode="grounded"`).
   - When `TUNA_LLM_API_KEY` is set (optional `TUNA_LLM_HOST` default
     `api.openai.com`, `TUNA_LLM_PATH` default `/v1/chat/completions`,
     `TUNA_LLM_MODEL` default `gpt-4o-mini`), calls the OpenAI-compatible
     chat-completions endpoint over Tuna's native `tls-eio` HTTPS client,
     strictly grounded in the assembled Midden provenance packet. *)

open Tuna_store.Direct
module Db = Tuna_store.Db
module V = Pgx.Value
module J = Yojson.Basic

let p_str s = V.of_string s
let col r i = List.nth r i
let str_col r i = match col r i with Some _ as v -> V.to_string_exn v | None -> ""
let int64_col r i = match col r i with Some _ as v -> V.to_int64_exn v | None -> 0L
let float_of_str s = match float_of_string_opt (String.trim s) with Some f -> f | None -> 0.0

let env_nonempty k =
  match Sys.getenv_opt k with
  | Some s when String.trim s <> "" -> Some (String.trim s)
  | _ -> None

let llm_api_key () =
  match env_nonempty "TUNA_LLM_API_KEY" with
  | Some _ as k -> k
  | None -> env_nonempty "SYNTHETIC_API_KEY"

let using_synthetic_fallback () =
  Option.is_none (env_nonempty "TUNA_LLM_API_KEY")
  && Option.is_some (env_nonempty "SYNTHETIC_API_KEY")

let llm_host () =
  Option.value (env_nonempty "TUNA_LLM_HOST")
    ~default:(if using_synthetic_fallback () then "api.synthetic.new" else "api.openai.com")

let llm_path () =
  Option.value (env_nonempty "TUNA_LLM_PATH")
    ~default:
      (if using_synthetic_fallback () then "/openai/v1/chat/completions"
       else "/v1/chat/completions")

let llm_model () =
  Option.value (env_nonempty "TUNA_LLM_MODEL")
    ~default:(if using_synthetic_fallback () then "hf:zai-org/GLM-4.7-Flash" else "gpt-4o-mini")

let llm_enabled () = Option.is_some (llm_api_key ())
let effective_llm_enabled () = llm_enabled () || Assistant.agent_enabled ()

let effective_llm_model () =
  if Assistant.agent_enabled () && Option.is_none (env_nonempty "TUNA_LLM_MODEL") then
    "assistant"
  else llm_model ()

let truncate_text max_len s =
  let s = String.trim s in
  if String.length s <= max_len then s
  else String.sub s 0 max_len ^ "..."

let fetch_note_excerpt pool ~slug : (string * string * string) option =
  (* Returns (title, folder, plain_excerpt) if note exists in note_index. *)
  let rows =
    try
      Db.q ~params:[ p_str slug ] pool
        {|SELECT COALESCE("title", ''), COALESCE("folder", ''), entity
          FROM "note_index"
          WHERE "slug" = $1
          LIMIT 1|}
    with _ -> []
  in
  match rows with
  | [] -> None
  | r :: _ ->
      let title = str_col r 0 in
      let folder = str_col r 1 in
      (* Fetch full note body via midden_entities/midden_values if available, or note_by_updated *)
      let body_raw =
        match
          try
            Db.q ~params:[ p_str slug ] pool
              {|SELECT COALESCE("body", '') FROM "note_by_updated" WHERE "slug" = $1 LIMIT 1|}
          with _ -> []
        with
        | r2 :: _ -> Notes.resolve_body pool (str_col r2 0)
        | [] -> ""
      in
      let plain =
        if body_raw = "" then ""
        else
          let root = Outline.decode_or_parse ~title body_raw in
          truncate_text 1400 (Outline.to_markdown root)
      in
      Some (title, folder, plain)

let fetch_backlinks pool ~slug : (string * string) list =
  let rows =
    try
      Db.q ~params:[ p_str slug ] pool
        {|SELECT DISTINCT COALESCE("from-slug", ''), COALESCE("from-title", '')
          FROM "note_backlinks"
          WHERE "to-slug" = $1
          ORDER BY 1 ASC
          LIMIT 12|}
    with _ -> []
  in
  List.filter_map
    (fun r ->
      let s = str_col r 0 in
      let t = str_col r 1 in
      if s = "" then None else Some (s, if t = "" then s else t))
    rows

let fetch_related_feedback pool ~needle : J.t list =
  let needle_l = String.lowercase_ascii (String.trim needle) in
  if needle_l = "" then []
  else
    let rows =
      try
        Db.q pool
          {|SELECT COALESCE("fid", ''), COALESCE("kind", ''), COALESCE("status", ''),
                   COALESCE("title", ''), COALESCE("context-entity", ''), COALESCE("rfc-slug", '')
            FROM "feedback_index"
            ORDER BY "created" DESC
            LIMIT 40|}
      with _ -> []
    in
    List.filter_map
      (fun r ->
        let fid = str_col r 0 in
        let kind = str_col r 1 in
        let status = str_col r 2 in
        let title = str_col r 3 in
        let ce = str_col r 4 in
        let rfc = str_col r 5 in
        let hay = String.lowercase_ascii (fid ^ " " ^ title ^ " " ^ ce) in
        let contains s sub =
          let sl = String.length s and subl = String.length sub in
          let rec scan i =
            if i + subl > sl then false
            else if String.sub s i subl = sub then true
            else scan (i + 1)
          in
          subl > 0 && scan 0
        in
        if contains hay needle_l then
          Some
            (`Assoc
               [
                 ("fid", `String fid);
                 ("kind", `String kind);
                 ("status", `String status);
                 ("title", `String title);
                 ("rfc_slug", `String rfc);
                 ("url", `String ("/feedback/" ^ fid));
               ])
        else None)
      rows

let fact label value =
  `Assoc [ ("label", `String label); ("value", `String value) ]

let link label url =
  `Assoc [ ("label", `String label); ("url", `String url) ]

(* -- grounded context assembly by schema ------------------------------- *)

let jurisdiction_context pool ~jid : J.t =
  let jid = Notes.normalize_slug jid in
  let jrow =
    try
      Db.q ~params:[ p_str jid ] pool
        {|SELECT COALESCE("name", ''), COALESCE("county", ''), COALESCE("unit-type", ''),
                 COALESCE("state", ''), COALESCE("platform", ''),
                 COALESCE("population", 0), COALESCE("enrollment", 0), COALESCE("meetings", 0),
                 COALESCE("portal-url", ''), COALESCE("website", '')
          FROM "jurisdiction_index"
          WHERE "jid" = $1
          LIMIT 1|}
    with _ -> []
  in
  let name, county, utype, state, platform, pop, enr, mtgs, portal_url, website =
    match jrow with
    | r :: _ ->
        ( str_col r 0,
          str_col r 1,
          str_col r 2,
          str_col r 3,
          str_col r 4,
          int64_col r 5,
          int64_col r 6,
          int64_col r 7,
          str_col r 8,
          str_col r 9 )
    | [] -> (jid, "", "", "unknown", "none", 0L, 0L, 0L, "", "")
  in
  let geo_row =
    try
      Db.q ~params:[ p_str jid ] pool
        {|SELECT layer, geojson_ref, source_hash, center_lat::text, center_lon::text
          FROM geo_boundaries
          WHERE jid = $1
          LIMIT 1|}
    with _ -> []
  in
  let geo_layer, geo_ref, geo_src, clat, clon =
    match geo_row with
    | r :: _ ->
        ( str_col r 0,
          str_col r 1,
          str_col r 2,
          float_of_str (str_col r 3),
          float_of_str (str_col r 4) )
    | [] -> ("", "", "", 0.0, 0.0)
  in
  let overlapping =
    if clat <> 0.0 && clon <> 0.0 then
      match J.Util.member "matches" (Geo.contains_json pool ~lat:clat ~lon:clon) with
      | `List xs -> xs
      | _ -> []
    else []
  in
  let note_opt = fetch_note_excerpt pool ~slug:jid in
  let note_excerpt =
    match note_opt with Some (_, _, ex) -> ex | None -> ""
  in
  let backlinks = fetch_backlinks pool ~slug:jid in
  let related_fb = fetch_related_feedback pool ~needle:jid in
  let facts =
    [
      fact "Entity ID" jid;
      fact "Jurisdiction" name;
      fact "County / Type" (Printf.sprintf "%s · %s" county utype);
      fact "Coverage State" state;
      fact "Platform" platform;
      fact "Meetings Indexed" (Int64.to_string mtgs);
    ]
    @ (if pop > 0L then [ fact "Population" (Int64.to_string pop) ] else [])
    @ (if enr > 0L then [ fact "Enrollment" (Int64.to_string enr) ] else [])
    @ (if geo_layer <> "" then [ fact "PostGIS Layer" geo_layer ] else [])
    @ (if geo_ref <> "" then [ fact "Boundary CAS" (truncate_text 26 geo_ref) ] else [])
  in
  let links =
    (if Option.is_some note_opt then
       [ link "Open Outline Brief →" ("/notes/" ^ jid) ]
     else [ link "Create Outline Brief →" ("/notes/" ^ jid) ])
    @ (if portal_url <> "" then [ link "Official Meeting Portal ↗" portal_url ] else [])
    @ (if website <> "" then [ link "Official Website ↗" website ] else [])
    @ [ link "View on Coverage Map" "/coverage/map" ]
    @ [ link "File Bug / RFC for this Body" ("/feedback?context_entity=" ^ jid) ]
  in
  let summary =
    Printf.sprintf
      "%s (%s, %s County) is currently `%s` on platform `%s` with %Ld indexed meeting records.%s%s"
      name utype county state platform mtgs
      (if backlinks <> [] then
         Printf.sprintf " Cited in %d workspace note(s) including %s."
           (List.length backlinks)
           (String.concat ", " (List.map (fun (s, _) -> "[[" ^ s ^ "]]") backlinks))
       else "")
      (if overlapping <> [] then
         Printf.sprintf " PostGIS centroid overlaps %d governing bodies."
           (List.length overlapping)
       else "")
  in
  `Assoc
    [
      ("schema", `String "jurisdiction");
      ("id", `String jid);
      ("title", `String name);
      ("llm_enabled", `Bool (effective_llm_enabled ()));
      ("llm_model", `String (effective_llm_model ()));
      ("summary", `String summary);
      ("facts", `List facts);
      ("links", `List links);
      ( "backlinks",
        `List
          (List.map
             (fun (s, t) ->
               `Assoc [ ("slug", `String s); ("title", `String t); ("url", `String ("/notes/" ^ s)) ])
             backlinks) );
      ("overlapping", `List overlapping);
      ("related_feedback", `List related_fb);
      ("excerpt", `String note_excerpt);
      ( "provenance",
        `Assoc
          [
            ("geojson_ref", `String geo_ref);
            ("source_hash", `String geo_src);
            ("has_note", `Bool (Option.is_some note_opt));
          ] );
    ]

let note_context pool ~slug : J.t =
  let slug = Notes.normalize_slug slug in
  let note_opt = fetch_note_excerpt pool ~slug in
  let title, folder, excerpt =
    match note_opt with
    | Some (t, f, ex) -> (t, f, ex)
    | None -> (slug, "", "")
  in
  let backlinks = fetch_backlinks pool ~slug in
  let related_fb = fetch_related_feedback pool ~needle:slug in
  let facts =
    [
      fact "Note Slug" slug;
      fact "Folder" (if folder = "" then "general" else folder);
      fact "Inbound Backlinks" (string_of_int (List.length backlinks));
    ]
  in
  let links =
    [
      link "Open Note" ("/notes/" ^ slug);
      link "All Notes" "/notes";
      link "File Bug / RFC" ("/feedback?context_entity=" ^ slug);
    ]
  in
  let summary =
    match note_opt with
    | None -> Printf.sprintf "Note `%s` has not been created yet." slug
    | Some _ ->
        Printf.sprintf
          "Outline note `%s` (%s, folder `%s`) with %d inbound backlink(s)."
          title slug folder (List.length backlinks)
  in
  `Assoc
    [
      ("schema", `String "note");
      ("id", `String slug);
      ("title", `String title);
      ("llm_enabled", `Bool (effective_llm_enabled ()));
      ("llm_model", `String (effective_llm_model ()));
      ("summary", `String summary);
      ("facts", `List facts);
      ("links", `List links);
      ( "backlinks",
        `List
          (List.map
             (fun (s, t) ->
               `Assoc [ ("slug", `String s); ("title", `String t); ("url", `String ("/notes/" ^ s)) ])
             backlinks) );
      ("overlapping", `List []);
      ("related_feedback", `List related_fb);
      ("excerpt", `String excerpt);
      ("provenance", `Assoc [ ("slug", `String slug); ("folder", `String folder) ]);
    ]

let feedback_context pool ~fid : J.t =
  let fid = String.trim fid in
  let frow =
    try
      Db.q ~params:[ p_str fid ] pool
        {|SELECT COALESCE("kind", ''), COALESCE("status", ''), COALESCE("title", ''),
                 COALESCE("who", ''), COALESCE("context-url", ''), COALESCE("context-entity", ''),
                 COALESCE("rfc-slug", '')
          FROM "feedback_index"
          WHERE "fid" = $1
          LIMIT 1|}
    with _ -> []
  in
  let kind, status, title, who, curl, cent, rfc_slug =
    match frow with
    | r :: _ ->
        ( str_col r 0,
          str_col r 1,
          str_col r 2,
          str_col r 3,
          str_col r 4,
          str_col r 5,
          str_col r 6 )
    | [] -> ("", "unknown", fid, "", "", "", "")
  in
  let rfc_excerpt =
    if rfc_slug <> "" then
      match fetch_note_excerpt pool ~slug:rfc_slug with
      | Some (_, _, ex) -> ex
      | None -> ""
    else ""
  in
  let facts =
    [
      fact "Feedback ID" fid;
      fact "Lane" (if kind = "feature" then "Feature Request (RFC Review)" else "Bug (Fast Factory Lane)");
      fact "Status" status;
      fact "Submitted By" who;
    ]
    @ (if cent <> "" then [ fact "Linked Entity" cent ] else [])
    @ (if rfc_slug <> "" then [ fact "Linked RFC Note" rfc_slug ] else [])
  in
  let links =
    [ link "Open Feedback Item" ("/feedback/" ^ fid) ]
    @ (if rfc_slug <> "" then [ link "Open Linked RFC Outline →" ("/notes/" ^ rfc_slug) ] else [])
    @ (if curl <> "" then [ link "Source Page" curl ] else [])
    @ [ link "All Feedback" "/feedback" ]
  in
  let summary =
    Printf.sprintf "%s `%s` (%s) submitted by %s — currently `%s`.%s"
      (if kind = "feature" then "Feature Request" else "Bug")
      title fid who status
      (if rfc_slug <> "" then " Linked design RFC at /notes/" ^ rfc_slug ^ "." else "")
  in
  `Assoc
    [
      ("schema", `String "feedback");
      ("id", `String fid);
      ("title", `String title);
      ("llm_enabled", `Bool (effective_llm_enabled ()));
      ("llm_model", `String (effective_llm_model ()));
      ("summary", `String summary);
      ("facts", `List facts);
      ("links", `List links);
      ("backlinks", `List []);
      ("overlapping", `List []);
      ("related_feedback", `List []);
      ("excerpt", `String rfc_excerpt);
      ("provenance", `Assoc [ ("fid", `String fid); ("rfc_slug", `String rfc_slug) ]);
    ]

let workspace_context pool : J.t =
  let cov_rows =
    try
      Db.q pool
        {|SELECT COALESCE("state", ''), COUNT(*) FROM "jurisdiction_index" GROUP BY 1 ORDER BY 2 DESC|}
    with _ -> []
  in
  let cov_summary =
    cov_rows
    |> List.map (fun r -> Printf.sprintf "%s: %Ld" (str_col r 0) (int64_col r 1))
    |> String.concat ", "
  in
  let total_cov =
    List.fold_left (fun acc r -> Int64.add acc (int64_col r 1)) 0L cov_rows
  in
  let total_notes =
    match (try Db.q pool {|SELECT COUNT(*) FROM "note_index"|} with _ -> []) with
    | r :: _ -> int64_col r 0
    | [] -> 0L
  in
  let open_fb =
    match
      (try
         Db.q pool
           {|SELECT COUNT(*) FROM "feedback_index" WHERE "status" IN ('open', 'needs_review', 'in_progress')|}
       with _ -> [])
    with
    | r :: _ -> int64_col r 0
    | [] -> 0L
  in
  let geo_st = Geo.status_json pool in
  let has_pg = J.Util.(geo_st |> member "postgis" |> to_bool) in
  let pg_v = J.Util.(geo_st |> member "postgis_version" |> to_string) in
  let facts =
    [
      fact "Jurisdictions Tracked" (Int64.to_string total_cov);
      fact "Coverage Breakdown" (if cov_summary = "" then "none yet" else cov_summary);
      fact "Outline Notes" (Int64.to_string total_notes);
      fact "Active Feedback Items" (Int64.to_string open_fb);
      fact "Spatial Engine" (if has_pg then "PostGIS " ^ pg_v ^ " (GIST)" else "BBox fallback");
    ]
  in
  let links =
    [
      link "Coverage Board" "/coverage";
      link "Coverage Map (PostGIS)" "/coverage/map";
      link "Notes & Digests" "/notes";
      link "Feedback (Bugs & RFCs)" "/feedback";
    ]
  in
  let summary =
    Printf.sprintf
      "Workspace tracks %Ld jurisdictions (%s), %Ld outline notes, and %Ld active feedback items%s."
      total_cov
      (if cov_summary = "" then "none" else cov_summary)
      total_notes open_fb
      (if has_pg then " with live PostGIS " ^ pg_v ^ " boundaries" else "")
  in
  `Assoc
    [
      ("schema", `String "workspace");
      ("id", `String "overview");
      ("title", `String (Layout.workspace_name () ^ " Workspace"));
      ("llm_enabled", `Bool (effective_llm_enabled ()));
      ("llm_model", `String (effective_llm_model ()));
      ("summary", `String summary);
      ("facts", `List facts);
      ("links", `List links);
      ("backlinks", `List []);
      ("overlapping", `List []);
      ("related_feedback", `List []);
      ("excerpt", `String "");
      ("provenance", geo_st);
    ]

let context_json pool ~schema ~id : J.t =
  match String.lowercase_ascii (String.trim schema) with
  | "jurisdiction" | "coverage" -> jurisdiction_context pool ~jid:id
  | "note" | "notes" -> note_context pool ~slug:id
  | "feedback" | "bug" | "feature" -> feedback_context pool ~fid:id
  | _ -> workspace_context pool

(* -- grounded answer synthesis (deterministic + optional LLM) ---------- *)

let contains_ci hay needle =
  let h = String.lowercase_ascii hay and n = String.lowercase_ascii needle in
  let hl = String.length h and nl = String.length n in
  let rec scan i =
    if i + nl > hl then false
    else if String.sub h i nl = n then true
    else scan (i + 1)
  in
  nl > 0 && scan 0

let synthesize_grounded_answer (ctx : J.t) (question : string) : string =
  let str k = match J.Util.member k ctx with `String s -> s | _ -> "" in
  let title = str "title" in
  let summary = str "summary" in
  let excerpt = str "excerpt" in
  let backlinks =
    match J.Util.member "backlinks" ctx with `List xs -> xs | _ -> []
  in
  let overlapping =
    match J.Util.member "overlapping" ctx with `List xs -> xs | _ -> []
  in
  let related_fb =
    match J.Util.member "related_feedback" ctx with `List xs -> xs | _ -> []
  in
  let parts = ref [ summary ] in
  if
    contains_ci question "overlap"
    || contains_ci question "govern"
    || contains_ci question "district"
    || contains_ci question "map"
    || overlapping <> []
  then (
    let names =
      List.filter_map
        (fun m ->
          match (J.Util.member "name" m, J.Util.member "unit_type" m, J.Util.member "state" m) with
          | `String n, `String ut, `String st ->
              Some (Printf.sprintf "%s (%s · %s)" n ut (if st = "" then "untracked" else st))
          | _ -> None)
        overlapping
    in
    if names <> [] then
      parts :=
        !parts
        @ [ "Overlapping governments (PostGIS ST_Contains): " ^ String.concat "; " names ^ "." ]);
  if
    contains_ci question "why"
    || contains_ci question "human"
    || contains_ci question "note"
    || contains_ci question "brief"
    || contains_ci question "agenda"
    || contains_ci question "digest"
  then (
    if excerpt <> "" then
      parts := !parts @ [ "From linked Outline Note:\n" ^ truncate_text 650 excerpt ];
    if backlinks <> [] then
      let bls =
        List.filter_map
          (fun b ->
            match J.Util.member "slug" b with `String s -> Some ("[[" ^ s ^ "]]") | _ -> None)
          backlinks
      in
      if bls <> [] then
        parts := !parts @ [ "Referenced by notes/digests: " ^ String.concat ", " bls ^ "." ]);
  if
    (contains_ci question "bug" || contains_ci question "feedback" || contains_ci question "rfc")
    && related_fb <> []
  then (
    let fbs =
      List.filter_map
        (fun f ->
          match (J.Util.member "fid" f, J.Util.member "status" f, J.Util.member "title" f) with
          | `String id, `String st, `String t -> Some (Printf.sprintf "%s [%s]: %s" id st t)
          | _ -> None)
        related_fb
    in
    parts := !parts @ [ "Related feedback items: " ^ String.concat "; " fbs ]);
  if List.length !parts = 1 && excerpt <> "" then
    parts := !parts @ [ "Latest linked brief excerpt:\n" ^ truncate_text 500 excerpt ];
  let _ = title in
  String.concat "\n\n" !parts

let call_llm_grounded (ctx : J.t) (question : string) : (string, string) result =
  match llm_api_key () with
  | None -> Error "no TUNA_LLM_API_KEY configured"
  | Some key ->
      let sys_prompt =
        "You are the grounded workspace assistant inside Tuna. Answer the user's question concisely using ONLY the provided live Midden/PostGIS context JSON. Cite exact entity IDs, note slugs (like [[slug]]), coverage states, and CAS hashes when relevant. Never invent meetings, URLs, or figures not present in the context."
      in
      let user_msg =
        Printf.sprintf "Question: %s\n\nLive Midden Context JSON:\n%s" question
          (truncate_text 6000 (J.to_string ctx))
      in
      let req_json =
        `Assoc
          [
            ("model", `String (llm_model ()));
            ("temperature", `Float 0.2);
            ( "messages",
              `List
                [
                  `Assoc [ ("role", `String "system"); ("content", `String sys_prompt) ];
                  `Assoc [ ("role", `String "user"); ("content", `String user_msg) ];
                ] );
          ]
      in
      let headers =
        [
          ("Authorization", "Bearer " ^ key);
          ("Content-Type", "application/json");
          ("Accept", "application/json");
        ]
      in
      match
        Chatgpt.https ~host:(llm_host ()) ~meth_:"POST" ~path:(llm_path ())
          ~headers ~body:(J.to_string req_json) ()
      with
      | Error m -> Error m
      | Ok (status, raw) when status < 200 || status >= 300 ->
          Error (Printf.sprintf "LLM HTTP %d: %s" status (truncate_text 200 raw))
      | Ok (_, raw) -> (
          try
            let j = J.from_string raw in
            match J.Util.member "choices" j with
            | `List (c :: _) -> (
                match J.Util.(c |> member "message" |> member "content") with
                | `String s -> Ok (String.trim s)
                | _ -> Error "LLM response missing choices[0].message.content")
            | _ -> Error "LLM response missing choices"
          with exn -> Error (Printexc.to_string exn))

let answer_query pool ~schema ~id ~question : J.t =
  let ctx = context_json pool ~schema ~id in
  let q = String.trim question in
  let mode, answer, note =
    if q = "" then
      ("grounded", synthesize_grounded_answer ctx "summary", "")
    else
      match call_llm_grounded ctx q with
      | Ok ans -> ("llm", ans, "")
      | Error err ->
          let fallback = synthesize_grounded_answer ctx q in
          let hint =
            if llm_enabled () then "LLM fallback (" ^ err ^ ")"
            else "Grounded Midden lookup (set TUNA_LLM_API_KEY for conversational LLM answers)"
          in
          ("grounded", fallback, hint)
  in
  `Assoc
    [
      ("mode", `String mode);
      ("model", `String (if mode = "llm" then llm_model () else "midden-grounded"));
      ("answer", `String answer);
      ("note", `String note);
      ("context", ctx);
    ]

(* -- HTTP handlers (shared by /api/ask and browser /ask) --------------- *)

let json_context pool req =
  let q k d = match Web.query req k with Some s -> String.trim s | None -> d in
  let schema = q "schema" "workspace" in
  let id = q "id" "overview" in
  return (200, context_json pool ~schema ~id)

let json_query pool (j : J.t) =
  let str k d = match J.Util.member k j with `String s -> String.trim s | _ -> d in
  let schema = str "schema" "workspace" in
  let id = str "id" "overview" in
  let question = str "question" "" in
  return (200, answer_query pool ~schema ~id ~question)

let web_context pool _user req =
  json_context pool req >>= fun (code, j) -> Web.json ~code (J.to_string j)

let build_assistant_prompt (ctx : J.t) ~schema ~id ~question =
  let str k = match J.Util.member k ctx with `String s -> s | _ -> "" in
  let title = str "title" in
  let summary = str "summary" in
  let excerpt = truncate_text 1400 (str "excerpt") in
  let facts_s =
    match J.Util.member "facts" ctx with
    | `List xs ->
        xs
        |> List.filter_map (fun f ->
               match (J.Util.member "label" f, J.Util.member "value" f) with
               | `String l, `String v -> Some (Printf.sprintf "- %s: %s" l v)
               | _ -> None)
        |> String.concat "\n"
    | _ -> ""
  in
  let buf = Buffer.create 1024 in
  Buffer.add_string buf
    (Printf.sprintf
       "Context: user clicked `? Ask` on workspace element `%s:%s` (%s).\n"
       schema id (if title = "" then id else title));
  if summary <> "" then Buffer.add_string buf ("Summary: " ^ summary ^ "\n");
  if facts_s <> "" then Buffer.add_string buf ("Facts:\n" ^ facts_s ^ "\n");
  if excerpt <> "" then Buffer.add_string buf ("Excerpt:\n" ^ excerpt ^ "\n");
  Buffer.add_string buf ("\nQuestion: " ^ question);
  Buffer.contents buf

let web_query pool user req =
  let raw = Web.body req in
  match (try Ok (J.from_string raw) with exn -> Error (Printexc.to_string exn)) with
  | Error m ->
      Web.json ~code:400
        (J.to_string (`Assoc [ ("error", `String ("invalid JSON: " ^ m)) ]))
  | Ok j -> (
      let str k d = match J.Util.member k j with `String s -> String.trim s | _ -> d in
      let schema = str "schema" "workspace" in
      let id = str "id" "overview" in
      let question = str "question" "" in
      let session_id = str "session_id" "" in
      if question <> "" && Assistant.agent_enabled () then
        let ctx = context_json pool ~schema ~id in
        let title_s =
          match J.Util.member "title" ctx with
          | `String t when String.trim t <> "" -> "Ask: " ^ truncate_text 48 t
          | _ -> Printf.sprintf "Ask: %s/%s" schema id
        in
        let prompt = build_assistant_prompt ctx ~schema ~id ~question in
        match Assistant.start_session ~user ~title:title_s ~prompt ~session_id () with
        | Ok (sid, surl) ->
            Web.json ~code:200
              (J.to_string
                 (`Assoc
                   [
                     ("mode", `String "assistant");
                     ("model", `String "assistant");
                     ("session_id", `String sid);
                     ("session_url", `String surl);
                     ("status", `String "running");
                     ("question", `String question);
                     ("answer", `String "");
                     ("note", `String "");
                     ("context", ctx);
                   ]))
        | Error err ->
            json_query pool j >>= fun (code, out) ->
            let out2 =
              match out with
              | `Assoc kvs ->
                  let kvs =
                    List.filter (fun (k, _) -> k <> "note") kvs
                    @ [ ("note", `String ("Assistant fallback (" ^ err ^ ")")) ]
                  in
                  `Assoc kvs
              | other -> other
            in
            Web.json ~code (J.to_string out2)
      else json_query pool j >>= fun (code, out) -> Web.json ~code (J.to_string out))
