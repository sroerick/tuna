(* Tuna Notes v0 test suite (borg/notes.borg):
   - pure slug normalization, [[wiki-link]] parsing, HTML link rendering
   - PG-backed end-to-end Midden + Sabra round-trip (notes-put, notes-get,
     notes-list, notes-del, notes-links-of, notes-link-put, notes-link-del)
   - optimistic CAS conflict detection on stale prev_head (409)
   - declarative note_backlinks & note_folders projections
   - capture to inbox / daily, replay verification, and JSON API parity *)

open Tuna_store.Direct

module Db = Tuna_store.Db
module S = Tuna_store.Store
module TS = Tuna_store.Tuna_schemas
module Notes = Tuna_server.Notes
module Outline = Tuna_server.Outline
module Coverage = Tuna_server.Coverage
module Coverage_seed = Tuna_server.Coverage_seed
module Feedback = Tuna_server.Feedback
module Geo = Tuna_server.Geo
module Ask = Tuna_server.Ask
module Feedback_seed = Tuna_server.Feedback_seed
module Pipe_seed = Tuna_server.Pipe_seed
module Pipes = Tuna_server.Pipes
module Notes_seed = Tuna_server.Notes_seed
module Stdlib_seed = Tuna_server.Stdlib_seed
module Repl_cmd = Tuna_server.Repl_cmd
module Replay = Tuna_server.Replay
module Run = Tuna_server.Run
module J = Yojson.Basic

let setup () =
  let pool = Db.init (Db.config_from_env ()) in
  let _applied =
    Db.apply_migrations pool
      ~dir:
        (try Sys.getenv "TUNA_TEST_MIGRATIONS" with Not_found -> "../migrations")
  in
  TS.ensure_all pool;
  let execute ~caller ~command =
    match
      Repl_cmd.execute pool ~caller ~command ~inputs:[] ~grant_ids:[]
        ~fuel:1_000_000 ~size_cap:1_000_000
        ~compile_deadline:(Run.compile_deadline_now ()) ()
    with
    | Ok _ -> Ok ()
    | Error (code, msg) -> Error (Printf.sprintf "%d: %s" code msg)
  in
  Stdlib_seed.boot pool ~execute ();
  Notes_seed.boot pool ~execute ();
  Coverage_seed.boot pool ~execute ();
  Feedback_seed.boot pool ~execute ();
  Pipe_seed.boot pool ~execute ();
  let user =
    match S.fetch_identity_by_name pool "roerick" with
    | Some i -> i
    | None ->
        S.bootstrap_identity pool ~is_admin:true ~name:"roerick"
          ~token:"test-notes-token-0001" ()
  in
  (pool, user)

let test_pure_helpers () =
  Alcotest.(check string) "normalize basic" "illinois-landscape"
    (Notes.normalize_slug "  Illinois Landscape!  ");
  Alcotest.(check string) "normalize slashes" "daily-2026-12-03"
    (Notes.normalize_slug "daily/2026-12-03");
  Alcotest.(check (list string)) "extract wikilinks dedup + pipe label"
    [ "illinois-landscape"; "tuna-notes-v0"; "oma-rules" ]
    (Notes.extract_wikilinks
       "See [[Illinois Landscape]], [[tuna-notes-v0|Tuna Notes]], \
        [[illinois-landscape]] again, and [[OMA Rules]].");
  let html = Notes.render_body_html "Hello [[Illinois Landscape|IL]]!" in
  Alcotest.(check bool) "renders anchor" true
    (String.length html > 0
    && String.contains html '<'
    && (let sub = "/notes/illinois-landscape" in
        let n = String.length sub and h = String.length html in
        let rec find i =
          if i + n > h then false
          else if String.sub html i n = sub then true
          else find (i + 1)
        in
        find 0));
  (* Pure Tree Outline algebra *)
  let md = "## Wave 1\n- Lake County\n  - Mundelein\n- TODO Verify [[illinois-landscape]]\n" in
  let r0 = Outline.of_markdown ~title:"Plan" md in
  Alcotest.(check int) "parsed heading child" 1 (List.length r0.Outline.kids);
  let id_a, r1 = Outline.add_child ~parent_id:"root" ~title:"Alpha" r0 in
  let id_b, r2 = Outline.add_sibling ~target_id:id_a ~title:"Beta" r1 in
  let r3 = Outline.demote ~id:id_b r2 in
  (match Outline.find ~id:id_a r3 with
   | Some a -> Alcotest.(check int) "demote moved Beta under Alpha" 1 (List.length a.Outline.kids)
   | None -> Alcotest.fail "Alpha missing after demote");
  let r4 = Outline.promote ~id:id_b r3 in
  (match Outline.find ~id:id_a r4 with
   | Some a -> Alcotest.(check int) "promote lifted Beta back out" 0 (List.length a.Outline.kids)
   | None -> Alcotest.fail "Alpha missing after promote");
  let r5 = Outline.cycle_todo ~id:id_b r4 |> Outline.move_up ~id:id_b |> Outline.archive ~id:id_a in
  (match Outline.find ~id:id_b r5 with
   | Some b -> Alcotest.(check string) "cycle_todo -> TODO" "TODO" b.Outline.todo
   | None -> Alcotest.fail "Beta missing");
  let env = Outline.encode_envelope r5 in
  (match Outline.decode_envelope env with
   | Some rt -> Alcotest.(check int) "envelope roundtrip node count" (Outline.count_nodes r5) (Outline.count_nodes rt)
   | None -> Alcotest.fail "outline envelope failed to decode");
  (* Public markdown renderer: headings, code, tables, links, HTML escaping *)
  let has_sub sub hay =
    let n = String.length sub and h = String.length hay in
    let rec find i =
      if i + n > h then false
      else if String.sub hay i n = sub then true
      else find (i + 1)
    in
    find 0
  in
  let pub_html =
    Notes.render_public_markdown
      "# Title\n\nSee [tuna](https://tuna.town/claims) & <script>alert(1)</script>\n\n```ocaml\ntype t = Leaf\n```\n\n| A | B |\n| --- | --- |\n| 1 | `ok` |\n"
  in
  Alcotest.(check bool) "public md heading" true (has_sub "<h2>Title</h2>" pub_html);
  Alcotest.(check bool) "public md link" true (has_sub {|href="https://tuna.town/claims"|} pub_html);
  Alcotest.(check bool) "public md escapes script" false (has_sub "<script>" pub_html);
  Alcotest.(check bool) "public md code block" true (has_sub "<pre class=\"code\">type t = Leaf</pre>" pub_html);
  Alcotest.(check bool) "public md table" true (has_sub "<table><thead><tr><th>A</th><th>B</th></tr></thead>" pub_html)

let test_roundtrip_and_backlinks () =
  let pool, user = setup () in
  let cid = user.S.i_id and cname = user.S.i_name in
  (* 1. Create target note *)
  let run1, head1, links1 =
    match
      Notes.save_note pool ~caller_id:cid ~caller_name:cname
        ~slug:"illinois-landscape" ~title:"Illinois Landscape"
        ~folder:"illinois" ~body:"8,505 local government units." ()
    with
    | Ok x -> x
    | Error _ -> Alcotest.fail "create target note failed"
  in
  Alcotest.(check int) "no outbound links" 0 (List.length links1);
  Alcotest.(check int) "zero denials" 0 run1.S.r_denial_count;
  (* Replay-verify the create run *)
  (match Replay.verify pool ~run:run1 () with
   | Replay.Verified _ -> ()
   | _ -> Alcotest.fail "notes-put run did not replay-verify");

  (* 2. Create source note linking to target *)
  let _run2, head2, links2 =
    match
      Notes.save_note pool ~caller_id:cid ~caller_name:cname
        ~slug:"index" ~title:"Notes Index" ~folder:"general"
        ~body:"Start with [[illinois-landscape|Illinois]] and [[missing-note]]." ()
    with
    | Ok x -> x
    | Error _ -> Alcotest.fail "create index note failed"
  in
  Alcotest.(check (list string)) "two links"
    [ "illinois-landscape"; "missing-note" ] links2;

  (* 3. Verify target note receives backlink from index *)
  let _get_run, note_opt, backlinks =
    match Notes.get_note pool ~caller_id:cid ~slug:"illinois-landscape" with
    | Ok x -> x
    | Error m -> Alcotest.fail ("get_note failed: " ^ m)
  in
  (match note_opt with
   | None -> Alcotest.fail "expected note to exist"
   | Some n ->
       Alcotest.(check string) "head matches" head1 n.Notes.head;
       Alcotest.(check string) "title matches" "Illinois Landscape" n.Notes.title;
       Alcotest.(check string) "folder matches" "illinois" n.Notes.folder);
  Alcotest.(check int) "one backlink" 1 (List.length backlinks);
  Alcotest.(check string) "backlink from index" "index"
    (List.hd backlinks).Notes.from_slug;

  (* 4. Optimistic CAS conflict on stale prev_head *)
  (match
     Notes.save_note pool ~caller_id:cid ~caller_name:cname
       ~slug:"illinois-landscape" ~title:"Stale Update" ~folder:"illinois"
       ~body:"should conflict" ~prev_head:"0000stale" ()
   with
   | Error (`Conflict _) -> ()
   | Ok _ -> Alcotest.fail "expected CAS conflict on stale prev_head"
   | Error (`Bad_input m | `Error m) ->
       Alcotest.fail ("expected Conflict, got: " ^ m));

  (* 5. Valid CAS update removing link retracts backlink *)
  let _run3, _head2b, links2b =
    match
      Notes.save_note pool ~caller_id:cid ~caller_name:cname
        ~slug:"index" ~title:"Notes Index" ~folder:"general"
        ~body:"No links now." ~prev_head:head2 ()
    with
    | Ok x -> x
    | Error _ -> Alcotest.fail "CAS update of index failed"
  in
  Alcotest.(check int) "zero links after edit" 0 (List.length links2b);
  let _, _, backlinks_after =
    match Notes.get_note pool ~caller_id:cid ~slug:"illinois-landscape" with
    | Ok x -> x
    | Error m -> Alcotest.fail ("get_note after unlink failed: " ^ m)
  in
  Alcotest.(check int) "backlink retracted" 0 (List.length backlinks_after);

  (* 6. Capture appends to inbox and creates it on demand *)
  let cap_slug, _cap_run, _cap_head, cap_links =
    match
      Notes.capture_note pool ~caller_id:cid ~caller_name:cname
        ~target_slug:"inbox" ~text:"Check [[illinois-landscape]] DuPage portals" ()
    with
    | Ok x -> x
    | Error _ -> Alcotest.fail "capture_note failed"
  in
  Alcotest.(check string) "captured to inbox" "inbox" cap_slug;
  Alcotest.(check (list string)) "capture extracts links"
    [ "illinois-landscape" ] cap_links;

  (* 7. List notes + folder counts *)
  let _, rows, folders =
    match Notes.list_notes pool ~caller_id:cid () with
    | Ok x -> x
    | Error m -> Alcotest.fail ("list_notes failed: " ^ m)
  in
  Alcotest.(check bool) "at least 3 notes listed" true (List.length rows >= 3);
  Alcotest.(check bool) "folder counts populated" true (List.length folders >= 2);

  (* 8. JSON API parity: PUT /api/notes/:slug -> 201, stale PUT -> 409, GET -> 200, DELETE -> 200 *)
  let code_create, j_create =
    Notes.api_put pool ~caller_id:cid ~caller_name:cname ~slug:"api-note"
      (`Assoc
         [
           ("title", `String "API Note");
           ("folder", `String "tooling");
           ("body", `String "Links [[illinois-landscape]].");
         ])
  in
  Alcotest.(check int) "api create 201" 201 code_create;
  let api_head = J.Util.(j_create |> member "head" |> to_string) in
  let code_conflict, _ =
    Notes.api_put pool ~caller_id:cid ~caller_name:cname ~slug:"api-note"
      (`Assoc
         [
           ("title", `String "Stale");
           ("body", `String "nope");
           ("prev_head", `String "bad-head");
         ])
  in
  Alcotest.(check int) "api stale 409" 409 code_conflict;
  let code_update, _ =
    Notes.api_put pool ~caller_id:cid ~caller_name:cname ~slug:"api-note"
      (`Assoc
         [
           ("title", `String "API Note v2");
           ("folder", `String "tooling");
           ("body", `String "Updated body");
           ("prev_head", `String api_head);
         ])
  in
  Alcotest.(check int) "api update 200" 200 code_update;
  let code_get, j_get = Notes.api_get pool ~caller_id:cid ~slug:"api-note" in
  Alcotest.(check int) "api get 200" 200 code_get;
  Alcotest.(check string) "api get title" "API Note v2"
    J.Util.(j_get |> member "note" |> member "title" |> to_string);
  let code_del, _ = Notes.api_delete pool ~caller_id:cid ~slug:"api-note" in
  Alcotest.(check int) "api delete 200" 200 code_del;
  let code_gone, _ = Notes.api_get pool ~caller_id:cid ~slug:"api-note" in
  Alcotest.(check int) "api deleted 404" 404 code_gone;

  (* 9. Large body (> 12 KB, far above ternary Prims.payload_cap) stored via CAS ref *)
  let big_body =
    String.concat "\n"
      (List.init 200 (fun i ->
           Printf.sprintf "- Line %03d: Lake County portal research [[illinois-landscape]]" i))
  in
  Alcotest.(check bool) "big_body > 12KB" true (String.length big_body > 12_000);
  let big_run, _big_head, big_links =
    match
      Notes.save_note pool ~caller_id:cid ~caller_name:cname
        ~slug:"big-spec" ~title:"Big Spec" ~folder:"illinois" ~body:big_body ()
    with
    | Ok x -> x
    | Error _ -> Alcotest.fail "save large 12KB note failed"
  in
  Alcotest.(check (list string)) "big note links" [ "illinois-landscape" ] big_links;
  (match Replay.verify pool ~run:big_run () with
   | Replay.Verified _ -> ()
   | _ -> Alcotest.fail "large note run did not replay-verify");
  let _, big_opt, _ =
    match Notes.get_note pool ~caller_id:cid ~slug:"big-spec" with
    | Ok x -> x
    | Error m -> Alcotest.fail ("get large note failed: " ^ m)
  in
  (match big_opt with
   | None -> Alcotest.fail "big-spec not found"
   | Some n -> Alcotest.(check string) "big body round-trips verbatim" big_body n.Notes.body);
  let _, rows_after_big, _ =
    match Notes.list_notes pool ~caller_id:cid () with
    | Ok x -> x
    | Error m -> Alcotest.fail ("list_notes after big note failed: " ^ m)
  in
  Alcotest.(check bool) "list_notes succeeds with large notes present" true
    (List.exists (fun (n : Notes.note_item) -> n.slug = "big-spec") rows_after_big);

  (* 10. Outline op API round-trip + backlinks + Coverage Board round-trip *)
  let op_code, op_json =
    Notes.api_op pool ~caller_id:cid ~caller_name:cname ~slug:"outline-live"
      (`Assoc
         [
           ("op", `String "add-child");
           ("node_id", `String "root");
           ("title", `String "Check [[illinois-landscape]] portals");
         ])
  in
  Alcotest.(check int) "api_op add-child 200" 200 op_code;
  let new_nid = J.Util.(op_json |> member "node_id" |> to_string) in
  let op2_code, _ =
    Notes.api_op pool ~caller_id:cid ~caller_name:cname ~slug:"outline-live"
      (`Assoc [ ("op", `String "cycle-todo"); ("node_id", `String new_nid) ])
  in
  Alcotest.(check int) "api_op cycle-todo 200" 200 op2_code;
  let c_code, _ =
    Coverage.api_put pool ~caller_id:cid ~caller_name:cname ~jid:"il-muni-mundelein"
      (`Assoc
         [
           ("county", `String "LAKE");
           ("unit_type", `String "municipality");
           ("name", `String "VILLAGE OF MUNDELEIN");
           ("state", `String "portal_mapped");
           ("platform", `String "granicus");
           ("population", `Int 31560);
           ("portal_url", `String "https://mundeleinvillageil.iqm2.com/citizens/default.aspx");
         ])
  in
  Alcotest.(check int) "coverage put 200" 200 c_code;
  let _, (cov_rows, cov_states, cov_plats) =
    match Coverage.list_items pool ~caller_id:cid ~county:"LAKE" () with
    | Ok x -> x
    | Error m -> Alcotest.fail ("coverage list failed: " ^ m)
  in
  Alcotest.(check int) "1 coverage row" 1 (List.length cov_rows);
  Alcotest.(check bool) "states projection populated" true (cov_states <> []);
  Alcotest.(check bool) "platforms projection populated" true (cov_plats <> []);

  (* 11. Feedback board: Bug (open) + Feature Request (needs_review + auto RFC outline note) *)
  let bug_code, bug_j =
    Feedback.api_create pool ~caller_id:cid ~caller_name:cname
      (`Assoc
         [
           ("kind", `String "bug");
           ("title", `String "Pager loses filter");
           ("context_url", `String "/coverage?state=seeded");
           ("details", `String "Clicking Next 10 drops query string.");
         ])
  in
  Alcotest.(check int) "bug create 201" 201 bug_code;
  Alcotest.(check string) "bug defaults open" "open"
    J.Util.(bug_j |> member "item" |> member "status" |> to_string);
  let feat_code, feat_j =
    Feedback.api_create pool ~caller_id:cid ~caller_name:cname
      (`Assoc
         [
           ("kind", `String "feature");
           ("title", `String "Add zoning email alerts");
           ("details", `String "Notify buyers when Lake County boards discuss variances.");
         ])
  in
  Alcotest.(check int) "feature create 201" 201 feat_code;
  Alcotest.(check string) "feature defaults needs_review" "needs_review"
    J.Util.(feat_j |> member "item" |> member "status" |> to_string);
  let rfc_slug = J.Util.(feat_j |> member "item" |> member "rfc_slug" |> to_string) in
  let rfc_code, _ = Notes.api_get pool ~caller_id:cid ~slug:rfc_slug in
  Alcotest.(check int) "auto-seeded RFC outline note exists" 200 rfc_code;
  let feat_fid = J.Util.(feat_j |> member "item" |> member "fid" |> to_string) in
  let st_code, _ =
    Feedback.api_status pool ~caller_id:cid ~fid:feat_fid
      (`Assoc [ ("status", `String "approved") ])
  in
  Alcotest.(check int) "feature status approved 200" 200 st_code;

  (* 12. Geo spatial projection: CAS GeoJSON import, live coverage join, ST_Contains / bbox lookup *)
  let g_code, g_j =
    Geo.import_features pool
      (`Assoc
         [
           ("layer", `String "lake-places");
           ("source_hash", `String "sha256:test-tiger");
           ( "features",
             `List
               [
                 `Assoc
                   [
                     ("feature_id", `String "il-muni-mundelein");
                     ("jid", `String "il-muni-mundelein");
                     ("county", `String "LAKE");
                     ("name", `String "VILLAGE OF MUNDELEIN");
                     ("unit_type", `String "municipality");
                     ( "geometry",
                       `Assoc
                         [
                           ("type", `String "Polygon");
                           ( "coordinates",
                             `List
                               [
                                 `List
                                   [
                                     `List [ `Float (-88.05); `Float 42.24 ];
                                     `List [ `Float (-87.95); `Float 42.24 ];
                                     `List [ `Float (-87.95); `Float 42.30 ];
                                     `List [ `Float (-88.05); `Float 42.30 ];
                                     `List [ `Float (-88.05); `Float 42.24 ];
                                   ];
                               ] );
                         ] );
                   ];
               ] );
         ])
  in
  Alcotest.(check int) "geo import 200" 200 g_code;
  Alcotest.(check int) "1 feature imported" 1
    J.Util.(g_j |> member "imported" |> to_int);
  let fc = Geo.features_geojson pool ~layer:"lake-places" () in
  let feats = J.Util.(fc |> member "features" |> to_list) in
  Alcotest.(check int) "1 geojson feature returned" 1 (List.length feats);
  let props = J.Util.(List.hd feats |> member "properties") in
  Alcotest.(check string) "geo joins live coverage state" "portal_mapped"
    J.Util.(props |> member "state" |> to_string);
  let hit = Geo.contains_json pool ~lat:42.265 ~lon:(-88.00) in
  Alcotest.(check int) "point inside polygon matches" 1
    (List.length J.Util.(hit |> member "matches" |> to_list));
  let miss = Geo.contains_json pool ~lat:40.0 ~lon:(-89.0) in
  Alcotest.(check int) "point outside polygon misses" 0
    (List.length J.Util.(miss |> member "matches" |> to_list));

  (* 13. Generic /pipes rim: Midden pipe_item upsert, auto-seeded waiting_human note,
     live stage/status projections, and authenticated human verdict *)
  let p_code, p_j =
    Pipes.api_put pool ~caller_id:cid ~caller_name:cname
      ~pipeline:"data-acquisition" ~item_id:"il-muni-indian-creek"
      (`Assoc
         [
           ("stage", `String "tier2-triage");
           ("status", `String "waiting_human");
           ("attempt", `Int 1);
           ("cost_usd", `Float 0.042);
           ("payload", `Assoc [ ("name", `String "VILLAGE OF INDIAN CREEK") ]);
           ("receipts", `List []);
         ])
  in
  Alcotest.(check int) "pipe item put 200" 200 p_code;
  let p_note = J.Util.(p_j |> member "item" |> member "note_slug" |> to_string) in
  let pn_code, _ = Notes.api_get pool ~caller_id:cid ~slug:p_note in
  Alcotest.(check int) "auto-seeded waiting_human outline note exists" 200 pn_code;
  let v_code, v_j =
    Pipes.api_verdict pool ~caller_id:cid ~caller_name:cname
      ~pipeline:"data-acquisition" ~item_id:"il-muni-indian-creek"
      (`Assoc [ ("verdict", `String "approve"); ("note", `String "Approved shift") ])
  in
  Alcotest.(check int) "pipe human verdict 200" 200 v_code;
  Alcotest.(check string) "last_verdict recorded" "approve"
    J.Util.(v_j |> member "item" |> member "last_verdict" |> to_string);
  let receipts_len =
    List.length J.Util.(v_j |> member "item" |> member "receipts" |> to_list)
  in
  Alcotest.(check int) "human verdict appended to receipts" 1 receipts_len;
  let lp_code, lp_j = Pipes.api_list_pipelines pool ~caller_id:cid in
  Alcotest.(check int) "list pipelines 200" 200 lp_code;
  Alcotest.(check bool) "data-acquisition listed in pipe_pipelines projection" true
    (List.exists
       (fun b -> J.Util.(b |> member "key" |> to_string) = "data-acquisition")
       J.Util.(lp_j |> member "pipelines" |> to_list));

  (* 14. Universal ? Ask / Midden provenance context + grounded query *)
  let ask_ctx = Ask.context_json pool ~schema:"jurisdiction" ~id:"il-muni-mundelein" in
  Alcotest.(check string) "ask context title matches jurisdiction" "VILLAGE OF MUNDELEIN"
    J.Util.(ask_ctx |> member "title" |> to_string);
  let ask_ans =
    Ask.answer_query pool ~schema:"jurisdiction" ~id:"il-muni-mundelein"
      ~question:"Why is it in this state and what overlaps it?"
  in
  Alcotest.(check bool) "ask answer non-empty" true
    (String.length J.Util.(ask_ans |> member "answer" |> to_string) > 20);

  (* 15. Public notes (/p and /p/:slug): only folder="public" notes are visible *)
  (match Notes.get_public_note pool ~slug:"illinois-landscape" with
   | Ok None -> ()
   | Ok (Some _) -> Alcotest.fail "private note must not be visible via get_public_note"
   | Error m -> Alcotest.fail ("get_public_note private errored: " ^ m));
  let _pub_run, _pub_head, _pub_links =
    match
      Notes.save_note pool ~caller_id:cid ~caller_name:cname
        ~slug:"leibniz-note" ~title:"Leibniz Public Note" ~folder:"public"
        ~body:"# Hello\n\nPublic prose." ()
    with
    | Ok x -> x
    | Error _ -> Alcotest.fail "create public note failed"
  in
  (match Notes.get_public_note pool ~slug:"leibniz-note" with
   | Ok (Some n) ->
       Alcotest.(check string) "public note title" "Leibniz Public Note" n.Notes.title
   | Ok None -> Alcotest.fail "expected public note to be visible"
   | Error m -> Alcotest.fail ("get_public_note errored: " ^ m));
  (match Notes.list_public_notes pool () with
   | Ok (_row, rows, _folders) ->
       Alcotest.(check bool) "public note in public list" true
         (List.exists (fun (n : Notes.note_item) -> n.Notes.slug = "leibniz-note") rows);
       Alcotest.(check bool) "private note absent from public list" false
         (List.exists (fun (n : Notes.note_item) -> n.Notes.slug = "illinois-landscape") rows)
   | Error m -> Alcotest.fail ("list_public_notes errored: " ^ m));

  (* 16. Native Tree-Calculus Proof Workbench & Member Permissions (Barry Jay E2E) *)
  let barry =
    match S.fetch_identity_by_name pool "barry-jay" with
    | Some i -> i
    | None ->
        S.bootstrap_identity pool ~is_admin:false ~name:"barry-jay"
          ~token:"test-barry-token-0001" ()
  in
  let outsider =
    match S.fetch_identity_by_name pool "outsider" with
    | Some i -> i
    | None ->
        S.bootstrap_identity pool ~is_admin:false ~name:"outsider"
          ~token:"test-outsider-token-0001" ()
  in
  let module Proofs = Tuna_server.Proofs in
  let src_v1 = "(theorem k-law (forall (x y) (= (K x y) x)) (reduce))" in
  let src_v2 =
    "(theorem k-law (forall (x y) (= (K x y) x)) (reduce))\n\
     (theorem b-law (forall (f g x) (= ((b-node f g) x) (f (g x)))) (reduce))"
  in
  let c1, j1 =
    Proofs.api_put pool ~user ~slug:"jay-collab"
      (`Assoc [ ("title", `String "Jay Collab"); ("source", `String src_v1); ("visibility", `String "private") ])
  in
  Alcotest.(check int) "owner creates private proof -> 201" 201 c1;
  Alcotest.(check string) "verified-ref status" "verified-ref"
    J.Util.(j1 |> member "status" |> to_string);
  let c_priv_barry, _ = Proofs.api_get pool ~user:barry ~slug:"jay-collab" in
  Alcotest.(check int) "private proof hidden from barry-jay (404)" 404 c_priv_barry;
  let c_sh, j_sh =
    Proofs.api_permissions pool ~user ~slug:"jay-collab"
      (`Assoc [ ("visibility", `String "shared"); ("shared_with", `String "barry-jay:view") ])
  in
  Alcotest.(check int) "owner shares with barry-jay:view -> 200" 200 c_sh;
  Alcotest.(check string) "visibility now shared" "shared"
    J.Util.(j_sh |> member "visibility" |> to_string);
  let c_view_barry, _ = Proofs.api_get pool ~user:barry ~slug:"jay-collab" in
  Alcotest.(check int) "barry-jay reads shared proof -> 200" 200 c_view_barry;
  let c_edit_denied, _ =
    Proofs.api_put pool ~user:barry ~slug:"jay-collab" (`Assoc [ ("source", `String src_v2) ])
  in
  Alcotest.(check int) "barry-jay view-only edit denied -> 403" 403 c_edit_denied;
  let c_fork, j_fork =
    Proofs.api_fork pool ~user:barry ~slug:"jay-collab" (`Assoc [])
  in
  Alcotest.(check int) "barry-jay forks shared proof -> 201" 201 c_fork;
  Alcotest.(check string) "fork owned by barry-jay" "barry-jay"
    J.Util.(j_fork |> member "owner" |> to_string);
  let c_out_sh, _ = Proofs.api_get pool ~user:outsider ~slug:"jay-collab" in
  Alcotest.(check int) "outsider cannot see shared proof -> 404" 404 c_out_sh;
  let c_ed, _ =
    Proofs.api_permissions pool ~user ~slug:"jay-collab"
      (`Assoc [ ("visibility", `String "shared"); ("shared_with", `String "barry-jay:edit") ])
  in
  Alcotest.(check int) "owner grants barry-jay:edit -> 200" 200 c_ed;
  let c_coedit, j_coedit =
    Proofs.api_put pool ~user:barry ~slug:"jay-collab" (`Assoc [ ("source", `String src_v2) ])
  in
  Alcotest.(check int) "barry-jay co-edits proof -> 200" 200 c_coedit;
  Alcotest.(check int) "co-edited proof has 2 verified theorems" 2
    J.Util.(j_coedit |> member "theorem_count" |> to_int);
  Alcotest.(check string) "owner unchanged after collaborator edit" "roerick"
    J.Util.(j_coedit |> member "owner" |> to_string);
  let c_perm_denied, _ =
    Proofs.api_permissions pool ~user:barry ~slug:"jay-collab"
      (`Assoc [ ("visibility", `String "public") ])
  in
  Alcotest.(check int) "collaborator cannot change permissions -> 403" 403 c_perm_denied;
  let c_del_denied, _ = Proofs.api_delete pool ~user:barry ~slug:"jay-collab" in
  Alcotest.(check int) "collaborator cannot delete -> 403" 403 c_del_denied;
  let c_pub, _ =
    Proofs.api_permissions pool ~user ~slug:"jay-collab"
      (`Assoc [ ("visibility", `String "public") ])
  in
  Alcotest.(check int) "owner publishes proof -> 200" 200 c_pub;
  let c_out_pub, _ = Proofs.api_get pool ~user:outsider ~slug:"jay-collab" in
  Alcotest.(check int) "outsider reads public proof -> 200" 200 c_out_pub;
  let c_del_ok, _ = Proofs.api_delete pool ~user ~slug:"jay-collab" in
  Alcotest.(check int) "owner deletes proof -> 200" 200 c_del_ok

let () =
  Tuna_test_eio.run "notes"
    [
      ("pure", [ Alcotest.test_case "slug + wikilinks + render" `Quick test_pure_helpers ]);
      ( "midden-sabra",
        [
          Alcotest.test_case "roundtrip, backlinks, CAS, capture, JSON API"
            `Quick test_roundtrip_and_backlinks;
        ] );
    ]
