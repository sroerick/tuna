(* Pure unit tests for Tuna_server.Live_edits, Layout live overrides,
   and Ask assistant prompt composition (no Postgres required). *)

module LE = Tuna_server.Live_edits
module L = Tuna_server.Layout
module A = Tuna_server.Ask

let contains hay sub =
  let hl = String.length hay and sl = String.length sub in
  let rec go i = i + sl <= hl && (String.sub hay i sl = sub || go (i + 1)) in
  sl = 0 || go 0

let test_validation () =
  Alcotest.(check bool) "valid slug" true (LE.valid_slug "ask-drawer_v1.2");
  Alcotest.(check bool) "reject empty slug" false (LE.valid_slug "");
  Alcotest.(check bool) "reject slash in slug" false (LE.valid_slug "foo/bar");
  Alcotest.(check bool) "reject uppercase slug" false (LE.valid_slug "FooBar");
  Alcotest.(check bool) "valid kinds" true
    (LE.valid_kind "css" && LE.valid_kind "js" && LE.valid_kind "patch");
  Alcotest.(check bool) "reject invalid kind" false (LE.valid_kind "exe");
  Alcotest.(check bool) "empty target_path ok" true (LE.valid_target_path "");
  Alcotest.(check bool) "repo-relative target_path ok" true
    (LE.valid_target_path "tuna/server/lib/pages/feedback.ml");
  Alcotest.(check bool) "reject absolute target_path" false
    (LE.valid_target_path "/etc/passwd");
  Alcotest.(check bool) "reject dotdot target_path" false
    (LE.valid_target_path "../secret.txt");
  Alcotest.(check bool) "reject backslash target_path" false
    (LE.valid_target_path "a\\b");
  Alcotest.(check bool) "reject </style> in css" true
    (match LE.validate_content ~kind:"css" "body{}</STYLE>" with Error _ -> true | Ok _ -> false);
  Alcotest.(check bool) "reject </script> in js" true
    (match LE.validate_content ~kind:"js" "alert(1)</script>" with Error _ -> true | Ok _ -> false);
  Alcotest.(check bool) "accept clean css" true
    (match LE.validate_content ~kind:"css" ".card { border-radius: 12px; }" with Ok () -> true | Error _ -> false)

let test_manifest_json_roundtrip () =
  let ed : LE.edit =
    {
      slug = "fix-header";
      kind = "css";
      target_path = "tuna/live-overrides/fix-header.css";
      fid = "bug-123";
      summary = "Polish header spacing";
      enabled = true;
      version = 2;
      content_hash = "abc123";
      author = "roerick";
      updated_at = 1797611000L;
      history =
        [
          {
            rev_version = 1;
            rev_content_hash = "def456";
            rev_enabled = true;
            rev_author = "roerick";
            rev_updated_at = 1797610900L;
            rev_summary = "Initial";
          };
        ];
    }
  in
  let j = LE.edit_to_json ed in
  match LE.edit_of_json j with
  | None -> Alcotest.fail "edit_of_json failed"
  | Some ed2 ->
      Alcotest.(check string) "slug roundtrip" ed.slug ed2.slug;
      Alcotest.(check string) "kind roundtrip" ed.kind ed2.kind;
      Alcotest.(check string) "target_path roundtrip" ed.target_path ed2.target_path;
      Alcotest.(check string) "fid roundtrip" ed.fid ed2.fid;
      Alcotest.(check bool) "enabled roundtrip" ed.enabled ed2.enabled;
      Alcotest.(check int) "version roundtrip" ed.version ed2.version;
      Alcotest.(check int) "history len roundtrip" 1 (List.length ed2.history)

let test_layout_live_overrides () =
  L.set_live_overrides ~css:"/* override-css */" ~js:"/* override-js */";
  let resp = L.page ~title:"Test" "<p>hello</p>" in
  Alcotest.(check bool) "injects tuna-live-css" true
    (contains resp.body "id=\"tuna-live-css\"" && contains resp.body "/* override-css */");
  Alcotest.(check bool) "injects tuna-live-js" true
    (contains resp.body "id=\"tuna-live-js\"" && contains resp.body "/* override-js */");
  L.set_live_overrides ~css:"" ~js:"";
  let resp_stock = L.page ~title:"Test" "<p>hello</p>" in
  Alcotest.(check bool) "clear restores stock without live css" false
    (contains resp_stock.body "id=\"tuna-live-css\"");
  Alcotest.(check bool) "clear restores stock without live js" false
    (contains resp_stock.body "id=\"tuna-live-js\"")

module F = Tuna_server.Feedback

let test_ask_prompt_builder () =
  let ctx =
    `Assoc
      [
        ("title", `String "District 109");
        ("summary", `String "Tracked in Lake County.");
        ("facts", `List [ `Assoc [ ("label", `String "State"); ("value", `String "needs_human") ] ]);
        ("excerpt", `String "BoardBook 20 verified meetings.");
      ]
  in
  let p = A.build_assistant_prompt ctx ~schema:"note" ~id:"il-school-203093" ~question:"Why needs_human?" in
  Alcotest.(check bool) "prompt contains schema:id" true (contains p "note:il-school-203093");
  Alcotest.(check bool) "prompt contains fact" true (contains p "State: needs_human");
  Alcotest.(check bool) "prompt contains question" true (contains p "Question: Why needs_human?")

let test_fix_prompt_streamlined () =
  let base : F.item =
    {
      fid = "bug-1";
      kind = "bug";
      status = "in_progress";
      title = "Header spacing";
      details = "Tighten icon spacing";
      context_url = "";
      context_entity = "";
      rfc_slug = "";
      who = "roerick";
      created = 1797610000L;
      head = "h1";
    }
  in
  let p_min = F.build_fix_prompt base in
  Alcotest.(check bool) "omits coverage.get when context_entity empty" false
    (contains p_min "`coverage.get`");
  Alcotest.(check bool) "omits notes.get when rfc_slug empty" false
    (contains p_min "`notes.get`");
  Alcotest.(check bool) "instructs not to browse unrelated notes" true
    (contains p_min "Do NOT browse unrelated Notes folders");
  let p_full =
    F.build_fix_prompt
      {
        base with
        fid = "feat-2";
        kind = "feature";
        rfc_slug = "rfc-feat-2";
        context_entity = "il-school-109";
      }
  in
  Alcotest.(check bool) "includes notes.get when rfc_slug set" true
    (contains p_full "`notes.get` (`slug=rfc-feat-2`)");
  Alcotest.(check bool) "includes coverage.get when context_entity set" true
    (contains p_full "`coverage.get` (`jid=il-school-109`)")

let test_tomato_brand_and_favicon () =
  let prev_mode = Option.value ~default:"" (Sys.getenv_opt "TUNA_UI_MODE") in
  let prev_name = Option.value ~default:"" (Sys.getenv_opt "TUNA_WORKSPACE_NAME") in
  Fun.protect
    ~finally:(fun () ->
      Unix.putenv "TUNA_UI_MODE" prev_mode;
      Unix.putenv "TUNA_WORKSPACE_NAME" prev_name)
    (fun () ->
      Unix.putenv "TUNA_UI_MODE" "workspace";
      Unix.putenv "TUNA_WORKSPACE_NAME" "Tomato Thrower";
      let resp = L.page ~title:"Notes" "<p>body</p>" in
      Alcotest.(check bool) "has ws-brand-icon in header" true
        (contains resp.body {|<a class="ws-brand" href="/"><span class="ws-brand-icon"|});
      Alcotest.(check bool) "has svg favicon in head" true
        (contains resp.body {|<link rel="icon" type="image/svg+xml"|});
      Unix.putenv "TUNA_WORKSPACE_NAME" "Plain Workspace";
      let resp_plain = L.page ~title:"Notes" "<p>body</p>" in
      Alcotest.(check bool) "non-tomato workspace omits ws-brand-icon span" false
        (contains resp_plain.body {|<span class="ws-brand-icon"|});
      Alcotest.(check bool) "non-tomato workspace omits svg favicon" false
        (contains resp_plain.body "data:image/svg+xml"))

let () =
  Alcotest.run "live-edits-and-ask"
    [
      ( "live_edits",
        [
          Alcotest.test_case "validation & injection guards" `Quick test_validation;
          Alcotest.test_case "manifest json roundtrip" `Quick test_manifest_json_roundtrip;
          Alcotest.test_case "layout live overrides inject and clear" `Quick test_layout_live_overrides;
          Alcotest.test_case "tomato brand icon and favicon" `Quick test_tomato_brand_and_favicon;
        ] );
      ( "ask",
        [
          Alcotest.test_case "assistant prompt builder" `Quick test_ask_prompt_builder;
          Alcotest.test_case "fix prompt includes only relevant inspect calls" `Quick
            test_fix_prompt_streamlined;
        ] );
    ]
