(* Tuna_server.Pages.Proofs: Native Tree-Calculus Proof Workbench & Permissions.
 *
 * Allows any authenticated Tuna member (e.g. Barry Jay or Roerick) to write,
 * verify (OCaml reference kernel or embedded stdlib/v2 `tree-kernel` AOT C
 * binary), share (`private` | `shared` with per-member `view`/`edit` ACLs |
 * `public`), fork, and publish native Tree-Calculus proofs.
 *
 * Backing store: Midden `proof_doc` v1 schema + `proof_doc_index` projection +
 * `midden_values` CAS blobs (zero new SQL tables, full Midden commit audit). *)

open Tuna_store.Direct

module S = Tuna_store.Store
module L = Layout
module PD = Tuna_compiler.Proof_dsl
module J = Yojson.Basic

let stdlib_v2_dict = lazy (Tuna_stdlib.Std_dict.dictionary_v2 ())

let v2_dict () = Lazy.force stdlib_v2_dict
let v2_kernel_tree () = List.assoc_opt "tree-kernel" (v2_dict ())

let reserved_slugs = [ ""; "new"; "guide"; "save"; "check"; "verify"; "fork" ]

let clean_slug s =
  let sl = Notes.normalize_slug s in
  if List.mem sl reserved_slugs then "" else sl

let iso_of_epoch (t : int64) =
  let tm = Unix.gmtime (Int64.to_float t) in
  Printf.sprintf "%04d-%02d-%02d %02d:%02dZ"
    (tm.Unix.tm_year + 1900) (tm.Unix.tm_mon + 1) tm.Unix.tm_mday
    tm.Unix.tm_hour tm.Unix.tm_min

let vis_badge = function
  | "public" -> L.badge "ok" "public"
  | "shared" -> L.badge "warn" "shared"
  | _ -> L.badge "muted" "private"

let proof_status_badge = function
  | "verified-aot" -> L.badge "ok" "verified (AOT tree-kernel)"
  | "verified-ref" -> L.badge "ok" "verified (ref)"
  | "failed" -> L.badge "bad" "failed"
  | _ -> L.badge "muted" "draft"

(* Run Proof_dsl.verify_source and produce storable metadata fields. *)
let run_verification ~use_aot source =
  let dict = v2_dict () in
  let kernel_tree = v2_kernel_tree () in
  match PD.verify_source ~dictionary:dict ?kernel_tree ~use_aot source with
  | Error msg ->
      let kh =
        match kernel_tree with
        | Some t -> Tuna.Hash.hex_of_tree t
        | None -> "ref-only"
      in
      ("failed", 0, "", kh, msg, None)
  | Ok rep ->
      let status =
        if not rep.ok then "failed"
        else if rep.mode = "aot-kernel" then "verified-aot"
        else "verified-ref"
      in
      let summary =
        rep.theorems
        |> List.map (fun (r : PD.theorem_report) ->
               let tag =
                 if r.ref_ok && Option.value r.aot_ok ~default:true then "QED"
                 else "FAIL"
               in
               let aot_s =
                 match (r.aot_steps, r.aot_ms) with
                 | Some st, Some ms ->
                     Printf.sprintf " aot=%Ld steps (%.1fms)" st ms
                 | _ -> ""
               in
               Printf.sprintf "%s %s (%d nodes, %s%s)" tag r.name r.proof_nodes
                 (L.short_hash r.proof_hash) aot_s)
        |> String.concat "\n"
      in
      ( status,
        List.length rep.theorems,
        rep.bundle_hash,
        rep.kernel_hash,
        summary,
        Some rep )

let render_verify_report_html = function
  | Error msg ->
      Printf.sprintf
        {|<div class="err"><strong>Verification failed:</strong> <pre class="code">%s</pre></div>|}
        (L.esc msg)
  | Ok (rep : PD.verify_report) ->
      let rows =
        rep.theorems
        |> List.map (fun (r : PD.theorem_report) ->
               let ok = r.ref_ok && Option.value r.aot_ok ~default:true in
               let aot_cell =
                 match (r.aot_ok, r.aot_steps, r.aot_ms) with
                 | Some true, Some st, Some ms ->
                     Printf.sprintf "%s (%Ld steps, %.1fms)" (L.badge "ok" "AOT") st ms
                 | Some false, _, _ -> L.badge "bad" "AOT FAIL"
                 | _ -> L.badge "muted" "ref"
               in
               Printf.sprintf
                 {|<tr><td>%s</td><td><code>%s</code></td><td>%d</td><td><code>%s</code></td><td>%s</td></tr>|}
                 (if ok then L.badge "ok" "QED" else L.badge "bad" "FAIL")
                 (L.esc r.name) r.proof_nodes (L.esc (L.short_hash r.proof_hash))
                 aot_cell)
        |> String.concat "\n"
      in
      Printf.sprintf
        {|<section><p>%s &middot; mode: <code>%s</code> &middot; bundle: <code>%s</code> &middot; kernel: <code>%s</code> &middot; %.1fms</p>
<table><thead><tr><th>Result</th><th>Theorem</th><th>Proof Nodes</th><th>Proof Hash</th><th>Checker</th></tr></thead><tbody>%s</tbody></table></section>|}
        (if rep.ok then L.badge "ok" "ALL QED" else L.badge "bad" "FAILED")
        (L.esc rep.mode) (L.esc (L.short_hash rep.bundle_hash))
        (L.esc (L.short_hash rep.kernel_hash))
        rep.elapsed_ms rows

let proof_table_html ~base_href (rows : S.proof_doc list) =
  if rows = [] then {|<p class="muted">None yet.</p>|}
  else
    let tr (pd : S.proof_doc) =
      let shared_note =
        if pd.pd_shared_with = "" then ""
        else Printf.sprintf {| <span class="muted">(%s)</span>|} (L.esc pd.pd_shared_with)
      in
      Printf.sprintf
        {|<tr><td><a href="%s/%s"><strong>%s</strong></a><br/><span class="muted"><code>%s</code></span></td><td>%s</td><td>%s%s</td><td><code>%s</code></td><td>%d</td><td class="muted">%s</td></tr>|}
        base_href (L.esc pd.pd_slug) (L.esc pd.pd_title) (L.esc pd.pd_slug)
        (proof_status_badge pd.pd_status) (vis_badge pd.pd_visibility) shared_note
        (L.esc pd.pd_owner) pd.pd_theorem_count
        (L.esc (iso_of_epoch pd.pd_updated))
    in
    Printf.sprintf
      {|<table><thead><tr><th>Proof</th><th>Status</th><th>Visibility</th><th>Owner</th><th>Theorems</th><th>Updated</th></tr></thead><tbody>%s</tbody></table>|}
      (String.concat "\n" (List.map tr rows))

(* -- HTML Pages (Authenticated Workbench) ------------------------------ *)

let view_index pool (user : S.identity) req =
  S.list_proof_docs pool () >>= fun all_docs ->
  let visible =
    List.filter (fun pd -> S.can_view_proof ~user:(Some user) pd) all_docs
  in
  let mine = List.filter (fun (pd : S.proof_doc) -> pd.pd_owner = user.S.i_name) visible in
  let shared_with_me =
    List.filter
      (fun (pd : S.proof_doc) ->
        pd.pd_owner <> user.S.i_name
        && List.mem_assoc user.S.i_name (S.parse_proof_acl pd.pd_shared_with))
      visible
  in
  let public_others =
    List.filter
      (fun (pd : S.proof_doc) ->
        pd.pd_visibility = "public" && pd.pd_owner <> user.S.i_name)
      visible
  in
  let tpl_key = Option.value (Web.query req "template") ~default:"combinators" in
  let default_title, default_source =
    match List.find_opt (fun (k, _, _) -> k = tpl_key) PD.starter_templates with
    | Some (_, t, s) -> (t, s)
    | None ->
        let _, t, s = List.hd PD.starter_templates in
        (t, s)
  in
  let tpl_links =
    PD.starter_templates
    |> List.map (fun (k, label, _) ->
           Printf.sprintf {|<a href="/proofs?template=%s">%s</a>|} (L.esc k)
             (L.esc label))
    |> String.concat " &middot; "
  in
  let banner =
    match Web.query req "deleted" with
    | Some sl when String.trim sl <> "" ->
        Printf.sprintf {|<p class="okmsg">Deleted proof <code>%s</code>.</p>|}
          (L.esc (String.trim sl))
    | _ -> ""
  in
  let body =
    Printf.sprintf
      {|<h2>Tree-Calculus Proof Workbench</h2>
<p class="muted">Write universal &amp; structural-induction proofs directly in Tree Calculus, verified by <code>stdlib/v2</code>'s embedded <code>tree-kernel</code> (zero Rocq at check time).
&nbsp;&middot;&nbsp;<a href="/proofs/guide"><strong>Guide: Coming from Rocq &rarr;</strong></a>
&nbsp;&middot;&nbsp;<a href="/p/proofs">Public proofs</a></p>
%s
<section><h3>My Proofs (%d)</h3>%s</section>
<section><h3>Shared With Me (%d)</h3>%s</section>
<section><h3>Public Proofs (%d)</h3>%s</section>
<section id="new-proof"><h3>New Proof</h3>
<p class="muted">Starter templates: %s</p>
<form method="post" action="/proofs/save">
<p>
  <label>Slug <input name="slug" placeholder="e.g. b-first-swap" style="width:24ch" required/></label>
  <label>Title <input name="title" value="%s" style="width:36ch" required/></label>
</p>
<p>
  <label>Visibility
    <select name="visibility">
      <option value="private" selected>private (only me)</option>
      <option value="shared">shared (selected members)</option>
      <option value="public">public (everyone + /p/proofs)</option>
    </select>
  </label>
  <label>Shared with <input name="shared_with" placeholder="barry-jay:edit, alice:view" style="width:32ch"/></label>
</p>
<p><label>Proof script (<code>.tpf</code>)<br/>
<textarea name="source" rows="16" cols="88" style="width:100%%;max-width:58rem">%s</textarea></label></p>
<p>
  <button type="submit" name="mode" value="ref">Save &amp; Verify (Ref)</button>
  <button type="submit" name="mode" value="aot">Save &amp; Certify (AOT tree-kernel)</button>
  <button type="button" hx-post="/proofs/check" hx-include="closest form" hx-target="#live-check">Quick Check (no save)</button>
</p>
<div id="live-check"></div>
</form></section>|}
      banner
      (List.length mine) (proof_table_html ~base_href:"/proofs" mine)
      (List.length shared_with_me)
      (proof_table_html ~base_href:"/proofs" shared_with_me)
      (List.length public_others)
      (proof_table_html ~base_href:"/proofs" public_others)
      tpl_links (L.esc default_title) (L.esc default_source)
  in
  L.page ~user ~title:"tuna — proofs" body

let view_guide _pool (user : S.identity) _req =
  let html = Notes.render_public_markdown Proof_guide_embed.markdown in
  L.page ~user ~title:"How to Write Proofs in Tree Calculus (Coming from Rocq)"
    (Printf.sprintf
       {|<p class="muted"><a href="/proofs">&larr; Proof Workbench</a> &middot; <a href="/p/proofs/guide">Public link</a></p>
<article style="max-width:56rem;line-height:1.58">%s</article>|}
       html)

let view_public_guide _pool _req =
  let html = Notes.render_public_markdown Proof_guide_embed.markdown in
  L.page ~title:"How to Write Proofs in Tree Calculus (Coming from Rocq)"
    (Printf.sprintf
       {|<p class="muted"><a href="/p/proofs">&larr; Public Proofs</a> &middot; <a href="/login">Sign in to write proofs</a></p>
<article style="max-width:56rem;line-height:1.58">%s</article>|}
       html)

let view_proof pool (user : S.identity) req =
  let slug = clean_slug (Web.param req "slug") in
  if slug = "" then L.not_found ~user "proof"
  else
    S.get_proof_doc pool ~slug >>= function
    | None -> L.not_found ~user ("proof " ^ slug)
    | Some pd ->
        if not (S.can_view_proof ~user:(Some user) pd) then
          L.not_found ~user ("proof " ^ slug)
        else
          let source = S.get_proof_source pool pd in
          let editable = S.can_edit_proof ~user pd in
          let manageable = S.can_manage_proof_permissions ~user pd in
          S.list_identities pool () >>= fun all_ids ->
          let banner =
            match Web.query req "msg" with
            | Some m when String.trim m <> "" ->
                Printf.sprintf {|<p class="okmsg">%s</p>|} (L.esc (String.trim m))
            | _ -> ""
          in
          let summary_block =
            if String.trim pd.pd_summary = "" then ""
            else
              Printf.sprintf
                {|<section><h3>Verification Receipt</h3><pre class="code">%s</pre></section>|}
                (L.esc pd.pd_summary)
          in
          let editor_block =
            if editable then
              Printf.sprintf
                {|<section><h3>Edit &amp; Verify</h3>
<form method="post" action="/proofs/save">
<input type="hidden" name="slug" value="%s"/>
<p><label>Title <input name="title" value="%s" style="width:44ch" required/></label></p>
<p><textarea name="source" rows="18" cols="88" style="width:100%%;max-width:58rem">%s</textarea></p>
<p>
  <button type="submit" name="mode" value="ref">Save &amp; Verify (Ref)</button>
  <button type="submit" name="mode" value="aot">Save &amp; Certify (AOT tree-kernel)</button>
  <button type="button" hx-post="/proofs/check" hx-include="closest form" hx-target="#live-check">Quick Check (no save)</button>
</p>
<div id="live-check"></div>
</form></section>|}
                (L.esc pd.pd_slug) (L.esc pd.pd_title) (L.esc source)
            else
              Printf.sprintf
                {|<section><h3>Proof Source (Read-Only)</h3>
<pre class="code">%s</pre>
<form method="post" action="/proofs/%s/fork" style="margin-top:.6rem">
  <label>Fork to my proofs as slug <input name="target_slug" value="%s-%s" style="width:28ch"/></label>
  <button type="submit">Fork to My Proofs</button>
</form></section>|}
                (L.esc source) (L.esc pd.pd_slug) (L.esc user.S.i_name)
                (L.esc pd.pd_slug)
          in
          let perms_block =
            if not manageable then ""
            else
              let sel v = if pd.pd_visibility = v then " selected" else "" in
              let member_options =
                all_ids
                |> List.filter (fun (i : S.identity) -> i.S.i_name <> pd.pd_owner)
                |> List.map (fun (i : S.identity) ->
                       Printf.sprintf {|<option value="%s">%s</option>|}
                         (L.esc i.S.i_name) (L.esc i.S.i_name))
                |> String.concat ""
              in
              let pub_link =
                if pd.pd_visibility = "public" then
                  Printf.sprintf
                    {| &middot; <a href="/p/proofs/%s">Public read-only URL</a>|}
                    (L.esc pd.pd_slug)
                else ""
              in
              Printf.sprintf
                {|<section><h3>Permissions &amp; Sharing</h3>
<p class="muted">Owner: <code>%s</code> &middot; Current visibility: %s%s</p>
<form method="post" action="/proofs/%s/permissions">
<p>
  <label>Visibility
    <select name="visibility">
      <option value="private"%s>private (owner &amp; admins only)</option>
      <option value="shared"%s>shared (owner + listed members)</option>
      <option value="public"%s>public (anyone can read + /p/proofs)</option>
    </select>
  </label>
</p>
<p>
  <label>Shared members (<code>name:view</code> or <code>name:edit</code>, comma-separated)<br/>
    <input name="shared_with" value="%s" style="width:52ch" placeholder="barry-jay:edit, alice:view"/>
  </label>
</p>
<p>
  <label>Quick-add member
    <select name="add_member"><option value="">-- pick identity --</option>%s</select>
  </label>
  <label>Role
    <select name="add_role">
      <option value="edit">edit (can verify &amp; save)</option>
      <option value="view">view (read &amp; fork)</option>
    </select>
  </label>
  <button type="submit">Update Permissions</button>
</p>
</form>
<form method="post" action="/proofs/%s/delete" style="margin-top:.8rem" onsubmit="return confirm('Delete this proof document?')">
  <button type="submit">Delete Proof</button>
</form></section>|}
                (L.esc pd.pd_owner) (vis_badge pd.pd_visibility) pub_link
                (L.esc pd.pd_slug) (sel "private") (sel "shared") (sel "public")
                (L.esc pd.pd_shared_with) member_options (L.esc pd.pd_slug)
          in
          let fork_block =
            if editable && pd.pd_owner <> user.S.i_name then
              Printf.sprintf
                {|<section><form method="post" action="/proofs/%s/fork">
  <label>Fork a personal copy as <input name="target_slug" value="%s-%s" style="width:28ch"/></label>
  <button type="submit">Fork</button>
</form></section>|}
                (L.esc pd.pd_slug) (L.esc user.S.i_name) (L.esc pd.pd_slug)
            else ""
          in
          let meta_line =
            Printf.sprintf
              {|<p class="muted"><a href="/proofs">&larr; Proof Workbench</a> &middot; <a href="/proofs/guide">Coming from Rocq guide</a></p>
<h2>%s</h2>
<p>%s %s &middot; owner: <code>%s</code> &middot; last edited by <code>%s</code> at %s</p>
<p class="muted">slug: <code>%s</code> &middot; theorems: <strong>%d</strong> &middot; proof hash: <code>%s</code> &middot; kernel: <code>%s</code></p>|}
              (L.esc pd.pd_title) (proof_status_badge pd.pd_status)
              (vis_badge pd.pd_visibility) (L.esc pd.pd_owner) (L.esc pd.pd_who)
              (L.esc (iso_of_epoch pd.pd_updated)) (L.esc pd.pd_slug)
              pd.pd_theorem_count
              (if pd.pd_proof_hash = "" then "-" else L.esc (L.short_hash pd.pd_proof_hash))
              (if pd.pd_kernel_hash = "" then "-" else L.esc (L.short_hash pd.pd_kernel_hash))
          in
          L.page ~user ~title:("tuna — " ^ pd.pd_title)
            (meta_line ^ banner ^ summary_block ^ editor_block ^ fork_block ^ perms_block)

let save_post pool (user : S.identity) req =
  Web.form ~csrf:false req >>= function
  | `Ok fields -> (
      let get k = Option.value (List.assoc_opt k fields) ~default:"" in
      let slug = clean_slug (get "slug") in
      let title =
        let t = String.trim (get "title") in
        if t = "" then slug else t
      in
      let source = get "source" in
      let use_aot = String.lowercase_ascii (String.trim (get "mode")) = "aot" in
      if slug = "" then
        L.err_page ~code:400 ~user "invalid or reserved proof slug"
      else
        S.get_proof_doc pool ~slug >>= fun existing_opt ->
        match existing_opt with
        | Some ex when not (S.can_edit_proof ~user ex) ->
            L.err_page ~code:403 ~user "you do not have edit permission on this proof"
        | _ ->
            let owner, visibility, shared_with =
              match existing_opt with
              | Some ex ->
                  if S.can_manage_proof_permissions ~user ex then
                    let v =
                      match List.assoc_opt "visibility" fields with
                      | Some s when String.trim s <> "" -> S.normalize_proof_visibility s
                      | _ -> ex.pd_visibility
                    in
                    let sw =
                      match List.assoc_opt "shared_with" fields with
                      | Some s -> S.normalize_proof_acl s
                      | None -> ex.pd_shared_with
                    in
                    (ex.pd_owner, v, sw)
                  else (ex.pd_owner, ex.pd_visibility, ex.pd_shared_with)
              | None ->
                  let v = S.normalize_proof_visibility (get "visibility") in
                  let sw = S.normalize_proof_acl (get "shared_with") in
                  (user.S.i_name, v, sw)
            in
            let status, theorem_count, proof_hash, kernel_hash, summary, _ =
              run_verification ~use_aot source
            in
            S.put_proof_doc pool ~slug ~title ~owner ~visibility ~shared_with
              ~status ~theorem_count ~proof_hash ~kernel_hash ~source ~summary
              ~who:user.S.i_name ()
            >>= fun _pd ->
            let msg =
              match status with
              | "verified-aot" -> "Saved+and+certified+by+AOT+tree-kernel"
              | "verified-ref" -> "Saved+and+verified+(ref+kernel)"
              | _ -> "Saved+(verification+failed+—+see+receipt)"
            in
            Web.redirect req (Printf.sprintf "/proofs/%s?msg=%s" slug msg))
  | _ -> L.err_page ~code:400 ~user "bad form submission"

let check_post _pool (user : S.identity) req =
  Web.form ~csrf:false req >>= function
  | `Ok fields ->
      let get k = Option.value (List.assoc_opt k fields) ~default:"" in
      let source = get "source" in
      let use_aot = String.lowercase_ascii (String.trim (get "mode")) = "aot" in
      let dict = v2_dict () in
      let kernel_tree = v2_kernel_tree () in
      let res = PD.verify_source ~dictionary:dict ?kernel_tree ~use_aot source in
      let frag = render_verify_report_html res in
      if L.is_htmx req then Web.html frag
      else L.page ~user ~title:"tuna — proof check" frag
  | _ -> L.err_page ~code:400 ~user "bad form submission"

let permissions_post pool (user : S.identity) req =
  let slug = clean_slug (Web.param req "slug") in
  if slug = "" then L.not_found ~user "proof"
  else
    S.get_proof_doc pool ~slug >>= function
    | None -> L.not_found ~user ("proof " ^ slug)
    | Some pd ->
        if not (S.can_view_proof ~user:(Some user) pd) then
          L.not_found ~user ("proof " ^ slug)
        else if not (S.can_manage_proof_permissions ~user pd) then
          L.err_page ~code:403 ~user "only the owner or an admin may change permissions"
        else
          Web.form ~csrf:false req >>= function
          | `Ok fields ->
              let get k = Option.value (List.assoc_opt k fields) ~default:"" in
              let vis = S.normalize_proof_visibility (get "visibility") in
              let raw_sw = get "shared_with" in
              let add_member = String.lowercase_ascii (String.trim (get "add_member")) in
              let add_role = String.lowercase_ascii (String.trim (get "add_role")) in
              let combined_sw =
                if add_member = "" then raw_sw
                else
                  let role_s = if add_role = "edit" then "edit" else "view" in
                  let entry = add_member ^ ":" ^ role_s in
                  if String.trim raw_sw = "" then entry else raw_sw ^ "," ^ entry
              in
              let vis =
                if add_member <> "" && vis = "private" then "shared" else vis
              in
              let source = S.get_proof_source pool pd in
              S.put_proof_doc pool ~slug:pd.pd_slug ~title:pd.pd_title
                ~owner:pd.pd_owner ~visibility:vis
                ~shared_with:(S.normalize_proof_acl combined_sw)
                ~status:pd.pd_status ~theorem_count:pd.pd_theorem_count
                ~proof_hash:pd.pd_proof_hash ~kernel_hash:pd.pd_kernel_hash
                ~source ~summary:pd.pd_summary ~who:user.S.i_name ()
              >>= fun _ ->
              Web.redirect req
                (Printf.sprintf "/proofs/%s?msg=Permissions+updated" pd.pd_slug)
          | _ -> L.err_page ~code:400 ~user "bad form submission"

let fork_post pool (user : S.identity) req =
  let slug = clean_slug (Web.param req "slug") in
  if slug = "" then L.not_found ~user "proof"
  else
    S.get_proof_doc pool ~slug >>= function
    | None -> L.not_found ~user ("proof " ^ slug)
    | Some src ->
        if not (S.can_view_proof ~user:(Some user) src) then
          L.not_found ~user ("proof " ^ slug)
        else
          Web.form ~csrf:false req >>= function
          | `Ok fields -> (
              let requested =
                match List.assoc_opt "target_slug" fields with
                | Some s when clean_slug s <> "" -> clean_slug s
                | _ -> clean_slug (user.S.i_name ^ "-" ^ src.pd_slug)
              in
              let rec pick_slug candidate n =
                S.get_proof_doc pool ~slug:candidate >>= function
                | None -> return candidate
                | Some _ when n < 50 ->
                    pick_slug (Printf.sprintf "%s-%d" requested n) (n + 1)
                | Some _ -> return candidate
              in
              pick_slug requested 2 >>= fun target_slug ->
              let source = S.get_proof_source pool src in
              S.put_proof_doc pool ~slug:target_slug
                ~title:(src.pd_title ^ " (fork)") ~owner:user.S.i_name
                ~visibility:"private" ~shared_with:"" ~status:src.pd_status
                ~theorem_count:src.pd_theorem_count ~proof_hash:src.pd_proof_hash
                ~kernel_hash:src.pd_kernel_hash ~source ~summary:src.pd_summary
                ~who:user.S.i_name ()
              >>= fun _ ->
              Web.redirect req
                (Printf.sprintf "/proofs/%s?msg=Forked+from+%s" target_slug src.pd_slug))
          | _ -> L.err_page ~code:400 ~user "bad form submission"

let delete_post pool (user : S.identity) req =
  let slug = clean_slug (Web.param req "slug") in
  if slug = "" then L.not_found ~user "proof"
  else
    S.get_proof_doc pool ~slug >>= function
    | None -> L.not_found ~user ("proof " ^ slug)
    | Some pd ->
        if not (S.can_view_proof ~user:(Some user) pd) then
          L.not_found ~user ("proof " ^ slug)
        else if not (S.can_manage_proof_permissions ~user pd) then
          L.err_page ~code:403 ~user "only the owner or an admin may delete this proof"
        else
          S.delete_proof_doc pool ~slug:pd.pd_slug ~author:user.S.i_name
          >>= fun () ->
          Web.redirect req ("/proofs?deleted=" ^ pd.pd_slug)

(* -- Public Read-Only Surface (/p/proofs and /p/proofs/:slug) ---------- *)

let view_public_index pool _req =
  S.list_proof_docs pool () >>= fun all_docs ->
  let pub_docs =
    List.filter (fun (pd : S.proof_doc) -> pd.pd_visibility = "public") all_docs
  in
  L.page ~title:"Public Tree-Calculus Proofs"
    (Printf.sprintf
       {|<h2>Public Tree-Calculus Proofs</h2>
<p class="muted">Proof documents published as <code>public</code> on Tuna and checked by <code>stdlib/v2</code>'s native <code>tree-kernel</code>.
&nbsp;&middot;&nbsp;<a href="/p/proofs/guide"><strong>Guide: Coming from Rocq &rarr;</strong></a>
&nbsp;&middot;&nbsp;<a href="/login">Sign in to write proofs</a></p>
%s|}
       (proof_table_html ~base_href:"/p/proofs" pub_docs))

let view_public_proof pool req =
  let slug = clean_slug (Web.param req "slug") in
  if slug = "" then L.not_found "public proof"
  else
    S.get_proof_doc pool ~slug >>= function
    | Some pd when pd.pd_visibility = "public" ->
        let source = S.get_proof_source pool pd in
        L.page ~title:pd.pd_title
          (Printf.sprintf
             {|<p class="muted"><a href="/p/proofs">&larr; Public Proofs</a> &middot; <a href="/p/proofs/guide">Coming from Rocq guide</a> &middot; <a href="/proofs/%s">Open in Workbench</a></p>
<article style="max-width:56rem">
<h2>%s</h2>
<p>%s %s &middot; author: <code>%s</code> &middot; updated %s</p>
<p class="muted">theorems: <strong>%d</strong> &middot; proof hash: <code>%s</code> &middot; kernel: <code>%s</code></p>
<h3>Verification Receipt</h3>
<pre class="code">%s</pre>
<h3>Proof Script (<code>.tpf</code>)</h3>
<pre class="code">%s</pre>
</article>|}
             (L.esc pd.pd_slug) (L.esc pd.pd_title)
             (proof_status_badge pd.pd_status) (vis_badge pd.pd_visibility)
             (L.esc pd.pd_owner) (L.esc (iso_of_epoch pd.pd_updated))
             pd.pd_theorem_count
             (if pd.pd_proof_hash = "" then "-" else L.esc pd.pd_proof_hash)
             (if pd.pd_kernel_hash = "" then "-" else L.esc pd.pd_kernel_hash)
             (L.esc pd.pd_summary) (L.esc source))
    | _ -> L.not_found ("public proof " ^ slug)

(* -- JSON API Parity (/api/proofs) ------------------------------------- *)

let proof_doc_to_json ?source (pd : S.proof_doc) : J.t =
  let acl =
    S.parse_proof_acl pd.pd_shared_with
    |> List.map (fun (nm, rl) ->
           `Assoc
             [
               ("member", `String nm);
               ("role", `String (match rl with S.Proof_edit -> "edit" | S.Proof_view -> "view"));
             ])
  in
  let base =
    [
      ("slug", `String pd.pd_slug);
      ("title", `String pd.pd_title);
      ("owner", `String pd.pd_owner);
      ("visibility", `String pd.pd_visibility);
      ("shared_with", `String pd.pd_shared_with);
      ("acl", `List acl);
      ("status", `String pd.pd_status);
      ("theorem_count", `Int pd.pd_theorem_count);
      ("proof_hash", `String pd.pd_proof_hash);
      ("kernel_hash", `String pd.pd_kernel_hash);
      ("summary", `String pd.pd_summary);
      ("who", `String pd.pd_who);
      ("updated", `Int (Int64.to_int pd.pd_updated));
    ]
  in
  let fields =
    match source with Some s -> base @ [ ("source", `String s) ] | None -> base
  in
  `Assoc fields

let str_opt j k =
  match J.Util.member k j with `String s -> Some s | _ -> None

let bool_opt j k =
  match J.Util.member k j with `Bool b -> Some b | _ -> None

let api_list pool ~(user : S.identity) =
  S.list_proof_docs pool () >>= fun all_docs ->
  let visible =
    List.filter (fun pd -> S.can_view_proof ~user:(Some user) pd) all_docs
  in
  return
    ( 200,
      `Assoc
        [
          ("proofs", `List (List.map (fun pd -> proof_doc_to_json pd) visible));
          ("count", `Int (List.length visible));
        ] )

let api_get pool ~(user : S.identity) ~slug =
  let slug = clean_slug slug in
  if slug = "" then return (404, `Assoc [ ("error", `String "not found") ])
  else
    S.get_proof_doc pool ~slug >>= function
    | Some pd when S.can_view_proof ~user:(Some user) pd ->
        let source = S.get_proof_source pool pd in
        return (200, proof_doc_to_json ~source pd)
    | _ -> return (404, `Assoc [ ("error", `String "not found") ])

let api_verify (j : J.t) =
  match str_opt j "source" with
  | None -> return (400, `Assoc [ ("error", `String "missing \"source\"") ])
  | Some source -> (
      let use_aot = Option.value (bool_opt j "aot") ~default:false in
      let dict = v2_dict () in
      let kernel_tree = v2_kernel_tree () in
      match PD.verify_source ~dictionary:dict ?kernel_tree ~use_aot source with
      | Error msg ->
          return (200, `Assoc [ ("ok", `Bool false); ("error", `String msg) ])
      | Ok rep ->
          let thms =
            rep.theorems
            |> List.map (fun (r : PD.theorem_report) ->
                   `Assoc
                     [
                       ("name", `String r.name);
                       ("ref_ok", `Bool r.ref_ok);
                       ("aot_ok", match r.aot_ok with Some b -> `Bool b | None -> `Null);
                       ("aot_steps", match r.aot_steps with Some s -> `Int (Int64.to_int s) | None -> `Null);
                       ("aot_ms", match r.aot_ms with Some m -> `Float m | None -> `Null);
                       ("proof_nodes", `Int r.proof_nodes);
                       ("proof_hash", `String r.proof_hash);
                       ("statement", `String r.statement);
                     ])
          in
          return
            ( 200,
              `Assoc
                [
                  ("ok", `Bool rep.ok);
                  ("mode", `String rep.mode);
                  ("bundle_hash", `String rep.bundle_hash);
                  ("kernel_hash", `String rep.kernel_hash);
                  ("elapsed_ms", `Float rep.elapsed_ms);
                  ("theorems", `List thms);
                ] ))

let api_put pool ~(user : S.identity) ~slug (j : J.t) =
  let slug = clean_slug slug in
  if slug = "" then
    return (400, `Assoc [ ("error", `String "invalid or reserved proof slug") ])
  else
    S.get_proof_doc pool ~slug >>= fun existing_opt ->
    match existing_opt with
    | Some ex when not (S.can_edit_proof ~user ex) ->
        if S.can_view_proof ~user:(Some user) ex then
          return (403, `Assoc [ ("error", `String "forbidden: read-only access") ])
        else return (404, `Assoc [ ("error", `String "not found") ])
    | _ ->
        let source =
          match str_opt j "source" with
          | Some s -> s
          | None -> (
              match existing_opt with
              | Some ex -> S.get_proof_source pool ex
              | None -> "")
        in
        let title =
          match str_opt j "title" with
          | Some s when String.trim s <> "" -> String.trim s
          | _ -> (
              match existing_opt with Some ex -> ex.pd_title | None -> slug)
        in
        let use_aot = Option.value (bool_opt j "aot") ~default:false in
        let owner, visibility, shared_with =
          match existing_opt with
          | Some ex ->
              if S.can_manage_proof_permissions ~user ex then
                let v =
                  match str_opt j "visibility" with
                  | Some s -> S.normalize_proof_visibility s
                  | None -> ex.pd_visibility
                in
                let sw =
                  match str_opt j "shared_with" with
                  | Some s -> S.normalize_proof_acl s
                  | None -> ex.pd_shared_with
                in
                (ex.pd_owner, v, sw)
              else (ex.pd_owner, ex.pd_visibility, ex.pd_shared_with)
          | None ->
              let v =
                S.normalize_proof_visibility
                  (Option.value (str_opt j "visibility") ~default:"private")
              in
              let sw =
                S.normalize_proof_acl
                  (Option.value (str_opt j "shared_with") ~default:"")
              in
              (user.S.i_name, v, sw)
        in
        let status, theorem_count, proof_hash, kernel_hash, summary, _ =
          run_verification ~use_aot source
        in
        S.put_proof_doc pool ~slug ~title ~owner ~visibility ~shared_with
          ~status ~theorem_count ~proof_hash ~kernel_hash ~source ~summary
          ~who:user.S.i_name ()
        >>= fun pd ->
        let code = if existing_opt = None then 201 else 200 in
        return (code, proof_doc_to_json ~source pd)

let api_permissions pool ~(user : S.identity) ~slug (j : J.t) =
  let slug = clean_slug slug in
  if slug = "" then return (404, `Assoc [ ("error", `String "not found") ])
  else
    S.get_proof_doc pool ~slug >>= function
    | None -> return (404, `Assoc [ ("error", `String "not found") ])
    | Some pd ->
        if not (S.can_view_proof ~user:(Some user) pd) then
          return (404, `Assoc [ ("error", `String "not found") ])
        else if not (S.can_manage_proof_permissions ~user pd) then
          return
            (403, `Assoc [ ("error", `String "only owner or admin may change permissions") ])
        else
          let vis =
            match str_opt j "visibility" with
            | Some s -> S.normalize_proof_visibility s
            | None -> pd.pd_visibility
          in
          let sw =
            match str_opt j "shared_with" with
            | Some s -> S.normalize_proof_acl s
            | None -> pd.pd_shared_with
          in
          let source = S.get_proof_source pool pd in
          S.put_proof_doc pool ~slug:pd.pd_slug ~title:pd.pd_title
            ~owner:pd.pd_owner ~visibility:vis ~shared_with:sw
            ~status:pd.pd_status ~theorem_count:pd.pd_theorem_count
            ~proof_hash:pd.pd_proof_hash ~kernel_hash:pd.pd_kernel_hash
            ~source ~summary:pd.pd_summary ~who:user.S.i_name ()
          >>= fun updated -> return (200, proof_doc_to_json updated)

let api_fork pool ~(user : S.identity) ~slug (j : J.t) =
  let slug = clean_slug slug in
  if slug = "" then return (404, `Assoc [ ("error", `String "not found") ])
  else
    S.get_proof_doc pool ~slug >>= function
    | Some src when S.can_view_proof ~user:(Some user) src ->
        let requested =
          match str_opt j "target_slug" with
          | Some s when clean_slug s <> "" -> clean_slug s
          | _ -> clean_slug (user.S.i_name ^ "-" ^ src.pd_slug)
        in
        let rec pick candidate n =
          S.get_proof_doc pool ~slug:candidate >>= function
          | None -> return candidate
          | Some _ when n < 50 ->
              pick (Printf.sprintf "%s-%d" requested n) (n + 1)
          | Some _ -> return candidate
        in
        pick requested 2 >>= fun target_slug ->
        let source = S.get_proof_source pool src in
        S.put_proof_doc pool ~slug:target_slug ~title:(src.pd_title ^ " (fork)")
          ~owner:user.S.i_name ~visibility:"private" ~shared_with:""
          ~status:src.pd_status ~theorem_count:src.pd_theorem_count
          ~proof_hash:src.pd_proof_hash ~kernel_hash:src.pd_kernel_hash ~source
          ~summary:src.pd_summary ~who:user.S.i_name ()
        >>= fun forked -> return (201, proof_doc_to_json ~source forked)
    | _ -> return (404, `Assoc [ ("error", `String "not found") ])

let api_delete pool ~(user : S.identity) ~slug =
  let slug = clean_slug slug in
  if slug = "" then return (404, `Assoc [ ("error", `String "not found") ])
  else
    S.get_proof_doc pool ~slug >>= function
    | None -> return (404, `Assoc [ ("error", `String "not found") ])
    | Some pd ->
        if not (S.can_view_proof ~user:(Some user) pd) then
          return (404, `Assoc [ ("error", `String "not found") ])
        else if not (S.can_manage_proof_permissions ~user pd) then
          return (403, `Assoc [ ("error", `String "only owner or admin may delete") ])
        else
          S.delete_proof_doc pool ~slug:pd.pd_slug ~author:user.S.i_name
          >>= fun () ->
          return (200, `Assoc [ ("deleted", `Bool true); ("slug", `String pd.pd_slug) ])
