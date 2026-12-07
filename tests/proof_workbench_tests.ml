(* Native Tree-Calculus Proof DSL, Rocq Guide, & Workbench Permissions Tests. *)

module PD = Tuna_compiler.Proof_dsl
module S = Tuna_store.Store
module Proofs = Tuna_server.Proofs
module Routes = Tuna_server.Routes
module J = Yojson.Basic

let passed = ref 0
let failed = ref 0

let check name cond =
  if cond then (
    incr passed;
    Printf.printf "  [OK]   %s\n%!" name)
  else (
    incr failed;
    Printf.printf "  [FAIL] %s\n%!" name)

let extract_tpf_blocks (md : string) : string list =
  let marker = "```tpf\n" in
  let close = "```" in
  let mlen = String.length marker in
  let clen = String.length close in
  let n = String.length md in
  let rec find_sub sub i =
    let sl = String.length sub in
    if i + sl > n then None
    else if String.sub md i sl = sub then Some i
    else find_sub sub (i + 1)
  in
  let rec loop pos acc =
    match find_sub marker pos with
    | None -> List.rev acc
    | Some s -> (
        let body_start = s + mlen in
        match find_sub close body_start with
        | None -> List.rev acc
        | Some e ->
            let blk = String.sub md body_start (e - body_start) in
            loop (e + clen) (blk :: acc))
  in
  loop 0 []

let mk_user ?(admin = false) name : S.identity =
  { i_id = "id-" ^ name; i_name = name; i_token_hash = ""; i_is_admin = admin }

let mk_doc ~owner ~visibility ~shared_with : S.proof_doc =
  {
    pd_entity = "ent-1";
    pd_slug = "b-first-swap";
    pd_title = "B first swap = second";
    pd_owner = owner;
    pd_visibility = visibility;
    pd_shared_with = S.normalize_proof_acl shared_with;
    pd_status = "verified-aot";
    pd_theorem_count = 1;
    pd_proof_hash = "abc";
    pd_kernel_hash = "def";
    pd_source_hash = "ghi";
    pd_summary = "QED";
    pd_who = owner;
    pd_updated = 0L;
  }

let () =
  let d2 = Tuna_stdlib.Std_dict.dictionary_v2 () in
  let kernel_tree = List.assoc "tree-kernel" d2 in

  Printf.printf "=== 1. Starter Templates (Ref + Embedded AOT tree-kernel) ===\n%!";
  List.iter
    (fun (key, _title, src) ->
      (* Run AOT check on combinators & silicon3; ref check on all 4 to keep suite fast *)
      let use_aot = key = "combinators" || key = "silicon3" in
      match PD.verify_source ~dictionary:d2 ~kernel_tree ~use_aot src with
      | Ok rep ->
          check
            (Printf.sprintf "starter template %S (%d thms, %s)" key
               (List.length rep.theorems) rep.mode)
            (rep.ok && List.length rep.theorems > 0)
      | Error msg ->
          Printf.printf "    err: %s\n%!" msg;
          check (Printf.sprintf "starter template %S" key) false)
    PD.starter_templates;

  Printf.printf "\n=== 2. Embedded Rocq-to-Tree-Calculus Guide Examples ===\n%!";
  let guide_md = Tuna_server.Proof_guide_embed.markdown in
  let blocks = extract_tpf_blocks guide_md in
  check "guide embeds >= 5 executable .tpf blocks" (List.length blocks >= 5);
  List.iteri
    (fun idx blk ->
      match PD.verify_source ~dictionary:d2 ~kernel_tree ~use_aot:false blk with
      | Ok rep ->
          check
            (Printf.sprintf "guide block #%d (%d thms, bundle=%s)" (idx + 1)
               (List.length rep.theorems) (String.sub rep.bundle_hash 0 10))
            (rep.ok && List.length rep.theorems > 0)
      | Error msg ->
          Printf.printf "    err: %s\n%!" msg;
          check (Printf.sprintf "guide block #%d" (idx + 1)) false)
    blocks;

  Printf.printf "\n=== 3. Adversarial Soundness Rejections via Proof_dsl ===\n%!";
  let expect_rejected label src =
    let rejected =
      match PD.verify_source ~dictionary:d2 ~kernel_tree ~use_aot:false src with
      | Error _ -> true
      | Ok rep -> not rep.ok
    in
    check label rejected
  in
  expect_rejected "reject bogus (refl) on 0 = %10"
    "(theorem bad (= %0 %10) (refl))";
  expect_rejected "reject CBV-unsound (beta-k) on non-value EApp"
    "(theorem bad (forall (x f y) (= ((k-node x) (f y)) x)) (beta-k))";
  expect_rejected "reject CBV-unsound (subst) with non-value EApp"
    "(theorem bad (forall (f y) (= (id (f y)) (f y))) (subst x (f y) (id x) x (auto-cases x 1)))";
  expect_rejected "reject (ind) when induction var is free in ctx"
    "(theorem bad (forall (x) (assume (= x %0)) (= x %0)) (ind x (a b c) (refl) (hyp) (hyp)))";

  Printf.printf "\n=== 4. Visibility & Collaborator Permission Matrix (Barry Jay Scenario) ===\n%!";
  let roerick = mk_user "roerick" in
  let barry = mk_user "barry-jay" in
  let carol = mk_user "carol" in
  let outsider = mk_user "outsider" in
  let admin = mk_user ~admin:true "root" in

  (* ACL parsing & canonical formatting *)
  check "ACL normalizes case, dedupes, prefers edit over view"
    (S.normalize_proof_acl "Barry-Jay:view, alice, barry-jay:edit, CAROL:write"
     = "alice:view,barry-jay:edit,carol:edit");
  check "visibility fails closed to private on bogus value"
    (S.normalize_proof_visibility "everyone" = "private");

  (* Private proof *)
  let doc_priv = mk_doc ~owner:"roerick" ~visibility:"private" ~shared_with:"barry-jay:edit" in
  check "private: owner can view/edit/manage"
    (S.can_view_proof ~user:(Some roerick) doc_priv
     && S.can_edit_proof ~user:roerick doc_priv
     && S.can_manage_proof_permissions ~user:roerick doc_priv);
  check "private: barry-jay CANNOT view or edit even if listed in stale ACL"
    ((not (S.can_view_proof ~user:(Some barry) doc_priv))
     && (not (S.can_edit_proof ~user:barry doc_priv)));
  check "private: anonymous CANNOT view"
    (not (S.can_view_proof ~user:None doc_priv));
  check "private: admin CAN view/edit/manage"
    (S.can_view_proof ~user:(Some admin) doc_priv
     && S.can_edit_proof ~user:admin doc_priv
     && S.can_manage_proof_permissions ~user:admin doc_priv);

  (* Shared proof: barry-jay has view, carol has edit *)
  let doc_shared =
    mk_doc ~owner:"roerick" ~visibility:"shared" ~shared_with:"barry-jay:view,carol:edit"
  in
  check "shared: barry-jay (view) can view, CANNOT edit, CANNOT manage perms"
    (S.can_view_proof ~user:(Some barry) doc_shared
     && (not (S.can_edit_proof ~user:barry doc_shared))
     && (not (S.can_manage_proof_permissions ~user:barry doc_shared)));
  check "shared: carol (edit) can view & edit, CANNOT manage perms"
    (S.can_view_proof ~user:(Some carol) doc_shared
     && S.can_edit_proof ~user:carol doc_shared
     && (not (S.can_manage_proof_permissions ~user:carol doc_shared)));
  check "shared: outsider CANNOT view or edit"
    ((not (S.can_view_proof ~user:(Some outsider) doc_shared))
     && (not (S.can_edit_proof ~user:outsider doc_shared)));
  check "shared: anonymous CANNOT view"
    (not (S.can_view_proof ~user:None doc_shared));

  (* Public proof: anyone reads; barry-jay has :edit *)
  let doc_pub =
    mk_doc ~owner:"roerick" ~visibility:"public" ~shared_with:"barry-jay:edit"
  in
  check "public: anonymous CAN view"
    (S.can_view_proof ~user:None doc_pub);
  check "public: outsider CAN view, CANNOT edit, CANNOT manage perms"
    (S.can_view_proof ~user:(Some outsider) doc_pub
     && (not (S.can_edit_proof ~user:outsider doc_pub))
     && (not (S.can_manage_proof_permissions ~user:outsider doc_pub)));
  check "public: barry-jay (:edit) CAN view & co-edit, CANNOT manage perms"
    (S.can_view_proof ~user:(Some barry) doc_pub
     && S.can_edit_proof ~user:barry doc_pub
     && (not (S.can_manage_proof_permissions ~user:barry doc_pub)));

  Printf.printf "\n=== 5. Reserved Routes & Stateless JSON API ===\n%!";
  check "routes.ml reserves /proofs (F11 rim law)"
    (Routes.reserved_site_path "proofs" && Routes.reserved_site_path "proofs/guide");

  let code_ok, json_ok =
    Proofs.api_verify
      (`Assoc
        [
          ("source", `String "(theorem k-ok (forall (x y) (= ((k-node x) y) x)) (beta-k))");
          ("aot", `Bool true);
        ])
  in
  check "POST /api/proofs/verify (AOT) returns 200 ok=true"
    (code_ok = 200 && J.Util.(member "ok" json_ok = `Bool true)
     && J.Util.(member "mode" json_ok = `String "aot-kernel"));

  let code_bad, json_bad =
    Proofs.api_verify (`Assoc [ ("source", `String "(theorem bad (= %0 %10) (refl))") ])
  in
  check "POST /api/proofs/verify rejects bogus theorem with ok=false"
    (code_bad = 200 && J.Util.(member "ok" json_bad = `Bool false));

  Printf.printf "\n=== Summary: %d passed, %d failed ===\n%!" !passed !failed;
  if !failed > 0 then exit 1
