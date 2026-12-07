(* Tuna_store.Tuna_schemas: authoritative Midden schemas and declarative
   projections for Tuna's state/product plane.

   Every schema here is registered idempotently into Midden_store on
   first touch / server boot, and its canonical SHA-256 hash is pinned
   by Midden.Borge_binding.schema_hash so tuna/tuna.borg can pin them by
   identity. *)

module C = Midden.Csexp
module S = Midden.Schema
module MS = Midden_store.Store

let atom s = C.Atom s
let form xs = C.List xs

let schema_form name version fields =
  form
    [ atom "schema"; atom name;
      form [ atom "version"; atom (string_of_int version) ];
      form (atom "fields" :: fields) ]

let field ?(opt = false) name typ =
  let base = [ atom name; atom typ ] in
  form (if opt then base @ [ atom ":optional" ] else base)

let def_form =
  schema_form "def" 1
    [ field "identity-id" ":string";
      field "identity-name" ":string";
      field "name" ":string";
      field "value-hash" ":string" ]

let def_visibility_form =
  schema_form "def_visibility" 1
    [ field "identity" ":string";
      field "public" ":bool" ]

let repl_session_form =
  schema_form "repl_session" 1
    [ field "identity-id" ":string";
      field "last-run-id" ":string" ]

let message_form =
  schema_form "message" 1
    [ field "body" ":string";
      field "body-hash" ":string";
      field "kind" ":string";
      field ~opt:true "re" ":string";
      field "recipient" ":string";
      field "sender" ":string" ]

let retention_policy_form =
  schema_form "retention_policy" 1
    [ field "enabled" ":bool";
      field "identity-id" ":string";
      field "keep-days" ":int";
      field "keep-failures" ":bool" ]

let cron_run_form =
  schema_form "cron_run" 1
    [ field "box" ":string";
      field "detail" ":string";
      field ~opt:true "ended-at" ":string";
      field ~opt:true "job" ":string";
      field "run-id" ":string";
      field ~opt:true "started-at" ":string";
      field ~opt:true "verdict" ":string" ]

let cron_job_form =
  schema_form "cron_job" 1
    [ field "box" ":string";
      field "detail" ":string";
      field "enabled" ":bool";
      field "job" ":string";
      field ~opt:true "schedule" ":string" ]

let cron_heartbeat_form =
  schema_form "cron_heartbeat" 1
    [ field "box" ":string";
      field "detail" ":string";
      field "name" ":string" ]

let todo_form =
  schema_form "todo" 1
    [ field "created" ":int";
      field "state" ":string";
      field "title" ":string";
      field "who" ":string" ]

let note_form =
  schema_form "note" 1
    [ field "body" ":string";
      field "folder" ":string";
      field "slug" ":string";
      field "title" ":string";
      field "updated" ":int";
      field "who" ":string" ]

let note_link_form =
  schema_form "note_link" 1
    [ field "from-slug" ":string";
      field "from-title" ":string";
      field "to-slug" ":string";
      field "updated" ":int" ]

let jurisdiction_form =
  schema_form "jurisdiction" 1
    [ field "county" ":string";
      field "enrollment" ":int";
      field "jid" ":string";
      field "meetings" ":int";
      field "name" ":string";
      field "notes" ":string";
      field "platform" ":string";
      field "population" ":int";
      field "portal-url" ":string";
      field "state" ":string";
      field "unit-type" ":string";
      field "updated" ":int";
      field "website" ":string";
      field "who" ":string" ]

let feedback_form =
  schema_form "feedback" 1
    [ field "context-entity" ":string";
      field "context-url" ":string";
      field "created" ":int";
      field "details" ":string";
      field "fid" ":string";
      field "kind" ":string";
      field "rfc-slug" ":string";
      field "status" ":string";
      field "title" ":string";
      field "who" ":string" ]

let pipe_item_form =
  schema_form "pipe_item" 1
    [ field "attempt" ":int";
      field "cost-micros" ":int";
      field "item-id" ":string";
      field "last-verdict" ":string";
      field "lease-owner" ":string";
      field "lease-until" ":int";
      field "note-slug" ":string";
      field "payload" ":string";
      field "pipeline" ":string";
      field "receipts" ":string";
      field "stage" ":string";
      field "status" ":string";
      field "updated" ":int";
      field "who" ":string" ]

let claim_form =
  schema_form "claim" 1
    [ field "body-hash" ":string";
      field "kind" ":string";
      field "path" ":string";
      field "subject" ":string";
      field "verdict" ":string" ]

let tree_compat_form =
  schema_form "tree_compat" 1
    [ field "owner" ":string";
      field "path" ":string";
      field "value-hash" ":string";
      field "version" ":int" ]

let op_audit_form =
  schema_form "op_audit" 1
    [ field "actor" ":string";
      field "op" ":string";
      field "op-hash" ":string";
      field "op-seq" ":int";
      field "path" ":string";
      field ~opt:true "prev-version" ":int";
      field "ts-unix" ":int";
      field ~opt:true "value-hash" ":string";
      field ~opt:true "version" ":int" ]

let proof_doc_form =
  schema_form "proof_doc" 1
    [ field "kernel-hash" ":string";
      field "owner" ":string";
      field "proof-hash" ":string";
      field "shared-with" ":string";
      field "slug" ":string";
      field "source-hash" ":string";
      field "status" ":string";
      field "summary" ":string";
      field "theorem-count" ":int";
      field "title" ":string";
      field "updated" ":int";
      field "visibility" ":string";
      field "who" ":string" ]

let parse_exn f =
  match S.of_csexp f with
  | Ok s -> s
  | Error e -> failwith ("tuna_schemas: " ^ S.string_of_error e)

let def_schema = parse_exn def_form
let def_visibility_schema = parse_exn def_visibility_form
let repl_session_schema = parse_exn repl_session_form
let message_schema = parse_exn message_form
let retention_policy_schema = parse_exn retention_policy_form
let cron_run_schema = parse_exn cron_run_form
let cron_job_schema = parse_exn cron_job_form
let cron_heartbeat_schema = parse_exn cron_heartbeat_form
let todo_schema = parse_exn todo_form
let note_schema = parse_exn note_form
let note_link_schema = parse_exn note_link_form
let jurisdiction_schema = parse_exn jurisdiction_form
let feedback_schema = parse_exn feedback_form
let pipe_item_schema = parse_exn pipe_item_form
let claim_schema = parse_exn claim_form
let tree_compat_schema = parse_exn tree_compat_form
let op_audit_schema = parse_exn op_audit_form
let proof_doc_schema = parse_exn proof_doc_form

let all_schemas =
  [ def_schema; def_visibility_schema; repl_session_schema; message_schema;
    retention_policy_schema; cron_run_schema; cron_job_schema;
    cron_heartbeat_schema; todo_schema; note_schema; note_link_schema;
    jurisdiction_schema; feedback_schema; pipe_item_schema; claim_schema;
    tree_compat_schema; op_audit_schema; proof_doc_schema ]

let schema_hash s = Midden.Borge_binding.schema_hash s

let def_hash = schema_hash def_schema
let def_visibility_hash = schema_hash def_visibility_schema
let repl_session_hash = schema_hash repl_session_schema
let message_hash = schema_hash message_schema
let retention_policy_hash = schema_hash retention_policy_schema
let cron_run_hash = schema_hash cron_run_schema
let cron_job_hash = schema_hash cron_job_schema
let cron_heartbeat_hash = schema_hash cron_heartbeat_schema
let todo_hash = schema_hash todo_schema
let note_hash = schema_hash note_schema
let note_link_hash = schema_hash note_link_schema
let jurisdiction_hash = schema_hash jurisdiction_schema
let feedback_hash = schema_hash feedback_schema
let pipe_item_hash = schema_hash pipe_item_schema
let claim_hash = schema_hash claim_schema
let tree_compat_hash = schema_hash tree_compat_schema
let op_audit_hash = schema_hash op_audit_schema
let proof_doc_hash = schema_hash proof_doc_schema

let schema_by_name name =
  List.find_opt (fun (s : S.schema) -> String.equal s.name name) all_schemas

(* Declarative projections maintained atomically by Midden_store. *)

let todo_counts_proj =
  form
    [ atom "projection"; atom "todo_counts";
      form [ atom "reads"; atom "todo"; atom "1" ];
      form [ atom "group"; atom "state" ];
      form [ atom "aggregate"; form [ atom "count" ] ] ]

let todo_open_proj =
  form
    [ atom "projection"; atom "todo_open";
      form [ atom "reads"; atom "todo"; atom "1" ];
      form [ atom "where"; form [ atom "="; atom "state"; atom "\"open\"" ] ];
      form [ atom "columns"; atom "created"; atom "state"; atom "title"; atom "who" ];
      form [ atom "index"; form [ atom "created" ] ] ]

let todo_by_created_proj =
  form
    [ atom "projection"; atom "todo_by_created";
      form [ atom "reads"; atom "todo"; atom "1" ];
      form [ atom "columns"; atom "created"; atom "state"; atom "title"; atom "who" ];
      form [ atom "index"; form [ atom "created" ]; form [ atom "state"; atom "created" ] ] ]

let def_view_proj =
  form
    [ atom "projection"; atom "def_view";
      form [ atom "reads"; atom "def"; atom "1" ];
      form [ atom "columns"; atom "identity-id"; atom "identity-name"; atom "name"; atom "value-hash"; atom "at" ];
      form [ atom "index"; form [ atom "identity-id"; atom "name" ]; form [ atom "identity-name"; atom "name" ] ] ]

let message_inbox_proj =
  form
    [ atom "projection"; atom "message_inbox";
      form [ atom "reads"; atom "message"; atom "1" ];
      form [ atom "columns"; atom "seq"; atom "sender"; atom "recipient"; atom "kind"; atom "re"; atom "body"; atom "body-hash"; atom "at" ];
      form [ atom "index"; form [ atom "recipient"; atom "seq" ]; form [ atom "seq" ] ] ]

let cron_run_idx_proj =
  form
    [ atom "projection"; atom "cron_run_idx";
      form [ atom "reads"; atom "cron_run"; atom "1" ];
      form [ atom "columns"; atom "box"; atom "run-id"; atom "job"; atom "verdict"; atom "started-at"; atom "ended-at"; atom "detail"; atom "at" ];
      form [ atom "index"; form [ atom "box"; atom "run-id" ]; form [ atom "job" ]; form [ atom "verdict" ] ] ]

let claim_by_kind_proj =
  form
    [ atom "projection"; atom "claim_by_kind";
      form [ atom "reads"; atom "claim"; atom "1" ];
      form [ atom "columns"; atom "path"; atom "kind"; atom "subject"; atom "verdict"; atom "body-hash"; atom "author"; atom "at" ];
      form [ atom "index"; form [ atom "kind" ]; form [ atom "verdict" ] ] ]

let tree_compat_by_path_proj =
  form
    [ atom "projection"; atom "tree_compat_by_path";
      form [ atom "reads"; atom "tree_compat"; atom "1" ];
      form [ atom "columns"; atom "path"; atom "value-hash"; atom "version"; atom "owner"; atom "at" ];
      form [ atom "index"; form [ atom "path" ] ] ]

let op_audit_by_seq_proj =
  form
    [ atom "projection"; atom "op_audit_by_seq";
      form [ atom "reads"; atom "op_audit"; atom "1" ];
      form [ atom "columns"; atom "op-seq"; atom "path"; atom "op"; atom "value-hash"; atom "prev-version"; atom "version"; atom "actor"; atom "ts-unix"; atom "op-hash" ];
      form [ atom "index"; form [ atom "op-seq" ]; form [ atom "path"; atom "op-seq" ] ] ]

let note_by_updated_proj =
  form
    [ atom "projection"; atom "note_by_updated";
      form [ atom "reads"; atom "note"; atom "1" ];
      form [ atom "columns"; atom "slug"; atom "title"; atom "folder"; atom "who"; atom "updated"; atom "body" ];
      form [ atom "index"; form [ atom "updated" ]; form [ atom "folder"; atom "updated" ]; form [ atom "slug" ] ] ]

let note_index_proj =
  form
    [ atom "projection"; atom "note_index";
      form [ atom "reads"; atom "note"; atom "1" ];
      form [ atom "columns"; atom "slug"; atom "title"; atom "folder"; atom "who"; atom "updated" ];
      form [ atom "index"; form [ atom "updated" ]; form [ atom "folder"; atom "updated" ]; form [ atom "slug" ] ] ]

let note_folders_proj =
  form
    [ atom "projection"; atom "note_folders";
      form [ atom "reads"; atom "note"; atom "1" ];
      form [ atom "group"; atom "folder" ];
      form [ atom "aggregate"; form [ atom "count" ] ] ]

let note_backlinks_proj =
  form
    [ atom "projection"; atom "note_backlinks";
      form [ atom "reads"; atom "note_link"; atom "1" ];
      form [ atom "columns"; atom "to-slug"; atom "from-slug"; atom "from-title"; atom "updated" ];
      form [ atom "index"; form [ atom "to-slug"; atom "updated" ]; form [ atom "from-slug" ] ] ]

let jurisdiction_index_proj =
  form
    [ atom "projection"; atom "jurisdiction_index";
      form [ atom "reads"; atom "jurisdiction"; atom "1" ];
      form [ atom "columns"; atom "jid"; atom "county"; atom "unit-type"; atom "name"; atom "state"; atom "platform"; atom "population"; atom "enrollment"; atom "meetings"; atom "portal-url"; atom "website"; atom "updated" ];
      form [ atom "index"; form [ atom "updated" ]; form [ atom "county"; atom "state" ]; form [ atom "state"; atom "unit-type" ]; form [ atom "platform" ]; form [ atom "jid" ] ] ]

let jurisdiction_states_proj =
  form
    [ atom "projection"; atom "jurisdiction_states";
      form [ atom "reads"; atom "jurisdiction"; atom "1" ];
      form [ atom "group"; atom "state" ];
      form [ atom "aggregate"; form [ atom "count" ] ] ]

let jurisdiction_platforms_proj =
  form
    [ atom "projection"; atom "jurisdiction_platforms";
      form [ atom "reads"; atom "jurisdiction"; atom "1" ];
      form [ atom "group"; atom "platform" ];
      form [ atom "aggregate"; form [ atom "count" ] ] ]

let feedback_index_proj =
  form
    [ atom "projection"; atom "feedback_index";
      form [ atom "reads"; atom "feedback"; atom "1" ];
      form [ atom "columns"; atom "fid"; atom "kind"; atom "status"; atom "title"; atom "context-url"; atom "context-entity"; atom "rfc-slug"; atom "who"; atom "created" ];
      form [ atom "index"; form [ atom "created" ]; form [ atom "kind"; atom "created" ]; form [ atom "kind"; atom "status"; atom "created" ]; form [ atom "fid" ] ] ]

let feedback_counts_proj =
  form
    [ atom "projection"; atom "feedback_counts";
      form [ atom "reads"; atom "feedback"; atom "1" ];
      form [ atom "group"; atom "kind" ];
      form [ atom "aggregate"; form [ atom "count" ] ] ]

let feedback_statuses_proj =
  form
    [ atom "projection"; atom "feedback_statuses";
      form [ atom "reads"; atom "feedback"; atom "1" ];
      form [ atom "group"; atom "status" ];
      form [ atom "aggregate"; form [ atom "count" ] ] ]

let pipe_item_index_proj =
  form
    [ atom "projection"; atom "pipe_item_index";
      form [ atom "reads"; atom "pipe_item"; atom "1" ];
      form [ atom "columns"; atom "pipeline"; atom "item-id"; atom "stage"; atom "status"; atom "attempt"; atom "cost-micros"; atom "last-verdict"; atom "lease-owner"; atom "lease-until"; atom "note-slug"; atom "who"; atom "updated" ];
      form [ atom "index"; form [ atom "pipeline"; atom "updated" ]; form [ atom "pipeline"; atom "stage"; atom "updated" ]; form [ atom "pipeline"; atom "status"; atom "updated" ]; form [ atom "pipeline"; atom "item-id" ] ] ]

let pipe_pipelines_proj =
  form
    [ atom "projection"; atom "pipe_pipelines";
      form [ atom "reads"; atom "pipe_item"; atom "1" ];
      form [ atom "group"; atom "pipeline" ];
      form [ atom "aggregate"; form [ atom "count" ] ] ]

let pipe_stages_proj =
  form
    [ atom "projection"; atom "pipe_stages";
      form [ atom "reads"; atom "pipe_item"; atom "1" ];
      form [ atom "group"; atom "pipeline"; atom "stage" ];
      form [ atom "aggregate"; form [ atom "count" ] ] ]

let pipe_statuses_proj =
  form
    [ atom "projection"; atom "pipe_statuses";
      form [ atom "reads"; atom "pipe_item"; atom "1" ];
      form [ atom "group"; atom "pipeline"; atom "status" ];
      form [ atom "aggregate"; form [ atom "count" ] ] ]

let proof_doc_index_proj =
  form
    [ atom "projection"; atom "proof_doc_index";
      form [ atom "reads"; atom "proof_doc"; atom "1" ];
      form
        [ atom "columns"; atom "slug"; atom "title"; atom "owner";
          atom "visibility"; atom "shared-with"; atom "status";
          atom "theorem-count"; atom "proof-hash"; atom "kernel-hash";
          atom "source-hash"; atom "summary"; atom "who"; atom "updated" ];
      form
        [ atom "index";
          form [ atom "updated" ];
          form [ atom "owner"; atom "updated" ];
          form [ atom "visibility"; atom "updated" ];
          form [ atom "slug" ] ] ]

let all_projections =
  [ todo_counts_proj; todo_open_proj; todo_by_created_proj;
    note_by_updated_proj; note_index_proj; note_folders_proj; note_backlinks_proj;
    jurisdiction_index_proj; jurisdiction_states_proj; jurisdiction_platforms_proj;
    feedback_index_proj; feedback_counts_proj; feedback_statuses_proj;
    pipe_item_index_proj; pipe_pipelines_proj; pipe_stages_proj; pipe_statuses_proj;
    proof_doc_index_proj;
    def_view_proj; message_inbox_proj; cron_run_idx_proj; claim_by_kind_proj;
    tree_compat_by_path_proj; op_audit_by_seq_proj ]

let ensure_all (p : Db.pool) =
  if not p.Db.schemas_ready then begin
    let m = Db.midden p in
    List.iter
      (fun (sc : S.schema) ->
        match MS.register_schema m (S.to_csexp sc) with
        | Ok _ -> ()
        | Error e ->
            failwith
              (Printf.sprintf "tuna_schemas: register %s failed: %s" sc.name
                 (MS.string_of_error e)))
      all_schemas;
    List.iter
      (fun proj_form ->
        match MS.define_projection m proj_form with
        | Ok _ -> ()
        | Error e ->
            failwith
              (Printf.sprintf "tuna_schemas: define_projection failed: %s"
                 (MS.string_of_error e)))
      all_projections;
    p.Db.schemas_ready <- true
  end

(* Helper to build a canonical Midden document record (byte-sorted, omitting None). *)
let record (fields : (string * C.t option) list) : C.t =
  let present =
    List.filter_map
      (fun (k, v_opt) -> Option.map (fun v -> (k, v)) v_opt)
      fields
  in
  match Midden.Record.canonical present with
  | Ok doc -> doc
  | Error e -> failwith ("tuna_schemas.record: " ^ Midden.Record.string_of_error e)

let req_str k v = (k, Some (C.Atom v))
let opt_str k v = (k, Option.map (fun s -> C.Atom s) v)
let req_int k v = (k, Some (C.Atom (Int64.to_string v)))
let opt_int k v = (k, Option.map (fun n -> C.Atom (Int64.to_string n)) v)
let req_bool k v = (k, Some (C.Atom (if v then "true" else "false")))
