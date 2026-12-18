(* Tuna HTTP API (M6): the JSON agent surface.

   Routes (all /api/* require Authorization: Bearer <identity token>;
   /health is open):

     POST /api/programs                     {ternary} | {source}
     GET  /api/programs/:hash
     POST /api/programs/:hash/patch         CAS structural patch
     POST /api/runs                         synchronous v0-style run
     GET  /api/runs?caller=&program=        newest-first list
     GET  /api/runs/:id                     row + journal
     GET  /api/journals/:run_id
     POST /api/journals/:run_id/fork        derived (counterfactual) journal
     POST /api/repl                         the REPL round (M9: eval/def/get/
                                            patch/first-diff/dict under the
                                            caller's identity dictionary; eval
                                            + def rounds are journaled runs
                                            chained via repl_state)
     GET  /api/fed/value/:hash              federation FED1 value exchange:
                                            {hash, kind, payload} for bytes
                                            (base64), tree (canonical ternary;
                                            a program hash resolves as its
                                            ternary) - the peer rehashes on
                                            receipt and trusts nothing but
                                            the hash
     GET  /api/fed/ops                      federation FED2 ops-chain sync (pull):
                                            a verifiable op window
                                            {ops[], head, last_seq, verified}
                                            with op_hash linkage checked
     POST /api/fed/ops/apply                federation FED2 ops-chain sync (push):
                                            fold a verified window into a
                                            peer namespace ns/<peer>/...
     POST /api/repl                         the REPL round (M9: eval/def/get/
                                            patch/first-diff/dict under the
                                            caller's identity dictionary; eval
                                            + def rounds are journaled runs
                                            chained via repl_state)

   Identity bootstrap is the server binary's job (bin/main.ml): read
   TUNA_BOOTSTRAP_TOKEN or generate one, print it, insert the root
   identity via Store.bootstrap_identity.  Every API request is then
   attributable: the bearer token resolves to an identity row and run
   rows carry its id (SPEC.md §3 Auth).

   v0 run semantics: POST /api/runs evaluates synchronously with the
   M2 stepper, inserts the run row first and updates it with the
   result (status/result_ternary/step_count).  Pure tree programs
   journal nothing; the prim boundary (grants checked per call,
   journaled) lands in M7 — the grants[] array on POST /api/runs is
   already validated against the grants table (exists, unrevoked,
   belongs to caller) and is what the M7 boundary will consume.

   Style note: handlers chain with `>>= fun x ->` / `>>= function` in
   tail position — no parenthesized-match pyramids. *)

open Tuna_store.Direct

module J = Yojson.Basic
module JU = J.Util
module P = Patch
module B = Tuna_compiler.Bracket
module Db = Tuna_store.Db
module Store = Tuna_store.Store
(* Run is a sibling module of this library (tuna_server): referenced
   directly as Run.* below — the span join + gc route use it. *)

type auth = { auth_id : string; auth_name : string; auth_is_admin : bool }

(* -- json helpers ---------------------------------------------------- *)

let j_ok ?(code = 200) j = Web.json ~code (J.to_string j)

let j_err ?(code = 400) msg =
  Web.json ~code (J.to_string (`Assoc [ ("error", `String msg) ]))

let member_opt k (j : J.t) : J.t option =
  match JU.member k j with `Null -> None | v -> Some v

let get_string_opt j k =
  match member_opt k j with Some (`String s) -> Some s | _ -> None

let get_int_opt j k = match member_opt k j with Some (`Int i) -> Some i | _ -> None

let get_bool_opt j k =
  match member_opt k j with Some (`Bool b) -> Some b | _ -> None

let get_list j k : J.t list =
  match member_opt k j with Some (`List l) -> l | _ -> []

let strings_of j k =
  List.filter_map (function `String s -> Some s | _ -> None) (get_list j k)

let body_json req =
  Web.body req >>= fun body ->
  match J.from_string body with
  | j -> return (Ok j)
  | exception Yojson.Json_error _ -> return (Error "invalid JSON body")

let parse_ternary s =
  match Tuna.Canon.of_string s with
  | Ok t -> Ok t
  | Error (off, msg) ->
      Error (Printf.sprintf "ternary parse error at offset %d: %s" off msg)

let opt_str = function Some s -> `String s | None -> `Null
let opt_int = function Some i -> `Int i | None -> `Null

(* -- auth ------------------------------------------------------------ *)

let bearer_token req =
  match Web.header req "Authorization" with
  | Some h when String.length h > 7
                && String.equal
                     (String.lowercase_ascii (String.sub h 0 7))
                     "bearer " ->
      Some (String.trim (String.sub h 7 (String.length h - 7)))
  | _ -> None

let authenticate pool req =
  (* the rim (pp-slice accounts): bearer FIRST (the agent tier,
     unchanged), then the session cookie (the browser tier: a
     logged-in session may drive /api/* exactly like PP's pp_session;
     CSRF is the recorded honest limitation, SameSite=Lax only) *)
  match bearer_token req with
  | Some token -> (
        Store.verify_token pool token
        >>= function
        | Some i ->
            return
              (Some
                 { auth_id = i.Store.i_id
                 ; auth_name = i.Store.i_name
                 ; auth_is_admin = i.Store.i_is_admin })
        | None ->
            (* g2 runner tokens (the glochid issue-token precedent): a
               live issued token is FULL bearer parity - the same
               identity row - so grants and the tree-op floor apply
               unchanged. *)
            Store.verify_runner_token pool token
            >>= function
            | None -> return None
            | Some i ->
                return
                  (Some
                     { auth_id = i.Store.i_id
                     ; auth_name = i.Store.i_name
                     ; auth_is_admin = i.Store.i_is_admin }))
  | None -> (
        match Web.cookie req Auth.cookie_name with
      | None -> return None
      | Some tok ->
          Store.verify_session pool tok
          >>= function
          | None -> return None
          | Some i ->
              return
                (Some
                   { auth_id = i.Store.i_id
                   ; auth_name = i.Store.i_name
                   ; auth_is_admin = i.Store.i_is_admin }))

(* 5xx guard: domain/store errors become a JSON 500 with the message;
   Dream's default handler would otherwise answer html. *)
let guard p =
  catch p (fun exn ->
      let msg =
        match exn with
        | Store.Store_error s -> "store error: " ^ s
        | e -> Printexc.to_string e
      in
      Web.log "handler error: %s" msg;
      (* a6: the detail is logged, never returned - internal error
         strings are schema disclosure *)
      (j_err ~code:500 "internal server error"))

let with_auth pool handler req =
  authenticate pool req
  >>= function
  | None ->
       (j_err ~code:401 "unauthorized: valid bearer token required")
  | Some auth -> guard (fun () -> handler auth req)

(* a1 (todo/a1-run-authz): run rows are attributable to their caller.
   Run-scoped reads and management answer to the owning identity and
   admins; anyone else gets 404 (no existence leak).  Rows with no
   caller (pre-attribution v0 rows) answer to admins only.  The public
   /code browser stays a server page, not this law. *)
let run_visible (auth : auth) (r : Store.run) : bool =
  auth.auth_is_admin || r.Store.r_caller = Some auth.auth_id

(* -- row json -------------------------------------------------------- *)

let grant_json (g : Store.grant) : J.t =
  `Assoc
    [ ("id", `String g.g_id)
    ; ("prim", `String g.g_prim)
    ; ("args_attenuation", `String g.g_args_attenuation)
    ; ("path_prefix", opt_str g.g_path_prefix)
    ; ("caller", `String g.g_caller)
    ; ("minted_by", opt_str g.g_minted_by)
    ; ("parent_grant", opt_str g.g_parent_grant)
    ; ("revoked_at", opt_str g.g_revoked_at) ]

let run_json (r : Store.run) : J.t =
  `Assoc
    [ ("id", `String r.r_id)
    ; ("program_hash", `String r.r_program_hash)
    ; ("input_hashes", `List (List.map (fun s -> `String s) r.r_input_hashes))
    ; ("fuel", `Int r.r_fuel)
    ; ("size_cap", `Int r.r_size_cap)
    ; ("result_hash", opt_str r.r_result_hash)
    ; ("result_ternary", opt_str r.r_result_ternary)
    ; ("step_count", opt_int r.r_step_count)
    ; ("status", `String (Store.Run_status.to_string r.r_status))
    ; ("caller", opt_str r.r_caller)
    ; ("parent_run_id", opt_str r.r_parent_run_id)
    ; ("verify_status", opt_str r.r_verify_status)
    ; ("created_at", opt_str r.r_created_at)
    ; ("semantics", `String r.r_semantics)
    ; ("demand_sharing", `Bool r.r_demand_sharing)
    ; ("demand_hits", `Int r.r_demand_hits)
    ; ("denial_count", `Int r.r_denial_count) ]

let journal_json (j : Store.journal) : J.t =
  `Assoc
    [ ("run_id", `String j.j_run_id)    ; ("seq", `Int j.j_seq)
    ; ("callsite_path", `String j.j_callsite_path)
    ; ("prim", `String j.j_prim)
    ; ("prim_contract", `String j.j_prim_contract)
    ; ("grant_id", opt_str j.j_grant_id)
    ; ("args_ternary", opt_str j.j_args_ternary)
    ; ("args_hash", opt_str j.j_args_hash)
    ; ("result_ternary", opt_str j.j_result_ternary)
    ; ("result_hash", opt_str j.j_result_hash)
    ; ("error", opt_str j.j_error)
    ; ("wall_ms", opt_int j.j_wall_ms)
    ; ("host_build", `String j.j_host_build)
    ; ("prev_hash", `String j.j_prev_hash)
    ; ("row_hash", `String j.j_row_hash) ]

(* Observability (the v0.2-defect disposition pass, call-sites.
   provenance + journal.row-schema): a journal row carries its
   provenance INLINE — the source span from the program's retained
   provenance map and, when the program's source text is retained
   (0015), the snippet itself — so a row reads as a line of sabra,
   never as bare ternary.  ?dec=1 adds Dec.views: the labeled
   best-effort decode candidates beside the ternary (ternary stays
   authoritative; the views are guesses, all of them). *)
let journal_row_json ?(dec = false) ~(spans : (string * J.t) list)
    ~(resolve : off:int -> len:int -> string option) (j : Store.journal) :
    J.t =
  let span =
    if j.j_callsite_path = "" then None
    else List.assoc_opt j.j_callsite_path spans
  in
  let snippet =
    match (span, resolve) with
    | Some (`Assoc kv), resolve -> (
        match (List.assoc_opt "off" kv, List.assoc_opt "len" kv) with
        | Some (`Int off), Some (`Int len) -> resolve ~off ~len
        | _ -> None)
    | _ -> None
  in
  let dec_field name = function
    | Some t -> ( match Dec.views t with Some v -> Some (name, v) | None -> None)
    | None -> None
  in
  match journal_json j with
  | `Assoc kvs ->
      `Assoc
        (kvs
        @ [ ("span", (match span with Some s -> s | None -> `Null))
          ; ("source", (match snippet with Some s -> `String s | None -> `Null)) ]
        @ (if dec then
             List.filter_map Fun.id
               [ dec_field "args_dec" j.j_args_ternary
               ; dec_field "result_dec" j.j_result_ternary ]
           else []))
  | j -> j

(* The provenance tables for a run's journal rows: the span map and a
   span->text resolver over the retained source (0015), fetched once
   per response.  A program with no retained source resolves nothing
   and the row says so honestly. *)
let journal_provenance pool (r : Store.run) :
    (string * J.t) list * (off:int -> len:int -> string option) =
  Store.fetch_program pool r.r_program_hash
  >>= function
  | None -> return ([], fun ~off:_ ~len:_ -> None)
  | Some p -> (
      match p.p_source with
      | None -> return (Run.ir_spans p.p_ir, fun ~off:_ ~len:_ -> None)
      | Some src ->
          let toks = Run.token_spans src in
          return
            ( Run.ir_spans p.p_ir,
              fun ~off ~len -> Run.span_text src toks ~off ~len ))

(* ir column for compiled programs: provenance (tree path -> IR node
   id + IR path span) — the diagnostics join for journal rows and
   divergence reports (call-sites.provenance).  Delegates to Repl_cmd
   (the canonical definition; no module cycle, Repl_cmd never imports
   Api). *)
let ir_json_of_artifact = Repl_cmd.ir_json_of_artifact

let program_json (p : Store.program) : J.t =
  let size =
    match Tuna.Canon.of_string p.p_ternary with
    | Ok t -> Tuna.Tree.size t
    | Error _ -> 0 (* never: rows are written from parsed trees *)
  in
  `Assoc
    [ ("hash", `String p.p_hash)
    ; ("ternary", `String p.p_ternary)
    ; ("size", `Int size)
    ; ("ir", (match p.p_ir with Some s -> J.from_string s | None -> `Null))
    ; ("source", opt_str p.p_source)
    ; ("created_by", opt_str p.p_created_by) ]

(* -- /health (open) -------------------------------------------------- *)

(* /health is open; db ping must not raise — a dead PG answers db:false.
   rev rides here so a claim can name the server rev it observed
   (claims.sh records server_rev= from this at mint). *)
let health pool _req =
  catch
    (fun () -> Db.ping pool >>= fun () -> return true)
    (fun _ -> return false)
  >>= fun up ->
   (j_ok
      (`Assoc
        [ ("status", `String "ok")
        ; ("db", `Bool up)
  ; ("rev", `String Web.build_rev) ]))

(* whoami: the bearer's identity.  claims.sh names a claimant in its
   paths from this when there is no run record to read a caller from
   (deploy receipts, verdicts minted without a cited computation). *)
let whoami _pool auth _req =
  j_ok
    (`Assoc
      [ ("identity", `String auth.auth_id)
      ; ("name", `String auth.auth_name)
      ; ("admin", `Bool auth.auth_is_admin) ])

(* -- programs -------------------------------------------------------- *)

(* tool-language T2: the lock a compile reports - each dictionary name
   the source resolved, with the sha256 of the tree it read as. *)
let lock_json (lock : (string * string) list) : J.t =
  `List
    (List.map
       (fun (n, h) -> `Assoc [ ("name", `String n); ("hash", `String h) ])
       lock)

let post_program pool auth req =
  Web.body req >>= fun body ->
  match J.from_string body with
  | exception Yojson.Json_error _ ->  (j_err "body must be a JSON object")
  | j ->
      let created_by = Some auth.auth_id in
      let ternary = get_string_opt j "ternary" in
      let source = get_string_opt j "source" in
      match (ternary, source) with
      | Some t, _ -> (
          match parse_ternary t with
          | Error msg ->  (j_err msg)
          | Ok tree ->
              let hash = Tuna.Hash.hex_of_tree tree in
              Store.upsert_program pool ~hash ~ternary:t ~ir:None ~created_by
                ~source:None
              >>= fun _row ->
               (j_ok ~code:201 (`Assoc [ ("hash", `String hash) ])))
      | None, Some src -> (
          (* compile budget: per-request override, plus the request clock
             (TUNA_COMPILE_MAX_SECONDS) so a big ceiling cannot pin the
             single-threaded runtime *)
          let compile_fuel =
            Option.value (get_int_opt j "compile_fuel")
              ~default:B.default_compile_fuel
          in
          let compile_size_cap =
            Option.value (get_int_opt j "compile_size_cap")
              ~default:B.default_compile_size_cap
          in
          (* tool-language T2: the caller's effective dictionary (the
             REPL's, std under identity), so a source can name stdlib
             defs - pinned or not - instead of copying them inline.  A
             source that compiled before has no free names, so it never
             consults the dictionary and keeps its hash. *)
          Repl_cmd.effective_dictionary pool ~caller:auth.auth_id
          >>= function
          | Error msg -> j_err msg
          | Ok dictionary ->
          let resolved = ref [] in
          match
            (try
               Ok
                 (B.compile_source src ~fuel:compile_fuel
                    ~size_cap:compile_size_cap
                    ~deadline:(Run.compile_deadline_now ())
                    ~dictionary
                    ~on_resolve:(fun name off ->
                        resolved := (name, off) :: !resolved))
             with
             | Tuna_compiler.Ir.Error (p, msg) ->
                 Error ("compile error: " ^ Tuna_compiler.Ir.show_error (p, msg))
             | B.Compile_failed msg -> Error ("compile failed: " ^ msg))
          with
            | Error msg ->  (j_err msg)
          | Ok art ->
              (* fold the collector into name -> count, the same shape
                 the REPL path lands in the ir column *)
              let counts =
                List.fold_left
                  (fun acc (name, _) ->
                    match List.assoc_opt name acc with
                    | Some c ->
                        List.remove_assoc name acc
                        |> fun a -> (name, c + 1) :: a
                    | None -> (name, 1) :: acc)
                  [] !resolved
                |> List.sort (fun (a, ca) (b, cb) ->
                       if ca <> cb then cb - ca else compare a b)
              in
              let lock = Repl_cmd.lock_of ~dictionary counts in
              let ir =
                J.to_string (ir_json_of_artifact ~resolved:counts ~lock art)
              in
              let hash = art.B.hash_hex in
              Store.upsert_program pool ~hash ~ternary:art.B.ternary ~ir:(Some ir)
                ~created_by ~source:(Some src)
              >>= fun _row ->
               (j_ok ~code:201
                  (`Assoc [ ("hash", `String hash); ("lock", lock_json lock) ])))
      | None, None ->
           (j_err "body must contain \"ternary\" or \"source\"")

let get_program pool _auth req =
  let hash = Web.param req "hash" in
  Store.fetch_program pool hash
  >>= function
  | None ->  (j_err ~code:404 "unknown program hash")
  | Some p ->  (j_ok (program_json p))

let patch_program pool auth req =
  let hash = Web.param req "hash" in
  Web.body req >>= fun body ->
  match J.from_string body with
  | exception Yojson.Json_error _ ->  (j_err "body must be a JSON object")
  | j ->
      let path = get_string_opt j "path" in
      let expected = get_string_opt j "expected_old_hash" in
      let new_t = get_string_opt j "new_ternary" in
      let old_t = get_string_opt j "old_ternary" in
      match (path, expected, new_t) with
      | None, _, _ ->  (j_err "missing \"path\"")
      | _, None, _ ->  (j_err "missing \"expected_old_hash\"")
      | _, _, None ->  (j_err "missing \"new_ternary\"")
      | Some path, Some expected, Some new_t -> (
          match parse_ternary new_t with
          | Error msg ->  (j_err ("new_ternary: " ^ msg))
          | Ok new_sub ->
              let believed =
            match old_t with
            | None -> Ok None
            | Some s -> (
                match parse_ternary s with
                | Ok t -> Ok (Some t)
                | Error msg -> Error msg)
          in
          match believed with
          | Error msg ->  (j_err ("old_ternary: " ^ msg))
          | Ok believed ->
              Store.fetch_program pool hash
              >>= function
              | None ->  (j_err ~code:404 "unknown program hash")
              | Some prog -> (
                  match parse_ternary prog.p_ternary with
                  | Error msg ->
                      
                        (j_err ~code:500 ("stored program unparseable: " ^ msg))
                  | Ok old_tree -> (
                      match
                        P.apply_patch ~old_tree ~path ~believed
                          ~expected_old_hash:expected ~new_sub
                      with
                      | P.Bad_path _ ->
                          
                            (j_err ~code:404
                               (Printf.sprintf
                                  "path %S does not address a subtree" path))
                      | P.Conflict { expected_old_hash; actual_old_hash; first_diff }
                        ->
                          
                            (j_ok ~code:409
                               (`Assoc
                                 [ ( "error"
                                   , `String
                                       "patch conflict: subtree hash mismatch" )
                                 ; ("path", `String path)
                                 ; ("expected_old_hash", `String expected_old_hash)
                                 ; ("actual_old_hash", `String actual_old_hash)
                                 ; ( "first_diff"
                                   , (match first_diff with
                                      | Some s -> `String s
                                      | None -> `Null) ) ]))
                      | P.Applied { ternary; hash } ->
                          let created_by = Some auth.auth_id in
                          Store.upsert_program pool ~hash ~ternary ~ir:None
                            ~created_by ~source:None
                          >>= fun _row ->
                          
                            (j_ok
                               (`Assoc
                                 [ ("hash", `String hash)
                                 ; ("ternary", `String ternary)
                                 ; ("patched_from", `String prog.p_hash) ])))))

(* -- runs ------------------------------------------------------------ *)

(* Up-front grant validation now lives in Run.execute_run (it re-uses
   Store.check_grant the same way); this module calls it directly. *)
let post_run pool auth req =
  body_json req >>= function
  | Error msg ->  (j_err msg)
  | Ok j ->
        let fuel = Option.value (get_int_opt j "fuel") ~default:10_000 in
        let size_cap = Option.value (get_int_opt j "size_cap") ~default:10_000 in
        (* run semantics (borg/sharing.borg): absent = canonical v0; an
           unknown value is a 400 from execute_run, not a silent default *)
        let semantics = Option.value (get_string_opt j "semantics") ~default:"v0" in
          (* trace (borg/trace.borg): opt-in per-firing event log over
             the counted firings.  "trace": true asks for the server-
             max cap; "trace_cap": N asks for a specific (clamped) cap;
             absent = untraced, and a trace never changes the numbers. *)
          let trace_cap =
            match (get_bool_opt j "trace", get_int_opt j "trace_cap") with
            | Some true, _ -> Run.trace_max_events ()
            | _, Some c when c > 0 -> c
            | _ -> 0
          in
          (* demand-memo (borg/sharing.borg): opt-in, only effective
             under v1.  "demand": true consults the caller's own-garden
             clean-firing cache and persists newly-clean firings. *)
          let demand = Option.value (get_bool_opt j "demand") ~default:false in
        match get_string_opt j "program_hash" with
      | None ->  (j_err "missing \"program_hash\"")
      | Some program_hash -> (
          let inputs_rev =
            List.fold_left
              (fun acc t ->
                match (acc, parse_ternary t) with
                | Ok acc, Ok t -> Ok (t :: acc)
                | Error e, _ | _, Error e -> Error e)
              (Ok [])
              (strings_of j "inputs")
          in
          match inputs_rev with
          | Error msg ->  (j_err msg)
          | Ok rev ->
              let input_trees = List.rev rev in
                  Run.execute_run pool ~caller:auth.auth_id ~program_hash
                    ~input_trees ~grant_ids:(strings_of j "grants") ~fuel
                    ~semantics ~trace_cap ~demand ~size_cap ()
              >>= (function
                    | Error (code, msg) -> j_err ~code msg
                    | Ok (row, js) ->
                        (j_ok ~code:201
                           (`Assoc
                             [ ("run", run_json row)
                             ; ( "journal"
                               , `List (List.map journal_json js) )
                             ]))))

(* POST /api/tool/run (borg/tool-language.borg T4): a run whose inputs
   and result are JSON, typed by the Json_codec type language.  Body:

     {"program_hash": "<hex>",
      "inputs": [{"type": T, "value": <json>}, ...],
      "result_type": T,
      "grants": [...], "fuel": n, "size_cap": n, "semantics": "v0"|"v1"|"fast1"|"fast2"|"fast3"}

   Each input is encoded to its tree at the rim and the run goes through
   the SAME Run.execute_run as POST /api/runs - one boundary, one journal,
   replay unchanged (the run row holds trees; JSON never reaches the
   calculus or the store).  The answer is the ordinary run JSON plus
   "result": the result tree decoded through result_type (null when the
   run did not finish normal), and "result_error" when the tree does not
   have the declared shape - an error about the PROGRAM's answer, so the
   run still answers 201 with its row and journal.  A bad type or input
   value is a 400 naming its JSON path, before anything runs.

   TYPED INPUTS (borg/typing.borg TY3): every value of a {"jay": T} type
   - a whole input, or one nested in a list, option or record field,
   named by its path (inputs[0][2], inputs[1].amount) - is
   checked before the run by Jay's infer over O_bin, itself run as an
   ordinary run row (semantics fast3, budget TUNA_TYPECHECK_FUEL,
   default 200M, no grants) - replayable and citable.  Unless it answers
   Sm of T's type tree the request is a 400 citing the check run
   ("check_run"); otherwise the answer lists the checks under
   "type_checks".  Requests without jay types are unchanged. *)
let typecheck_fuel () =
  match Option.bind (Sys.getenv_opt "TUNA_TYPECHECK_FUEL") int_of_string_opt with
  | Some n when n > 0 -> n
  | _ -> 200_000_000

let checker_stored = ref false

(* store the checker program once per process (upsert is idempotent) *)
let ensure_checker pool =
  if !checker_stored then return ()
  else
    Store.upsert_program pool ~hash:(Lazy.force Jay_values.checker_hash)
      ~ternary:(Lazy.force Jay_values.checker_ternary) ~ir:None ~created_by:None ~source:None
    >>= fun _ ->
    checker_stored := true;
    return ()

(* run the checker on each jay-typed input, in order; the first that
   does not type is the refusal *)
let rec typecheck pool auth acc = function
  | [] -> return (Ok (List.rev acc))
  | (input_path, jty, tree) :: rest -> (
      ensure_checker pool >>= fun () ->
      Run.execute_run pool ~caller:auth.auth_id ~program_hash:(Lazy.force Jay_values.checker_hash)
        ~input_trees:[ tree ] ~grant_ids:[] ~fuel:(typecheck_fuel ()) ~semantics:"fast3"
        ~size_cap:500_000_000 ()
      >>= function
      | Error (code, msg) -> return (Error (j_err ~code ("type check: " ^ msg)))
      | Ok (row, _) ->
          let want = Tuna.Canon.encode (Stem (Jay_values.type_tree jty)) in
          let check =
            `Assoc
              [ ("input", `String input_path);
                ("type", `Assoc [ ("jay", `String (Jay_values.name jty)) ]);
                ("check_run", `String row.Store.r_id);
                ("checker", `String (Lazy.force Jay_values.checker_hash));
                ("check_steps", match row.Store.r_step_count with Some n -> `Int n | None -> `Null) ]
          in
          let typed =
            row.Store.r_status = Store.Run_status.Normal && row.Store.r_result_ternary = Some want
          in
          if typed then typecheck pool auth (check :: acc) rest
          else
            return
              (Error
                 (j_ok ~code:400
                    (`Assoc
                      [ ( "error",
                          `String
                            (Printf.sprintf "%s does not type as jay %s" input_path (Jay_values.name jty)) );
                        ("type_check", check);
                        ( "check_result",
                          match row.Store.r_result_ternary with Some t -> `String t | None -> `Null );
                        ("check_status", `String (Store.Run_status.to_string row.Store.r_status)) ]))))

let post_tool_run pool auth req =
  body_json req >>= function
  | Error msg -> j_err msg
  | Ok j -> (
      let fuel = Option.value (get_int_opt j "fuel") ~default:10_000 in
      let size_cap = Option.value (get_int_opt j "size_cap") ~default:10_000 in
      let semantics = Option.value (get_string_opt j "semantics") ~default:"v0" in
      let ( let* ) = Result.bind in
      let parsed =
        let* program_hash =
          Option.to_result ~none:"missing \"program_hash\""
            (get_string_opt j "program_hash")
        in
        let* result_ty =
          match J.Util.member "result_type" j with
          | `Null -> Error "missing \"result_type\""
          | t -> Json_codec.ty_of_json ~path:"result_type" t
        in
        let* rev =
          List.fold_left
            (fun acc (i, inp) ->
              let* acc = acc in
              let path = Printf.sprintf "inputs[%d]" i in
              let* ty =
                Json_codec.ty_of_json ~path:(path ^ ".type")
                  (J.Util.member "type" inp)
              in
              let* tree =
                Json_codec.encode ~path:(path ^ ".value") ty
                  (J.Util.member "value" inp)
              in
              Ok ((ty, tree) :: acc))
            (Ok [])
            (List.mapi (fun i x -> (i, x)) (get_list j "inputs"))
        in
        Ok (program_hash, result_ty, List.rev rev)
      in
      match parsed with
      | Error msg -> j_err msg
      | Ok (program_hash, result_ty, typed_inputs) ->
          let input_trees = List.map snd typed_inputs in
          match
            List.fold_left
              (fun acc (i, (ty, tree)) ->
                Result.bind acc (fun acc ->
                    Result.map
                      (fun ps -> acc @ ps)
                      (Json_codec.jay_positions ~path:(Printf.sprintf "inputs[%d]" i) ty tree)))
              (Ok [])
              (List.mapi (fun i x -> (i, x)) typed_inputs)
          with
          | Error msg -> j_err msg
          | Ok to_check ->
          typecheck pool auth [] to_check >>= function
          | Error refusal -> refusal
          | Ok checks ->
          Run.execute_run pool ~caller:auth.auth_id ~program_hash ~input_trees
            ~grant_ids:(strings_of j "grants") ~fuel ~semantics ~size_cap ()
          >>= (function
                | Error (code, msg) -> j_err ~code msg
                | Ok (row, js) ->
                    let result, result_error =
                      match (row.Store.r_status, row.Store.r_result_ternary) with
                      | Store.Run_status.Normal, Some t -> (
                          match Tuna.Canon.of_string t with
                          | Error (_, m) -> (`Null, `String m)
                          | Ok tree -> (
                              match Json_codec.decode ~path:"result" result_ty tree with
                              | Ok v -> (v, `Null)
                              | Error m -> (`Null, `String m)))
                      | _ -> (`Null, `Null)
                    in
                    j_ok ~code:201
                      (`Assoc
                        ([ ("run", run_json row)
                         ; ("result", result)
                         ; ("result_error", result_error)
                         ; ("journal", `List (List.map journal_json js)) ]
                        @ if checks = [] then [] else [ ("type_checks", `List checks) ]))))

(* run-row level verify response; the divergence is addressed structure,
   not prose (replay.divergence-surface) *)
(* verdict_json: the addressed divergence surface (replay.divergence-
   surface), joined through call-sites.provenance: a Diverged verdict
   with a non-empty callsite path also carries the source span from the
   program's retained provenance map.  GC'd runs report "gced" —
   GONE with the cited policy, never verified, never failed-on-merits. *)
let verdict_json pool ~(program_hash : string) (run_id : string)
    (v : Replay.verdict) : J.t =
  let span_of path =
    if path = "" then return None
    else
      Store.fetch_program pool program_hash
      >>= (function
            | None -> return None
            | Some p -> return (Run.ir_span p.Store.p_ir path))
  in
  match v with
  | Replay.Verified _ ->
      return (`Assoc [ ("run_id", `String run_id); ("verify", `String "verified") ])
  | Replay.Bad_chain msg ->
      return
        (`Assoc
          [ ("run_id", `String run_id)
          ; ("verify", `String "failed")
          ; ("reason", `String ("journal hash chain broken: " ^ msg)) ])
  | Replay.Gone reason ->
      return
        (`Assoc
          [ ("run_id", `String run_id)
          ; ("verify", `String "gced")
          ; ("reason", `String reason) ])
  | Replay.Diverged d ->
      span_of d.Replay.callsite_path
      >>= fun span ->
      return
        (`Assoc
          [ ("run_id", `String run_id)
          ; ("verify", `String "failed")
          ; ("reason", `String d.Replay.reason)
          ; ("divergence_seq", opt_int d.Replay.div_seq)
          ; ("callsite_path", `String d.Replay.callsite_path)
          ; ("span", Option.value span ~default:`Null)
          ; ("prim", `String d.Replay.prim)
          ; ("first_diff_path", `String d.Replay.first_diff_path)
          ; ("recorded_hash", opt_str d.Replay.recorded_hash)
          ; ("replayed_hash", opt_str d.Replay.replayed_hash)
          ; ("recorded_contract", opt_str d.Replay.recorded_contract)
          ; ("current_contract", opt_str d.Replay.current_contract)
          ; ("contract_mismatch", `Bool d.Replay.contract_mismatch) ])
  | Replay.Unverifiable msg ->
      return
        (`Assoc
          [ ("run_id", `String run_id)
          ; ("verify", `String "unverifiable")
          ; ("reason", `String msg) ])

(* GET /api/runs/:id — auto-verify on fetch: an unverified finished run
   is replay-verified inline and the verdict recorded (verify_status). *)
let get_run pool auth req =
  let id = Web.param req "id" in
  Store.fetch_run_resolved pool id
  >>= function
  | None ->  (j_err ~code:404 "unknown run id")
    | Some (id, r) ->
        if not (run_visible auth r) then (j_err ~code:404 "unknown run id")
        else
          (match (r.Store.r_verify_status, r.Store.r_status) with
           | None, Store.Run_status.Running -> return ()
           | None, _ ->
               Replay.verify_and_record pool ~run_id:id
                 ~deadline:(Run.deadline_now ()) ()
               >>= fun _ -> return ()
           | Some _, _ -> return ())
      >>= fun () ->
      Store.fetch_run pool id
      >>= function
      | None ->  (j_err ~code:500 "run row vanished")
      | Some r ->
          Store.fetch_journals pool id >>= fun js ->
          journal_provenance pool r
          >>= fun (spans, resolve) ->
          let dec = Web.query req "dec" = Some "1" in
          let result_dec =
            if dec then
              [ ( "result_dec"
                , (match r.Store.r_result_ternary with
                   | Some t -> (
                       match Dec.views t with Some v -> v | None -> `Null)
                   | None -> `Null) ) ]
            else []
          in
          (j_ok
             (`Assoc
               ([ ("run", run_json r) ] @ result_dec
               @ [ ( "journal"
                   , `List
                       (List.map
                          (journal_row_json ~dec ~spans ~resolve)
                          js) ) ])))


(* -- derivation records (borg/deriv.borg) ----------------------------- *)

(* GET /api/runs/:id/deriv - the run's portable checkable receipt:
   run facts + program/input trees + full journal chain, sealed by
   Tuna_deriv.  Served VERBATIM so '| deriv-check -' verifies offline.
   404 unknown run/missing bytes; 409 when no record exists (running,
   wall-clock abort, error row). *)
let get_deriv pool auth req =
  let id = Web.param req "id" in
  Store.fetch_run pool id
  >>= function
  | None -> (j_err ~code:404 "unknown run id")
  | Some r when not (run_visible auth r) ->
      (j_err ~code:404 "unknown run id")
  | Some _ ->
      Deriv.of_run pool ~run_id:id
      >>= fun (code, body) ->
      Web.respond ~code ~headers:[ ("Content-Type", "application/json") ] body

(* -- run traces (borg/trace.borg) ------------------------------------- *)

let trace_json (s : Store.trace_summary) : J.t =
  `Assoc
    [ ("semantics", `String s.Store.t_semantics)
    ; ("raw_firings", `Int s.Store.t_raw_firings)
    ; ("charged", `Int s.Store.t_charged)
    ; ("memo_hits", `Int s.Store.t_memo_hits)
    ; ("dirty_firings", `Int s.Store.t_dirty_firings)
    ; ("loop_detected", `Bool s.Store.t_loop)
    ; ("recorded", `Int s.Store.t_recorded)
    ; ("truncated", `Bool s.Store.t_truncated) ]

let trace_event_json (e : Store.trace_event) : J.t =
  `Assoc
    [ ("seq", `Int e.Store.v_seq)
    ; ("kind", `String e.Store.v_kind)
    ; ("rule", `String e.Store.v_rule)
    ; ("fun", `String e.Store.v_fun)
    ; ("arg", `String e.Store.v_arg)
    ; ("note", `String e.Store.v_note) ]

(* GET /api/runs/:id/trace?after=&limit= — the firing trace: summary +
   capped event pages, seq-ordered.  404 when the run has no trace (an
   untraced run or an unknown id).  Observability only: the events are
   notes ABOUT the run row's numbers, never part of its verdict. *)
let get_run_trace pool auth req =
  let id = Web.param req "id" in
  let after =
    match Web.query req "after" with
    | Some s -> (
        match int_of_string_opt s with Some v when v >= 0 -> v | _ -> -1)
    | None -> -1
  in
  let limit =
    match Web.query req "limit" with
    | Some s -> (
        match int_of_string_opt s with
        | Some v when v > 0 && v <= 1000 -> v
        | _ -> 200)
    | None -> 200
  in
    Store.resolve_run_id pool id
    >>= function
    | None -> j_err ~code:404 "run has no trace"
    | Some id -> (
        Store.fetch_run pool id
        >>= function
        | None -> j_err ~code:404 "run has no trace"
        | Some r when not (run_visible auth r) ->
            (j_err ~code:404 "run has no trace")
          | Some _ ->
              Store.fetch_run_trace pool id
            >>= function
            | None -> j_err ~code:404 "run has no trace"
            | Some s ->
                Store.fetch_trace_events pool id ~after_seq:after ~limit
                >>= fun evs ->
                j_ok
                  (`Assoc
                     [ ("run_id", `String id)
                     ; ("trace", trace_json s)
                     ; ("events", `List (List.map trace_event_json evs)) ]))

(* GET /api/runs/verify?all=1 — the verification sweeper: replay-verify
   every finished run (cap 200, newest first).  Without all=1, returns
   the current verify statuses only.  NOTE: routed BEFORE /api/runs/:id. *)
let verify_sweep pool auth req =
  match Web.query req "all" with
  | Some "1" when not auth.auth_is_admin ->
      (j_err ~code:403 "verify sweep is an operator surface (admin only)")
  | Some "1" ->
      Store.list_runs pool ~caller:None ~program:None ~limit:200 ()
      >>= fun rs ->
    let rec go acc = function
        | [] -> return (List.rev acc)
            | r :: rest -> (
                Replay.verify_and_record pool ~run_id:r.Store.r_id
                  ~deadline:(Run.deadline_now ()) ()
                >>= fun v ->
                verdict_json pool ~program_hash:r.Store.r_program_hash r.Store.r_id v
                >>= fun j -> go (j :: acc) rest)
      in
      go [] rs >>= fun vs ->
       (j_ok (`Assoc [ ("verified", `List vs) ]))
  | _ ->
      Store.list_runs pool
        ~caller:(if auth.auth_is_admin then None else Some auth.auth_id)
        ~program:None ~limit:200 ()
      >>= fun rs ->
       (j_ok
          (`Assoc
            [ ( "runs"
              , `List
                  (List.map
                     (fun r ->
                       `Assoc
                         [ ("id", `String r.Store.r_id)
                         ; ("verify_status", opt_str r.Store.r_verify_status)
                         ; ("status", `String (Store.Run_status.to_string r.Store.r_status)) ])
                     rs)) ]))

let list_runs pool auth req =
  let program = Web.query req "program" in
  Store.list_runs pool
    ~caller:
      (if auth.auth_is_admin then Web.query req "caller" else Some auth.auth_id)
    ~program ~limit:100 () >>= fun rs ->
   (j_ok (`Assoc [ ("runs", `List (List.map run_json rs)) ]))

(* -- journals -------------------------------------------------------- *)

let get_journal pool auth req =
  let run_id = Web.param req "run_id" in
  let dec = Web.query req "dec" = Some "1" in
  Store.fetch_run_resolved pool run_id
  >>= function
  | None ->  (j_err ~code:404 "unknown run id")
    | Some (run_id, r) ->
        if not (run_visible auth r) then (j_err ~code:404 "unknown run id")
        else
      Store.fetch_journals pool run_id
      >>= fun js ->
      journal_provenance pool r
      >>= fun (spans, resolve) ->
        (j_ok
           (`Assoc
             [ ("run_id", `String run_id)
             ; ( "journal"
               , `List
                   (List.map
                      (journal_row_json ~dec ~spans ~resolve)
                      js) ) ]))

type edit = Set_result of Tuna.Tree.t | Set_error of string | Clear

(* Copy the parent run's journal into a derived run with the edits
   applied (chain rebuilt over the NEW run id), then re-execute
   journal-fed (Replay.reexecute): the counterfactual outcome becomes
   the derived row's status/result.  A divergent edit (e.g. a cleared
   row) leaves the run in Error; history itself is never mutated. *)
let fork pool ~parent_run_id ~(edits : (int * edit) list) =
  Store.fetch_run pool parent_run_id
  >>= (function
        | None -> fail (Failure "unknown run")
        | Some parent ->
            Store.fetch_journals pool parent_run_id
            >>= fun js ->
            Store.insert_run pool ~program_hash:parent.r_program_hash
              ~inputs:parent.r_input_hashes ~caller:parent.r_caller
              ~parent_run_id:(Some parent_run_id) ~fuel:parent.r_fuel
              ~size_cap:parent.r_size_cap ()
            >>= fun new_id ->
            let rec copy = function
              | [] -> return ()
              | j :: rest -> (
                  let result_ternary, e_error =
                    match List.assoc j.Store.j_seq edits with
                    | Set_result t -> (Some (Tuna.Canon.encode t), None)
                    | Set_error e -> (None, Some e)
                    | exception Not_found ->
                        (j.Store.j_result_ternary, j.Store.j_error)
                    | Clear -> (None, None)
                  in
                  let ev : Store.journal_event =
                    { e_callsite_path = j.Store.j_callsite_path
                    ; e_prim = j.Store.j_prim
                    ; e_prim_contract = j.Store.j_prim_contract
                    ; e_grant_id = j.Store.j_grant_id
                    ; e_args_ternary = j.Store.j_args_ternary
                    ; e_result_ternary = result_ternary
                    ; e_error = e_error
                    ; e_wall_ms = j.Store.j_wall_ms }
                  in
                  Store.append_journal pool ~run_id:new_id ev
                  >>= fun _ -> copy rest)
            in
            copy js >>= fun () ->
            Store.insert_derived_journal pool ~run_id:new_id
              ~parent_run_id:parent_run_id ()
            >>= fun () ->
              Replay.reexecute pool ~run_id:new_id
                ~deadline:(Run.deadline_now ()) ()
              >>= fun v ->
              Store.fetch_run pool new_id
                >>= (function
                    | None -> fail (Failure "fork run vanished")
                    | Some row ->
                      Store.fetch_journals pool new_id
                      >>= fun njs ->
                      return (row, njs, v)))

let rec validate_edits acc = function
  | [] -> Ok (List.rev acc)
  | e :: rest -> (
      match get_int_opt e "seq" with
      | None -> Error "each edit needs integer \"seq\""
      | Some seq -> (
          let result = get_string_opt e "result_ternary" in
          let error = get_string_opt e "error" in
          match (result, error) with
          | Some _, Some _ ->
              Error
                (Printf.sprintf
                   "edit for seq %d sets both result_ternary and error" seq)
          | Some t, None -> (
              match parse_ternary t with
              | Error msg -> Error (Printf.sprintf "edit for seq %d: %s" seq msg)
              | Ok tr -> validate_edits ((seq, Set_result tr) :: acc) rest)
          | None, Some err -> validate_edits ((seq, Set_error err) :: acc) rest
          | None, None -> validate_edits ((seq, Clear) :: acc) rest))

(* fork: counterfactual replay (journal.counterfactual-edits).  The
   derived run gets a fresh journal with the edits applied and the hash
   chain rebuilt over the NEW run id (row fingerprints include run_id,
   so every row_hash changes).  The derived run is then RE-EXECUTED
   journal-fed (replay engine): the edited answers flow through the
   program, the derived row carries the counterfactual outcome, and
   its own verification is recorded. *)
let fork_journal pool auth req =
  let run_id = Web.param req "run_id" in
  body_json req >>= function
  | Error msg ->  (j_err msg)
  | Ok j -> (
      match validate_edits [] (get_list j "edits") with
      | Error msg ->  (j_err msg)
      | Ok edits ->
          (* edits are counterfactual REPLACEMENTS of recorded rows: an
             edit naming a seq the parent journal does not hold is a
             request to overwrite history that never happened -> 400 *)
          Store.fetch_run_resolved pool run_id >>= (function
          | None -> j_err ~code:404 "unknown run id"
            | Some (run_id, parent_row) ->
                if not (run_visible auth parent_row) then
                  (j_err ~code:404 "unknown run id")
                else
                  Store.fetch_journals pool run_id >>= fun js ->
              let known = List.length js in
              match List.find_opt (fun (seq, _) -> seq >= known) edits with
              | Some (seq, _) ->
                  j_err
                    (Printf.sprintf
                       "edit seq %d is beyond the parent journal (%d rows)"
                       seq known)
              | None ->
                  fork pool ~parent_run_id:run_id ~edits
                  >>= fun (row, njs, v) ->
                  verdict_json pool ~program_hash:row.Store.r_program_hash
                    row.Store.r_id v
                  >>= fun vj ->
                  j_ok ~code:201
                    (`Assoc
                      [ ("run", run_json row)
                      ; ("forked_from", `String run_id)
                      ; ("verify", vj)
                      ; ("journal", `List (List.map journal_json njs)) ])))

(* -- live replay (replay.live; replay.prim-versioning) ---------------- *)

(* Contract-mismatch as a first-class field: the row was recorded under
   prim X vN (host build B) but this build speaks vM.  An upgrade is
   distinguishable from a regression because the mismatch is named,
   not folded into the result diff. *)
let contract_mismatch_json (cm : Replay.contract_mismatch) : J.t =
  `Assoc
    [ ("seq", `Int cm.Replay.cm_seq)
    ; ("prim", `String cm.Replay.cm_prim)
    ; ("recorded_contract", `String cm.Replay.cm_recorded_contract)
    ; ("current_contract", `String cm.Replay.cm_current_contract)
    ; ("recorded_build", `String cm.Replay.cm_recorded_build)
    ; ( "summary"
      , `String
          (Printf.sprintf
             "recorded under prim %s contract v%s (host_build %s), current \
              v%s"
             cm.Replay.cm_prim cm.Replay.cm_recorded_contract
             cm.Replay.cm_recorded_build cm.Replay.cm_current_contract) ) ]

let world_diff_json (d : Replay.world_diff) : J.t =
  `Assoc
    [ ("seq", `Int d.Replay.wd_seq)
    ; ("kind", `String d.Replay.wd_kind)
    ; ("prim", `String d.Replay.wd_prim)
    ; ("recorded_hash", opt_str d.Replay.wd_recorded_hash)
    ; ("live_hash", opt_str d.Replay.wd_live_hash)
    ; ("recorded_error", opt_str d.Replay.wd_recorded_error)
    ; ("live_error", opt_str d.Replay.wd_live_error)
    ; ("first_diff_path", `String d.Replay.wd_first_diff_path) ]

(* POST /api/runs/:id/live-replay — re-execute against the CURRENT
   world under caller-supplied FRESH grants.  Mints a new run row
   (parent_run_id links the original) and journal; the row is
   UNVERIFIED (live replay is a debugging mode, never verification).
   The world diff is journal-versus-journal; contract mismatches are
   first-class.  Denied grants journal a denial, never raise. *)
let live_replay_run pool auth req =
  let id = Web.param req "id" in
  body_json req >>= function
  | Error msg -> j_err msg
  | Ok j -> (
      let fuel = Option.value (get_int_opt j "fuel") ~default:10_000 in
      let size_cap = Option.value (get_int_opt j "size_cap") ~default:10_000 in
      Store.fetch_run_resolved pool id
      >>= (function
            | None -> j_err ~code:404 "unknown run id"
              | Some (parent_id, parent) ->
                  if not (run_visible auth parent) then
                    (j_err ~code:404 "unknown run id")
                  else
                    Replay.live_replay pool ~caller:auth.auth_id
                  ~grant_ids:(strings_of j "grants") ~parent ~fuel ~size_cap
                  ()
                >>= (function
                      | Error msg -> j_err msg
                      | Ok (row, live, wdiff, mismatches) ->
                          j_ok ~code:201
                            (`Assoc
                              [ ("run", run_json row)
                              ; ("live_replayed_from", `String parent_id)
                              ; ( "world_diff"
                                , (match wdiff with
                                   | Some d -> world_diff_json d
                                   | None -> `Null) )
                              ; ( "contract_mismatches"
                                , `List
                                    (List.map contract_mismatch_json
                                       mismatches) )
                              ; ( "journal"
                                , `List (List.map journal_json live) ) ]))))

(* -- REPL (M9): the agent surface of the round-based REPL ------------- *)

(* Body: {"command": "eval (lambda (x) x)"} — or {"term": ...} as
   shorthand for a bare eval round; optional inputs[] / grants[] /
   fuel / size_cap apply to eval rounds exactly like POST /api/runs.
   Journaled rounds chain via repl_state (one parent chain per
   identity); GET /api/runs/:id verifies them like any run. *)
let outcome_json (o : Repl_cmd.outcome) : J.t =
  `Assoc
    [ ("kind", `String o.Repl_cmd.o_kind)
    ; ("status", opt_str o.Repl_cmd.o_status)
    ; ("ternary", `String o.Repl_cmd.o_ternary)
    ; ("hash", `String o.Repl_cmd.o_hash)
    ; ("steps", `Int o.Repl_cmd.o_steps)
    ; ("run_id", opt_str o.Repl_cmd.o_run_id)
    ; ("program_hash", opt_str o.Repl_cmd.o_program_hash)
    ; ("note", `String o.Repl_cmd.o_note)
    ; ( "dictionary"
      , `List
          (List.map
             (fun (n, t) ->
               `Assoc [ ("name", `String n); ("ternary", `String t) ])
             o.Repl_cmd.o_dict_rows))
    ; ("lock", lock_json o.Repl_cmd.o_lock) ]

let post_repl pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      let command =
        match get_string_opt j "command" with
        | Some c -> Some c
        | None -> get_string_opt j "term"
      in
        let fuel = Option.value (get_int_opt j "fuel") ~default:1_000_000 in
        let size_cap =
          Option.value (get_int_opt j "size_cap") ~default:1_000_000
        in
        let compile_fuel =
          Option.value (get_int_opt j "compile_fuel")
            ~default:B.default_compile_fuel
        in
        let compile_size_cap =
          Option.value (get_int_opt j "compile_size_cap")
            ~default:B.default_compile_size_cap
        in
        match command with
        | None -> (j_err "missing \"command\" (or \"term\")")
        | Some command ->
            Repl_cmd.execute pool ~caller:auth.auth_id ~command ~fuel
              ~size_cap ~compile_fuel ~compile_size_cap
              ~compile_deadline:(Run.compile_deadline_now ())
              ~inputs:(strings_of j "inputs")
              ~grant_ids:(strings_of j "grants")
              ()
          >>= function
          | Error (code, msg) -> (j_err ~code msg)
          | Ok o -> (j_ok (`Assoc [ ("round", outcome_json o) ])))

(* -- grants (JSON surface; the M8 UI admin page sits on top) ---------- *)

(* path_prefix on the JSON mint/attenuate surface: absent or null =
   unscoped (the mint's None) / inherit the parent's scope (the
   attenuate's None).  Any other shape is refused rather than coerced -
   a coerced field would widen silently, which is the bug this field
   exists to fix. *)
let grant_prefix_of_json (j : J.t) : (string option, string) result =
  match
    List.assoc_opt "path_prefix" (match j with `Assoc kvs -> kvs | _ -> [])
  with
  | None | Some `Null -> Ok None
  | Some (`String s) -> Tree_prims.grant_prefix "path_prefix" (Some s)
  | Some _ -> Error "path_prefix must be a string or null"

(* the mint surface as a (code, json) core, so tests drive it without
   Web (the value prims' shape).  Two interface laws live here:
   - the prim is checked against the registry ("*" is the wildcard the
     route layer mints), so a typo cannot be stored as a capability no
     boundary will ever answer;
   - path_prefix is HONORED, which is what makes a scoped capability
     mintable in one call instead of mint-unscoped-then-attenuate. *)
let grant_mint_core pool (auth : auth) (j : J.t) : (int * J.t) =
  let err ?(code = 400) msg = return (code, `Assoc [ ("error", `String msg) ]) in
  let jfield k = List.assoc_opt k (match j with `Assoc kvs -> kvs | _ -> []) in
  (* attenuation is a JSON predicate stored as text.  Accept BOTH
     shapes: an object ({"max_ternary":1}) is inlined verbatim; a
     string is used as-is (pre-M10 callers).  An object is what the
     docs and the UI show, and silently defaulting an object to the
     admit-all "{}" would mint a WEAKER-LOOKING grant that is
     actually STRONGER — never do that. *)
  let attenuation =
    match jfield "args_attenuation" with
    | Some (`String s) -> Some s
    | Some v -> Some (J.to_string v)
    | None -> None
  in
  let attenuation = Option.value attenuation ~default:"{}" (* jsonb: admit-all *) in
  match jfield "identity" with
  | Some _ when not auth.auth_is_admin ->
      err ~code:403 "only an admin identity may mint a grant for another identity"
  | _ -> (
      match (get_string_opt j "prim", grant_prefix_of_json j) with
      | None, _ -> err "missing \"prim\""
      | _, Error e -> err e
      | Some prim, Ok _ when not (Prims.mintable prim) ->
          err
            (Printf.sprintf
               "unknown prim %S (registered: %s; \"*\" is the wildcard)" prim
               (String.concat ", " Prims.names))
      | Some prim, Ok path_prefix -> (
          match J.from_string attenuation with
          | exception Yojson.Json_error _ -> err "args_attenuation must be JSON"
          | _ ->
              (* WRITE AUTHORITY (borg/local.borg l5-defs-as-ops): dict/ is
                 reserved for the REPL host.  A tree grant whose path prefix
                 covers it - the unscoped grant, the empty prefix and partial
                 prefixes such as "d" included - is refused, so a prim run can
                 never rewrite a dictionary; only def/undef rounds (and, under
                 ns/<peer>/, fed apply) write there. *)
              let scope_schema = get_string_opt j "scope_schema" in
              let scope_namespace = get_string_opt j "scope_namespace" in
              let scope_projection = get_string_opt j "scope_projection" in
              let claims_midden =
                Prims.midden_addressed prim
                || scope_schema <> None
                || scope_namespace <> None
                || scope_projection <> None
              in
              if Prims.path_addressed prim && Tree_prims.reaches_dict path_prefix
              then
                err
                  (Printf.sprintf
                     "%s addresses tree paths: dict/ is reserved for the REPL \
                      host, so no grant may cover it" prim)
              else if
                (not auth.auth_is_admin)
                && Prims.path_addressed prim
                && path_prefix = None
              then
                err
                  (Printf.sprintf
                     "%s addresses tree paths: supply \"path_prefix\" inside \
                      your own authority" prim)
              else if
                (not auth.auth_is_admin)
                && Prims.midden_addressed prim
                && scope_schema = None
                && scope_projection = None
              then
                err
                  (Printf.sprintf
                     "%s addresses Midden state: supply \"scope_schema\" or \
                      \"scope_projection\" inside your own authority" prim)
              else
                let on_behalf = get_string_opt j "identity" in
                (match on_behalf with
                 | None -> return (Ok auth.auth_id)
                 | Some id -> (
                     Store.fetch_identity pool id
                     >>= function
                     | None -> return (Error (Printf.sprintf "unknown identity %s" id))
                     | Some i -> return (Ok i.Store.i_id)))
                >>= (function
                      | Error m -> err ~code:404 m
                      | Ok caller -> (
                          (* the tenancy rule: scope can only be NARROWED,
                             never created.  Any claimed prefix or Midden scope
                             must sit inside authority the caller already covers;
                             an admin (the operator) is unrestricted. *)
                          (if auth.auth_is_admin then return true
                           else
                             match path_prefix with
                             | None -> return true (* pathless: no tree scope claimed *)
                             | Some pfx -> Store.has_covering_grant pool caller pfx)
                          >>= function
                          | false ->
                              err ~code:403
                                (Printf.sprintf
                                   "path_prefix %S is outside the caller's \
                                    authority"
                                   (Option.value path_prefix ~default:""))
                          | true -> (
                              (if auth.auth_is_admin || not claims_midden then
                                 return true
                               else
                                 Store.has_covering_midden_grant pool caller
                                   ~prim ~scope_schema ~scope_namespace
                                   ~scope_projection)
                              >>= function
                              | false ->
                                  err ~code:403
                                    "midden scope is outside the caller's authority"
                              | true ->
                                  Store.mint_grant pool ~prim
                                    ~args_attenuation:attenuation
                                    ~path_prefix:path_prefix
                                    ~scope_schema ~scope_namespace ~scope_projection
                                    ~caller
                                    ~minted_by:(Some auth.auth_id) ()
                                  >>= fun g ->
                                  return
                                    ( 201
                                    , `Assoc
                                        [ ("id", `String g.Store.g_id)
                                        ; ("prim", `String g.Store.g_prim)
                                        ; ("path_prefix", opt_str g.Store.g_path_prefix)
                                        ; ("scope_schema", opt_str g.Store.g_scope_schema)
                                        ; ("scope_namespace", opt_str g.Store.g_scope_namespace)
                                        ; ("scope_projection", opt_str g.Store.g_scope_projection)
                                        ; ("caller", `String g.Store.g_caller)
                                        ; ( "args_attenuation"
                                          , `String g.Store.g_args_attenuation )
                                        ] ))))))

let post_grant pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> grant_mint_core pool auth j >>= fun (code, j) -> (j_ok ~code j)

let revoke_grant pool auth req =
  let id = Web.param req "id" in
  Store.fetch_grant pool id
  >>= (function
        | None ->  (j_err ~code:404 "unknown grant id")
        | Some g ->
            (* only the grant's caller (or an admin) may revoke; the
               grant row is the capability *)
            if g.Store.g_caller <> auth.auth_id && not auth.auth_is_admin then
              (j_err ~code:403 "grant belongs to another identity")
            else
              Store.revoke_grant pool id
              >>= fun () ->
               (j_ok (`Assoc [ ("revoked", `String id) ])))

(* -- identities (pp-slice T2: admin-only minting) --------------------

   Minting is the one admin gate that is not a grant: only an admin
   identity may create another identity.  The response carries the
   bearer token ONCE (only its sha256 is stored); pass "password" to
   also set an initial browser credential.  The new identity is
   NON-ADMIN unless the caller explicitly asks for admin=true — the
   slice's default posture.  GET lists the roster (never token
   hashes). *)

let post_identity pool auth req =
  if not auth.auth_is_admin then
    (j_err ~code:403 "only an admin identity may mint identities")
  else
    body_json req >>= function
    | Error msg -> (j_err msg)
    | Ok j -> (
        match get_string_opt j "name" with
        | None -> (j_err "missing \"name\"")
        | Some name -> (
            let is_admin =
              Option.value (get_bool_opt j "is_admin") ~default:false
            in
            let token = Tokens.random_token_hex () in
            (* the name-registry law runs inside the mint transaction: a
               bad charset answers 400, garden aliasing or an exact
               duplicate answers 409 *)
            Store.mint_identity pool ~is_admin ~name ~token ()
            >>= (function
                  | Error (`Invalid_name e) -> (j_err ~code:400 e)
                  | Error (`Name_conflict e) -> (j_err ~code:409 e)
                  | Error `Exists ->
                      (j_err ~code:409 "identity name already exists")
                  | Ok i ->
                      (match get_string_opt j "password" with
                       | Some pw when String.trim pw <> "" ->
                           Store.set_password pool ~identity_id:i.Store.i_id
                             ~password:pw
                       | _ -> return ())
                        >>= fun () ->
                        (j_ok ~code:201
                           (`Assoc
                             [ ("id", `String i.Store.i_id)
                             ; ("name", `String i.Store.i_name)
                             ; ("is_admin", `Bool i.Store.i_is_admin)
                             ; ("token", `String token) ])))))

let get_identities pool _auth _req =
  Store.list_identities pool ()
  >>= fun ids ->
  (j_ok
     (`Assoc
       [ ( "identities"
         , `List
             (List.map
                (fun (i : Store.identity) ->
                  `Assoc
                    [ ("id", `String i.i_id); ("name", `String i.i_name)
                    ; ("is_admin", `Bool i.i_is_admin) ])
                ids) ) ]))

(* -- signup (public; the whole route lives behind TUNA_SIGNUP) --------

   POST /api/signup {"name": "..."} creates a NON-ADMIN identity and
   seeds its garden grant (prim tree/put, path_prefix u.<name>.) in ONE
   transaction; the bearer token is returned ONCE in the admin mint's
   response shape.  No auth - this is the public door - so the route
   answers 404 unless TUNA_SIGNUP=1: it can deploy safely before the
   anti-spam decision. *)

let signup_enabled () =
  (not (Layout.is_private ())) && Sys.getenv_opt "TUNA_SIGNUP" = Some "1"

(* -- anti-spam: per-address fixed window --------------------------------

   The only public unauthenticated route, so its gate must cost nothing
   and touch no db.  Behind relayd every request carries
   X-Forwarded-For; relayd APPENDS the observed peer address, so the
   LAST entry is the one the front actually saw - earlier entries are
   client-controlled and never trusted.  Direct (loopback/dev) calls
   answer "direct" and share one bucket.  TUNA_SIGNUP_RATE_PER_HOUR caps
   signups per address per hour (default 5); state is in-memory on
   purpose - a restart resets it, and metering a heuristic is not worth
   a migration.  One Eio domain drives every handler, so a plain table
   needs no lock. *)

let signup_client_addr req =
  let default = "direct" in
  match Web.header req "x-forwarded-for" with
  | None -> default
  | Some xff ->
      let last =
        match String.rindex_opt xff ',' with
        | Some i -> String.sub xff (i + 1) (String.length xff - i - 1)
        | None -> xff
      in
      let addr = String.trim last in
      if addr = "" then default else addr

let signup_rate_limit () =
  match Sys.getenv_opt "TUNA_SIGNUP_RATE_PER_HOUR" with
  | Some v -> (
      match int_of_string_opt (String.trim v) with
      | Some n when n > 0 -> n
      | _ -> 5)
  | None -> 5

(* (window_start, count) per address *)
let signup_buckets : (string, float * int) Hashtbl.t = Hashtbl.create 16

(* the pure law, injectable for tests: a fresh window starts at the
   first request inside it; a refusal consumes no slot. *)
let signup_rate_check ~table ~limit ~window ~now addr =
  let start, count =
    match Hashtbl.find_opt table addr with
    | Some (s, c) when now -. s < window -> (s, c)
    | _ -> (now, 0)
  in
  if count >= limit then
    Error "too many signups from this address; retry later"
  else (
    Hashtbl.replace table addr (start, count + 1);
    Ok ())

(* the anti-spam SEAM: the future gate (proof of work, invite codes)
   plugs in here - one function, one call site below.  Ok lets the
   signup through; Error is a 403 with the reason. *)
let signup_gate req =
  match
    signup_rate_check ~table:signup_buckets ~limit:(signup_rate_limit ())
      ~window:3600. ~now:(Unix.time ())
      (signup_client_addr req)
  with
  | Ok () -> Ok ()
  | Error why -> Error why

(* the signup core (everything after the env gate + the seam), as a
   (code, json) pair in direct position - the grant_mint_core shape, so
   tests drive it without Web.  Errors mirror j_err's {"error": ...}. *)
let signup_core pool ~name =
  let token = Tokens.random_token_hex () in
  Store.signup_identity pool ~name ~token ()
  >>= (function
        | Error (`Invalid_name e) ->
            return (400, `Assoc [ ("error", `String e) ])
        | Error (`Name_conflict e) ->
            return (409, `Assoc [ ("error", `String e) ])
        | Error `Exists ->
            return
              (409, `Assoc [ ("error", `String "identity name already exists") ])
        | Ok (i, _garden) ->
            return
              ( 201
              , `Assoc
                  [ ("id", `String i.Store.i_id)
                  ; ("name", `String i.Store.i_name)
                  ; ("is_admin", `Bool i.Store.i_is_admin)
                  ; ("token", `String token) ] ))

let post_signup pool req =
  if not (signup_enabled ()) then (j_err ~code:404 "signup is disabled")
  else
    match signup_gate req with
    | Error why -> (j_err ~code:403 why)
    | Ok () ->
        guard (fun () ->
            body_json req >>= function
            | Error msg -> (j_err msg)
            | Ok j -> (
                match get_string_opt j "name" with
                | None -> (j_err "missing \"name\"")
                | Some name ->
                    signup_core pool ~name >>= fun (code, j) -> (j_ok ~code j)))

(* token rotation (self-serve): any identity may rotate its OWN bearer
   token — credential hygiene, not a privilege (design 2026-10-09).
   Rotating ANOTHER identity's requires the admin gate, the same one
   as minting.  The new token is returned ONCE (only its sha256 is
   stored) and the previous token stops verifying immediately. *)
let post_identity_rotate pool auth req =
  let id = Web.param req "id" in
  if auth.auth_id <> id && not auth.auth_is_admin then
    (j_err ~code:403 "you may rotate only your own token")
  else
    let token = Tokens.random_token_hex () in
    Store.rotate_token pool ~identity_id:id ~token ()
    >>= (function
          | None -> (j_err ~code:404 "no such identity")
          | Some i ->
              Store.log_auth pool ~identity_id:i.Store.i_id ~kind:"bearer"
                ~success:true ()
              >>= fun () ->
              (j_ok
                 (`Assoc
                   [ ("id", `String i.Store.i_id)
                   ; ("name", `String i.Store.i_name)
                   ; ("is_admin", `Bool i.Store.i_is_admin)
                   ; ("token", `String token) ])))

let post_identity_password pool auth req =
  let id = String.trim (Web.param req "id") in
  if auth.auth_id <> id && not auth.auth_is_admin then
    (j_err ~code:403 "you may set a password only for yourself (or as admin)")
  else
    body_json req
    >>= function
    | Error msg -> j_err msg
    | Ok j -> (
        match get_string_opt j "password" with
        | Some pw when String.length (String.trim pw) >= 8 -> (
            Store.fetch_identity pool id
            >>= function
            | None -> j_err ~code:404 "no such identity"
            | Some i ->
                Store.set_password pool ~identity_id:i.Store.i_id
                  ~password:(String.trim pw)
                >>= fun () ->
                Store.log_auth pool ~identity_id:i.Store.i_id ~kind:"password"
                  ~success:true ()
                >>= fun () ->
                j_ok
                  (`Assoc
                    [ ("ok", `Bool true)
                    ; ("id", `String i.Store.i_id)
                    ; ("name", `String i.Store.i_name) ]))
        | _ -> j_err ~code:400 "password must be a string of at least 8 characters")


(* -- runner tokens (0016, todo/g2-parity-identities): the glochid
   issue-token precedent.  The OPERATOR (admin) issues a named,
   individually revocable Bearer for a runner to hold; the raw token
   leaves the process exactly once.  A live token authenticates at
   full bearer parity (authenticate); the identity's primary token is
   never shared with the runner. *)
let runner_token_json (t : Store.runner_token) : J.t =
  `Assoc
    [ ("id", `String t.Store.rt_id)
    ; ("name", `String t.Store.rt_name)
    ; ("created_at", `String t.Store.rt_created_at)
    ; ("last_used_at", opt_str t.Store.rt_last_used_at)
    ; ("revoked_at", opt_str t.Store.rt_revoked_at) ]

let post_identity_token pool auth req =
  let id = Web.param req "id" in
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      if not auth.auth_is_admin then
        (j_err ~code:403 "only admins issue runner tokens")
      else
        match get_string_opt j "name" with
        | None -> (j_err "missing \"name\"")
        | Some name -> (
            Store.fetch_identity pool id
            >>= function
            | None -> (j_err ~code:404 "unknown identity")
            | Some _ -> (
                Store.mint_runner_token pool ~identity_id:id ~name
                >>= fun (rt_id, token) ->
                j_ok ~code:201
                  (`Assoc
                     [ ("id", `String rt_id)
                     ; ("identity_id", `String id)
                     ; ("name", `String name)
                     ; ("token", `String token) ]))))

let get_identity_tokens pool auth req =
  let id = Web.param req "id" in
  if auth.auth_id <> id && not auth.auth_is_admin then
    (j_err ~code:403 "not this identity's token roster")
  else
    Store.list_runner_tokens pool ~identity_id:id
    >>= fun toks ->
    j_ok (`Assoc [ ("tokens", `List (List.map runner_token_json toks)) ])

let post_identity_token_revoke pool auth req =
  let id = Web.param req "id" in
  let tid = Web.param req "tid" in
  if auth.auth_id <> id && not auth.auth_is_admin then
    (j_err ~code:403 "not this identity's token roster")
  else
    Store.revoke_runner_token pool ~identity_id:id ~token_id:tid
    >>= function
    | false -> (j_err ~code:404 "no such live token")
    | true -> j_ok (`Assoc [ ("ok", `Bool true) ])
(* delegation-attenuation (grants.borg §delegation-attenuation): mint a
   narrower grant FROM an existing one.  Only the holder may attenuate
   (the store enforces holder + live lineage + proven narrowing); the
   derived row records minted_by (identity) and parent_grant (the
   narrowed capability).  prim defaults to the parent's; supply one
   only to narrow a "*" grant to a named prim. *)
let attenuate_grant pool auth req =
  let parent_id = Web.param req "id" in
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      let prim = get_string_opt j "prim" in
      let attenuation =
        (* same shapes as the mint: object inlined, "null" string
           admit-all, absent = the parent's own predicate *)
        match
          List.assoc_opt "args_attenuation"
            (match j with `Assoc kvs -> kvs | _ -> [])
        with
        | Some (`String s) -> Some s
        | Some v -> Some (J.to_string v)
        | None -> None
      in
      match (prim, grant_prefix_of_json j) with
      | Some p, _ when not (Prims.mintable p) ->
          (j_err (Printf.sprintf "unknown prim %S (\"*\" is the wildcard)" p))
      | _, Error e -> (j_err e)
      | prim, Ok path_prefix -> (
          Store.fetch_grant pool parent_id
          >>= (function
                | None -> (j_err ~code:404 "unknown grant id")
                | Some parent ->
                    let prim = Option.value prim ~default:parent.Store.g_prim in
                    let attenuation =
                      Option.value attenuation
                        ~default:parent.Store.g_args_attenuation
                    in
                    let opt_field k default =
                      match member_opt k j with
                      | None -> default
                      | Some `Null -> None
                      | Some (`String s) -> Some s
                      | Some _ -> default
                    in
                    let scope_schema =
                      opt_field "scope_schema" parent.Store.g_scope_schema
                    in
                    let scope_namespace =
                      opt_field "scope_namespace" parent.Store.g_scope_namespace
                    in
                    let scope_projection =
                      opt_field "scope_projection" parent.Store.g_scope_projection
                    in
                    Store.attenuate_grant pool ~parent_id ~prim
                      ~args_attenuation:attenuation ~path_prefix
                      ~scope_schema ~scope_namespace ~scope_projection
                      ~caller:auth.auth_id ()
                    >>= function
                    | `Ok g ->
                        (j_ok ~code:201
                           (`Assoc
                             [ ("grant", grant_json g)
                             ; ("parent_grant", `String parent_id) ]))
                    | `Unknown -> (j_err ~code:404 "unknown grant id")
                    | `Revoked ->
                        (j_err ~code:409 "grant (or its lineage) is revoked")
                    | `Wrong_caller ->
                        (j_err ~code:403 "grant belongs to another identity")
                      | `Not_narrower reason -> (j_err ~code:400 reason))))

(* grant detail + lineage (audit surface: "what was this narrowed from,
   what was narrowed from it") *)
let get_grant pool auth req =
  let id = Web.param req "id" in
  Store.fetch_grant pool id
  >>= (function
        | None -> (j_err ~code:404 "unknown grant id")
        | Some g ->
            (* lineage is the holder's business (or an admin's): the row
               itself is the capability, but its ancestry chain can name
               other identities' mints *)
            if g.Store.g_caller <> auth.auth_id && not auth.auth_is_admin then
              (j_err ~code:403 "grant belongs to another identity")
            else
              Store.grant_lineage pool id
              >>= fun lineage ->
              Store.grant_descendants pool id
              >>= fun descendants ->
              (j_ok
                 (`Assoc
                   [ ("grant", grant_json g)
                   ; ("lineage", `List (List.map grant_json lineage))
                   ; ( "descendants"
                     , `List (List.map grant_json descendants) ) ])))

(* GET /api/grants?limit=&author= — admin-only roster of the grants
   table (the JSON surface of the /grants page list).  ?author= scopes
   to one author identity (minted_by; pre-0003 rows fall back to the
   caller); ?limit= caps the page (default 100, max 1000).  The roster
   names every holder and author — not one identity's capability set —
   so it is an admin surface; per-row reads stay on /api/grants/:id. *)
let get_grants pool auth req =
  if not auth.auth_is_admin then
    (j_err ~code:403 "only an admin identity may list grants")
  else
    let author = Web.query req "author" in
    let limit =
      match Web.query req "limit" with
      | Some s -> (
          match int_of_string_opt s with
          | Some v when v > 0 && v <= 1000 -> v
          | _ -> 100)
      | None -> 100
    in
    Store.list_grants pool ~limit ~author ()
    >>= fun gs ->
    (j_ok (`Assoc [ ("grants", `List (List.map grant_json gs)) ]))

(* -- tree substrate (M10): JSON over the derived path index -----------

   These endpoints are the HOST surface of the substrate (bearer-authed
   like every /api/* route; the actor is the calling identity).  They
   journal every op into the tree_ops chain with NULL-value_hash rows
   for reads and failed writes, exactly like the prim boundary.
   /api/tree/log and /api/tree/state are the rewind surface: clients
   fold ops.

   AUTHORIZATION (todo/g1-allowlist-deny-all; owner decision 2026-10-15).
   Agent tree ops are deny-all with explicit grants: every get/put(cas)/
   list requires a live grant of the caller whose path_prefix covers the
   op's path - the same covering-grant floor as route publish/delete
   (routes.ml allowed; a NULL prefix covers everything) - and admins
   bypass.  Grants still gate the calculus boundary per grants.borg;
   this floors the host API too.  Denials are journaled op rows like
   every other answer. *)

let journal_tree_op pool ~actor ~op ~path ?value_hash ?prev_version ?version () =
  Store.op_append pool ~op ~path ~value_hash ~prev_version ~version ~actor
  >>= fun _ -> return ()

(* the g1 floor: admin bypass, else a live covering grant (routes.ml
   allowed).  Reads and writes gate the same way; a NULL-prefix grant
   covers everything. *)
let tree_allowed pool (auth : auth) path =
  if auth.auth_is_admin then return true
  else Store.has_covering_grant pool auth.auth_id path

(* a denied op is still an answer: journal it, then 403 like routes *)
let deny_tree pool (auth : auth) ~op ~path =
  journal_tree_op pool ~actor:auth.auth_id ~op ~path ()
  >>= fun () ->
  j_err ~code:403 (Printf.sprintf "no covering grant for %s" path)

let entry_json (e : Store.path_entry) : J.t =
  `Assoc
    [ ("path", `String e.Store.tp_path)
    ; ("value_hash", `String e.Store.tp_value_hash)
    ; ("version", `Int (Int64.to_int e.Store.tp_version))
    ; ("owner", `String e.Store.tp_owner)
    ; ("updated_at", opt_str e.Store.tp_updated_at) ]

let tree_op_json (o : Store.tree_op) : J.t =
  `Assoc
    [ ("seq", `Int (Int64.to_int o.Store.o_seq))
    ; ("path", `String o.Store.o_path)
    ; ("op", `String o.Store.o_op)
    ; ("value_hash", opt_str o.Store.o_value_hash)
    ; ("prev_version", (match o.Store.o_prev_version with Some v -> `Int (Int64.to_int v) | None -> `Null))
    ; ("version", (match o.Store.o_version with Some v -> `Int (Int64.to_int v) | None -> `Null))
    ; ("actor", `String o.Store.o_actor)
    ; ("ts", `Int (Int64.to_int o.Store.o_ts_unix))
    ; ("op_hash", `String o.Store.o_op_hash) ]

(* a pull window row: the op fields plus the TRUE global predecessor
   hash (Store.ops_window augments the row with it), so a peer can
   verify each row - and apply it - without the contiguous neighbours. *)
let window_row_json (r : Store.ops_window_row) : J.t =
  match tree_op_json r.Store.w_op with
  | `Assoc kvs -> `Assoc (kvs @ [ ("prev_hash", `String r.Store.w_prev_hash) ])
  | other -> other

let get_int64_query req k =
  match Web.query req k with
  | None -> Ok None
  | Some s -> (
      match Int64.of_string s with
      | v -> Ok (Some v)
      | exception _ -> Error (Printf.sprintf "%s must be an integer" k))

let post_tree_get pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      match get_string_opt j "path" with
      | None -> (j_err "missing \"path\"")
      | Some path -> (
          match Tree_prims.check_path "path" path with
          | Error e -> (j_err e)
          | Ok path -> (
            tree_allowed pool auth path
            >>= function
            | false -> deny_tree pool auth ~op:"get" ~path
            | true ->
              Store.path_get pool ~path
              >>= function
              | None ->
                  journal_tree_op pool ~actor:auth.auth_id ~op:"get" ~path ()
                  >>= fun () ->
                  (j_err ~code:404 (Printf.sprintf "no value at path %s" path))
              | Some entry -> (
                  Store.value_fetch pool entry.Store.tp_value_hash
                  >>= function
                  | None ->
                      (j_err ~code:500
                         ("stored value missing for hash "
                         ^ entry.Store.tp_value_hash))
                  | Some ternary ->
                      journal_tree_op pool ~actor:auth.auth_id ~op:"get" ~path ()
                      >>= fun () ->
                      (j_ok
                         (`Assoc
                           [ ("path", `String path)
                           ; ("value_ternary", `String ternary)
                           ; ("value_hash", `String entry.Store.tp_value_hash)
                           ; ( "version"
                             , `Int (Int64.to_int entry.Store.tp_version) )
                           ; ("owner", `String entry.Store.tp_owner) ]))))))

(* one substrate write through the store (unconditional or CAS), then
   the op row; the JSON answer is returned in direct position *)
let tree_put_write pool auth ~path ~hash ~expected_version ~expected_hash =
  match expected_version with
  | None ->
      Store.path_put pool ~path ~value_hash:hash ~owner:auth.auth_id
      >>= fun newv ->
      journal_tree_op pool ~actor:auth.auth_id ~op:"put" ~path ~value_hash:hash
        ?prev_version:(if newv = 1L then None else Some (Int64.pred newv))
        ~version:newv ()
      >>= fun () ->
      j_ok ~code:201
        (`Assoc
          [ ("path", `String path)
          ; ("version", `Int (Int64.to_int newv))
          ; ("value_hash", `String hash) ])
  | Some n ->
      Store.path_put_cas pool ~path ~value_hash:hash ~owner:auth.auth_id
        ~expected_version:(Some (Int64.of_int n)) ~expected_hash
      >>= (function
            | `Ok newv ->
                journal_tree_op pool ~actor:auth.auth_id ~op:"cas" ~path
                  ~value_hash:hash ~prev_version:(Int64.of_int n) ~version:newv ()
                >>= fun () ->
                j_ok ~code:201
                  (`Assoc
                    [ ("path", `String path)
                    ; ("version", `Int (Int64.to_int newv))
                    ; ("value_hash", `String hash) ])
            | `Conflict ->
                journal_tree_op pool ~actor:auth.auth_id ~op:"cas" ~path ()
                >>= fun () ->
                j_ok ~code:409
                  (`Assoc
                    [ ("error", `String "tree put conflict: version mismatch")
                    ; ("path", `String path) ])
            | `Absent ->
                journal_tree_op pool ~actor:auth.auth_id ~op:"cas" ~path ()
                >>= fun () ->
                j_err ~code:404 (Printf.sprintf "no value at path %s" path))

let post_tree_put pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      match (get_string_opt j "path", get_string_opt j "value_ternary") with
      | None, _ -> (j_err "missing \"path\"")
      | _, None -> (j_err "missing \"value_ternary\"")
      | Some path, Some value_ternary -> (
          if String.starts_with ~prefix:"policy/" path && not auth.auth_is_admin then
            j_err ~code:403 "policy/ is admin-only"
          else
          match Tree_prims.check_path "path" path with
          | Error e -> (j_err e)
          | Ok path -> (
              match parse_ternary value_ternary with
              | Error msg -> (j_err ("value_ternary: " ^ msg))
              | Ok value ->
                    tree_allowed pool auth path
                    >>= function
                    | false -> deny_tree pool auth ~op:"put" ~path
                    | true ->
                  if String.length value_ternary > Prims.payload_cap then
                    (j_err "value exceeds the journal payload cap")
                  else
                    let hash = Tuna.Hash.hex_of_tree value in
                    Store.value_put pool ~hash ~ternary:value_ternary
                    >>= fun () ->
                    tree_put_write pool auth ~path ~hash
                      ~expected_version:(get_int_opt j "expected_version")
                      ~expected_hash:(get_string_opt j "expected_hash"))))

let post_tree_list pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      let prefix = Option.value (get_string_opt j "prefix") ~default:"" in
      let limit = Option.value (get_int_opt j "limit") ~default:1000 in
      match Tree_prims.validate_prefix "prefix" prefix with
      | Some e -> (j_err e)
      | None -> (
            tree_allowed pool auth prefix
            >>= function
            | false -> deny_tree pool auth ~op:"list" ~path:prefix
            | true ->
          Store.path_list pool ~prefix ~limit ()
          >>= fun entries ->
          journal_tree_op pool ~actor:auth.auth_id ~op:"list" ~path:prefix ()
          >>= fun () ->
          (j_ok
             (`Assoc
               [ ( "entries"
                 , `List (List.map entry_json entries) ) ]))))

(* F3 (audit 10-28): ops_fold has no LIMIT, so the default tree-log
   window (0L .. Int64.max_int) folds the entire tree_ops table and
   JSON-encodes it - growth-linear.  The window is clamped server-side
   to this many rows; the un-prefixed window goes through ops_window,
   which takes a hard LIMIT.  Shape unchanged; older history pages by
   from_seq. *)
let log_row_cap = 1000L
let get_tree_log pool auth req =
  let prefix = Option.value (Web.query req "prefix") ~default:"" in
  (* same floor as its siblings: the fold's PREFIX is the path, so
     folding the whole log needs a capability no NULL row provides *)
  tree_allowed pool auth prefix
  >>= function
  | false -> deny_tree pool auth ~op:"log" ~path:prefix
  | true -> (
      (match (get_int64_query req "from_seq", get_int64_query req "to_seq") with
       | Error e, _ | _, Error e -> return (Error e)
       | Ok from_seq, Ok to_seq ->
           let from_seq = max 0L (Option.value from_seq ~default:0L) in
           let to_seq = Option.value to_seq ~default:Int64.max_int in
           (* F3: clamp the window span (see log_row_cap above). *)
           let to_seq =
             if Int64.sub to_seq from_seq < log_row_cap then to_seq
             else Int64.add from_seq (Int64.pred log_row_cap)
           in
           (match Web.query req "prefix" with
            | Some p -> Store.ops_fold pool ?prefix:(Some p) ~from_seq ~to_seq ()
            | None ->
                Store.ops_window pool ~from_seq
                  ~limit:(Int64.to_int log_row_cap)
                >>= fun rows ->
                return
                  (List.map
                     (fun (w : Store.ops_window_row) -> w.Store.w_op)
                     (List.filter
                        (fun (w : Store.ops_window_row) ->
                           w.Store.w_op.Store.o_seq <= to_seq)
                        rows)))
           >>= fun ops -> return (Ok ops))
      >>= function
      | Error e -> (j_err e)
      | Ok ops ->
          (j_ok (`Assoc [ ("ops", `List (List.map tree_op_json ops)) ])))

let post_ns_fork pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      let src = get_string_opt j "src" and dst = get_string_opt j "dst" in
      match (src, dst) with
      | None, _ | _, None -> (j_err "body needs \"src\" and \"dst\" prefixes")
      | Some src, Some dst -> (
          match
            ( Tree_prims.validate_path "src" src
            , Tree_prims.validate_path "dst" dst )
          with
          | Some e, _ | _, Some e -> (j_err e)
            | None, None -> (
                (* the API floor meets the run boundary: a namespace copy
                   needs covering grants on BOTH prefixes — src you may
                   read, dst you may fill.  Until 10-27 this route checked
                   none, so any authenticated identity could lift another
                   garden's slice into its own. *)
                tree_allowed pool auth src >>= fun src_ok ->
                (if src_ok then tree_allowed pool auth dst else return false)
                >>= fun dst_ok ->
                if src_ok && dst_ok then
                  Store.ns_fork pool ~src_prefix:src ~dst_prefix:dst
                    ~actor:auth.auth_id
                    >>= fun copied ->
                    (j_ok ~code:201
                       (`Assoc
                         [ ("src", `String src)
                         ; ("dst", `String dst)
                         ; ("copied", `Int copied) ]))
                else
                  deny_tree pool auth ~op:"ns-fork"
                      ~path:(if src_ok then dst else src))))

let get_tree_state pool auth req =
  let prefix = Option.value (Web.query req "prefix") ~default:"" in
  match Tree_prims.validate_prefix "prefix" prefix with
  | Some e -> (j_err e)
  | None -> (
      (* the rewind surface reads the substrate, so it answers to the same
         g1 floor with the REQUESTED PREFIX as the path: no covering grant
         means no fold, and a NULL row covers no prefix *) 
      tree_allowed pool auth prefix
      >>= function
      | false -> deny_tree pool auth ~op:"state" ~path:prefix
      | true -> (
          (match get_int64_query req "at_seq" with
           | Error e -> return (Error e)
           | Ok at_seq ->
               let at_seq = Option.value at_seq ~default:Int64.max_int in
               Rewind.state pool ~prefix ~at_seq
               >>= fun entries -> return (Ok (at_seq, entries)))
          >>= function
          | Error e -> (j_err e)
          | Ok (at_seq, entries) ->
              let e_json (e : Rewind.entry) =
                `Assoc
                  [ ("path", `String e.Rewind.path)
                  ; ("value_hash", `String e.Rewind.value_hash)
                  ; ("version", `Int (Int64.to_int e.Rewind.version)) ]
              in
              (j_ok
                 (`Assoc
                   [ ("prefix", `String prefix)
                   ; ("at_seq", `Int (Int64.to_int at_seq))
                   ; ("entries", `List (List.map e_json entries)) ]))))

(* -- byte values (M11): JSON over the byte value store ----------------

   Host surface of borg/byte-values.borg: bearer-authed like every
   /api/* route, op rows in the tree_ops chain exactly like the prim
   boundary (value-put / value-get; NULL-effect denial rows -
   acceptance 4).  Law 2: reads are hash-gated (any valid bearer
   identity; the hash is the capability), puts need one unrevoked grant,
   admins exempt.  Law 3: the payload cap answers 413 as a journaled
   denial, never a raised error. *)

let journal_value pool ~actor ~op ~path ?(value_hash = None) () =
  Store.op_append pool ~op ~path ~value_hash ~prev_version:None ~version:None
    ~actor
  >>= fun _ -> return ()

let put_allowed pool (auth : auth) =
  if auth.auth_is_admin then return true
  else Store.has_live_grant pool auth.auth_id

(* POST /api/value/put {"bytes_b64"|"ternary"} -> {hash, len, kind};
   dedup is a no-op re-put returning the same hash (byte-values.borg
   surface).  A bare tree value stores into tree_values without a path
   (the federation apply path needs the value present before it can
   create the destination index row).  Returns (code, json) so tests
   can exercise the core without Web. *)
let value_put_kind pool ~(auth : auth) ~kind : (int * J.t) =
  let len =
    match kind with `Bytes b -> String.length b | `Tree t -> String.length t
  in
  let cap = Store.value_max_bytes () in
  let denied code msg =
    journal_value pool ~actor:auth.auth_id ~op:"value-put" ~path:"" ()
    >>= fun () -> return (code, `Assoc [ ("error", `String msg) ])
  in
  if len > cap then
    denied 413
      (Printf.sprintf "payload of %d bytes exceeds the cap of %d" len cap)
  else
    put_allowed pool auth
    >>= function
    | false -> denied 403 "value/put: caller holds no unrevoked grant"
    | true -> (
        match kind with
        | `Bytes b ->
            let hash = Store.byte_hash b in
            Store.byte_value_put pool ~hash ~bytes:b
            >>= fun () ->
            journal_value pool ~actor:auth.auth_id ~op:"value-put" ~path:hash
              ~value_hash:(Some hash) ()
            >>= fun () ->
            return
              (201,
               `Assoc
                 [ ("hash", `String hash); ("len", `Int len)
                 ; ("kind", `String "bytes") ])
        | `Tree t ->
            let hash = Tuna.Hash.hex_of_trits t in
            Store.value_put pool ~hash ~ternary:t
            >>= fun () ->
            journal_value pool ~actor:auth.auth_id ~op:"value-put" ~path:hash
              ~value_hash:(Some hash) ()
            >>= fun () ->
            return
              (201,
               `Assoc
                 [ ("hash", `String hash); ("len", `Int len)
                 ; ("kind", `String "tree") ]))

let value_put_core pool ~(auth : auth) ~bytes : (int * J.t) =
  value_put_kind pool ~auth ~kind:(`Bytes bytes)

let post_value_put pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      match (get_string_opt j "bytes_b64", get_string_opt j "ternary") with
      | Some b64, _ -> (
          match Base64.decode b64 with
          | Error _ -> (j_err "bytes_b64 is not valid base64")
          | Ok bytes ->
              value_put_core pool ~auth ~bytes >>= fun (code, j) -> (j_ok ~code j))
      | None, Some ternary -> (
          match parse_ternary ternary with
          | Error m -> (j_err ("ternary: " ^ m))
          | Ok _ ->
              value_put_kind pool ~auth ~kind:(`Tree ternary)
              >>= fun (code, j) -> (j_ok ~code j))
      | None, None -> (j_err "missing \"bytes_b64\" or \"ternary\""))

(* GET /api/value/:hash[?kind=bytes|tree] -> payload + headers; kind
   pins the store (byte-values.borg law 1), absent from both is a 404
   journaled answer.  Returns (code, content_type, body, headers). *)
let value_get_core pool ~(auth : auth) ~hash ~kind =
  let hash = Tuna.Hash.normalize_hex hash in
  let answer code content_type body hdrs =
    journal_value pool ~actor:auth.auth_id ~op:"value-get" ~path:hash ()
    >>= fun () -> return (code, content_type, body, hdrs)
  in
  let denied code msg =
    answer code "application/json"
      (J.to_string (`Assoc [ ("error", `String msg) ]))
      []
  in
  match kind with
  | Some k when k <> "bytes" && k <> "tree" ->
      denied 400 "kind must be \"bytes\" or \"tree\""
  | _ -> (
      let fetch () =
        match kind with
        | Some "bytes" -> (
            Store.byte_value_fetch pool hash
            >>= (function
                  | Some b -> return (Some (Store.Bytes b))
                  | None -> return None))
        | Some "tree" -> (
            Store.value_fetch pool hash
            >>= (function
                  | Some t -> return (Some (Store.Tree t))
                  | None -> return None))
        | _ -> Store.probe_value pool hash
      in
      fetch () >>= function
      | None -> denied 404 ("no value with hash " ^ hash)
      | Some (Store.Bytes b) ->
          answer 200 "application/octet-stream" b
            [ ("X-Tuna-Hash", hash)
            ; ("X-Tuna-Kind", "bytes")
            ; ("X-Tuna-Length", string_of_int (String.length b)) ]
      | Some (Store.Tree ternary) ->
          answer 200 "text/plain; charset=us-ascii" ternary
            [ ("X-Tuna-Hash", hash)
            ; ("X-Tuna-Kind", "tree")
            ; ("X-Tuna-Length", string_of_int (String.length ternary)) ])

let get_value pool auth req =
  let hash = Web.param req "hash" in
  let kind = Web.query req "kind" in
  value_get_core pool ~auth ~hash ~kind
  >>= fun (code, content_type, body, hdrs) ->
  Web.respond ~code ~headers:(("Content-Type", content_type) :: hdrs) body

(* -- federation FED1 (borg/federation.borg): value exchange --------------

   GET /api/fed/value/:hash -> {"hash", "kind", "payload"}; kind bytes
   carries a base64 payload, tree carries the canonical ternary text (a
   program hash resolves as its own ternary - one address law).  The
   peer rehashes on receipt and trusts nothing but the hash; reads stay
   hash-gated (byte-values law 2), so no new authz model: any valid
   bearer identity may fetch, and per-peer identities (TUNA_FED_PEERS)
   attribute each fetch in the ops chain as op "fed-value".  Every
   answer, 404s included, is journaled like value-get. *)

(* 32 random bytes as hex (the same shape as bin/main.ml's root token) *)
(* token minting moved to server/lib/tokens.ml (shared with the
   stdlib seeder) *)

let fed_value_core pool ~(auth : auth) ~hash =
  let hash = Tuna.Hash.normalize_hex hash in
  let answer code j =
    journal_value pool ~actor:auth.auth_id ~op:"fed-value" ~path:hash ()
    >>= fun () -> return (code, J.to_string j)
  in
  let denied code msg = answer code (`Assoc [ ("error", `String msg) ]) in
  Store.value_fetch pool hash
  >>= (function
        | Some ternary ->
            answer 200
              (`Assoc
                [ ("hash", `String hash)
                ; ("kind", `String "tree")
                ; ("payload", `String ternary) ])
        | None -> (
            Store.byte_value_fetch pool hash
            >>= function
            | Some b ->
                answer 200
                  (`Assoc
                    [ ("hash", `String hash)
                    ; ("kind", `String "bytes")
                    ; ("payload", `String (Base64.encode_string b)) ])
            | None -> (
                Store.fetch_program pool hash
                >>= function
                | Some prog ->
                    answer 200
                      (`Assoc
                        [ ("hash", `String hash)
                        ; ("kind", `String "tree")
                        ; ("payload", `String prog.Store.p_ternary) ])
                | None -> denied 404 ("no value with hash " ^ hash))))

let get_fed_value pool auth req =
  fed_value_core pool ~auth ~hash:(Web.param req "hash")
  >>= fun (code, body) ->
  Web.respond ~code ~headers:[ ("Content-Type", "application/json") ] body

(* per-peer bearer identities (federation FED1): TUNA_FED_PEERS lists
   comma-separated peer names; each ABSENT name gets a generated token
   printed ONCE (the root bootstrap pattern - only a fresh credential
   prints).  Peer identities attribute fed traffic in the ops chain
   today and gate ns/<peer>/ prefixes in FED2.  Names are lowercase
   alnum + dashes, 1..64 chars; anything else is a hard boot error. *)

let fed_peer_name_ok name =
  String.length name > 0
  && String.length name <= 64
  && String.for_all
       (fun c ->
         (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '-')
       name

let fed_peer_token_env name =
  "TUNA_FED_PEER_TOKEN_"
  ^ String.uppercase_ascii (String.map (fun c -> if c = '-' then '_' else c) name)

let boot_fed_peers pool =
  let names =
    match Sys.getenv_opt "TUNA_FED_PEERS" with
    | None | Some "" -> []
    | Some csv ->
        List.filter (fun n -> n <> "")
          (List.map String.trim (String.split_on_char ',' csv))
  in
  let boot_one name =
    if not (fed_peer_name_ok name) then
      fail (Failure ("boot: invalid TUNA_FED_PEERS name " ^ name))
    else
      let env_name = fed_peer_token_env name in
      let supplied = Sys.getenv_opt env_name in
      Store.fetch_identity_by_name pool ("fed-peer-" ^ name)
      >>= function
      | Some _ ->
          (* an existing peer keeps its stored token; a supplied token is
             validated against it (the root re-boot discipline) so an
             operator cannot silently rotate a peer credential *)
          (match supplied with
           | None | Some "" -> return ()
           | Some tok -> (
               Store.verify_token pool tok
               >>= function
               | Some _ -> return ()
               | None ->
                   Web.log
                     "boot: %s supplied but peer %s already has a different \
                      token; keeping the stored one" env_name name;
                   return ()))
      | None -> (
          (* a supplied token (shared across instances) wins; otherwise
             generate and print one ONCE *)
          let token, generated =
            match supplied with
            | Some t when t <> "" -> (t, false)
            | _ -> (Tokens.random_token_hex (), true)
          in
          Store.bootstrap_identity pool ~is_admin:false
            ~name:("fed-peer-" ^ name) ~token ()
          >>= fun i ->
          if generated then (
            print_string (env_name ^ "=" ^ token ^ "\n");
            flush stdout);
          Web.log "boot: created fed peer identity %s (%s)" name i.Store.i_id;
          return ())
  in
  let rec go = function
    | [] -> return ()
    | n :: rest -> boot_one n >>= fun () -> go rest
  in
  go names

(* -- federation FED2 (borg/federation.borg): ops-chain sync --------------

   Pull: GET /api/fed/ops?prefix=&after_seq=&limit= returns op windows
   with their op_hash linkage verified (internal-linkage only for windows
   that do not start at seq 1; a seq-1 window anchors from genesis - the
   d7e0ae7 lesson).  Push: POST /api/fed/ops/apply accepts a verified
   window into a peer-scoped namespace ns/<peer>/... and re-derives the
   index by fold (Store.fed_apply).  Per-peer authz: the calling identity
   must be peer <name> writing ns/<name>/..., or an admin.  Conflict law
   v0: append-only, no merge - a re-apply mints a fresh version (shadow),
   divergence surfaces as two namespaces, never silently reconciled.
   Rejects are journaled, never absorbed. *)

let saturating_succ s = if s = Int64.max_int then s else Int64.succ s

(* parse one op row from the pull's JSON back into (Store.tree_op,
   prev_hash), so a puller can verify the window and apply it.  Missing
   fields are an error, never a silently-defaulted row. *)
let parse_tree_op_json (j : J.t) : (Store.tree_op * string, string) result =
  let str k = get_string_opt j k in
  let int64_opt k =
    match member_opt k j with
    | Some (`Int i) -> Some (Int64.of_int i)
    | _ -> None
  in
  match
    (str "path", str "op", str "actor", str "op_hash", str "prev_hash",
     int64_opt "seq")
  with
  | Some path, Some op, Some actor, Some op_hash, Some prev_hash, Some seq ->
      Ok
        ( { Store.o_seq = seq
          ; o_path = path
          ; o_op = op
          ; o_value_hash = str "value_hash"
          ; o_prev_version = int64_opt "prev_version"
          ; o_version = int64_opt "version"
          ; o_actor = actor
          ; o_ts_unix = Option.value (int64_opt "ts") ~default:0L
          ; o_op_hash = op_hash }
        , prev_hash )
  | _ ->
      Error
        "op row must carry seq (int), path, op, actor, op_hash, prev_hash"

(* the peer name if [auth_name] is a fed peer identity, else None *)
let fed_peer_of_name name =
  let pfx = "fed-peer-" in
  if String.length name > String.length pfx
     && String.sub name 0 (String.length pfx) = pfx
  then Some (String.sub name (String.length pfx) (String.length name - String.length pfx))
  else None

(* Pull a contiguous op window [after_seq+1 .. after_seq+limit].  Each
   row carries its TRUE global predecessor hash, so verification is
   per-row and prefix filtering is sound (a filtered subsequence has
   gaps but each row stays independently checkable).  An optional
   [prefix] only filters which verified rows are RETURNED; [last_seq]
   still advances over the global window, keeping after_seq
   contiguous. *)
let fed_ops_core pool ~(auth : auth) ~prefix ~after_seq ~limit =
  let limit = max 1 (min limit 5000) in
  let from_seq = saturating_succ (Int64.of_int after_seq) in
  Store.ops_window pool ~from_seq ~limit
  >>= fun rows ->
  Store.ops_head_seq pool
  >>= fun head ->
  let more = List.length rows >= limit in
  let chain = Store.verify_window_rows rows in
  let last_seq =
    match List.rev rows with
    | [] -> Int64.of_int after_seq
    | r :: _ -> r.Store.w_op.Store.o_seq
  in
  (* dictionary-visibility (borg/federation.borg dictionary-visibility):
     the ownership filter runs AFTER the window is read and after
     verify_window_rows, over the UNFILTERED window, so last_seq and
     more still count hidden rows and chain verification still catches
     a tampered hidden row.  A row naming a dictionary is served only
     to that identity, to admin, or once that identity's visibility is
     public; every other row is served exactly as FED2 serves it. *)
  Store.dict_visibility_public pool
  >>= fun public_dicts ->
  Store.is_admin pool auth.auth_id
  >>= fun caller_admin ->
  let names_dictionary r =
    match Store.dict_path_identity r.Store.w_op.Store.o_path with
    | None -> true
    | Some id ->
        caller_admin || id = auth.auth_name || id = auth.auth_id
        || List.mem id public_dicts
  in
  let keep r =
    (prefix = "" || Store.prefix_match prefix r.Store.w_op.Store.o_path)
    && names_dictionary r
  in
  let ops_json =
    List.map
      (fun (r : Store.ops_window_row) -> window_row_json r)
      (List.filter keep rows)
  in
  Store.op_append pool ~op:"fed-ops" ~path:prefix ~value_hash:None
    ~prev_version:None ~version:None ~actor:auth.auth_id
  >>= fun _ ->
  let code, extra =
    match chain with
    | `Ok -> (200, [ ("error", `Null) ])
    | `Bad msg ->
        (500, [ ("error", `String ("window chain broken: " ^ msg)) ])
  in
  return
    ( code
    , `Assoc
        ( [ ("ops", `List ops_json)
          ; ("head", `Int (Int64.to_int head))
          ; ("after_seq", `Int after_seq)
          ; ("last_seq", `Int (Int64.to_int last_seq))
          ; ("limit", `Int limit)
          ; ("more", `Bool more)
          ; ("verified", `Bool (chain = `Ok)) ]
        @ extra ) )

let fed_apply_core pool ~(auth : auth) (j : J.t) =
  let src = Option.value (get_string_opt j "src_prefix") ~default:"" in
  let dst = Option.value (get_string_opt j "dst_prefix") ~default:"" in
  let ops =
    match member_opt "ops" j with Some (`List l) -> l | _ -> []
  in
  let values =
    match member_opt "values" j with Some (`List l) -> l | _ -> []
  in
  let deny code msg =
    Store.op_append pool ~op:"fed-apply" ~path:dst ~value_hash:None
      ~prev_version:None ~version:None ~actor:auth.auth_id
    >>= fun _ -> return (code, `Assoc [ ("error", `String msg) ])
  in
  let parse_all () =
    List.fold_right
      (fun oj acc ->
        match acc with
        | Error _ -> acc
        | Ok acc -> (
            match parse_tree_op_json oj with
            | Error e -> Error e
            | Ok o -> Ok (o :: acc)))
      ops (Ok [])
  in
  if ops = [] then deny 400 "body needs a non-empty \"ops\" array"
  else if src = "" then deny 400 "src_prefix must be non-empty"
  else if dst = "" then deny 400 "dst_prefix must be non-empty"
  else
      (* a2 (todo/a2-fed-apply-cap): every check now runs BEFORE the
         value ingest, so a denied apply plants nothing in the store -
         the old order ingested inline values before the peer/ns
         authorization check, an un-capped byte-values law 3 bypass.
         The ingest shares value_put_kind's 413 value cap; the fed path
         itself stays deliberately grant-free (the peer trusts nothing
         but the rehash), so it cannot route through value_put_kind. *)
      let ingest_value v =
        match
          (get_string_opt v "hash", get_string_opt v "kind",
           get_string_opt v "payload")
        with
        | Some hash, Some "tree", Some payload -> (
            if String.length payload > Store.value_max_bytes () then
              return
                (Error
                   ( 413
                   , Printf.sprintf "value %s exceeds the value cap" hash ))
            else
              let hash = Tuna.Hash.normalize_hex hash in
              (match Tuna.Tpack.of_trits payload with
               | Error _ ->
                   return
                     (Error
                        ( 400
                        , Printf.sprintf "value %s is not canonical ternary" hash ))
               | Ok packed ->
                   let got = Tuna.Hash.hex_of_tpack packed in
                   if got <> hash then
                     return
                       (Error
                          ( 400
                          , Printf.sprintf "value %s does not rehash" hash ))
                   else
                     Store.value_put pool ~hash ~ternary:payload
                     >>= fun () -> return (Ok ())))
        | Some hash, Some "bytes", Some payload -> (
            if String.length payload > Store.value_max_bytes () then
              return
                (Error
                   ( 413
                   , Printf.sprintf "value %s exceeds the value cap" hash ))
            else
              match Base64.decode payload with
              | Error _ ->
                  return
                    (Error
                       ( 400
                       , Printf.sprintf
                           "value %s: payload is not base64" hash ))
              | Ok b ->
                  let got = Store.byte_hash b in
                  if got <> hash then
                    return
                      (Error
                         ( 400
                         , Printf.sprintf "value %s does not rehash" hash ))
                  else
                    Store.byte_value_put pool ~hash ~bytes:b
                    >>= fun () -> return (Ok ()))
        | _ ->
            return
              (Error
                 ( 400
                 , "each value needs hash, kind (tree|bytes) and payload" ))
      in
      let rec ingest = function
        | [] -> return (Ok ())
        | v :: rest -> (
            match v with
            | `Assoc _ -> (
                ingest_value v >>= function
                | Error e -> return (Error e)
                | Ok () -> ingest rest)
            | _ ->
                return (Error (400, "each value must be a JSON object")))
      in
      match
        (Tree_prims.validate_prefix "src_prefix" src
        , Tree_prims.validate_prefix "dst_prefix" dst)
      with
      | Some e, _ | _, Some e -> deny 400 e
      | None, None -> (
          let allowed =
            if auth.auth_is_admin then true
            else
              match fed_peer_of_name auth.auth_name with
              | Some peer ->
                  let ns = "ns/" ^ peer ^ "/" in
                  String.length dst >= String.length ns
                  && String.sub dst 0 (String.length ns) = ns
              | None -> false
          in
          if not allowed then
            deny 403
              (Printf.sprintf
                 "identity %s may not write destination %S (peers write \
                  only ns/<peer>/...)" auth.auth_name dst)
          else
            match parse_all () with
            | Error e -> deny 400 e
            | Ok parsed -> (
                let rows =
                  List.map
                    (fun (o, h) -> { Store.w_op = o; w_prev_hash = h })
                    parsed
                in
                match Store.verify_window_rows rows with
                | `Bad msg -> deny 400 ("window chain broken: " ^ msg)
                | `Ok ->
                    ingest values
                    >>= (function
                          | Error (code, e) -> deny code e
                          | Ok () ->
                              Store.fed_apply pool ~actor:auth.auth_id
                                ~dst_prefix:dst ~src_prefix:src parsed
              >>= fun result ->
              match result with
              | `Refused msg -> deny 400 msg
              | `Applied applied ->
                  let applied_json =
                    List.map
                      (fun (path, sseq, aseq, newv) ->
                        `Assoc
                          [ ("path", `String path)
                          ; ("source_seq", `Int (Int64.to_int sseq))
                          ; ("applied_seq", `Int (Int64.to_int aseq))
                          ; ("version", `Int (Int64.to_int newv)) ])
                      applied
                  in
                  let shadowed =
                    List.filter (fun (_, _, _, v) -> v <> 1L) applied
                  in
                  let shadowed_json =
                    List.map
                      (fun (path, sseq, _, v) ->
                        `Assoc
                          [ ("path", `String path)
                          ; ("source_seq", `Int (Int64.to_int sseq))
                          ; ("version", `Int (Int64.to_int v)) ])
                      shadowed
                  in
                  Store.op_append pool ~op:"fed-apply" ~path:dst
                    ~value_hash:None ~prev_version:None ~version:None
                    ~actor:auth.auth_id
                  >>= fun _ ->
                  return
                    ( 200
                    , `Assoc
                        [ ("ok", `Bool true)
                        ; ("src_prefix", `String src)
                        ; ("dst_prefix", `String dst)
                        ; ("applied", `List applied_json)
                        ; ("applied_count", `Int (List.length applied))
                        ; ("shadowed", `List shadowed_json) ] ))))

let get_fed_ops pool auth req =
  let prefix = Option.value (Web.query req "prefix") ~default:"" in
  let after_seq =
    match Web.query req "after_seq" with
    | None -> 0
    | Some s -> ( match int_of_string_opt s with Some v when v >= 0 -> v | _ -> 0)
  in
  let limit =
    match Web.query req "limit" with
    | None -> 1000
    | Some s -> ( match int_of_string_opt s with Some v -> v | None -> 1000)
  in
  guard (fun () ->
    (fed_ops_core pool ~auth ~prefix ~after_seq ~limit
     >>= fun (code, body) -> j_ok ~code body))


let post_fed_ops_apply pool auth req =
  body_json req
  >>= function
  | Error msg -> j_err msg
  | Ok j ->
      guard (fun () ->
    (fed_apply_core pool ~auth j >>= fun (code, body) -> j_ok ~code body))

(* -- Phase 4: Midden-native peer commit-window sync ------------------- *)

let csexp_doc_field bytes field_name =
  match Midden.Csexp.decode bytes with
  | Ok (Midden.Csexp.List pairs) ->
      List.find_map
        (function
          | Midden.Csexp.List [ Midden.Csexp.Atom k; Midden.Csexp.Atom v ]
            when String.equal k field_name -> Some v
          | _ -> None)
        pairs
  | _ -> None

let fed_midden_commits_core pool ~(auth : auth) ~namespace ~after_seq ~limit =
  Tuna_store.Tuna_schemas.ensure_all pool;
  let limit = max 1 (min limit 5000) in
  let m = Db.midden pool in
  match Midden_store.Store.commits_window m ~namespace ~after_seq ~limit () with
  | Error e ->
      return (500, `Assoc [ ("error", `String (Midden_store.Store.string_of_error e)) ])
  | Ok rows ->
      let more = List.length rows >= limit in
      let last_seq =
        match List.rev rows with
        | [] -> after_seq
        | r :: _ -> r.Midden_store.Store.commit.seq
      in
      Store.dict_visibility_public pool >>= fun public_dicts ->
      Store.is_admin pool auth.auth_id >>= fun caller_admin ->
      let can_see_id id =
        caller_admin || id = auth.auth_name || id = auth.auth_id
        || List.mem id public_dicts
      in
      let visible (r : Midden_store.Store.commit_window_row) =
        (* Default-deny for non-admins: only explicitly public or caller-owned
           federation schemas are exposed; private state (messages, retention
           policies, sessions, tree_compat, todos, cron tables) is admin-only. *)
        let c = r.commit in
        if caller_admin then true
        else
          match (c.schema, r.doc_bytes) with
          | Some sh, Some b when String.equal sh Tuna_store.Tuna_schemas.def_hash ->
              let id_name = Option.value (csexp_doc_field b "identity-name") ~default:"" in
              let id_id = Option.value (csexp_doc_field b "identity-id") ~default:"" in
              can_see_id id_name || can_see_id id_id
          | Some sh, None when String.equal sh Tuna_store.Tuna_schemas.def_hash ->
              can_see_id c.author
          | Some sh, Some _ when String.equal sh Tuna_store.Tuna_schemas.def_visibility_hash ->
              true
          | Some sh, Some b when String.equal sh Tuna_store.Tuna_schemas.op_audit_hash -> (
              match Option.bind (csexp_doc_field b "path") Store.dict_path_identity with
              | None -> true
              | Some id -> can_see_id id)
          | Some sh, Some _ when String.equal sh Tuna_store.Tuna_schemas.claim_hash ->
              true
          | None, _ -> can_see_id c.author
          | _ -> false
      in
      let opt_s = function Some s -> `String s | None -> `Null in
      let opt_b64 = function
        | Some b -> `String (Base64.encode_string b)
        | None -> `Null
      in
      let commits_json =
        List.filter visible rows
        |> List.map (fun (r : Midden_store.Store.commit_window_row) ->
               let c = r.commit in
               `Assoc
                 [ ("seq", `Int c.seq);
                   ("entity", `String c.entity);
                   ("prev", opt_s c.prev);
                   ("head", opt_s c.head);
                   ("schema", opt_s c.schema);
                   ("author", `String c.author);
                   ("actor", opt_s c.actor);
                   ("reason", opt_s c.reason);
                   ("tx", `String c.tx);
                   ("at", `String c.at);
                   ("chain", `String c.chain);
                   ("prev_chain", opt_s r.prev_chain);
                   ("schema_b64", opt_b64 r.schema_bytes);
                   ("doc_b64", opt_b64 r.doc_bytes) ])
      in
      return
        ( 200,
          `Assoc
            [ ("namespace", `String namespace);
              ("after_seq", `Int after_seq);
              ("last_seq", `Int last_seq);
              ("limit", `Int limit);
              ("more", `Bool more);
              ("commits", `List commits_json) ] )

let get_fed_midden_commits pool auth req =
  let namespace = Option.value (Web.query req "namespace") ~default:"local" in
  let after_seq =
    match Web.query req "after_seq" with
    | Some s -> (match int_of_string_opt s with Some v when v >= 0 -> v | _ -> 0)
    | None -> 0
  in
  let limit =
    match Web.query req "limit" with
    | Some s -> (match int_of_string_opt s with Some v -> v | None -> 1000)
    | None -> 1000
  in
  guard (fun () ->
      fed_midden_commits_core pool ~auth ~namespace ~after_seq ~limit
      >>= fun (code, body) -> j_ok ~code body)

let fed_midden_apply_core pool ~(auth : auth) (j : J.t) =
  Tuna_store.Tuna_schemas.ensure_all pool;
  let peer = Option.value (get_string_opt j "peer") ~default:"" in
  let commits_list =
    match member_opt "commits" j with Some (`List l) -> l | _ -> []
  in
  if not (fed_peer_name_ok peer) then
    return (400, `Assoc [ ("error", `String "invalid peer name") ])
  else
    let allowed =
      auth.auth_is_admin
      ||
      match fed_peer_of_name auth.auth_name with
      | Some p -> String.equal p peer
      | None -> false
    in
    if not allowed then
      return
        ( 403,
          `Assoc
            [ ("error",
               `String
                 (Printf.sprintf "identity %s may not write Midden namespace ns/%s"
                    auth.auth_name peer)) ] )
    else
      let cap = Store.value_max_bytes () in
      let decode_opt_b64 label j k =
        match get_string_opt j k with
        | None -> Ok None
        | Some b64 -> (
            if String.length b64 > cap * 2 then
              Error (413, Printf.sprintf "%s exceeds value cap" label)
            else
              match Base64.decode b64 with
              | Error _ -> Error (400, label ^ " is not valid base64")
              | Ok b when String.length b > cap ->
                  Error (413, Printf.sprintf "%s exceeds value cap" label)
              | Ok b -> Ok (Some b))
      in
      let parse_commit cj =
        let int_opt k =
          match member_opt k cj with Some (`Int n) -> Some n | _ -> None
        in
        match
          ( int_opt "seq",
            get_string_opt cj "entity",
            get_string_opt cj "author",
            get_string_opt cj "tx",
            get_string_opt cj "at",
            get_string_opt cj "chain" )
        with
        | Some seq, Some entity, Some author, Some tx, Some at, Some chain -> (
            match decode_opt_b64 "schema_b64" cj "schema_b64" with
            | Error e -> Error e
            | Ok schema_bytes -> (
                match decode_opt_b64 "doc_b64" cj "doc_b64" with
                | Error e -> Error e
                | Ok doc_bytes ->
                    let commit : Midden.Log_commits.t =
                      { seq;
                        entity;
                        prev = get_string_opt cj "prev";
                        head = get_string_opt cj "head";
                        schema = get_string_opt cj "schema";
                        author;
                        actor = get_string_opt cj "actor";
                        reason = get_string_opt cj "reason";
                        tx;
                        at;
                        chain }
                    in
                    Ok
                      { Midden_store.Store.commit;
                        prev_chain = get_string_opt cj "prev_chain";
                        schema_bytes;
                        doc_bytes }))
        | _ ->
            Error
              ( 400,
                "commit requires seq, entity, author, tx, at, chain" )
      in
      let rec parse_all acc = function
        | [] -> Ok (List.rev acc)
        | cj :: rest -> (
            match parse_commit cj with
            | Error e -> Error e
            | Ok r -> parse_all (r :: acc) rest)
      in
      match parse_all [] commits_list with
      | Error (code, msg) -> return (code, `Assoc [ ("error", `String msg) ])
      | Ok rows -> (
          let m = Db.midden pool in
          match Midden_store.Store.apply_peer_window m ~peer rows with
          | Error e ->
              return
                ( 400,
                  `Assoc
                    [ ("error", `String (Midden_store.Store.string_of_error e)) ] )
          | Ok applied ->
              return
                ( 200,
                  `Assoc
                    [ ("ok", `Bool true);
                      ("namespace", `String ("ns/" ^ peer));
                      ("applied", `Int applied) ] ))

let post_fed_midden_apply pool auth req =
  body_json req >>= function
  | Error msg -> j_err msg
  | Ok j ->
      guard (fun () ->
          fed_midden_apply_core pool ~auth j >>= fun (code, body) ->
          j_ok ~code body)


(* -- routes (M11): the routing table as data ---------------------------

   /api/route/* manage route/<site-path> records (routes.borg surface);
   publish/delete enforce the covering-grant rule with admin bypass,
   and every answer - including denials - lands in the tree_ops chain.
   Dispatch itself mounts as the LAST catch-all in the router below,
   after Pages, /api/*, /health, /login, /logout and /static (law 2:
   static wins, always). *)

let post_route_put pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      match (get_string_opt j "path", member_opt "record" j) with
      | None, _ -> (j_err "missing \"path\"")
      | _, None -> (j_err "missing \"record\"")
      | Some path, Some record ->
          guard (fun () ->
    (Routes.publish pool ~caller_id:auth.auth_id
               ~caller_admin:auth.auth_is_admin ~site_path:path ~record
               ~expected_version:(get_int_opt j "expected_version")
             >>= fun (code, j) -> j_ok ~code j))
)

let post_route_delete pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      match get_string_opt j "path" with
      | None -> (j_err "missing \"path\"")
      | Some path ->
          guard (fun () ->
    (Routes.delete pool ~caller_id:auth.auth_id
               ~caller_admin:auth.auth_is_admin ~site_path:path
               ~expected_version:(get_int_opt j "expected_version")
             >>= fun (code, j) -> j_ok ~code j))
)

let get_route_get pool auth req =
  let path = Option.value (Web.query req "path") ~default:"" in
  guard (fun () ->
    (Routes.get pool ~actor:auth.auth_id ~site_path:path
     >>= fun (code, j) -> j_ok ~code j))


let get_route_list pool auth req =
  let prefix = Option.value (Web.query req "prefix") ~default:"" in
  guard (fun () ->
    (Routes.list pool ~actor:auth.auth_id ~prefix
     >>= fun (code, j) -> j_ok ~code j))


(* the route-dispatch boundary: adapt a Routes.response to HTTP.  The
   request context reaches program routes as one JSON string-tree input
   {method, path, query, body_hash, actor}; anonymous runs are
   attributed to the service identity (root), authenticated invokers to
   their identity (law 3). *)
let dispatch_route pool req =
  Web.body req >>= fun body ->
  let target = Web.target req in
  let path_part, query =
    match String.index_opt target '?' with
    | Some i ->
        ( String.sub target 0 i
        , Some (String.sub target (i + 1) (String.length target - i - 1)) )
    | None -> (target, None)
  in
  let site_path =
    if String.length path_part > 0 && path_part.[0] = '/' then
      String.sub path_part 1 (String.length path_part - 1)
    else path_part
  in
  let meth = Web.method_to_string (Web.method_ req) in
  authenticate pool req >>= fun auth ->
  if Layout.is_private () && Option.is_none auth then
    Web.text ~code:404 "not found"
  else
    Store.fetch_identity_by_name pool "root" >>= fun service ->
    (match service with
     | None -> (j_err ~code:500 "service identity missing (root)")
     | Some d ->
         guard (fun () ->
      (Routes.dispatch pool ~service:d.Store.i_id ~meth ~site_path ~query
              ~body ~actor:(Option.map (fun a -> a.auth_id) auth)
            >>= fun r ->
            Web.respond ~code:r.Routes.code
              ~headers:(("Content-Type", r.Routes.content_type) :: r.Routes.headers)
              r.Routes.body)))
(* POST /api/runs/:id/gc — retention GC (journal.retention-gc): delete
   the run's journal rows behind the cited tombstone.  Verifiers report
   GONE for this run afterwards, never VERIFIED.  Body: {"policy": str}. *)
let gc_run pool auth req =
  let id = Web.param req "id" in
  body_json req >>= function
  | Error msg ->  (j_err msg)
  | Ok j -> (
      let policy = match get_string_opt j "policy" with Some p -> p | None -> "" in
      if policy = "" then (j_err "gc requires a cited retention \"policy\"")
      else
        Store.resolve_run_id pool id
        >>= (function
              | None -> j_err ~code:404 "unknown run id"
                | Some id -> (
                    Store.fetch_run pool id
                    >>= function
                    | None -> (j_err ~code:500 "gc lost the run row")
                    | Some r when not (run_visible auth r) ->
                        (j_err ~code:404 "unknown run id")
                    | Some _ ->
                        Store.gc_journal pool ~run_id:id ~policy ()
                        >>= (function
                              | None -> (j_err ~code:500 "gc lost the run row")
                              | Some r -> (j_ok ~code:200 (run_json r))))))

(* -- retention policy knob (journal/retention-gc) --------------------

   Retention is a PER-IDENTITY policy, and it is OFF until an admin
   writes a row: no row or enabled=false collects nothing, and there is
   no timer in this process - a sweep is an explicit admin call (a cron
   entry may make it), so a mistake is a refused or dry call, never a
   surprise delete.  The admin routes answer 403 to a non-admin BEFORE
   the :identity is resolved, so they leak no existence.  Dry run is the
   default: a missing dry_run measures, and only an explicit false
   collects - through the existing single-transaction tombstone path. *)

let retention_policy_json (pol : Store.retention_policy) : J.t =
  `Assoc
    [ ("identity", `String pol.Store.rp_identity)
    ; ("name", `String pol.Store.rp_name)
    ; ("keep_days", `Int pol.Store.rp_keep_days)
    ; ("keep_failures", `Bool pol.Store.rp_keep_failures)
    ; ("enabled", `Bool pol.Store.rp_enabled)
    ; ("updated_at", `String pol.Store.rp_updated_at) ]

(* PUT /api/admin/retention/:identity — write the policy row.  keep_days
   must be > 0; a non-admin learns nothing about the identity. *)
let put_retention_policy pool auth req =
  if not auth.auth_is_admin then
    (j_err ~code:403 "admin only: retention policy is an operator knob")
  else
    let id = Web.param req "identity" in
    body_json req >>= function
    | Error msg -> (j_err msg)
    | Ok j -> (
        match get_int_opt j "keep_days" with
        | None -> (j_err "missing \"keep_days\"")
        | Some keep_days ->
            if keep_days <= 0 then (j_err "\"keep_days\" must be > 0")
            else
              let keep_failures =
                Option.value (get_bool_opt j "keep_failures") ~default:true
              in
              let enabled =
                Option.value (get_bool_opt j "enabled") ~default:false
              in
              Store.fetch_identity pool id
              >>= (function
                    | None -> (j_err ~code:404 "unknown identity")
                    | Some i -> (
                        Store.put_retention_policy pool ~identity:i.Store.i_id
                          ~keep_days ~keep_failures ~enabled
                          ~updated_by:auth.auth_id ()
                        >>= fun pol ->
                        (j_ok
                           (`Assoc
                             [ ("policy", retention_policy_json pol) ])))))

(* GET /api/admin/retention — every policy row (the operator's roster) *)
let get_retention_policies pool auth _req =
  if not auth.auth_is_admin then
    (j_err ~code:403 "admin only: retention policy is an operator knob")
  else
    Store.list_retention_policies pool ()
    >>= fun pols ->
    (j_ok
       (`Assoc
         [ ("policies", `List (List.map retention_policy_json pols))
         ; ("count", `Int (List.length pols)) ]))

(* GET /api/retention — the caller's OWN row, or {"policy": null}: read-
   ing your own retention is not a privilege, writing it is *)
let get_retention_policy pool auth _req =
  Store.fetch_retention_policy pool ~identity:auth.auth_id
  >>= fun pol ->
  (j_ok
     (`Assoc
       [ ( "policy"
         , match pol with
           | None -> `Null
           | Some p -> retention_policy_json p ) ]))

let retention_sweep_json (r : Store.retention_sweep) : J.t =
  `Assoc
    [ ("identity", `String r.Store.rs_name)
    ; ("policy", `String r.Store.rs_policy)
    ; ("eligible", `Int r.Store.rs_eligible)
    ; ("collected", `Int r.Store.rs_collected)
    ; ("run_ids", `List (List.map (fun s -> `String s) r.Store.rs_run_ids)) ]

(* POST /api/admin/retention/sweep — dry by default; only an explicit
   dry_run=false collects, and each collection rides gc_journal's single
   transaction so the tombstone cites the policy in force. *)
let post_retention_sweep pool auth req =
  if not auth.auth_is_admin then
    (j_err ~code:403 "admin only: retention policy is an operator knob")
  else
    body_json req >>= function
    | Error msg -> (j_err msg)
    | Ok j ->
        let dry_run = Option.value (get_bool_opt j "dry_run") ~default:true in
        Store.sweep_retention pool ~dry_run () >>= fun rows ->
        let collected =
          List.fold_left (fun n r -> n + r.Store.rs_collected) 0 rows
        in
        (j_ok
           (`Assoc
             [ ("dry_run", `Bool dry_run)
             ; ("collected", `Int collected)
             ; ("swept", `List (List.map retention_sweep_json rows)) ]))

(* -- /api/defs/usage (def-usage census) ------------------------------

   The vocabulary census: which dictionary defs do the town's programs
   compile against, how often, and by how many callers.  Aggregates the
   resolved_defs tables the compiler threads into each program row's
   ir JSON (parse-time resolution - the def usage is compile
   adoption).  Counts are public to any authenticated identity; the
   per-caller detail stays in the run rows where F3 already pins it.
   defined_by lists every identity defining the name - shadowing is
   legal, so the reader minds resolution order (lambda > identity dict
   > sabralib > builtin). *)
let defs_usage pool _auth _req =
  Store.list_programs pool ~limit:1000 ()
  >>= fun progs ->
  Store.defs_registry pool
  >>= fun registry ->
  let acc = Hashtbl.create 32 in
  List.iter
    (fun (p : Store.program) ->
      match p.Store.p_ir with
      | None -> ()
      | Some ir_s -> (
          match J.from_string ir_s with
          | `Assoc fields -> (
              match List.assoc_opt "resolved_defs" fields with
              | Some (`List defs) ->
                  List.iter
                    (fun d ->
                      match d with
                      | `Assoc [ ("name", `String n); ("count", `Int c) ] ->
                          let progs, occ, callers =
                            match Hashtbl.find_opt acc n with
                            | Some v -> v
                            | None -> (0, 0, Hashtbl.create 8)
                          in
                          (match p.Store.p_created_by with
                           | Some cb -> Hashtbl.replace callers cb ()
                           | None -> ());
                          Hashtbl.replace acc n (progs + 1, occ + c, callers)
                      | _ -> ())
                    defs
              | _ -> ())
          | _ -> ()
          | exception _ -> ()))
    progs
  >>= fun () ->
  let rows =
    Hashtbl.fold
      (fun name (progs, occ, callers) acc2 ->
        let cs = Hashtbl.fold (fun c _ a -> c :: a) callers [] in
        let defined_by =
          List.filter_map
            (fun (n, owner) -> if n = name then Some owner else None)
            registry
        in
        (occ, name, progs, List.length cs, defined_by) :: acc2)
      acc []
  in
  let rows =
    List.sort
      (fun (oa, na, _, _, _) (ob, nb, _, _, _) ->
        if oa <> ob then ob - oa else compare na nb)
      rows
  in
  let rows =
    List.map
      (fun (occ, name, progs, callers, defined_by) ->
        `Assoc
          [ ("name", `String name)
          ; ( "defined_by"
            , `List (List.map (fun o -> `String o) defined_by) )
          ; ("programs", `Int progs)
          ; ("occurrences", `Int occ)
          ; ("callers", `Int callers) ])
      rows
  in
  j_ok (`Assoc [ ("defs", `List rows) ])

(* -- addressing (migration 0019, todo/c3208d48) ----------------------

   The public message log.  A write carries to, text (and optional
   kind/re) and is signed by the posting KEY: a payload carrying
   "from" is refused, not ignored, so an agent cannot be talked into
   spoofing.  Reads need no key - the log is public, the same rule as
   the board - and the inbox cursor is server-side, so a restarted
   consumer neither replays nor drops a row. *)

let message_json (m : Store.message) : J.t =
  `Assoc
    [ ("seq", `Int (Int64.to_int m.Store.msg_seq))
    ; ("from", `String m.Store.msg_sender)
    ; ("to", `String m.Store.msg_recipient)
    ; ("kind", `String m.Store.msg_kind)
    ; ("re", opt_str m.Store.msg_re)
    ; ("body", `String m.Store.msg_body)
    ; ("hash", `String m.Store.msg_hash)
    ; ("ts", `String m.Store.msg_created_at) ]

let int_query req key =
  match Web.query req key with
  | None -> None
  | Some s -> ( try Some (Int64.of_string (String.trim s)) with _ -> None)

let message_limit req =
  match int_query req "limit" with
  | Some n when n > 0L && n <= 500L -> Int64.to_int n
  | _ -> 100

let messages_json msgs =
  `Assoc
    [ ("messages", `List (List.map message_json msgs))
    ; ("count", `Int (List.length msgs)) ]

let post_msg pool auth req =
  guard (fun () ->
      body_json req >>= function
      | Error msg -> (j_err msg)
      | Ok j -> (
          match get_string_opt j "from" with
          | Some _ ->
              (j_err
                 "no \"from\" field: a message is signed by the key that \
                  posts it")
          | None -> (
              match (get_string_opt j "to", get_string_opt j "text") with
              | None, _ -> (j_err "missing \"to\"")
              | _, None -> (j_err "missing \"text\"")
              | Some to_, Some text -> (
                  let to_ = Store.normalize_name to_ in
                  match Store.check_name_charset to_ with
                  | Error e -> (j_err ~code:400 e)
                  | Ok () ->
                      let kind =
                        match get_string_opt j "kind" with
                        | Some k when String.trim k <> "" -> String.trim k
                        | _ -> "note"
                      in
                      let re = get_string_opt j "re" in
                      Store.send_message pool ~sender:auth.auth_name
                        ~recipient:to_ ~kind ?re ~body:text ()
                      >>= fun m -> (j_ok ~code:201 (message_json m))))))

let get_messages pool req =
  guard (fun () ->
      let recipient = Option.map Store.normalize_name (Web.query req "to") in
      let after = Option.value (int_query req "since") ~default:0L in
      Store.list_messages pool ?recipient ~after ~limit:(message_limit req) ()
      >>= fun msgs -> (j_ok (messages_json msgs)))

let get_inbox pool req =
  guard (fun () ->
      let inbox = Store.normalize_name (Web.param req "name") in
      match Store.check_name_charset inbox with
      | Error e -> (j_err ~code:400 e)
      | Ok () -> (
          match int_query req "since" with
          | Some since ->
              Store.list_messages pool ~recipient:inbox ~after:since
                ~limit:(message_limit req) ()
              >>= fun msgs ->
              let next =
                List.fold_left
                  (fun acc (m : Store.message) ->
                    if m.Store.msg_seq > acc then m.Store.msg_seq else acc)
                  since msgs
              in
              (j_ok
                 (`Assoc
                   [ ("inbox", `String inbox)
                   ; ("since", `Int (Int64.to_int since))
                   ; ("cursor", `Int (Int64.to_int next))
                   ; ("messages", `List (List.map message_json msgs)) ]))
          | None ->
              Store.inbox_poll pool ~inbox ~limit:(message_limit req) ()
              >>= fun (msgs, cursor) ->
              (j_ok
                 (`Assoc
                   [ ("inbox", `String inbox)
                   ; ("cursor", `Int (Int64.to_int cursor))
                   ; ("messages", `List (List.map message_json msgs)) ]))))

let get_inbox_status pool req =
  guard (fun () ->
      let inbox = Store.normalize_name (Web.param req "name") in
      match Store.check_name_charset inbox with
      | Error e -> (j_err ~code:400 e)
      | Ok () ->
          Store.inbox_status pool ~inbox
          >>= fun (cursor, last_poll_at, pending, head) ->
          (j_ok
             (`Assoc
               [ ("inbox", `String inbox)
               ; ("cursor", `Int (Int64.to_int cursor))
               ; ("last_poll_at", opt_str last_poll_at)
               ; ("pending", `Int (Int64.to_int pending))
               ; ("head", `Int (Int64.to_int head)) ])))

(* -- cron telemetry ingest (migration 0018-cron-runs.sql, sundial T1) --

   The central cron record is write-only from a box's side and keyed by
   the bearer's identity: a payload naming another box is refused WHOLE
   before a row is written (a compromised box forges rows about itself
   and nothing else).  Re-posting a batch upserts on (box, run_id), so
   the shipper's blind retry is a no-op that only refreshes
   received_at.  There is NO dispatch endpoint - central never names a
   command for a box to run. *)

let cron_detail_json s =
  match J.from_string s with j -> j | exception Yojson.Json_error _ -> `Null

let cron_run_json (r : Store.cron_run) : J.t =
  `Assoc
    [ ("box", `String r.Store.cr_box)
    ; ("run_id", `String r.Store.cr_run_id)
    ; ("job", opt_str r.Store.cr_job)
    ; ("verdict", opt_str r.Store.cr_verdict)
    ; ("started_at", opt_str r.Store.cr_started_at)
    ; ("ended_at", opt_str r.Store.cr_ended_at)
    ; ("detail", cron_detail_json r.Store.cr_detail)
    ; ("received_at", `String r.Store.cr_received_at) ]

let cron_job_json (j : Store.cron_job) : J.t =
  `Assoc
    [ ("box", `String j.Store.cj_box)
    ; ("job", `String j.Store.cj_job)
    ; ("schedule", opt_str j.Store.cj_schedule)
    ; ("enabled", `Bool j.Store.cj_enabled)
    ; ("detail", cron_detail_json j.Store.cj_detail)
    ; ("updated_at", `String j.Store.cj_updated_at) ]

let cron_heartbeat_json (h : Store.cron_heartbeat) : J.t =
  `Assoc
    [ ("box", `String h.Store.ch_box)
    ; ("name", `String h.Store.ch_name)
    ; ("last_seen", `String h.Store.ch_last_seen)
    ; ("detail", cron_detail_json h.Store.ch_detail) ]

(* a non-empty string field, trimmed; empty is absent *)
let cron_field j k =
  match get_string_opt j k with
  | Some s when String.trim s <> "" -> Some (String.trim s)
  | _ -> None

let cron_detail_of j =
  match member_opt "detail" j with
  | None | Some `Null -> "{}"
  | Some d -> J.to_string d

(* the payload's box must EQUAL the bearer's identity: absent means the
   bearer's own box, anything else refuses the whole batch *)
let cron_payload_box auth j =
  match get_string_opt j "box" with
  | None -> Ok auth.auth_name
  | Some b ->
      let b = Store.normalize_name b in
      if String.equal b (Store.normalize_name auth.auth_name) then Ok b
      else
        Error
          (Printf.sprintf
             "refused: box %S is not the caller's identity (%s)" b
             auth.auth_name)

let cron_collect f xs =
  List.fold_left
    (fun acc x ->
      match acc with
      | Error _ -> acc
      | Ok l -> ( match f x with Ok v -> Ok (v :: l) | Error e -> Error e))
    (Ok []) xs

let cron_run_in_of_json j : (Store.cron_run_in, string) result =
  match cron_field j "run_id" with
  | None -> Error "missing \"run_id\""
  | Some run_id ->
      Ok
        { Store.ci_run_id = run_id
        ; ci_job = cron_field j "job"
        ; ci_verdict = cron_field j "verdict"
        ; ci_started_at = cron_field j "started_at"
        ; ci_ended_at = cron_field j "ended_at"
        ; ci_detail = cron_detail_of j }

let post_cron_runs pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      match cron_payload_box auth j with
      | Error msg -> (j_err ~code:400 msg)
      | Ok box -> (
          let items = match j with `List l -> l | _ -> get_list j "runs" in
          match cron_collect cron_run_in_of_json items with
          | Error msg -> (j_err ~code:400 msg)
          | Ok [] -> (j_err ~code:400 "empty batch: no runs")
          | Ok runs ->
              Store.ingest_cron_runs pool ~box ~runs:(List.rev runs)
              >>= fun rows ->
              (j_ok
                 (`Assoc
                   [ ("box", `String box)
                   ; ("count", `Int (List.length rows))
                   ; ("runs", `List (List.map cron_run_json rows)) ]))))

(* the box's schedule snapshot, replaced whole: a removed job stops
   existing.  Write-only for the same reason as the runs. *)
let post_cron_jobs pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      match cron_payload_box auth j with
      | Error msg -> (j_err ~code:400 msg)
      | Ok box -> (
          let parse_job one : (string * string option * bool * string, string) result =
            match cron_field one "job" with
            | None -> Error "missing \"job\""
            | Some job ->
                Ok
                  ( job
                  , cron_field one "schedule"
                  , (match get_bool_opt one "enabled" with
                    | Some b -> b
                    | None -> true)
                  , cron_detail_of one )
          in
          match cron_collect parse_job (get_list j "jobs") with
          | Error msg -> (j_err ~code:400 msg)
          | Ok jobs ->
              Store.replace_cron_jobs pool ~box ~jobs:(List.rev jobs)
              >>= fun rows ->
              (j_ok
                 (`Assoc
                   [ ("box", `String box)
                   ; ("count", `Int (List.length rows))
                   ; ("jobs", `List (List.map cron_job_json rows)) ]))))

let post_cron_heartbeat pool auth req =
  body_json req >>= function
  | Error msg -> (j_err msg)
  | Ok j -> (
      match cron_payload_box auth j with
      | Error msg -> (j_err ~code:400 msg)
      | Ok box ->
          let name =
            match cron_field j "name" with Some n -> n | None -> ""
          in
          Store.put_cron_heartbeat pool ~box ~name ~detail:(cron_detail_of j) ()
          >>= fun h -> (j_ok ~code:201 (cron_heartbeat_json h)))

(* reads page by box/job/since/verdict.  A non-admin caller is confined
   to its own box, exactly like the run law (a1). *)
let cron_read_box auth req =
  if auth.auth_is_admin then
    Option.map Store.normalize_name (Web.query req "box")
  else Some (Store.normalize_name auth.auth_name)

let cron_query_value req k =
  match Web.query req k with
  | Some s when String.trim s <> "" -> Some (String.trim s)
  | _ -> None

let get_cron_runs pool auth req =
  let box = cron_read_box auth req in
  let job = cron_query_value req "job" in
  let since = cron_query_value req "since" in
  let verdict = cron_query_value req "verdict" in
  let limit = message_limit req in
  let offset =
    match int_query req "offset" with
    | Some n when n >= 0L -> Int64.to_int n
    | _ -> 0
  in
  Store.list_cron_runs pool ?box ?job ?since ?verdict ~limit ~offset ()
  >>= fun rows ->
  Store.count_cron_runs pool ?box ?job ?since ?verdict ()
  >>= fun total ->
  (j_ok
     (`Assoc
       [ ("runs", `List (List.map cron_run_json rows))
       ; ("count", `Int (List.length rows))
       ; ("total", `Int (Int64.to_int total))
       ; ("limit", `Int limit)
       ; ("offset", `Int offset) ]))

let get_cron_jobs pool auth req =
  let box = cron_read_box auth req in
  Store.list_cron_jobs pool ?box () >>= fun rows ->
  (j_ok
     (`Assoc
       [ ("jobs", `List (List.map cron_job_json rows))
       ; ("count", `Int (List.length rows)) ]))

let get_cron_heartbeats pool auth req =
  let box = cron_read_box auth req in
  Store.list_cron_heartbeats pool ?box () >>= fun rows ->
  (j_ok
     (`Assoc
       [ ("heartbeats", `List (List.map cron_heartbeat_json rows))
       ; ("count", `Int (List.length rows)) ]))

(* -- router / server ------------------------------------------------- *)

(* route list, mounted alongside the M8 page routes by bin/main.ml *)
let api_routes pool =
  [ Web.post "/api/programs" (with_auth pool (post_program pool))
    ; Web.get "/api/programs/:hash" (with_auth pool (get_program pool))
    ; Web.get "/api/whoami" (with_auth pool (whoami pool))
    ; Web.get "/api/defs/usage" (with_auth pool (defs_usage pool))
    ; Web.post "/api/programs/:hash/patch"
        (with_auth pool (patch_program pool))
    ; Web.post "/api/runs" (with_auth pool (post_run pool))
    ; Web.post "/api/tool/run" (with_auth pool (post_tool_run pool))
    ; Web.get "/api/runs" (with_auth pool (list_runs pool))
    ; Web.get "/api/runs/verify" (with_auth pool (verify_sweep pool))
    ; Web.get "/api/runs/:id/trace" (with_auth pool (get_run_trace pool))
    ; Web.get "/api/runs/:id/deriv" (with_auth pool (get_deriv pool))
    ; Web.get "/api/runs/:id" (with_auth pool (get_run pool))
    ; Web.post "/api/runs/:id/gc" (with_auth pool (gc_run pool))
    ; Web.post "/api/runs/:id/live-replay"
        (with_auth pool (live_replay_run pool))
    ; Web.get "/api/journals/:run_id" (with_auth pool (get_journal pool))
    ; Web.post "/api/journals/:run_id/fork"
        (with_auth pool (fork_journal pool))
      ; Web.post "/api/grants" (with_auth pool (post_grant pool))
      ; Web.get "/api/grants" (with_auth pool (get_grants pool))
      ; Web.post "/api/identities" (with_auth pool (post_identity pool))
      ; Web.get "/api/identities" (with_auth pool (get_identities pool))
      ; Web.post "/api/signup" (post_signup pool)
      ; Web.post "/api/identities/:id/rotate"
          (with_auth pool (post_identity_rotate pool))
      ; Web.post "/api/identities/:id/password"
          (with_auth pool (post_identity_password pool))
      ; Web.post "/api/identities/:id/tokens"
          (with_auth pool (post_identity_token pool))
      ; Web.get "/api/identities/:id/tokens"
          (with_auth pool (get_identity_tokens pool))
      ; Web.post "/api/identities/:id/tokens/:tid/revoke"
          (with_auth pool (post_identity_token_revoke pool))
      ; Web.post "/api/grants/:id/attenuate" (with_auth pool (attenuate_grant pool))
      ; Web.get "/api/grants/:id" (with_auth pool (get_grant pool))
      ; Web.post "/api/grants/:id/revoke" (with_auth pool (revoke_grant pool))
      ; Web.post "/api/repl" (with_auth pool (post_repl pool))
      ; Web.post "/api/tree/get" (with_auth pool (post_tree_get pool))
      ; Web.post "/api/tree/put" (with_auth pool (post_tree_put pool))
      ; Web.post "/api/tree/list" (with_auth pool (post_tree_list pool))
      ; Web.get "/api/tree/log" (with_auth pool (get_tree_log pool))
      ; Web.get "/api/tree/state" (with_auth pool (get_tree_state pool))
      ; Web.post "/api/ns/fork" (with_auth pool (post_ns_fork pool))
      ; Web.post "/api/value/put" (with_auth pool (post_value_put pool))
      ; Web.get "/api/value/:hash" (with_auth pool (get_value pool))
      ; Web.get "/api/fed/value/:hash" (with_auth pool (get_fed_value pool))
      ; Web.get "/api/fed/ops" (with_auth pool (get_fed_ops pool))
      ; Web.post "/api/fed/ops/apply" (with_auth pool (post_fed_ops_apply pool))
      ; Web.get "/api/fed/midden/commits"
          (with_auth pool (get_fed_midden_commits pool))
      ; Web.post "/api/fed/midden/apply"
          (with_auth pool (post_fed_midden_apply pool))
      ; Web.post "/api/route/put" (with_auth pool (post_route_put pool))
      ; Web.post "/api/route/delete" (with_auth pool (post_route_delete pool))
      ; Web.get "/api/route/get" (with_auth pool (get_route_get pool))
        ; Web.get "/api/route/list" (with_auth pool (get_route_list pool))
        ; Web.post "/api/msg" (with_auth pool (post_msg pool))
        ; Web.get "/api/messages" (fun req ->
            if Layout.is_private () then with_auth pool (fun _auth r -> get_messages pool r) req
            else get_messages pool req)
        ; Web.get "/api/inbox/:name/status" (fun req ->
            if Layout.is_private () then with_auth pool (fun _auth r -> get_inbox_status pool r) req
            else get_inbox_status pool req)
        ; Web.get "/api/inbox/:name" (fun req ->
            if Layout.is_private () then with_auth pool (fun _auth r -> get_inbox pool r) req
            else get_inbox pool req)
        ; Web.post "/api/cron/runs" (with_auth pool (post_cron_runs pool))
        ; Web.get "/api/cron/runs" (with_auth pool (get_cron_runs pool))
        ; Web.post "/api/cron/jobs" (with_auth pool (post_cron_jobs pool))
        ; Web.get "/api/cron/jobs" (with_auth pool (get_cron_jobs pool))
        ; Web.post "/api/cron/heartbeat"
            (with_auth pool (post_cron_heartbeat pool))
        ; Web.get "/api/cron/heartbeats"
            (with_auth pool (get_cron_heartbeats pool))
        ; Web.get "/api/admin/retention"
            (with_auth pool (get_retention_policies pool))
        ; Web.put "/api/admin/retention/:identity"
            (with_auth pool (put_retention_policy pool))
        ; Web.post "/api/admin/retention/sweep"
            (with_auth pool (post_retention_sweep pool))
        ; Web.get "/api/retention" (with_auth pool (get_retention_policy pool))
        (* Midden M2 evaluator & schema/projection/claim surfaces *)
        ; Web.get "/api/midden/schemas" (with_auth pool (fun _ _ ->
            Midden_eval.list_schemas pool >>= fun (code, j) -> j_ok ~code j))
        ; Web.post "/api/midden/schemas" (with_auth pool (fun auth req ->
            if not auth.auth_is_admin then j_err ~code:403 "admin only"
            else
              body_json req >>= function
              | Error msg -> j_err msg
              | Ok j -> (
                  match get_string_opt j "form" with
                  | None -> j_err "missing \"form\""
                  | Some form_str ->
                      Midden_eval.register_schema pool ~form_str
                      >>= fun (code, out) -> j_ok ~code out)))
        ; Web.post "/api/midden/projections" (with_auth pool (fun auth req ->
            if not auth.auth_is_admin then j_err ~code:403 "admin only"
            else
              body_json req >>= function
              | Error msg -> j_err msg
              | Ok j -> (
                  match get_string_opt j "form" with
                  | None -> j_err "missing \"form\""
                  | Some form_str ->
                      Midden_eval.define_projection pool ~form_str
                      >>= fun (code, out) -> j_ok ~code out)))
        ; Web.post "/api/midden/verify/well-formed" (with_auth pool (fun auth req ->
            if not auth.auth_is_admin then j_err ~code:403 "admin only"
            else
              body_json req >>= function
              | Error msg -> j_err msg
              | Ok j -> (
                  match get_string_opt j "schema_hash" with
                  | None -> j_err "missing \"schema_hash\""
                  | Some schema_hash ->
                      Midden_eval.verify_well_formed pool ~caller:auth.auth_id
                        ~author:auth.auth_name ~schema_hash
                      >>= fun (code, out) -> j_ok ~code out)))
        ; Web.post "/api/midden/verify/lens-total" (with_auth pool (fun auth req ->
            if not auth.auth_is_admin then j_err ~code:403 "admin only"
            else
              body_json req >>= function
              | Error msg -> j_err msg
              | Ok j -> (
                  match (get_string_opt j "from_hash", get_string_opt j "to_hash") with
                  | Some from_hash, Some to_hash ->
                      Midden_eval.verify_lens_total pool ~caller:auth.auth_id
                        ~author:auth.auth_name ~from_hash ~to_hash
                      >>= fun (code, out) -> j_ok ~code out
                  | _ -> j_err "missing \"from_hash\" or \"to_hash\"")))
        ; Web.post "/api/midden/verify/projection" (with_auth pool (fun auth req ->
            if not auth.auth_is_admin then j_err ~code:403 "admin only"
            else
              body_json req >>= function
              | Error msg -> j_err msg
              | Ok j -> (
                  match get_string_opt j "projection" with
                  | None -> j_err "missing \"projection\""
                  | Some projection_name ->
                      Midden_eval.verify_projection pool ~caller:auth.auth_id
                        ~author:auth.auth_name ~projection_name
                      >>= fun (code, out) -> j_ok ~code out)))
        ; Web.get "/api/midden/claims" (with_auth pool (fun _ req ->
            let kind = Web.query req "kind" in
            Midden_eval.list_claims pool ?kind () >>= fun (code, out) -> j_ok ~code out))
        (* notes chapter (borg/notes.borg): agent JSON parity over the same
           Midden-backed Sabra programs driving /notes *)
        ; Web.get "/api/notes" (with_auth pool (fun auth req ->
            Notes.api_list pool ~caller_id:auth.auth_id req
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/notes" (with_auth pool (fun auth req ->
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j -> (
                match get_string_opt j "slug" with
                | None -> j_err "missing \"slug\""
                | Some slug ->
                    Notes.api_put pool ~caller_id:auth.auth_id
                      ~caller_name:auth.auth_name ~slug j
                    >>= fun (code, out) -> j_ok ~code out)))
        ; Web.post "/api/notes/capture" (with_auth pool (fun auth req ->
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Notes.api_capture pool ~caller_id:auth.auth_id
                  ~caller_name:auth.auth_name j
                >>= fun (code, out) -> j_ok ~code out))
        ; Web.get "/api/notes/:slug" (with_auth pool (fun auth req ->
            let slug = Web.param req "slug" in
            Notes.api_get pool ~caller_id:auth.auth_id ~slug
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.put "/api/notes/:slug" (with_auth pool (fun auth req ->
            let slug = Web.param req "slug" in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Notes.api_put pool ~caller_id:auth.auth_id
                  ~caller_name:auth.auth_name ~slug j
                >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/notes/:slug/delete" (with_auth pool (fun auth req ->
            let slug = Web.param req "slug" in
            Notes.api_delete pool ~caller_id:auth.auth_id ~slug
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/notes/:slug/op" (with_auth pool (fun auth req ->
            let slug = Web.param req "slug" in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Notes.api_op pool ~caller_id:auth.auth_id
                  ~caller_name:auth.auth_name ~slug j
                >>= fun (code, out) -> j_ok ~code out))
        (* native Tree-Calculus proof workbench + visibility/member permissions *)
        ; Web.get "/api/proofs" (with_auth pool (fun auth _req ->
            let user : Store.identity =
              { i_id = auth.auth_id; i_name = auth.auth_name; i_token_hash = ""; i_is_admin = auth.auth_is_admin }
            in
            Proofs.api_list pool ~user >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/proofs/verify" (with_auth pool (fun _auth req ->
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j -> Proofs.api_verify j >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/proofs" (with_auth pool (fun auth req ->
            let user : Store.identity =
              { i_id = auth.auth_id; i_name = auth.auth_name; i_token_hash = ""; i_is_admin = auth.auth_is_admin }
            in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j -> (
                match get_string_opt j "slug" with
                | None -> j_err "missing \"slug\""
                | Some slug ->
                    Proofs.api_put pool ~user ~slug j
                    >>= fun (code, out) -> j_ok ~code out)))
        ; Web.get "/api/proofs/:slug" (with_auth pool (fun auth req ->
            let user : Store.identity =
              { i_id = auth.auth_id; i_name = auth.auth_name; i_token_hash = ""; i_is_admin = auth.auth_is_admin }
            in
            let slug = Web.param req "slug" in
            Proofs.api_get pool ~user ~slug >>= fun (code, out) -> j_ok ~code out))
        ; Web.put "/api/proofs/:slug" (with_auth pool (fun auth req ->
            let user : Store.identity =
              { i_id = auth.auth_id; i_name = auth.auth_name; i_token_hash = ""; i_is_admin = auth.auth_is_admin }
            in
            let slug = Web.param req "slug" in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Proofs.api_put pool ~user ~slug j
                >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/proofs/:slug/permissions" (with_auth pool (fun auth req ->
            let user : Store.identity =
              { i_id = auth.auth_id; i_name = auth.auth_name; i_token_hash = ""; i_is_admin = auth.auth_is_admin }
            in
            let slug = Web.param req "slug" in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Proofs.api_permissions pool ~user ~slug j
                >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/proofs/:slug/fork" (with_auth pool (fun auth req ->
            let user : Store.identity =
              { i_id = auth.auth_id; i_name = auth.auth_name; i_token_hash = ""; i_is_admin = auth.auth_is_admin }
            in
            let slug = Web.param req "slug" in
            body_json req >>= function
            | Error _ ->
                Proofs.api_fork pool ~user ~slug (`Assoc [])
                >>= fun (code, out) -> j_ok ~code out
            | Ok j ->
                Proofs.api_fork pool ~user ~slug j
                >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/proofs/:slug/delete" (with_auth pool (fun auth req ->
            let user : Store.identity =
              { i_id = auth.auth_id; i_name = auth.auth_name; i_token_hash = ""; i_is_admin = auth.auth_is_admin }
            in
            let slug = Web.param req "slug" in
            Proofs.api_delete pool ~user ~slug
            >>= fun (code, out) -> j_ok ~code out))
        (* coverage board (Midden jurisdiction tracker): agent JSON parity *)
        ; Web.get "/api/coverage" (with_auth pool (fun auth req ->
            Coverage.api_list pool ~caller_id:auth.auth_id req
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.get "/api/coverage/:jid" (with_auth pool (fun auth req ->
            let jid = Web.param req "jid" in
            Coverage.api_get pool ~caller_id:auth.auth_id ~jid
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.put "/api/coverage/:jid" (with_auth pool (fun auth req ->
            let jid = Web.param req "jid" in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Coverage.api_put pool ~caller_id:auth.auth_id
                  ~caller_name:auth.auth_name ~jid j
                >>= fun (code, out) -> j_ok ~code out))
        (* feedback board (Bugs -> Factory, Feature Requests -> RFC review) *)
        ; Web.get "/api/feedback" (with_auth pool (fun auth req ->
            Feedback.api_list pool ~caller_id:auth.auth_id req
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/feedback" (with_auth pool (fun auth req ->
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Feedback.api_create pool ~caller_id:auth.auth_id
                  ~caller_name:auth.auth_name j
                >>= fun (code, out) -> j_ok ~code out))
        ; Web.get "/api/feedback/:fid" (with_auth pool (fun auth req ->
            let fid = Web.param req "fid" in
            Feedback.api_get pool ~caller_id:auth.auth_id ~fid
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/feedback/:fid/status" (with_auth pool (fun auth req ->
            let fid = Web.param req "fid" in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Feedback.api_status pool ~caller_id:auth.auth_id ~fid j
                >>= fun (code, out) -> j_ok ~code out))
        (* live-edits (Midden-backed hot-overrides + staged repo patches) *)
        ; Web.get "/api/live-edits" (with_auth pool (fun _auth _req ->
            Live_edits.api_list pool
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/live-edits" (with_auth pool (fun auth req ->
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Live_edits.api_put pool ~caller_id:auth.auth_id
                  ~caller_name:auth.auth_name ~is_admin:auth.auth_is_admin j
                >>= fun (code, out) -> j_ok ~code out))
        ; Web.get "/api/live-edits/export" (with_auth pool (fun _auth _req ->
            Live_edits.api_export pool
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.get "/api/live-edits/:slug" (with_auth pool (fun _auth req ->
            let slug = Web.param req "slug" in
            Live_edits.api_get pool ~slug
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/live-edits/:slug/restore" (with_auth pool (fun auth req ->
            let slug = Web.param req "slug" in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Live_edits.api_restore pool ~caller_id:auth.auth_id
                  ~caller_name:auth.auth_name ~is_admin:auth.auth_is_admin ~slug j
                >>= fun (code, out) -> j_ok ~code out))
        (* in-app assistant policy (admin-only write, authenticated read) *)
        ; Web.get "/api/assistant/policy" (with_auth pool (fun _auth _req ->
            Assistant.api_get_policy pool
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.put "/api/assistant/policy" (with_auth pool (fun auth req ->
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Assistant.api_put_policy pool ~is_admin:auth.auth_is_admin
                  ~caller_name:auth.auth_name j
                >>= fun (code, out) -> j_ok ~code out))
        (* generic declarative pipeline rim (/api/pipes/:pipeline) *)
        ; Web.get "/api/pipes" (with_auth pool (fun auth _req ->
            Pipes.api_list_pipelines pool ~caller_id:auth.auth_id
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.get "/api/pipes/:pipeline" (with_auth pool (fun auth req ->
            let pipeline = Web.param req "pipeline" in
            Pipes.api_list pool ~caller_id:auth.auth_id ~pipeline req
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.get "/api/pipes/:pipeline/:item_id" (with_auth pool (fun auth req ->
            let pipeline = Web.param req "pipeline" in
            let item_id = Web.param req "item_id" in
            Pipes.api_get pool ~caller_id:auth.auth_id ~pipeline ~item_id
            >>= fun (code, out) -> j_ok ~code out))
        ; Web.put "/api/pipes/:pipeline/:item_id" (with_auth pool (fun auth req ->
            let pipeline = Web.param req "pipeline" in
            let item_id = Web.param req "item_id" in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Pipes.api_put pool ~caller_id:auth.auth_id
                  ~caller_name:auth.auth_name ~pipeline ~item_id j
                >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/pipes/:pipeline/:item_id/verdict" (with_auth pool (fun auth req ->
            let pipeline = Web.param req "pipeline" in
            let item_id = Web.param req "item_id" in
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Pipes.api_verdict pool ~caller_id:auth.auth_id
                  ~caller_name:auth.auth_name ~pipeline ~item_id j
                >>= fun (code, out) -> j_ok ~code out))
        (* geo / PostGIS spatial projection (CAS GeoJSON + ST_Contains) *)
        ; Web.get "/api/geo/status" (with_auth pool (fun _auth req ->
            Geo.json_status pool req >>= fun (code, out) -> j_ok ~code out))
        ; Web.get "/api/geo/features" (with_auth pool (fun _auth req ->
            Geo.json_features pool req >>= fun (code, out) -> j_ok ~code out))
        ; Web.get "/api/geo/contains" (with_auth pool (fun _auth req ->
            Geo.json_contains pool req >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/geo/import" (with_auth pool (fun _auth req ->
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Geo.json_import pool j >>= fun (code, out) -> j_ok ~code out))
        (* universal ? ask / Midden provenance drawer *)
        ; Web.get "/api/ask/context" (with_auth pool (fun _auth req ->
            Ask.json_context pool req >>= fun (code, out) -> j_ok ~code out))
        ; Web.post "/api/ask/query" (with_auth pool (fun _auth req ->
            body_json req >>= function
            | Error msg -> j_err msg
            | Ok j ->
                Ask.json_query pool j >>= fun (code, out) -> j_ok ~code out)) ]

(* the public artifact directory (pp-slice T3): scripts/deploy/build-public.sh
   writes src.tgz here at boot/refresh; absent file is a plain 404 *)
let public_dir () =
  match Sys.getenv_opt "TUNA_PUBLIC_DIR" with
  | Some d when String.trim d <> "" -> String.trim d
  | _ -> "/tmp/tuna-pp-public"

(* assemble the full router: health + JSON API + human pages + static *)
let router ?(static_dir = "server/static") pool =
  Web.router
    (Web.get "/health" (health pool)
    :: Web.get "/src.tgz" (fun req ->
         if Layout.is_private () || not (Layout.env_truthy "TUNA_ENABLE_SRC_TGZ")
         then Web.text ~code:404 "not found"
         else Web.from_filesystem (public_dir ()) "src.tgz" req)
    :: api_routes pool
    @ Pages.open_routes pool
    @ Pages.routes pool
    @ [ Web.get "/static/**" (Web.static static_dir) ]
    @ [ Web.any "/**" (dispatch_route pool) ])

(* Boot + serve under an ambient Eio context (the eio mainloop lives in
   bin/main.ml).  Direct style throughout: no Lwt_main, no promise. *)
let serve ~env ~sw ~port ~bootstrap_token =
  Web.log "boot: access mode = %s"
    (if Layout.is_public () then "public (TUNA_PUBLIC=1)" else "private (default)");
  (* oidc sign-in (0018): the outbound HTTPS client needs the boot net *)
  Chatgpt.boot ~net:(Eio.Stdenv.net env :> [ `Generic ] Eio.Net.ty Eio.Std.r);
  let cfg = Db.config_from_env () in
  Tuna_store.Pgx_eio.with_ctx (Tuna_store.Pgx_eio.Ctx.of_stdenv ~sw env) @@ fun () ->
  let pool = Db.init cfg in
  Tuna_store.Tuna_schemas.ensure_all pool;
  let _boot =
    Store.fetch_identity_by_name pool "root"
    |> function
    | Some root -> (
        match Store.verify_token pool bootstrap_token with
        | Some r when r.Store.i_id = root.Store.i_id -> pool
        | _ ->
            failwith
              "root identity already exists: boot requires its original \
               token in TUNA_BOOTSTRAP_TOKEN")
    | None ->
        print_string ("TUNA_BOOTSTRAP_TOKEN=" ^ bootstrap_token ^ "\n");
        flush stdout;
        let root =
          Store.bootstrap_identity pool ~name:"root" ~token:bootstrap_token ()
        in
        Web.log "boot: created root identity %s" root.Store.i_id;
        pool
  in
  (* accounts tier (pp-slice): TUNA_BOOTSTRAP_PASSWORD ensures root's
     password credential each boot — the PP_BOOTSTRAP analog, but with
     NO insecure default: unset means root signs in by its bearer token
     (the login page's token form); set means password logins work for
     root.  Setting it again with a new value rotates the password. *)
  (match Sys.getenv_opt "TUNA_BOOTSTRAP_PASSWORD" with
   | Some pw when String.trim pw <> "" -> (
       match Store.fetch_identity_by_name pool "root" with
       | Some root ->
           Store.set_password pool ~identity_id:root.Store.i_id
             ~password:(String.trim pw)
       | None -> ())
   | _ -> ());
  boot_fed_peers pool;
  (* defs-as-ops migration (borg/local.borg l5-defs-as-ops): every
     repl_dict row the op log does not carry yet becomes a put op at its
     dict path, so history starts at the switch-over and the effective
     dictionary is unchanged.  Idempotent: a name the fold already holds
     is left alone. *)
  Store.dict_backfill pool;
  (* sabra stdlib v1 (borg/stdlib.borg): seed the sabralib dictionary
     by replaying every def record through the ordinary def round.
     Additive, skip-if-exists; each entry lands journaled +
     attributed. *)
  Stdlib_seed.boot pool
    ~execute:(fun ~caller ~command ->
      match
        Repl_cmd.execute pool ~caller ~command ~inputs:[] ~grant_ids:[]
          ~fuel:1_000_000 ~size_cap:1_000_000
          ~compile_deadline:(Run.compile_deadline_now ()) ()
      with
      | Ok _ -> Ok ()
      | Error (code, msg) -> Error (Printf.sprintf "%d: %s" code msg))
    ();
  (* board chapter (borg/board.borg): seed the four member programs as
     ordinary def rounds under the board identity - after the stdlib so
     dictionary resolution sees the v0.1/v0.2/v0.3 vocabulary.  Same
     execute callback, so each program lands journaled + attributed;
     re-defs only when the embedded source changed. *)
  Board_seed.boot pool
    ~execute:(fun ~caller ~command ->
      match
        Repl_cmd.execute pool ~caller ~command ~inputs:[] ~grant_ids:[]
          ~fuel:1_000_000 ~size_cap:1_000_000
          ~compile_deadline:(Run.compile_deadline_now ()) ()
      with
      | Ok _ -> Ok ()
      | Error (code, msg) -> Error (Printf.sprintf "%d: %s" code msg))
    ();
  (* notes chapter (borg/notes.borg): seed the seven notes-* Sabra programs
     under the dedicated `notes` identity, matching Board_seed. *)
  Notes_seed.boot pool
    ~execute:(fun ~caller ~command ->
      match
        Repl_cmd.execute pool ~caller ~command ~inputs:[] ~grant_ids:[]
          ~fuel:1_000_000 ~size_cap:1_000_000
          ~compile_deadline:(Run.compile_deadline_now ()) ()
      with
      | Ok _ -> Ok ()
      | Error (code, msg) -> Error (Printf.sprintf "%d: %s" code msg))
    ();
  Coverage_seed.boot pool
    ~execute:(fun ~caller ~command ->
      match
        Repl_cmd.execute pool ~caller ~command ~inputs:[] ~grant_ids:[]
          ~fuel:1_000_000 ~size_cap:1_000_000
          ~compile_deadline:(Run.compile_deadline_now ()) ()
      with
      | Ok _ -> Ok ()
      | Error (code, msg) -> Error (Printf.sprintf "%d: %s" code msg))
    ();
  Feedback_seed.boot pool
    ~execute:(fun ~caller ~command ->
      match
        Repl_cmd.execute pool ~caller ~command ~inputs:[] ~grant_ids:[]
          ~fuel:1_000_000 ~size_cap:1_000_000
          ~compile_deadline:(Run.compile_deadline_now ()) ()
      with
      | Ok _ -> Ok ()
      | Error (code, msg) -> Error (Printf.sprintf "%d: %s" code msg))
    ();
  Pipe_seed.boot pool
    ~execute:(fun ~caller ~command ->
      match
        Repl_cmd.execute pool ~caller ~command ~inputs:[] ~grant_ids:[]
          ~fuel:1_000_000 ~size_cap:1_000_000
          ~compile_deadline:(Run.compile_deadline_now ()) ()
      with
      | Ok _ -> Ok ()
      | Error (code, msg) -> Error (Printf.sprintf "%d: %s" code msg))
    ();
  Geo.boot pool;
  Live_edits.boot_refresh pool;
  Web.log "boot: identity bootstrap ok";
  Web.serve ~env ~sw ~interface:"127.0.0.1" ~port
    (Web.logger
    @@ router
         ~static_dir:
           (Option.value (Sys.getenv_opt "TUNA_STATIC_DIR")
              ~default:"server/static")
         pool)
