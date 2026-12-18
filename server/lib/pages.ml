(* Tuna_server.Pages: the human surface (M8) — server-rendered pages +
   htmx fragments, session-cookie auth over the ONE credential store
   (identities.token_hash), and no-JS-degradable forms everywhere.

   Routes (session auth; login/logout are open):

      GET  /                    dashboard (session); anonymous / -> /welcome
     GET  /console               operator console (SWARM-2, anonymous;
                                 /console/feed/* htmx polling fragments)
     GET  /login   POST /login GET /logout
          (+ /login/chatgpt: oidc sign-in, 0018 — dormant unless the
           ChatGPT client env is set)
     GET  /frag/runs           runs-table fragment (htmx tick / no-JS view)
     GET  /programs/lookup?hash=…
     GET  /programs/:hash
     POST /programs/:hash/patch    CAS structural patch
     POST /programs/:hash/run       run with inputs (+grants)
      GET  /runs/:id
      GET  /runs/:id/journal       journal tick fragment
      GET  /runs/:id/trace         firing trace (borg/trace.borg)
      POST /runs/:id/verify         replay-verify button
       GET  /grants (read-only view; mint/revocation live on the /api/grants surface)
     GET  /grants/:id            one capability: its live lineage + the runs it authorized
     GET  /repl       POST /repl/eval
      GET  /view/:hash             value viewer (tree/bytes/program)
      GET  /todo                   the todo board (store-backed)
      POST /todo/add  /todo/:id/state  /todo/:id/del
      GET  /notes                  notes index (Midden-backed Sabra)
      GET  /notes/daily            redirect to today's daily note
      GET  /notes/:slug            view/edit note + backlinks
      POST /notes/save  /notes/capture  /notes/:slug/del

   The JSON agent surface lives in Api (mounted alongside these routes
   by bin/main.ml). *)

module S = Tuna_store.Store
module L = Layout
module A = Auth

let routes pool =
  List.map
    (fun (method_, path, handler) ->
      (match method_ with
       | `Get -> Web.get path (A.require_auth pool handler)
       | `Post -> Web.post path (A.require_auth pool handler)))
      [ (`Get, "/frag/runs", Dashboard.frag_runs pool)
    ; (`Get, "/programs/:hash", Program.view pool)
    ; (`Post, "/programs/:hash/patch", Program.patch_post pool)
    ; (`Post, "/programs/:hash/run", Program.run_post pool)
    ; (`Get, "/runs/:id", Run_page.view pool)
      ; (`Get, "/runs/:id/journal", Run_page.journal_frag pool)
      ; (`Get, "/runs/:id/trace", Run_page.trace_page pool)
    ; (`Post, "/runs/:id/verify", Run_page.verify_post pool)
    ; (`Get, "/grants", Grants.view pool)
    ; (`Get, "/grants/:id", Grants.detail pool)
    ; (`Get, "/identities", Identities.view pool)
    ; (`Post, "/identities/mint", Identities.mint pool)
    ; (`Post, "/identities/:id/password", Identities.set_password_post pool)
    ; (`Get, "/repl", Repl.view pool)
      ; (`Post, "/repl/eval", Repl.eval pool)
    ; (`Get, "/view/:hash", Value_view.view pool)
    ; (`Get, "/todo", Todo.view pool)
    ; (`Post, "/todo/add", Todo.add pool)
    ; (`Post, "/todo/:id/state", Todo.set_state pool)
    ; (`Post, "/todo/:id/del", Todo.del pool)
    ; (`Get, "/notes", Notes.view_index pool)
    ; (`Get, "/notes/daily", Notes.daily_redirect pool)
    ; (`Post, "/notes/save", Notes.save_post pool)
    ; (`Post, "/notes/capture", Notes.capture_post pool)
    ; (`Post, "/notes/:slug/op", Notes.op_post pool)
    ; (`Post, "/notes/:slug/del", Notes.del_post pool)
    ; (`Get, "/notes/:slug", Notes.view_note pool)
    ; (`Get, "/proofs", Proofs.view_index pool)
    ; (`Get, "/proofs/guide", Proofs.view_guide pool)
    ; (`Post, "/proofs/save", Proofs.save_post pool)
    ; (`Post, "/proofs/check", Proofs.check_post pool)
    ; (`Post, "/proofs/:slug/permissions", Proofs.permissions_post pool)
    ; (`Post, "/proofs/:slug/fork", Proofs.fork_post pool)
    ; (`Post, "/proofs/:slug/delete", Proofs.delete_post pool)
    ; (`Get, "/proofs/:slug", Proofs.view_proof pool)
    ; (`Get, "/coverage", Coverage.view_board pool)
    ; (`Get, "/coverage/map", Geo.view_map pool)
    ; (`Get, "/coverage/map/status", Geo.web_status pool)
    ; (`Get, "/coverage/map/features", Geo.web_features pool)
    ; (`Get, "/coverage/map/contains", Geo.web_contains pool)
    ; (`Post, "/coverage/:jid/state", Coverage.state_post pool)
    ; (`Get, "/feedback", Feedback.view_board pool)
    ; (`Post, "/feedback/add", Feedback.add_post pool)
    ; (`Get, "/feedback/live-edits", Live_edits.view_board pool)
    ; (`Get, "/feedback/live-edits/export", Live_edits.web_export pool)
    ; (`Post, "/feedback/live-edits/save", Live_edits.save_post pool)
    ; (`Post, "/feedback/live-edits/:slug/restore", Live_edits.restore_post pool)
    ; (`Post, "/feedback/live-edits/:slug/disable", Live_edits.disable_post pool)
    ; (`Post, "/feedback/:fid/status", Feedback.status_post pool)
    ; (`Post, "/feedback/:fid/fix", Feedback.start_fix_post pool)
    ; (`Get, "/feedback/:fid", Feedback.view_detail pool)
    ; (`Get, "/pipes", Pipes.view_index pool)
    ; (`Get, "/pipes/:pipeline", Pipes.view_board pool)
    ; (`Post, "/pipes/:pipeline/:item_id/verdict", Pipes.verdict_post pool)
    ; (`Get, "/pipes/:pipeline/:item_id", Pipes.view_detail pool)
    ; (`Get, "/assistant/policy", Assistant.view_policy pool)
    ; (`Post, "/assistant/policy", Assistant.post_policy pool)
    ; (`Get, "/assistant", Assistant.proxy_request pool)
    ; (`Get, "/assistant/**", Assistant.proxy_request pool)
    ; (`Post, "/assistant/**", Assistant.proxy_request pool)
    ; (`Get, "/ask/context", Ask.web_context pool)
    ; (`Post, "/ask/query", Ask.web_query pool) ]

let open_routes pool =
  let pub h =
    fun req ->
      if L.is_private () then A.require_auth pool (fun _user r -> h r) req
      else h req
  in
  [ Web.get "/login" (A.login_get ~chatgpt_enabled:(Chatgpt.enabled ()))
  ; Web.post "/login" (A.login_post pool)
  ; Web.get "/logout" (A.logout_get pool)
      (* oidc sign-in (0018, "Sign in with ChatGPT"): the browser tier's
         agentless path; 404 unless TUNA_CHATGPT_CLIENT_ID+SECRET set *)
    ; Web.get "/login/chatgpt" (Chatgpt.start pool)
    ; Web.get "/login/chatgpt/callback" (Chatgpt.callback pool)
    (* pp-slice T3: public-face pages — gated behind login by default;
       accessible anonymously only when TUNA_PUBLIC=1 (e.g. tuna.town). *)
    ; Web.get "/" (Public.home pool)
    ; Web.get "/welcome" (pub (Public.welcome pool None))
    ; Web.get "/prims" (pub (Public.prims pool None))
    ; Web.get "/claims" (pub (Public.claims pool None))
    (* a claim is identified by its PATH, not by an opaque id: the path IS
       the assertion, and it contains dots and slashes-in-name only, so a
       trailing ** capture carries it verbatim (no encoding round-trip on a
       URL a human types).  Registered after the exact /claims so the
       registry still wins its own request. *)
    ; Web.get "/claims/**" (pub (Public.claim_detail pool None))
    ; Web.get "/p" (pub (Notes.view_public_index pool))
    ; Web.get "/p/proofs" (pub (Proofs.view_public_index pool))
    ; Web.get "/p/proofs/guide" (pub (Proofs.view_public_guide pool))
    ; Web.get "/p/proofs/:slug" (pub (Proofs.view_public_proof pool))
    ; Web.get "/p/:slug" (pub (Notes.view_public_note pool))
    ; Web.get "/code" (pub (Public.code pool None))
    (* 2026-10-28 operator-console homepage (SWARM-2 port): the public
       console page + its htmx feed fragments (gated behind login in
       private/workspace mode). *)
    ; Web.get "/console" (pub (Console.console pool None))
    ; Web.get "/console/feed/claims" (pub (Console.feed_claims pool None))
    ; Web.get "/console/feed/stats" (pub (Console.feed_stats pool None))
    ; Web.get "/console/feed/code" (pub (Console.feed_code pool None))
    ; Web.get "/console/feed/charts" (pub (Console.feed_charts pool None))
    (* TU2: the home strip's gidget feed *)
    ; Web.get "/console/feed/strip" (pub (Filmstrip.feed pool None))
    ; Web.get "/agent.txt" (pub (Public.agent_txt pool))
    ; Web.get "/agent" (pub (Public.agent_page pool))
    ; Web.get "/.well-known/agent.json" (pub (Public.agent_json pool))
  ; Web.get "/programs/lookup"
      (A.require_auth pool (fun _user req ->
           let hash =
             match Web.query req "hash" with
             | Some h -> String.trim h
             | None -> ""
           in
           Web.redirect req ("/programs/" ^ hash))) ]
