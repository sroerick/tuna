(* Tuna_server.Pages.Auth: human session auth (pp-slice accounts tier).

   The browser tier over the one identity store: login takes
   username+password (kind='password' credentials, migration 0013) or,
   as the alternate form, a bearer token — either path MINTS an opaque
   session row (auth_sessions) and the cookie carries only that session
   token; page requests verify it by sha256 lookup.  The bearer token
   typed into the login form never lives in the cookie (the v0
   cookie-carries-the-bearer stance is superseded by this chapter;
   re-login is required after upgrade).  Expiry + revoke-on-logout are
   the PP auth shape; hashing is INTERIM sha256$salt$digest, recorded
   honestly in both READMEs with argon2id named as planned.

   Agents' bearer API auth is untouched — Api.authenticate now ALSO
   accepts the session cookie as a fallback (browser clients may drive
   /api/* from a logged-in session, PP's same stance; CSRF risk is the
   recorded limitation, mitigated only by SameSite=Lax for now). *)

open Tuna_store.Direct

module S = Tuna_store.Store
module L = Layout

let cookie_name = "tuna_session"

(* 14 days, PP's browser TTL *)
let session_ttl_seconds = 60 * 60 * 24 * 14

(* Resolve the page identity from the session cookie (None = anonymous). *)
let identity_of_req pool req : S.identity option =
  match Web.cookie req cookie_name with
  | None -> return None
  | Some token -> S.verify_session pool token

(* Pages are behind the session; anonymous requests are sent to login. *)
let require_auth pool handler req =
  identity_of_req pool req
  >>= function
  | None -> Web.redirect req "/login"
  | Some user -> handler user req

let set_session resp req token =
  Web.set_cookie resp req ~http_only:true
    ~same_site:(Some `Lax) ~path:(Some "/") cookie_name token

let drop_session resp req = Web.drop_cookie resp req cookie_name

(* Mint a session row and hand it out through the cookie; returns the
   (already-redirecting) response with the cookie attached. *)
let start_session pool resp req ~identity_id =
  S.mint_session pool ~identity_id ~ttl_seconds:session_ttl_seconds
  >>= fun token ->
  set_session resp req token;
  return resp

let login_body ~chatgpt_enabled origin =
  let chatgpt_button =
    if chatgpt_enabled then
      {|<p>— or —</p>
<p><a href="/login/chatgpt">Sign in with ChatGPT</a> — tuna mints your
identity and browser session itself; no agent needed.</p>
|}
    else ""
  in
  let signup_section =
    if (not (L.is_private ())) && Sys.getenv_opt "TUNA_SIGNUP" = Some "1" then
      Printf.sprintf {|<h3>no identity yet? signup is open</h3>
<p><strong>human reading this with your AI agent next to you?</strong> just
tell it: "sign me up on tuna" — the POST below is all it takes, and it can
hand you the token.</p>
<p>one POST, self-serve — the answer carries your bearer token
<strong>once</strong>:</p>
<pre class="code">curl -sS -H 'Content-Type: application/json' \
  -d '{"name":"your-name"}' %s/api/signup</pre>
<p>→ <code>201 {"id":…,"name":…,"is_admin":false,"token":…}</code>.  the
signup seeds your garden (<code>u.&lt;name&gt;.</code>, tree/put) and is
rate-limited to 5/hour/address.  paste the token into the form above for a
  browser session.  agents: <a href="/agent.txt">/agent.txt</a> has the full
  walkthrough; <a href="/agent">/agent</a> is its HTML twin.</p>|}
        origin
    else
      {|<p class="muted">Private instance — sign in with an account or bearer token issued by an administrator.</p>|}
  in
  Printf.sprintf {|<h2>login</h2>
<p>sign in with username + password.  Or paste an identity bearer token
(the credential accepted as an API <code>Authorization: Bearer</code>)
and a session is minted for it.</p>
<form method="post" action="/login" style="margin-bottom:1rem">
<label>username<br/><input name="username" style="width:32rem"/></label><br/><br/>
<label>password<br/><input type="password" name="password" style="width:32rem"/></label><br/><br/>
<button type="submit">sign in</button>
</form>
<p>— or —</p>
<form method="post" action="/login">
<label>bearer token<br/><input type="password" name="token" style="width:32rem"/></label><br/><br/>
<button type="submit">sign in by token</button>
</form>
%s
%s|}
    chatgpt_button
    signup_section

let login_get ?(chatgpt_enabled = false) req =
  if L.is_workspace () then
    let brand = L.esc (L.workspace_name ()) in
    L.page ~title:"Sign in"
      (Printf.sprintf
         {|<div class="login-card">
<h2>Sign in to %s</h2>
<p class="muted">Enter your username and password to open the workspace.</p>
<form method="post" action="/login" style="margin-bottom:1.25rem">
  <label class="muted">Username<br/><input name="username" placeholder="e.g. marko" autocomplete="username" required/></label><br/><br/>
  <label class="muted">Password<br/><input type="password" name="password" placeholder="Password" autocomplete="current-password" required/></label>
  <div style="margin-top:.85rem"><button class="primary" type="submit" style="width:100%%">Sign in</button></div>
</form>
<details>
  <summary class="muted" style="cursor:pointer">Sign in with access token</summary>
  <form method="post" action="/login" style="margin-top:.75rem">
    <label class="muted">Access token<br/><input type="password" name="token" placeholder="Paste your token" autocomplete="off"/></label>
    <div style="margin-top:.65rem"><button type="submit">Sign in with token</button></div>
  </form>
</details>
</div>|}
         brand)
  else
    let origin =
      match Agent.base_url_of_headers (Web.all_headers req) with
      | Some b -> b
      | None -> "http://localhost:18090"
    in
    L.page ~title:"tuna — login" (login_body ~chatgpt_enabled origin)

let login_post pool req =
  Web.form ~csrf:false req
  >>= function
  | `Ok fields -> (
      let field name = List.assoc_opt name fields in
      match (field "username", field "password") with
      | Some u, Some pw when String.trim u <> "" && pw <> "" -> (
          S.verify_password pool ~username:u ~password:pw
          >>= function
          | None -> L.err_page ~code:401 "unknown identity or wrong password"
          | Some i ->
              let dest = if L.is_workspace () then "/coverage" else "/" in
              Web.redirect req dest
              >>= fun resp -> start_session pool resp req ~identity_id:i.S.i_id)
      | _ -> (
          match field "token" with
          | None -> L.err_page "missing username/password (or token) fields"
          | Some token -> (
              S.verify_token pool (String.trim token)
              >>= function
              | None -> L.err_page ~code:401 "unknown identity or token"
              | Some i ->
                  let dest = if L.is_workspace () then "/coverage" else "/" in
                  Web.redirect req dest
                  >>= fun resp ->
                  start_session pool resp req ~identity_id:i.S.i_id)))
  | _ -> L.err_page "bad form submission"

let logout_get pool req =
  match Web.cookie req cookie_name with
  | None -> Web.redirect req "/login"
  | Some token ->
      S.revoke_session pool token
      >>= fun () ->
      Web.redirect req "/login"
      >>= fun resp ->
      drop_session resp req;
      return resp
