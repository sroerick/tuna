(* Tuna_server.Pages.Identities: the admin identity-minting page
   (pp-slice T2) over the same Store accessors the JSON API uses.
   Admin-only: a non-admin sees an explanation, never the form.  htmx
   enhances the mint in place; plain forms redirect back.

   The bearer token is shown ONCE in the mint result (only its sha256
   lands in the DB); the operator copies it to the agent or, when an
   initial password is given, the human signs in at /login. *)

open Tuna_store.Direct

module S = Tuna_store.Store
module L = Layout

let view pool user req =
  S.list_identities pool ()
  >>= fun ids ->
  let saved_banner =
    match Web.query req "pw_set" with
    | Some name when String.trim name <> "" ->
        Printf.sprintf {|<p class="okmsg">Password updated for <code>%s</code>.</p>|}
          (L.esc (String.trim name))
    | _ -> ""
  in
  let row (i : S.identity) =
    let pw_cell =
      if user.S.i_is_admin || user.S.i_id = i.S.i_id then
        Printf.sprintf
          {|<form method="post" action="/identities/%s/password" style="display:inline-flex;gap:.35rem;align-items:center">
  <input type="password" name="password" placeholder="New password" style="width:16ch;padding:.2rem .4rem;font-size:.82rem" required/>
  <button type="submit" style="padding:.2rem .55rem;font-size:.8rem">Set password</button>
</form>|}
          (L.esc i.S.i_id)
      else L.esc (L.short_hash i.S.i_id)
    in
    Printf.sprintf
      {|<tr><td><code>%s</code></td><td>%s</td><td>%s</td><td>%s</td></tr>|}
      (L.esc (L.short_hash i.S.i_id))
      (L.esc i.S.i_name)
      (if i.S.i_is_admin then L.badge "warn" "admin" else L.badge "muted" "member")
      pw_cell
  in
  let rows = String.concat "" (List.map row ids) in
  let roster =
    Printf.sprintf
      {|<section><h3>identities</h3>
%s
<table>
<tr><th>id</th><th>name</th><th>role</th><th>password</th></tr>
%s
</table></section>|}
      saved_banner rows
  in
  let mint_form =
    if not user.S.i_is_admin then
      {|<section><h3>mint</h3>
<p class="err">only an admin identity may mint identities.</p></section>|}
    else
      {|<section><h3>mint</h3>
<form hx-post="/identities/mint" hx-target="#mint-result" method="post" action="/identities/mint">
<p><label>name <input name="name" style="width:24ch"/></label>
<label>initial password <input type="password" name="password" style="width:24ch"/></label>
<label><input type="checkbox" name="is_admin" value="true"/> admin</label></p>
<button type="submit">mint</button>
</form>
<div id="mint-result"></div>
<p class="muted">The bearer token is shown once, below. Leave password blank for a
bearer-only agent identity.</p>
</section>|}
  in
  L.page ~user ~title:"tuna — identities" (roster ^ mint_form)

let mint_result ~user i token =
  L.page ~user ~title:"tuna — identities"
    (Printf.sprintf
       {|<h2>minted %s</h2><p class="okmsg">bearer token (shown once):</p><pre class="code">%s</pre><p><a href="/identities">back to identities</a></p>|}
       (L.esc i.S.i_name) (L.esc token))

let mint pool user req =
  if not user.S.i_is_admin then
    L.err_page ~code:403 ~user "only an admin identity may mint identities"
  else
    Web.form ~csrf:false req
    >>= function
    | `Ok fields -> (
        match List.assoc_opt "name" fields with
        | None -> L.err_page ~user "missing name"
        | Some name -> (
            let name = String.trim name in
            if name = "" then L.err_page ~user "name must be non-empty"
            else
              let is_admin =
                match List.assoc_opt "is_admin" fields with
                | Some _ -> true
                | None -> false
              in
                let token = Tokens.random_token_hex () in
                (* the name-registry law runs inside the mint transaction *)
                S.mint_identity pool ~is_admin ~name ~token ()
                >>= (function
                      | Error (`Invalid_name e) -> L.err_page ~code:400 ~user e
                      | Error (`Name_conflict e) -> L.err_page ~code:409 ~user e
                      | Error `Exists ->
                          L.err_page ~code:409 ~user
                            (Printf.sprintf "identity %S already exists"
                               (S.normalize_name name))
                      | Ok i ->
                        let pw =
                          Option.value (List.assoc_opt "password" fields)
                            ~default:""
                          |> String.trim
                        in
                        (if pw = "" then return ()
                         else S.set_password pool ~identity_id:i.S.i_id ~password:pw)
                        >>= fun () ->
                        if L.is_htmx req then
                          Web.html
                            (Printf.sprintf
                               {|<span class="okmsg">minted <code>%s</code>. bearer token (shown once): <code>%s</code></span>|}
                               (L.esc i.S.i_name) (L.esc token))
                        else mint_result ~user i token)))
    | _ -> L.err_page ~user "bad form submission"

let set_password_post pool user req =
  let id = String.trim (Web.param req "id") in
  if user.S.i_id <> id && not user.S.i_is_admin then
    L.err_page ~code:403 ~user "only an admin (or the user themselves) may set a password"
  else
    Web.form ~csrf:false req
    >>= function
    | `Ok fields -> (
        let pw =
          Option.value (List.assoc_opt "password" fields) ~default:"" |> String.trim
        in
        if String.length pw < 8 then
          L.err_page ~code:400 ~user "password must be at least 8 characters"
        else
          S.fetch_identity pool id
          >>= function
          | None -> L.err_page ~code:404 ~user "no such identity"
          | Some target ->
              S.set_password pool ~identity_id:target.S.i_id ~password:pw
              >>= fun () ->
              Web.redirect req ("/identities?pw_set=" ^ target.S.i_name))
    | _ -> L.err_page ~user "bad form submission"
