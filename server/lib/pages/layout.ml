(* Tuna_server.Pages.Layout: the page shell + small HTML helpers.

   Everything is server-rendered strings (PP-style); htmx progressively
   enhances — every interactive control also works as a plain form/POST
   ending in a redirect, so the UI degrades to pure HTML with JS
   disabled.  htmx requests (HX-Request: true) get fragments instead.

   Responders here return response promises directly. *)

module S = Tuna_store.Store

let esc = Web.html_escape

let live_css_ref : string ref = ref ""
let live_js_ref : string ref = ref ""

let set_live_overrides ~css ~js =
  live_css_ref := css;
  live_js_ref := js

let live_overrides () = (!live_css_ref, !live_js_ref)

let is_htmx req =
  match Web.header req "HX-Request" with
  | Some "true" -> true
  | _ -> false

let short_hash h = if String.length h > 10 then String.sub h 0 10 else h

let badge class_ text =
  Printf.sprintf {|<span class="badge %s">%s</span>|} class_ (esc text)

let status_badge status =
  match status with
  | "normal" | "verified" -> badge "ok" status
  | "running" -> badge "warn" status
  | "failed" | "error" -> badge "bad" status
  | "fuel_exhausted" | "size_exhausted" | "deadline_exceeded" ->
      badge "warn" status
  | _ -> badge "muted" status

let verify_badge = function
  | Some "verified" -> badge "ok" "verified"
  | Some "failed" -> badge "bad" "verify failed"
  | Some other -> badge "muted" other
  | None -> badge "muted" "unverified"

let code_block s = Printf.sprintf {|<pre class="code">%s</pre>|} (esc s)

let link_run id = Printf.sprintf {|<a href="/runs/%s">%s…</a>|} id (esc (short_hash id))
let link_program h =
  Printf.sprintf {|<a href="/programs/%s">%s…</a>|} h (esc (short_hash h))

(* Pretty ASCII outline of a tree (no-JS friendly). *)
let tree_outline (t : Tuna.Tree.t) : string =
  let buf = Buffer.create 512 in
  let add = Buffer.add_string buf in
  let rec go ~pre ~cont = function
    | Tuna.Tree.Leaf -> add (pre ^ "leaf\n")
    | Tuna.Tree.Stem a ->
        add (pre ^ "stem\n");
        go ~pre:(cont ^ "\xe2\x94\x94\xe2\x94\x80 ") ~cont:(cont ^ "   ") a
    | Tuna.Tree.Fork (a, b) ->
        add (pre ^ "fork\n");
        go ~pre:(cont ^ "\xe2\x94\x9c\xe2\x94\x80 ") ~cont:(cont ^ "\xe2\x94\x82  ") a;
        go ~pre:(cont ^ "\xe2\x94\x94\xe2\x94\x80 ") ~cont:(cont ^ "   ") b
  in
  go ~pre:"" ~cont:"" t;
  Buffer.contents buf

let env_truthy name =
  match Sys.getenv_opt name with
  | Some s ->
      let v = String.lowercase_ascii (String.trim s) in
      v = "1" || v = "true" || v = "yes"
  | None -> false

let is_workspace () =
  match Sys.getenv_opt "TUNA_UI_MODE" with
  | Some m -> String.lowercase_ascii (String.trim m) = "workspace"
  | None -> false

(* Private by default: anonymous access to public/garden surfaces is
   disabled unless an operator explicitly opts in with TUNA_PUBLIC=1
   (e.g. for public habitats like tuna.town).  TUNA_PRIVATE=1 or
   TUNA_UI_MODE=workspace always forces private mode even if TUNA_PUBLIC
   is set. *)
let is_public () =
  env_truthy "TUNA_PUBLIC"
  && (not (env_truthy "TUNA_PRIVATE"))
  && (not (is_workspace ()))

let is_private () = not (is_public ())

let workspace_name () =
  match Sys.getenv_opt "TUNA_WORKSPACE_NAME" with
  | Some s when String.trim s <> "" -> String.trim s
  | _ -> "Workspace"

let contains_substr ~sub s =
  let sl = String.length sub and hl = String.length s in
  if sl = 0 then true
  else if sl > hl then false
  else
    let rec go i =
      i + sl <= hl && (String.sub s i sl = sub || go (i + 1))
    in
    go 0

let is_tomato_workspace () =
  is_workspace ()
  && contains_substr ~sub:"tomato" (String.lowercase_ascii (workspace_name ()))

let tomato_svg_inline =
  {|<svg viewBox="0 0 32 32" width="18" height="18" focusable="false" aria-hidden="true"><circle cx="16" cy="19.5" r="11" fill="#e0362c"/><ellipse cx="12.2" cy="16.2" rx="4.4" ry="3.2" fill="#ffffff" opacity="0.22" transform="rotate(-28 12.2 16.2)"/><path d="M16 10.2C14.4 8.2 12 7.7 10 8.6c1 1.6 3.2 2.4 6 2 2.8.4 5-.4 6-2-2-.9-4.4-.4-6 1.6z" fill="#2f9e44"/><path d="M16 10.2c.05-1.6.5-2.9 1.4-3.9" fill="none" stroke="#2f9e44" stroke-width="1.7" stroke-linecap="round"/></svg>|}

let brand_icon_html () =
  if is_tomato_workspace () then
    {|<span class="ws-brand-icon" aria-hidden="true">|} ^ tomato_svg_inline
    ^ {|</span>|}
  else ""

let favicon_link_tag () =
  if is_tomato_workspace () then
    {|<link rel="icon" type="image/svg+xml" href="data:image/svg+xml,%3Csvg%20xmlns='http://www.w3.org/2000/svg'%20viewBox='0%200%2032%2032'%3E%3Ccircle%20cx='16'%20cy='19.5'%20r='11'%20fill='%23e0362c'/%3E%3Cellipse%20cx='12.2'%20cy='16.2'%20rx='4.4'%20ry='3.2'%20fill='%23ffffff'%20opacity='0.22'%20transform='rotate(-28%2012.2%2016.2)'/%3E%3Cpath%20d='M16%2010.2C14.4%208.2%2012%207.7%2010%208.6c1%201.6%203.2%202.4%206%202%202.8.4%205-.4%206-2-2-.9-4.4-.4-6%201.6z'%20fill='%232f9e44'/%3E%3Cpath%20d='M16%2010.2c.05-1.6.5-2.9%201.4-3.9'%20fill='none'%20stroke='%232f9e44'%20stroke-width='1.7'%20stroke-linecap='round'/%3E%3C/svg%3E"/>|}
  else ""

let nav user =
  if is_workspace () then
    let brand = esc (workspace_name ()) in
    let icon = brand_icon_html () in
    let right =
      match user with
      | Some i ->
          Printf.sprintf
            {|<div class="nav-right"><button type="button" class="ask-nav-btn" data-ask-schema="workspace" data-ask-id="overview" data-ask-label="%s Workspace" title="Ask about this workspace">? Ask</button><details class="engine-menu"><summary>Engine</summary><div class="engine-drop"><a href="/frag/runs">Runs</a><a href="/grants">Grants</a><a href="/identities">Identities</a><a href="/repl">REPL</a><a href="/prims">Prims</a><a href="/code">Code</a></div></details><span class="who">%s</span><a class="nav-quiet" href="/logout">Sign out</a></div>|}
            brand (esc i.S.i_name)
      | None -> {|<div class="nav-right"><a href="/login">Sign in</a></div>|}
    in
    let links =
      match user with
      | Some _ ->
          {|<div class="nav-links"><a href="/pipes">Pipes</a><a href="/coverage">Coverage</a><a href="/notes">Notes</a><a href="/proofs">Proofs</a><a href="/todo">Tasks</a><a href="/feedback">Feedback</a><a href="/assistant">Assistant</a></div>|}
      | None -> ""
    in
    Printf.sprintf
      {|<header class="ws-header"><nav class="ws-nav"><a class="ws-brand" href="/">%s%s</a>%s%s</nav></header>|}
      icon brand links right
  else if is_private () && Option.is_none user then
    {|<nav><strong>tuna</strong> <a href="/login">login</a></nav>|}
  else
    let who =
      match user with
      | Some i ->
          Printf.sprintf {|<span class="who">%s</span> <a href="/logout">logout</a>|}
            (esc i.S.i_name)
      | None -> {|<a href="/login">login</a>|}
    in
    Printf.sprintf
      {|<nav><a href="/">runs</a> <a href="/repl">repl</a> <a href="/proofs">proofs</a> <a href="/grants">grants</a> <a href="/identities">identities</a> <a href="/todo">todo</a> <a href="/notes">notes</a> <a href="/pipes">pipes</a> <a href="/coverage">coverage</a> <a href="/feedback">feedback</a> <a href="/assistant">assistant</a> <a href="/prims">prims</a> <a href="/claims">claims</a> <a href="/welcome">welcome</a> <a href="/code">code</a> %s</nav>|}
      who

let inspector_css =
  {|body { font-family: monospace; margin: 1rem; background: #111; color: #ddd; }
a { color: #7fb4ca; }
nav { border-bottom: 1px solid #333; padding-bottom: .5rem; margin-bottom: 1rem; }
nav a, nav .who { margin-right: 1rem; }
table { border-collapse: collapse; width: 100%; margin-bottom: 1rem; }
th, td { text-align: left; padding: .15rem .6rem; border-bottom: 1px solid #222; }
pre.code { background: #181818; padding: .6rem; overflow-x: auto; border: 1px solid #333; }
.badge { padding: 0 .4rem; border-radius: 3px; font-size: .85em; }
.ok { background: #1d3321; color: #a6d189; }
.warn { background: #3a2d1b; color: #dbb65f; }
.bad { background: #3a1d1d; color: #e67172; }
.muted { background: #222; color: #888; }
input, textarea, select { background: #181818; color: #ddd; border: 1px solid #333; font-family: inherit; }
button { background: #222; color: #ddd; border: 1px solid #444; padding: .2rem .8rem; cursor: pointer; }
section { margin-bottom: 1.5rem; }
h3 { margin: .4rem 0; }
.who { color: #9cc; }
.err { color: #e67172; }
.okmsg { color: #a6d189; }
code { color: #c9a; }
.ol-tree { list-style: none; padding-left: 0; margin: .6rem 0; }
.ol-kids { list-style: none; padding-left: 1.35rem; border-left: 1px solid #2b2b2b; margin: .2rem 0 .2rem .45rem; }
.ol-node { padding: .22rem 0; }
.ol-row { display: flex; flex-wrap: wrap; align-items: baseline; gap: .35rem; }
.ol-fold { background: none; border: none; color: #888; padding: 0 .25rem; cursor: pointer; font-size: .9em; }
.ol-body { margin: .15rem 0 .25rem 1.5rem; color: #aaa; white-space: pre-wrap; }
.ol-controls { display: inline-flex; flex-wrap: wrap; gap: .2rem; margin-left: .4rem; opacity: .75; }
.ol-controls button { font-size: .78em; padding: .05rem .35rem; }
.ol-edit-box { margin: .35rem 0 .4rem 1.5rem; padding: .5rem; background: #181818; border: 1px solid #333; }
.stat-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(150px, 1fr)); gap: .7rem; margin: .8rem 0 1.2rem; }
.stat-card { background: #181818; border: 1px solid #333; padding: .7rem .9rem; }
.stat-val { font-size: 1.5rem; font-weight: bold; }
.stat-lbl { font-size: .82em; color: #888; }
svg.tsv { background: #161616; border: 1px solid #333; max-width: 100%; height: auto; }
.tsv-e { stroke: #4a5560; stroke-width: 1.6; }
.tsv-leaf { fill: #161616; stroke: #9ccfd8; stroke-width: 1.4; }
.tsv-stem { fill: #161616; stroke: #9ccfd8; stroke-width: 1.4; }
.tsv-half { fill: #9ccfd8; }
.tsv-fork { fill: #9ccfd8; }
.tsv-box { fill: #1d2a33; stroke: #587d8c; stroke-width: 1.2; }
.tsv-label { fill: #d8dee9; font: 13px monospace; text-anchor: middle; }
.tsv-legend { background: none; }
details.treebox summary { cursor: pointer; color: #7fb4ca; }|}

let workspace_css =
  {|:root {
  --bg: #f6f5f1;
  --surface: #ffffff;
  --surface-alt: #f0eee8;
  --border: #e2dfd7;
  --ink: #1c1917;
  --muted: #6b665f;
  --accent: #c2410c;
  --accent-soft: #ffedd5;
  --link: #1d4ed8;
  --ok-bg: #dcfce7;
  --ok-fg: #166534;
  --warn-bg: #fef3c7;
  --warn-fg: #92400e;
  --bad-bg: #fee2e2;
  --bad-fg: #991b1b;
}
* { box-sizing: border-box; }
body {
  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Inter, Roboto, sans-serif;
  margin: 0;
  background: var(--bg);
  color: var(--ink);
  line-height: 1.55;
  font-size: 15px;
}
a { color: var(--link); text-decoration: none; }
a:hover { text-decoration: underline; }
.ws-header {
  background: var(--surface);
  border-bottom: 1px solid var(--border);
  position: sticky;
  top: 0;
  z-index: 20;
}
.ws-nav {
  max-width: 1120px;
  margin: 0 auto;
  padding: .75rem 1.25rem;
  display: flex;
  align-items: center;
  gap: 1.5rem;
}
.ws-brand {
  display: inline-flex;
  align-items: center;
  gap: .45rem;
  font-weight: 700;
  font-size: 1.05rem;
  color: var(--ink);
  letter-spacing: -0.01em;
}
.ws-brand-icon {
  display: inline-flex;
  align-items: center;
  justify-content: center;
  width: 20px;
  height: 20px;
  flex: 0 0 auto;
}
.ws-brand-icon svg { display: block; width: 100%; height: 100%; }
.ws-brand:hover { text-decoration: none; color: var(--accent); }
.nav-links { display: flex; gap: 1.1rem; }
.nav-links a { color: var(--ink); font-weight: 500; padding: .25rem .45rem; border-radius: 6px; }
.nav-links a:hover { background: var(--surface-alt); text-decoration: none; }
.nav-right { margin-left: auto; display: flex; align-items: center; gap: .9rem; font-size: .9rem; }
.nav-quiet { color: var(--muted); }
.who { font-weight: 600; color: var(--ink); background: var(--surface-alt); padding: .2rem .55rem; border-radius: 999px; font-size: .85rem; }
.engine-menu { position: relative; }
.engine-menu summary { cursor: pointer; color: var(--muted); list-style: none; font-size: .85rem; padding: .2rem .45rem; border-radius: 6px; }
.engine-menu summary:hover { background: var(--surface-alt); color: var(--ink); }
.engine-drop {
  position: absolute; right: 0; top: 1.9rem; background: var(--surface);
  border: 1px solid var(--border); border-radius: 8px; padding: .4rem;
  box-shadow: 0 8px 24px rgba(0,0,0,.08); display: flex; flex-direction: column; min-width: 130px; z-index: 30;
}
.engine-drop a { padding: .3rem .6rem; border-radius: 5px; color: var(--ink); font-size: .88rem; }
.engine-drop a:hover { background: var(--surface-alt); text-decoration: none; }
main { max-width: 1120px; margin: 1.5rem auto 3rem; padding: 0 1.25rem; }
h1, h2, h3 { letter-spacing: -0.015em; margin-top: 0; }
h2 { font-size: 1.5rem; margin-bottom: .4rem; }
h3 { font-size: 1.05rem; margin-bottom: .5rem; }
.card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 10px;
  padding: 1.1rem 1.25rem;
  margin-bottom: 1.1rem;
}
section { margin-bottom: 1.25rem; }
.muted { color: var(--muted); font-size: .92em; }
.err { color: var(--bad-fg); background: var(--bad-bg); padding: .5rem .8rem; border-radius: 8px; }
.okmsg { color: var(--ok-fg); }
code {
  font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
  background: var(--surface-alt);
  padding: .1rem .35rem;
  border-radius: 4px;
  font-size: .88em;
}
pre.code {
  background: var(--surface-alt);
  padding: .85rem 1rem;
  border-radius: 8px;
  border: 1px solid var(--border);
  overflow-x: auto;
  font-size: .86rem;
}
table {
  width: 100%;
  border-collapse: collapse;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 10px;
  overflow: hidden;
  margin-bottom: 1rem;
}
th, td { text-align: left; padding: .6rem .85rem; border-bottom: 1px solid var(--border); vertical-align: middle; }
th { background: var(--surface-alt); font-size: .8rem; text-transform: uppercase; letter-spacing: .04em; color: var(--muted); font-weight: 600; }
tr:last-child td { border-bottom: none; }
tr:hover td { background: #faf9f6; }
.badge {
  display: inline-block;
  padding: .12rem .55rem;
  border-radius: 999px;
  font-size: .78rem;
  font-weight: 600;
  white-space: nowrap;
}
.ok { background: var(--ok-bg); color: var(--ok-fg); }
.warn { background: var(--warn-bg); color: var(--warn-fg); }
.bad { background: var(--bad-bg); color: var(--bad-fg); }
.badge.muted { background: var(--surface-alt); color: var(--muted); }
.badge.info { background: #dbeafe; color: #1e40af; }
input, textarea, select {
  background: var(--surface);
  color: var(--ink);
  border: 1px solid var(--border);
  border-radius: 7px;
  padding: .45rem .65rem;
  font-family: inherit;
  font-size: .94rem;
}
input:focus, textarea:focus, select:focus { outline: 2px solid #fdba74; border-color: var(--accent); }
button {
  background: var(--surface);
  color: var(--ink);
  border: 1px solid var(--border);
  border-radius: 7px;
  padding: .42rem .85rem;
  font-family: inherit;
  font-size: .9rem;
  font-weight: 500;
  cursor: pointer;
}
button:hover { background: var(--surface-alt); }
button.primary { background: var(--accent); color: #fff; border-color: var(--accent); }
button.primary:hover { background: #9a3412; }
.pill-bar { display: flex; flex-wrap: wrap; gap: .45rem; margin: .7rem 0 1rem; align-items: center; }
.pill {
  display: inline-block; padding: .25rem .7rem; border-radius: 999px;
  background: var(--surface); border: 1px solid var(--border); color: var(--ink); font-size: .85rem; font-weight: 500;
}
.pill:hover { background: var(--surface-alt); text-decoration: none; }
.pill.active { background: var(--ink); color: #fff; border-color: var(--ink); }
.stat-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(175px, 1fr)); gap: .85rem; margin: 1rem 0 1.3rem; }
.stat-card { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: .9rem 1.05rem; }
.stat-val { font-size: 1.7rem; font-weight: 700; line-height: 1.15; letter-spacing: -0.02em; }
.stat-lbl { font-size: .82rem; color: var(--muted); margin-top: .2rem; }
.wikilink { color: var(--accent); background: var(--accent-soft); padding: .05rem .35rem; border-radius: 5px; font-weight: 500; }
.wikilink:hover { text-decoration: none; background: #fed7aa; }
/* Tree Outline Editor */
.ol-wrap { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 1rem 1.2rem; margin-bottom: 1.1rem; }
.ol-tree { list-style: none; padding-left: 0; margin: .4rem 0; }
.ol-kids { list-style: none; padding-left: 1.45rem; border-left: 2px solid var(--border); margin: .25rem 0 .25rem .55rem; }
.ol-node { padding: .22rem 0; }
.ol-row { display: flex; flex-wrap: wrap; align-items: center; gap: .38rem; padding: .22rem .35rem; border-radius: 6px; }
.ol-row:hover { background: #faf9f6; }
.ol-fold {
  background: none; border: none; color: var(--muted); padding: 0; width: 1.25rem; height: 1.25rem;
  display: inline-flex; align-items: center; justify-content: center; border-radius: 4px; font-size: .82rem;
}
.ol-fold:hover { background: var(--surface-alt); color: var(--ink); }
.ol-dot { display: inline-block; width: 1.25rem; text-align: center; color: #bbb5ab; font-size: .9rem; }
.ol-title { font-weight: 500; color: var(--ink); }
.ol-title.done { text-decoration: line-through; color: var(--muted); }
.ol-body { margin: .18rem 0 .35rem 1.7rem; color: #44403c; font-size: .93rem; white-space: pre-wrap; }
.ol-controls { display: inline-flex; flex-wrap: wrap; gap: .22rem; margin-left: auto; opacity: .28; transition: opacity .12s; }
.ol-row:hover .ol-controls, .ol-row:focus-within .ol-controls { opacity: 1; }
.ol-controls button { font-size: .75rem; padding: .12rem .42rem; border-radius: 5px; }
.ol-edit-box { margin: .4rem 0 .5rem 1.65rem; padding: .75rem; background: var(--bg); border: 1px solid var(--border); border-radius: 8px; }
.ol-add-root { display: flex; gap: .5rem; margin-top: .8rem; padding-top: .8rem; border-top: 1px solid var(--border); }
.login-card { max-width: 440px; margin: 2.5rem auto; background: var(--surface); border: 1px solid var(--border); border-radius: 12px; padding: 1.75rem; }
.login-card input { width: 100%; margin-top: .25rem; }
svg.tsv { background: #161616; border: 1px solid #333; max-width: 100%; height: auto; border-radius: 8px; }
.tsv-e { stroke: #4a5560; stroke-width: 1.6; }
.tsv-leaf, .tsv-stem { fill: #161616; stroke: #9ccfd8; stroke-width: 1.4; }
.tsv-half, .tsv-fork { fill: #9ccfd8; }
.tsv-box { fill: #1d2a33; stroke: #587d8c; stroke-width: 1.2; }
.tsv-label { fill: #d8dee9; font: 13px monospace; text-anchor: middle; }
details.treebox summary { cursor: pointer; color: var(--muted); font-size: .88rem; }
/* Universal ? Ask / Provenance Drawer */
.ask-nav-btn {
  background: var(--accent-soft); color: var(--accent); border: 1px solid #fdba74;
  border-radius: 999px; padding: .22rem .68rem; font-size: .83rem; font-weight: 600; cursor: pointer;
}
.ask-nav-btn:hover { background: #fed7aa; }
.ask-btn {
  display: inline-flex; align-items: center; justify-content: center;
  width: 1.45rem; height: 1.45rem; padding: 0; border-radius: 999px;
  font-size: .78rem; font-weight: 700; line-height: 1;
  background: var(--surface-alt); color: var(--muted); border: 1px solid var(--border);
  cursor: pointer; vertical-align: middle; margin-left: .3rem;
}
.ask-btn:hover { background: var(--accent-soft); color: var(--accent); border-color: #fdba74; }
#ask-backdrop {
  display: none; position: fixed; inset: 0; background: rgba(28, 25, 23, .28); z-index: 90;
}
#ask-backdrop.open { display: block; }
#ask-drawer {
  position: fixed; top: 0; right: -460px; width: min(440px, 95vw); height: 100vh;
  background: var(--surface); border-left: 1px solid var(--border);
  box-shadow: -8px 0 28px rgba(0,0,0,.12); z-index: 100;
  display: flex; flex-direction: column; transition: right .18s ease;
}
#ask-drawer.open { right: 0; }
.ask-hd {
  padding: .9rem 1.1rem; border-bottom: 1px solid var(--border);
  display: flex; align-items: flex-start; justify-content: space-between; gap: .6rem;
}
.ask-hd h3 { margin: 0; font-size: 1rem; line-height: 1.3; }
.ask-sub { font-size: .78rem; color: var(--muted); margin-top: .15rem; }
.ask-body { padding: .95rem 1.1rem; overflow-y: auto; flex: 1; }
.ask-facts {
  display: grid; grid-template-columns: auto 1fr; gap: .28rem .7rem;
  font-size: .83rem; background: var(--bg); border: 1px solid var(--border);
  border-radius: 8px; padding: .65rem .8rem; margin-bottom: .8rem;
}
.ask-facts dt { color: var(--muted); font-weight: 500; }
.ask-facts dd { margin: 0; word-break: break-word; }
.ask-chips { display: flex; flex-wrap: wrap; gap: .35rem; margin-bottom: .75rem; }
.ask-chip {
  font-size: .78rem; padding: .22rem .55rem; border-radius: 999px;
  background: var(--surface-alt); border: 1px solid var(--border); cursor: pointer;
}
.ask-chip:hover { background: var(--accent-soft); border-color: #fdba74; color: var(--accent); }
.ask-answer {
  white-space: pre-wrap; font-size: .89rem; line-height: 1.5;
  background: #fffbeb; border: 1px solid #fde68a; border-radius: 8px;
  padding: .75rem .85rem; margin-bottom: .8rem;
}
.ask-links { display: flex; flex-wrap: wrap; gap: .45rem; margin-bottom: .8rem; font-size: .82rem; }
.ask-links a {
  background: var(--surface-alt); padding: .22rem .55rem; border-radius: 6px; border: 1px solid var(--border);
}
.ask-ft {
  padding: .75rem 1.1rem; border-top: 1px solid var(--border); background: var(--bg);
}
.ask-form { display: flex; gap: .45rem; }
.ask-form input { flex: 1; font-size: .9rem; padding: .45rem .65rem; }|}

let ask_drawer_html =
  {|<div id="ask-backdrop"></div>
<aside id="ask-drawer" aria-label="Ask about data element">
  <div class="ask-hd">
    <div>
      <h3 id="ask-title">Ask Workspace</h3>
      <div class="ask-sub" id="ask-sub">Midden provenance inspector</div>
    </div>
    <button type="button" id="ask-close" style="padding:.2rem .55rem;font-size:.85rem">&times;</button>
  </div>
  <div class="ask-body" id="ask-body">
    <p class="muted" style="font-size:.88rem">Click <strong>?</strong> next to any jurisdiction, map entity, note, or feedback item to inspect its live Midden provenance and ask questions.</p>
  </div>
  <div class="ask-ft">
    <form class="ask-form" id="ask-form">
      <input type="text" id="ask-input" placeholder="Ask about this data element..." autocomplete="off">
      <button type="submit" class="primary">Ask</button>
    </form>
  </div>
</aside>
<script>
(function() {
  const drawer = document.getElementById('ask-drawer');
  const backdrop = document.getElementById('ask-backdrop');
  const titleEl = document.getElementById('ask-title');
  const subEl = document.getElementById('ask-sub');
  const bodyEl = document.getElementById('ask-body');
  const formEl = document.getElementById('ask-form');
  const inputEl = document.getElementById('ask-input');
  let cur = { schema: 'workspace', id: 'overview', label: 'Workspace', sessionId: null };
  let lastCtx = null;
  let pollToken = 0;

  function esc(s) {
    return String(s || '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  }
  function close() {
    pollToken++;
    drawer.classList.remove('open');
    backdrop.classList.remove('open');
  }
  function renderContext(ctx, answerObj) {
    if (ctx && Object.keys(ctx).length) lastCtx = ctx;
    const c = ctx && Object.keys(ctx).length ? ctx : (lastCtx || {});
    titleEl.textContent = c.title || cur.label || cur.id;
    subEl.textContent = (c.schema || cur.schema) + ' · ' + (c.id || cur.id) +
      (c.llm_enabled ? (' · ' + (c.llm_model || 'Assistant')) : ' · Grounded Midden');
    let html = '';
    if (answerObj) {
      html += '<div class="ask-answer">';
      if (answerObj.question) {
        html += '<div class="muted" style="font-size:.8rem;margin-bottom:.35rem"><strong>You:</strong> ' + esc(answerObj.question) + '</div>';
      }
      if (answerObj.session_url) {
        html += '<div style="margin-bottom:.4rem;font-size:.8rem;display:flex;justify-content:space-between;align-items:center;gap:.5rem">' +
          '<span class="muted">Status: <strong id="ask-status-text">' + esc(answerObj.status || 'running') + '</strong></span>' +
          '<a href="' + esc(answerObj.session_url) + '">Open in Assistant &rarr;</a></div>';
      }
      if (answerObj.tool_calls && answerObj.tool_calls.length) {
        html += '<div class="muted" style="font-size:.76rem;margin-bottom:.35rem">Tools: ' +
          answerObj.tool_calls.map(t => '<code>' + esc(t) + '</code>').join(' ') + '</div>';
      }
      if (answerObj.answer) {
        html += '<div style="white-space:pre-wrap">' + esc(answerObj.answer) + '</div>';
      } else if (answerObj.status === 'running') {
        html += '<div class="muted" style="font-size:.85rem">Thinking and checking workspace tools...</div>';
      }
      if (answerObj.note) {
        html += '<div class="muted" style="font-size:.76rem;margin-top:.45rem">' + esc(answerObj.note) + '</div>';
      }
      html += '</div>';
    } else if (c.summary) {
      html += '<p style="margin:0 0 .7rem 0;font-size:.9rem">' + esc(c.summary) + '</p>';
    }
    const chips = (c.schema === 'jurisdiction')
      ? ['Why is it in this state?', 'What overlaps this body?', 'What notes or digests cite this?']
      : (c.schema === 'note'
          ? ['Summarize this note', 'What links here?', 'Any related bugs or RFCs?']
          : ['Summarize current status', 'What needs attention next?']);
    html += '<div class="ask-chips">' +
      chips.map(ch => '<button type="button" class="ask-chip" data-ask-q="' + esc(ch) + '">' + esc(ch) + '</button>').join('') +
      '</div>';
    if (c.facts && c.facts.length) {
      html += '<dl class="ask-facts">' +
        c.facts.map(f => '<dt>' + esc(f.label) + '</dt><dd>' + esc(f.value) + '</dd>').join('') +
        '</dl>';
    }
    if (c.links && c.links.length) {
      html += '<div class="ask-links">' +
        c.links.map(l => '<a href="' + esc(l.url) + '"' + (l.url.startsWith('http') ? ' target="_blank" rel="noopener"' : '') + '>' + esc(l.label) + '</a>').join('') +
        '</div>';
    }
    if (c.overlapping && c.overlapping.length) {
      html += '<div style="margin-bottom:.75rem"><strong style="font-size:.82rem">Overlapping Governments (PostGIS)</strong><ul style="margin:.3rem 0 0 1.1rem;padding:0;font-size:.83rem">' +
        c.overlapping.map(o => '<li>' + esc(o.name) + ' <span class="muted">(' + esc(o.unit_type) + ' · ' + esc(o.state || 'untracked') + ')</span></li>').join('') +
        '</ul></div>';
    }
    if (c.backlinks && c.backlinks.length) {
      html += '<div style="margin-bottom:.75rem"><strong style="font-size:.82rem">Cited In Notes</strong><div class="ask-links" style="margin-top:.3rem">' +
        c.backlinks.map(b => '<a href="' + esc(b.url) + '">[[' + esc(b.slug) + ']]</a>').join('') +
        '</div></div>';
    }
    if (c.excerpt) {
      html += '<details><summary style="cursor:pointer;font-size:.83rem;color:var(--muted)">Linked note / provenance excerpt</summary>' +
        '<pre style="white-space:pre-wrap;font-size:.8rem;margin:.4rem 0 0 0;background:var(--bg);padding:.6rem;border-radius:6px;border:1px solid var(--border)">' + esc(c.excerpt) + '</pre></details>';
    }
    bodyEl.innerHTML = html;
  }
  async function openAsk(schema, id, label) {
    pollToken++;
    cur = { schema: schema || 'workspace', id: id || 'overview', label: label || id || 'Workspace', sessionId: null };
    lastCtx = null;
    titleEl.textContent = cur.label;
    subEl.textContent = 'Loading Midden provenance...';
    bodyEl.innerHTML = '<p class="muted" style="font-size:.88rem">Loading live context from Midden...</p>';
    drawer.classList.add('open');
    backdrop.classList.add('open');
    const resp = await fetch('/ask/context?schema=' + encodeURIComponent(cur.schema) + '&id=' + encodeURIComponent(cur.id));
    const ctx = await resp.json();
    renderContext(ctx, null);
  }
  async function pollAssistantSession(sessionId, sessionUrl, q, token) {
    for (let i = 0; i < 120; i++) {
      if (token !== pollToken) return;
      await new Promise(r => setTimeout(r, 1000));
      if (token !== pollToken) return;
      const resp = await fetch('/assistant/api/sessions/' + encodeURIComponent(sessionId));
      if (!resp.ok) continue;
      const st = await resp.json();
      if (token !== pollToken) return;
      const ansText = st.last_answer || (st.last_error ? ('Error: ' + st.last_error) : '');
      renderContext(lastCtx || {}, {
        question: q,
        session_url: st.session_url || sessionUrl,
        status: st.status || 'running',
        tool_calls: st.tool_calls || [],
        answer: ansText
      });
      if (st.status && st.status !== 'running') {
        subEl.textContent = (cur.schema) + ' · ' + (cur.id) + ' · Assistant (' + st.status + ')';
        return;
      }
    }
  }
  async function submitQuestion(q) {
    if (!q) return;
    const myToken = ++pollToken;
    subEl.textContent = 'Sending to Assistant...';
    renderContext(lastCtx || {}, { question: q, status: 'running', answer: '' });
    const resp = await fetch('/ask/query', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ schema: cur.schema, id: cur.id, question: q, session_id: cur.sessionId || '' })
    });
    const data = await resp.json();
    if (myToken !== pollToken) return;
    if (data.mode === 'assistant' && data.session_id) {
      cur.sessionId = data.session_id;
      renderContext(data.context || {}, {
        question: q,
        session_url: data.session_url,
        status: data.status || 'running',
        answer: data.answer || ''
      });
      pollAssistantSession(data.session_id, data.session_url, q, myToken);
    } else {
      renderContext(data.context || {}, Object.assign({ question: q }, data));
    }
  }
  document.addEventListener('click', (e) => {
    const btn = e.target.closest('[data-ask-schema]');
    if (btn) {
      e.preventDefault();
      e.stopPropagation();
      openAsk(btn.getAttribute('data-ask-schema'), btn.getAttribute('data-ask-id'), btn.getAttribute('data-ask-label'));
      return;
    }
    const chip = e.target.closest('[data-ask-q]');
    if (chip) {
      inputEl.value = chip.getAttribute('data-ask-q');
      submitQuestion(inputEl.value);
    }
  });
  formEl.addEventListener('submit', (e) => {
    e.preventDefault();
    const q = inputEl.value.trim();
    if (q) { submitQuestion(q); inputEl.value = ''; }
  });
  document.getElementById('ask-close').addEventListener('click', close);
  backdrop.addEventListener('click', close);
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') close(); });
})();
</script>|}

(* Full document; [user] is the signed-in identity (None shows a login link). *)
let page ?(code = 200) ?user ~title body =
  let css = if is_workspace () then workspace_css else inspector_css in
  let full_title =
    if is_workspace () then Printf.sprintf "%s — %s" title (workspace_name ())
    else title
  in
  let drawer =
    if Option.is_some user && is_workspace () then ask_drawer_html else ""
  in
  let live_css, live_js = live_overrides () in
  let live_css_tag =
    if live_css <> "" then Printf.sprintf "<style id=\"tuna-live-css\">\n%s\n</style>" live_css
    else ""
  in
  let live_js_tag =
    if live_js <> "" then Printf.sprintf "<script id=\"tuna-live-js\">\n%s\n</script>" live_js
    else ""
  in
  let favicon_tag = favicon_link_tag () in
  Web.html ~code
    (Printf.sprintf
       {|<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1"/>
<title>%s</title>
%s<script src="/static/htmx.min.js"></script>
<style>
%s
</style>
%s
</head>
<body>
%s
<main>
%s
</main>
%s
%s
</body>
</html>|}
       (esc full_title) favicon_tag css live_css_tag (nav user) body drawer live_js_tag)

(* 404 rendered inside the shell (no-JS navigable error surface). *)
let not_found ?(user : S.identity option) what =
  page ?user ~code:404 ~title:"Not found"
    (Printf.sprintf
       {|<h2>Not found</h2><p class="err">%s</p><p><a href="/">Back home</a></p>|}
       (esc what))

let err_page ?(code = 400) ?(user : S.identity option) msg =
  page ?user ~code ~title:"Error"
    (Printf.sprintf {|<h2>Error</h2><p class="err">%s</p><p><a href="/">Back</a></p>|} (esc msg))
