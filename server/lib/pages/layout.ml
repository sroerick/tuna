(* Tuna_server.Pages.Layout: the page shell + small HTML helpers.

   Everything is server-rendered strings (PP-style); htmx progressively
   enhances — every interactive control also works as a plain form/POST
   ending in a redirect, so the UI degrades to pure HTML with JS
   disabled.  htmx requests (HX-Request: true) get fragments instead.

   Responders here return response promises directly. *)

module S = Tuna_store.Store

let esc = Web.html_escape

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

let is_workspace () =
  match Sys.getenv_opt "TUNA_UI_MODE" with
  | Some m -> String.lowercase_ascii (String.trim m) = "workspace"
  | None -> false

let workspace_name () =
  match Sys.getenv_opt "TUNA_WORKSPACE_NAME" with
  | Some s when String.trim s <> "" -> String.trim s
  | _ -> "Workspace"

let nav user =
  if is_workspace () then
    let brand = esc (workspace_name ()) in
    let right =
      match user with
      | Some i ->
          Printf.sprintf
            {|<div class="nav-right"><details class="engine-menu"><summary>Engine</summary><div class="engine-drop"><a href="/frag/runs">Runs</a><a href="/grants">Grants</a><a href="/identities">Identities</a><a href="/repl">REPL</a><a href="/prims">Prims</a><a href="/code">Code</a></div></details><span class="who">%s</span><a class="nav-quiet" href="/logout">Sign out</a></div>|}
            (esc i.S.i_name)
      | None -> {|<div class="nav-right"><a href="/login">Sign in</a></div>|}
    in
    let links =
      match user with
      | Some _ ->
          {|<div class="nav-links"><a href="/pipes">Pipes</a><a href="/coverage">Coverage</a><a href="/notes">Notes</a><a href="/todo">Tasks</a><a href="/feedback">Feedback</a><a href="/assistant">Assistant</a></div>|}
      | None -> ""
    in
    Printf.sprintf
      {|<header class="ws-header"><nav class="ws-nav"><a class="ws-brand" href="/">%s</a>%s%s</nav></header>|}
      brand links right
  else
    let who =
      match user with
      | Some i ->
          Printf.sprintf {|<span class="who">%s</span> <a href="/logout">logout</a>|}
            (esc i.S.i_name)
      | None -> {|<a href="/login">login</a>|}
    in
    Printf.sprintf
      {|<nav><a href="/">runs</a> <a href="/repl">repl</a> <a href="/grants">grants</a> <a href="/identities">identities</a> <a href="/todo">todo</a> <a href="/notes">notes</a> <a href="/pipes">pipes</a> <a href="/coverage">coverage</a> <a href="/feedback">feedback</a> <a href="/assistant">assistant</a> <a href="/prims">prims</a> <a href="/claims">claims</a> <a href="/welcome">welcome</a> <a href="/code">code</a> %s</nav>|}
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
  font-weight: 700;
  font-size: 1.05rem;
  color: var(--ink);
  letter-spacing: -0.01em;
}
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
details.treebox summary { cursor: pointer; color: var(--muted); font-size: .88rem; }|}

(* Full document; [user] is the signed-in identity (None shows a login link). *)
let page ?(code = 200) ?user ~title body =
  let css = if is_workspace () then workspace_css else inspector_css in
  let full_title =
    if is_workspace () then Printf.sprintf "%s — %s" title (workspace_name ())
    else title
  in
  Web.html ~code
    (Printf.sprintf
       {|<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1"/>
<title>%s</title>
<script src="/static/htmx.min.js"></script>
<style>
%s
</style>
</head>
<body>
%s
<main>
%s
</main>
</body>
</html>|}
       (esc full_title) css (nav user) body)

(* 404 rendered inside the shell (no-JS navigable error surface). *)
let not_found ?(user : S.identity option) what =
  page ?user ~code:404 ~title:"Not found"
    (Printf.sprintf
       {|<h2>Not found</h2><p class="err">%s</p><p><a href="/">Back home</a></p>|}
       (esc what))

let err_page ?(code = 400) ?(user : S.identity option) msg =
  page ?user ~code ~title:"Error"
    (Printf.sprintf {|<h2>Error</h2><p class="err">%s</p><p><a href="/">Back</a></p>|} (esc msg))
