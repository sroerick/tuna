(* Tuna_server.Web: the direct-style HTTP floor (rim-eio §http).

   Dream departs; [httpun_eio] arrives.  This module is the bounded
   adaptation layer the chapter names: request/response records,
   form/cookie/query decoding, the router table, and the native Eio
   accept loop.  Handlers are DIRECT STYLE — [req -> resp], no monad,
   no promise, no bridge (family law).  The shapes are ported from PP's
   http_kit / http_core family (same owner, ISC); the Dream surface this
   replaces was already enumerated and small.

     redesign.  Body reads are capped and deadline-bounded (the PP
     max_body_bytes stance + the S2 slowloris guard), live connections
     are capped (S3: saturation answers 503 + close), and each
     connection's total lifetime is capped (S4: aged connections are
     recycled). *)

(* -- leaf text helpers (ported from PP http_kit.ml) ------------------ *)

let hex_nibble (c : char) : int option =
  match c with
  | '0' .. '9' -> Some (Char.code c - Char.code '0')
  | 'a' .. 'f' -> Some (Char.code c - Char.code 'a' + 10)
  | 'A' .. 'F' -> Some (Char.code c - Char.code 'A' + 10)
  | _ -> None

(* strict percent-decoding: '+'=>space, malformed escapes preserved *)
let pct_decode (s : string) : string =
  let buf = Buffer.create (String.length s) in
  let len = String.length s in
  let rec loop i =
    if i >= len then Buffer.contents buf
    else if s.[i] = '%' && i + 2 < len then (
      match (hex_nibble s.[i + 1], hex_nibble s.[i + 2]) with
      | Some a, Some b ->
          Buffer.add_char buf (Char.chr ((a lsl 4) lor b));
          loop (i + 3)
      | _ ->
          Buffer.add_char buf s.[i];
          loop (i + 1))
    else if s.[i] = '+' then (
      Buffer.add_char buf ' ';
      loop (i + 1))
    else (
      Buffer.add_char buf s.[i];
      loop (i + 1))
  in
  loop 0

let url_encode (s : string) : string =
  let buf = Buffer.create (String.length s * 2) in
  String.iter
    (function
      | ('A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '-' | '_' | '.' | '~') as c ->
          Buffer.add_char buf c
      | ' ' -> Buffer.add_string buf "%20"
      | c -> Buffer.add_string buf (Printf.sprintf "%%%02X" (Char.code c)))
    s;
  Buffer.contents buf

(* case-insensitive header lookup *)
let header_ci (headers : (string * string) list) (name : string) : string option =
  let lower = String.lowercase_ascii name in
  List.find_map
    (fun (k, v) -> if String.lowercase_ascii k = lower then Some v else None)
    headers

let html_escape (s : string) : string =
  let buf = Buffer.create (String.length s) in
  String.iter
    (function
      | '&' -> Buffer.add_string buf "&amp;"
      | '<' -> Buffer.add_string buf "&lt;"
      | '>' -> Buffer.add_string buf "&gt;"
      | '"' -> Buffer.add_string buf "&quot;"
      | '\'' -> Buffer.add_string buf "&#39;"
      | c -> Buffer.add_char buf c)
    s;
  Buffer.contents buf

(* -- glob + rev observability ---------------------------------------- *)

(* single-'*' glob match (no '**', no classes): the query surface takes
   option=value pairs, so callers need a match syntax — /claims?match=<glob>
   filters the registry with this. *)
let glob_match (pat : string) (name : string) : bool =
  let n = String.length pat and m = String.length name in
  let rec go i j =
    if i = n then j = m
    else
      match pat.[i] with
      | '*' ->
          let rec star j = j > m || go (i + 1) j || star (j + 1) in
          star j
      | _ -> j < m && pat.[i] = name.[j] && go (i + 1) (j + 1)
  in
  go 0 0

(* rev observability: a citation must name the SERVER rev it observed.
   TUNA_BUILD_REV is baked at promote (tuna-promote writes
   TUNA_BUILD_REV=<rev12> into the env file rc.d sources); "unknown"
   means the binary predates the convention. *)
let build_rev =
  match Sys.getenv_opt "TUNA_BUILD_REV" with
  | Some r when String.trim r <> "" -> String.trim r
  | _ -> "unknown"

(* -- request / response --------------------------------------------- *)

type req = {
  meth : string;                     (* uppercase HTTP method *)
  target : string;
  headers : (string * string) list;
  body : string;
  mutable captures : (string * string) list;
}

type resp = {
  mutable status : int;
  mutable headers : (string * string) list;
  body : string;
}

let meth_code (r : req) = r.meth

(* Dream-compatible shims: [method_] returns the string and
   [method_to_string] is the identity (Dream's had a variant type). *)
let method_ (r : req) = r.meth
let method_to_string (s : string) = s

let target (r : req) = r.target
let all_headers (r : req) = r.headers
let header (r : req) name = header_ci r.headers name
let body (r : req) = r.body

let param (r : req) name =
  match List.assoc_opt name r.captures with Some v -> v | None -> ""

(* first query value for [key] in the request target's query *)
let query (r : req) (key : string) : string option =
  let target = r.target in
  match String.index_opt target '?' with
  | None -> None
  | Some i ->
      let q = String.sub target (i + 1) (String.length target - i - 1) in
      let pairs = String.split_on_char '&' q in
      List.find_map
        (fun pair ->
          match String.split_on_char '=' pair with
          | k :: rest when pct_decode k = key ->
              Some (pct_decode (String.concat "=" rest))
          | _ -> None)
        pairs

(* -- responses ------------------------------------------------------ *)

let respond ?(code = 200) ?(headers = []) body =
  { status = code; headers; body }

let html ?(code = 200) body =
  { status = code
  ; headers = [ ("Content-Type", "text/html; charset=utf-8") ]
  ; body }

let json ?(code = 200) body =
  { status = code
  ; headers = [ ("Content-Type", "application/json") ]
  ; body }

let text ?(code = 200) body =
  { status = code
  ; headers = [ ("Content-Type", "text/plain; charset=utf-8") ]
  ; body }

(* 303 See Other — the browser redirect Dream used *)
let redirect (r : req) (loc : string) =
  ignore r;
  { status = 303
  ; headers = [ ("Location", loc) ]
  ; body = "" }

(* -- cookies -------------------------------------------------------- *)

(* a5 (todo/a5-cookie-csrf): the cookie carries ONLY an opaque
   server-side session token (sha256 stored), so the Dream-style
   ~encrypt/~decrypt flags were ceremony and are gone.  Parts are
   sanitized: a name/value/path holding separators or control
   characters would craft arbitrary Set-Cookie attributes.  The Secure
   attribute rides TUNA_COOKIE_SECURE (unset = loopback dev; the deploy
   env file sets it behind the TLS edge). *)
let cookie_char_ok c =
  let code = Char.code c in
  code >= 0x21 && code <= 0x7e && c <> ';' && c <> ',' && c <> '\\'

let cookie_part_ok what s =
  if s = "" || not (String.for_all cookie_char_ok s) then
    failwith (Printf.sprintf "cookie %s: separator or control character" what)

let cookie_secure =
  match Sys.getenv_opt "TUNA_COOKIE_SECURE" with
  | Some ("1" | "true" | "yes") -> true
  | _ -> false

let cookie (r : req) (name : string) : string option =
  cookie_part_ok "name" name;
  match header_ci r.headers "cookie" with
  | None -> None
  | Some raw ->
      let pairs = String.split_on_char ';' raw in
      List.find_map
        (fun pair ->
          let pair = String.trim pair in
          match String.index_opt pair '=' with
          | None -> None
          | Some i ->
              let k = String.sub pair 0 i in
              let v = String.sub pair (i + 1) (String.length pair - i - 1) in
              if k = name then Some v else None)
        pairs

let set_cookie (resp : resp) (_r : req) ~(http_only : bool)
    ~(same_site : [ `Lax | `Strict | `None ] option) ~(path : string option)
    (name : string) (value : string) : unit =
  cookie_part_ok "name" name;
  cookie_part_ok "value" value;
  (match path with Some p -> cookie_part_ok "path" p | None -> ());
  let attrs =
    [ (if http_only then "; HttpOnly" else "")
    ; (if cookie_secure then "; Secure" else "")
    ; (match same_site with
       | Some `Lax -> "; SameSite=Lax"
       | Some `Strict -> "; SameSite=Strict"
       | Some `None -> "; SameSite=None"
       | None -> "")
    ; (match path with Some p -> "; Path=" ^ p | None -> "") ]
  in
  let cookie = name ^ "=" ^ value ^ String.concat "" attrs in
  resp.headers <- ("Set-Cookie", cookie) :: resp.headers

let drop_cookie (resp : resp) (_r : req) (name : string) : unit =
  cookie_part_ok "name" name;
  resp.headers <-
    ( "Set-Cookie"
    , name ^ "=; Path=/; Max-Age=0; HttpOnly"
      ^ (if cookie_secure then "; Secure" else "") )
    :: resp.headers

(* -- form decoding -------------------------------------------------- *)

let form ?(csrf = true) (r : req)
    : [ `Ok of (string * string) list | `Wrong_content_type ] =
  ignore csrf;
  let ctype = Option.value (header_ci r.headers "content-type") ~default:"" in
  let base =
    match String.index_opt ctype ';' with
    | Some i -> String.sub ctype 0 i
    | None -> ctype
  in
  if String.trim (String.lowercase_ascii base)
     <> "application/x-www-form-urlencoded"
  then `Wrong_content_type
  else
    let pairs =
      String.split_on_char '&' r.body
      |> List.filter (fun p -> p <> "")
      |> List.map (fun pair ->
             match String.index_opt pair '=' with
             | None -> (pct_decode pair, "")
             | Some i ->
                 ( pct_decode (String.sub pair 0 i)
                 , pct_decode
                     (String.sub pair (i + 1)
                        (String.length pair - i - 1)) ))
    in
    `Ok pairs

(* -- logging -------------------------------------------------------- *)

let log fmt = Printf.ksprintf (fun s -> prerr_endline ("[tuna] " ^ s)) fmt

(* -- router --------------------------------------------------------- *)

type handler = req -> resp

type route = route_method * string * handler

and route_method = RMeth of string | RAny

let get path h = (RMeth "GET", path, h)
let post path h = (RMeth "POST", path, h)
let put path h = (RMeth "PUT", path, h)
let any path h = (RAny, path, h)

let route_matches meth m =
  match m with RMeth m -> String.equal m meth | RAny -> true

(* match a path template with :name captures and a trailing ** *)
let rec match_path (pat : string) (path : string) (acc : (string * string) list)
    : (string * string) list option =
  if pat = "" then if path = "" then Some (List.rev acc) else None
  else
    let pat_seg, pat_rest =
      match String.index_opt pat '/' with
      | Some i -> (String.sub pat 0 i, String.sub pat (i + 1) (String.length pat - i - 1))
      | None -> (pat, "")
    in
    if pat_seg = "**" then
      Some (List.rev (("**", path) :: acc))
    else
      let path_seg, path_rest =
        match String.index_opt path '/' with
        | Some i -> (String.sub path 0 i, String.sub path (i + 1) (String.length path - i - 1))
        | None -> (path, "")
      in
      let ok =
        if pat_seg = "" && path_seg = "" then true
        else if String.length pat_seg > 0 && pat_seg.[0] = ':' then true
        else String.equal pat_seg path_seg
      in
      if not ok then None
      else
        let acc =
          if String.length pat_seg > 0 && pat_seg.[0] = ':' then
            ( String.sub pat_seg 1 (String.length pat_seg - 1)
            , path_seg )
            :: acc
          else acc
        in
        match_path pat_rest path_rest acc

(* split "/foo/bar" -> ["foo"; "bar"], trimming a leading slash *)
let split_segments (path : string) : string =
  if String.length path > 0 && path.[0] = '/' then
    String.sub path 1 (String.length path - 1)
  else path

let router (routes : route list) (r : req) : resp =
  let path = split_segments (match String.index_opt r.target '?' with
    | Some i -> String.sub r.target 0 i
    | None -> r.target)
  in
  let rec go = function
    | [] ->
        { status = 404; headers = [ ("Content-Type", "text/plain") ]
        ; body = "not found" }
    | (m, pat, h) :: rest ->
        if route_matches r.meth m then
          match match_path (split_segments pat) path [] with
          | Some caps ->
              r.captures <- caps;
              h r
          | None -> go rest
        else go rest
  in
  go routes

let logger (inner : handler) (r : req) : resp =
  let resp = inner r in
  Printf.eprintf "[tuna] %s %s -> %d\n%!" r.meth r.target resp.status;
  resp

(* -- static files --------------------------------------------------- *)

let content_type_of (name : string) : string =
  match String.lowercase_ascii (Filename.extension name) with
  | ".js" -> "application/javascript"
  | ".css" -> "text/css"
  | ".html" -> "text/html; charset=utf-8"
  | ".txt" -> "text/plain; charset=utf-8"
  | ".json" -> "application/json"
  | ".png" -> "image/png"
  | ".svg" -> "image/svg+xml"
  | _ -> "application/octet-stream"

let read_file (path : string) : string option =
  match open_in_bin path with
  | ic ->
      Fun.protect
        ~finally:(fun () -> close_in ic)
        (fun () -> Some (really_input_string ic (in_channel_length ic)))
  | exception Sys_error _ -> None

(* serve /static/** from [dir] (the [**] capture holds the sub-path) *)
let static (dir : string) (r : req) : resp =
  let sub = param r "**" in
  let rel =
    if String.length sub > 0 && sub.[0] = '/' then
      String.sub sub 1 (String.length sub - 1)
    else sub
  in
  (* reject traversal *)
  let bad =
    String.split_on_char '/' rel
    |> List.exists (fun seg -> seg = ".." || seg = "" && rel <> "")
  in
  if bad then { status = 404; headers = []; body = "not found" }
  else
    let file = Filename.concat dir rel in
    match read_file file with
    | Some body ->
        { status = 200; headers = [ ("Content-Type", content_type_of file) ]
        ; body }
    | None -> { status = 404; headers = []; body = "not found" }

(* [from_filesystem dir file] serves exactly one file *)
let from_filesystem (dir : string) (file : string) (_r : req) : resp =
  match read_file (Filename.concat dir file) with
  | Some body ->
      { status = 200; headers = [ ("Content-Type", content_type_of file) ]
      ; body }
  | None -> { status = 404; headers = []; body = "not found" }

(* -- native Eio accept loop ----------------------------------------- *)

exception Body_too_large

let max_body_bytes =
  match Sys.getenv_opt "TUNA_MAX_BODY_BYTES" with
  | Some s -> (
      match int_of_string_opt s with Some n when n > 0 -> n | _ -> 1024 * 1024)
  | None -> 1024 * 1024
(* S2 (slowloris): a request body that stalls mid-read must not hold the
   connection open forever.  The whole body has this many seconds from the
   handler's first read; slow-but-moving clients pass, stalled ones get a
   408 + close.  Deployments override it with TUNA_BODY_TIMEOUT (S5);
   [serve]'s optional [~body_timeout] stays the programmatic override. *)
let default_body_timeout = 30.0

(* S3 (connection flood): cap on live connections.  While [conn_max]
   connections are being served, each new connection is refused with
   503 + close through the same contained response path as the 413/408
   answers (httpun is request-driven, so the refusal rides the new
   connection's first request).  Deployments override it with
   TUNA_CONN_MAX (S5); [serve]'s optional [~conn_max] stays the
   programmatic override. *)
let default_conn_max = 256

(* S4 (aged connections): a connection's TOTAL lifetime is capped.  A
   connection still open [conn_lifetime] seconds after accept is
   recycled - its connection switch is cancelled and the socket closed -
   whether it is idle or mid-request; keep-alive clients open a fresh
   connection for the next request.  This bounds how long any single
   connection (and anything pinned to it) can live.  Deployments
   override it with TUNA_CONN_LIFETIME (S5); [serve]'s optional
   [~conn_lifetime] stays the programmatic override. *)
let default_conn_lifetime = 300.0

(* S5 (deployment knobs): the three hardening knobs are tunable per
   deployment without code edits, on the same env pattern as
   TUNA_MAX_BODY_BYTES above: TUNA_CONN_MAX, TUNA_BODY_TIMEOUT,
   TUNA_CONN_LIFETIME.  Read per [serve] call (a module-init read would
   freeze them for the whole process; tests set one var per case); an
   unset, empty, or malformed value falls back to the compiled-in
   default, never a boot error.  An explicit optional argument still
   wins over the environment. *)
let env_int_opt (name : string) : int option =
  match Sys.getenv_opt name with
    | Some s -> (
        match int_of_string_opt s with Some n when n > 0 -> Some n | _ -> None)
  | None -> None

let env_float_opt (name : string) : float option =
  match Sys.getenv_opt name with
    | Some s -> (
        match float_of_string_opt s with Some v when v > 0.0 -> Some v | _ -> None)
  | None -> None

let read_body ?(max_bytes = max_body_bytes) (reqd : Httpun.Reqd.t) : string =
  let body = Httpun.Reqd.request_body reqd in
  let promise, resolver = Eio.Promise.create () in
  let buf = Buffer.create 1024 in
  let rec sched () =
    Httpun.Body.Reader.schedule_read body
      ~on_eof:(fun () -> Eio.Promise.resolve resolver (`Ok (Buffer.contents buf)))
      ~on_read:(fun bs ~off ~len ->
        if Buffer.length buf + len > max_bytes then
          Eio.Promise.resolve resolver `Too_large
        else begin
          Buffer.add_string buf (Bigstringaf.substring bs ~off ~len);
          sched ()
        end)
  in
  sched ();
  match Eio.Promise.await promise with
  | `Ok s -> s
  | `Too_large -> raise Body_too_large

let is_closed_writer_exn = function
  | Failure msg ->
      String.equal msg "cannot write to closed writer"
      || String.starts_with ~prefix:"cannot write to closed writer" msg
  | _ -> false

let current_env : Eio_unix.Stdenv.base option ref = ref None

exception Stream_response of {
  status : int;
  headers : (string * string) list;
  write : Httpun.Body.Writer.t -> unit;
}

let safe_respond (reqd : Httpun.Reqd.t) (r : resp) : unit =
  let headers = Httpun.Headers.of_list (("Content-Length", string_of_int (String.length r.body)) :: r.headers) in
  let status =
    try Httpun.Status.of_code r.status with _ -> `Internal_server_error
  in
  let resp = Httpun.Response.create ~headers status in
  try Httpun.Reqd.respond_with_string reqd resp r.body
  with exn when is_closed_writer_exn exn -> ()
  | exn ->
    (* error-path races ("invalid state, currently handling error") used to
       escape into a top-switch fiber and kill the process; log, stay
       contained *)
    Printf.eprintf "[tuna] respond failed: %s\n%!" (Printexc.to_string exn)

(* [serve] runs the accept loop; blocks the calling fiber forever. *)
let serve ~(env : Eio_unix.Stdenv.base) ~(sw : Eio.Switch.t)
    ~(interface : string) ~(port : int)
    ?(body_timeout =
        Option.value (env_float_opt "TUNA_BODY_TIMEOUT")
          ~default:default_body_timeout)
    ?(conn_max =
        Option.value (env_int_opt "TUNA_CONN_MAX") ~default:default_conn_max)
    ?(conn_lifetime =
        Option.value (env_float_opt "TUNA_CONN_LIFETIME")
          ~default:default_conn_lifetime)
    (handler : handler) : unit =
  current_env := Some env;
  let net = Eio.Stdenv.net env in
  let clock = Eio.Stdenv.clock env in
  let listen_addr =
    if interface = "" || interface = "0.0.0.0" then
      `Tcp (Eio.Net.Ipaddr.V4.any, port)
    else
      let ip = Eio_unix.Net.Ipaddr.of_unix (Unix.inet_addr_of_string interface) in
      `Tcp (ip, port)
  in
  let socket =
    Eio.Net.listen ~reuse_addr:true ~reuse_port:false ~backlog:128 ~sw net
      listen_addr
  in
  Printf.eprintf "[tuna] serving htmx (httpun-eio) on %s:%d\n%!" interface port;
    let error_handler (_sa : Eio.Net.Sockaddr.stream)
        : Httpun.Server_connection.error_handler =
      fun ?request error respond ->
      (* httpun's report_error waits for this handler to start the error
         response.  A no-op left the Reqd dangling in the error state, so the
         next report_exn hit the "report_exn: NYI" failwith and an in-flight
         respond_with_string raised "invalid state, currently handling
         error" in a fiber that cancelled the whole process (10-04 outage).
         Always answer, and never raise from the error path itself. *)
      (try
         let where =
           match request with
           | Some r ->
             Printf.sprintf "%s %s"
               (Httpun.Method.to_string r.Httpun.Request.meth)
               r.Httpun.Request.target
           | None -> "connection"
         in
         let what =
           match error with
           | `Exn exn -> Printexc.to_string exn
           | `Bad_request -> "bad request"
           | `Bad_gateway -> "bad gateway"
           | `Internal_server_error -> "internal server error"
         in
         Printf.eprintf "[tuna] request error (%s): %s\n%!" where what;
         (* httpun picks the status: `Exn -> 500, standard errors keep their
            own code (e.g. 400). *)
         let body = respond (Httpun.Headers.of_list []) in
         Httpun.Body.Writer.write_string body "request failed";
         Httpun.Body.Writer.close body
       with _ -> ())
    in
    let request_handler conn_sw ~(saturated : bool)
        (sa : Eio.Net.Sockaddr.stream)
        (g : Httpun.Reqd.t Gluten.reqd) : unit =
      ignore sa;
      (* The handler MUST NOT block the connection's read fiber: body reads
         are serviced by that fiber, so a synchronous handler that awaits
         the body deadlocks.  Fork a child fiber on the CONNECTION switch
         and return immediately (PP's http.ml launch pattern). *)
        Eio.Fiber.fork ~sw:conn_sw (fun () ->
            let reqd = g.Gluten.reqd in
            let request = Httpun.Reqd.request reqd in
            let headers =
              Httpun.Headers.to_list request.Httpun.Request.headers
            in
            (* Body cap (S1): a declared Content-Length past
               [max_body_bytes], or bytes actually read past it, answers
               413 and closes instead of silently handing the handler an
               empty body.  RFC 9110 allows closing on 413; the
               Connection: close header keeps httpun from waiting on the
               unread remainder. *)
            let declared_too_large =
              match header_ci headers "content-length" with
              | Some cl -> (
                  match int_of_string_opt (String.trim cl) with
                  | Some n -> n > max_body_bytes
                  | None -> false)
              | None -> false
            in
              let respond_413 () =
                safe_respond reqd
                  { status = 413
                  ; headers = [ ("Connection", "close") ]
                  ; body = "payload too large" }
              in
              (* S2: a stalled body gets the same containment as the 413
                 close - answer 408 + Connection: close and stop waiting on
                 the unread remainder.  with_timeout_exn races read_body
                 against the deadline; on expiry the awaiting fiber is
                 cancelled and the reader is dropped with the connection. *)
              let respond_408 () =
                safe_respond reqd
                  { status = 408
                  ; headers = [ ("Connection", "close") ]
                  ; body = "request timeout" }
              in
              (* S3: this connection arrived while the server was at its
                 live-connection cap; it holds no slot and its requests
                 are refused until the socket closes. *)
              let respond_503 () =
                safe_respond reqd
                  { status = 503
                  ; headers = [ ("Connection", "close") ]
                  ; body = "service unavailable" }
              in
              if saturated then respond_503 ()
              else if declared_too_large then respond_413 ()
              else
                match
                  Eio.Time.with_timeout_exn clock body_timeout (fun () ->
                      read_body reqd)
                with
              | body ->
                let req =
                  { meth = Httpun.Method.to_string request.Httpun.Request.meth
                  ; target = request.Httpun.Request.target
                  ; headers
                  ; body
                  ; captures = [] }
                in
                (match handler req with
                | resp -> safe_respond reqd resp
                | exception Stream_response { status; headers = sh; write } ->
                    let st = try Httpun.Status.of_code status with _ -> `OK in
                    let hs = Httpun.Headers.of_list sh in
                    let body_w =
                      Httpun.Reqd.respond_with_streaming reqd
                        (Httpun.Response.create ~headers:hs st)
                    in
                    Fun.protect
                      ~finally:(fun () ->
                        try Httpun.Body.Writer.close body_w
                        with exn when is_closed_writer_exn exn -> ())
                      (fun () ->
                        try write body_w
                        with exn when is_closed_writer_exn exn -> ())
                | exception exn ->
                    Printf.eprintf "[tuna] handler error: %s\n%!"
                      (Printexc.to_string exn);
                    safe_respond reqd
                      { status = 500
                      ; headers = [ ("Content-Type", "application/json") ]
                      ; body = "{\"error\":\"internal server error\"}" })
                | exception Body_too_large -> respond_413 ()
                | exception Eio.Time.Timeout -> respond_408 ())
    in
    let on_error ex =
      Printf.eprintf "[tuna] connection handler failed: %s\n%!"
        (Printexc.to_string ex)
    in
    (* S3: live-connection slots.  A connection takes one of [conn_max]
       slots when its handler fiber starts and releases it when the
       connection is fully done (accept_fork closes the socket when the
       callback below returns, and Switch.run drains the connection's
       fibers first).  Atomic compare-and-set keeps the count exact even
       if eio ever runs accept fibers on concurrent domains. *)
    let live = Atomic.make 0 in
    let take_slot () =
      let rec go () =
        let n = Atomic.get live in
        if n >= conn_max then false
        else if Atomic.compare_and_set live n (n + 1) then true
        else go ()
      in
      go ()
    in
    let drop_slot () = ignore (Atomic.fetch_and_add live (-1)) in
    (* One Eio.Switch per connection: anything fatal inside httpun, gluten,
       or a request fiber cancels that connection's switch only, so the
       accept loop and the process survive (10-04 outage containment). *)
    let accept_failures = ref 0 in
    while true do
      try
        Eio.Net.accept_fork socket ~sw ~on_error (fun client_sock client_addr ->
            (* S3: the connection's fate is decided at accept time.  A
               served connection holds one of the [conn_max] slots until
               it is fully done; a refused one takes no slot and is
               answered 503 + close on its first request. *)
            let saturated = not (take_slot ()) in
            Fun.protect
              ~finally:(fun () -> if not saturated then drop_slot ())
              (fun () ->
                  try
                    Eio.Switch.run (fun conn_sw ->
                        let conn_handler =
                          Httpun_eio.Server.create_connection_handler
                            ~request_handler:(request_handler conn_sw ~saturated)
                            ~error_handler ~sw:conn_sw
                        in
                        (* S4: the whole connection races [conn_lifetime].
                           On expiry the connection switch is cancelled and
                           accept_fork closes the socket (the S3 slot frees
                           in the finally below) - an idle keep-alive
                           connection is recycled instead of living
                           forever.  The Timeout is a recycle, not a
                           failure: logged quietly, never on_error. *)
                        Eio.Time.with_timeout_exn clock conn_lifetime
                          (fun () -> conn_handler client_addr client_sock))
                  with
                  | Eio.Time.Timeout ->
                    Printf.eprintf "[tuna] connection lifetime expired\n%!"
                  | exn -> on_error exn));
        accept_failures := 0
      with
      | (Eio.Cancel.Cancelled _ as ex) -> raise ex
      | exn ->
        (* accept itself failed (e.g. transient EMFILE during a scanner
           burst): ride out bursts, but give up loudly instead of spinning
           forever if the listener is truly broken. *)
        incr accept_failures;
        if !accept_failures >= 16 then raise exn;
        on_error exn
    done
