(* Tuna_server.Notes_seed — the notes chapter's program tier
   (borg/notes.borg, mirroring Board_seed).

   OWNER: a dedicated non-admin identity `notes` (token via TUNA_NOTES_TOKEN,
   generated and printed ONCE otherwise; only its sha256 is stored).

   The seven member programs (notes-list/get/put/del/links-of/link-put/
   link-del) live as scripts/dialect/notes-*.sabra and are embedded by dune
   (Notes_embed).  Boot seeds each as an ordinary def round under the `notes`
   identity; unchanged sources journal nothing. *)

open Tuna_store.Direct
module S = Tuna_store.Store

let identity_name = "notes"
let token_env = "TUNA_NOTES_TOKEN"

let ensure_identity pool =
  S.fetch_identity_by_name pool identity_name >>= function
  | Some i -> return i
  | None ->
      let token, generated =
        match Sys.getenv_opt token_env with
        | Some t when t <> "" -> (t, false)
        | _ -> (Tokens.random_token_hex (), true)
      in
      S.bootstrap_identity pool ~is_admin:false ~name:identity_name ~token ()
      >>= fun i ->
      if generated then (
        print_string (token_env ^ "=" ^ token ^ "\n\n");
        flush stdout);
      Web.log "boot: created notes identity %s" i.S.i_id;
      return i

let seed pool ~execute () =
  ensure_identity pool >>= fun i ->
  S.dict_list pool ~identity_id:i.S.i_id >>= fun existing ->
  let have = List.map (fun d -> (d.S.d_name, d.S.d_ternary)) existing in
  let srcs = List.map (fun (n, s) -> (n, String.trim s)) Notes_embed.programs in
  let needs name src =
    match List.assoc_opt name have with
    | None -> return true
    | Some tern -> (
        S.fetch_program pool (Tuna.Hash.hex_of_trits tern) >>= function
        | Some p -> (
            match p.S.p_source with
            | Some stored -> return (String.trim stored <> src)
            | None -> return true)
        | None -> return true)
  in
  let rec go = function
    | [] -> return ()
    | (name, src) :: rest ->
        needs name src >>= fun stale ->
        if not stale then go rest
        else
          execute ~caller:i.S.i_id ~command:("def " ^ name ^ " " ^ src)
          >>= fun _ -> go rest
  in
  go srcs

let boot pool ~execute () = seed pool ~execute ()

let program_hash pool ~name : (string, string) result =
  ensure_identity pool >>= fun i ->
  S.dict_list pool ~identity_id:i.S.i_id >>= fun rows ->
  match List.find_opt (fun d -> d.S.d_name = name) rows with
  | None -> return (Error ("notes program " ^ name ^ " is not seeded"))
  | Some d -> return (Ok (Tuna.Hash.hex_of_trits d.S.d_ternary))
