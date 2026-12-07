(* Tuna CLI: thin terminal clients.

   Subcommands:
     tuna eval <corpus-file>     evaluate a corpus entry (M3 harness)
     tuna compile <source-file>  compile a surface s-expr program
                                 (M4); prints hash/ternary/size/steps
     tuna eval-compiled <ternary> [args...] [--fuel N] [--cap N]
                                 apply a ternary program to ternary args
     tuna eval-source <source-file> [arg-terms...] [--fuel N] [--cap N]
                                 compile a source program and each arg
                                 term, then apply (borg/local.borg L1)
     tuna run <source-file> [arg-terms...] [--grant PRIM]... [--allow-host H]...
              [--dir D] [--fuel N] [--cap N] [--semantics S]
                                 a journaled run with prims answered by the
                                 local host; seals a derivation record that
                                 tools/deriv-check verifies (borg/local.borg L3)
     tuna repl [--dir D] [--identity N] [--input TERM]... [--fuel N]
               [--cap N] [--semantics S] [--grant PRIM]... [--allow-host H]...
                                 the REPL grammar over a local directory
                                 (borg/local.borg L2/L3): one command per
                                 stdin line, rounds as on /api/repl; eval
                                 and def rounds answer prims under grants

   TYPED I/O (borg/local.borg L4): --in TYPE (repeatable, in order) and
   --out TYPE take the SAME type grammar as POST /api/tool/run, written
   as one JSON value on the command line and read through the same codec
   library (Tuna_codec.Json_codec).  With --in the positional arguments
   are JSON values, not source terms.  Without a type the CLI prints
   ternary, since trees are untyped.

   Source compiles resolve names against the frozen stdlib
   (Tuna_stdlib.Std_dict, borg/local.borg L1): lambda param > std >
   reader builtins, as on a server for an identity with no defs. *)

let read_file path =
  try
    let ic = open_in path in
    let n = in_channel_length ic in
    let s = really_input_string ic n in
    close_in ic;
    s
  with Sys_error msg -> prerr_endline msg; exit 2

let print_result = function
  | Tuna_interp.Eval.Normal (t, steps) ->
      Printf.printf "normal %s %d\n" (Tuna.Canon.encode t) steps
  | Tuna_interp.Eval.Loop steps ->
      Printf.printf "loop - %d\n" steps
  | Tuna_interp.Eval.Fuel_exhausted steps ->
      Printf.printf "fuel_exhausted - %d\n" steps
  | Tuna_interp.Eval.Size_exhausted steps ->
      Printf.printf "size_exhausted - %d\n" steps
  | Tuna_interp.Eval.Deadline_exceeded steps ->
      Printf.printf "deadline_exceeded - %d\n" steps

(* typed I/O (borg/local.borg L4): --in TYPE / --out TYPE take the
   tool-language T4 type grammar, written as one JSON value on the
   command line, through the SAME codec library POST /api/tool/run
   links (Tuna_codec.Json_codec) - so the CLI adds no second grammar.
   Without a type the CLI keeps printing ternary. *)
module C = Tuna_codec.Json_codec
module J = Yojson.Basic

let codec_type flag s =
  match C.ty_of_json ~path:flag (J.from_string s) with
  | Ok t -> t
  | Error m -> prerr_endline (flag ^ ": " ^ m); exit 2

let codec_value flag ty s =
  (* the flag is the JSON path root, so an error names it as the server
     names inputs[0].value: --in: $.exit *)
  match C.encode ~path:(flag ^ ": $") ty (J.from_string s) with
  | Ok t -> t
  | Error m -> prerr_endline m; exit 2

(* the answer through --out, printed as the JSON value /api/tool/run
   answers in its "result" field; a tree that does not have the declared
   shape is a result_error, as on the server (the run still happened) *)
let print_typed_tree out_ty ternary =
  let ty = codec_type "--out" out_ty in
  match Tuna.Canon.of_string ternary with
  | Error (_, m) -> Printf.printf "result_error %s\n" m
  | Ok t -> (
      match C.decode ~path:"result" ty t with
      | Ok v -> Printf.printf "result %s\n" (J.to_string v)
      | Error m -> Printf.printf "result_error %s\n" m)

let print_result_typed out_ty = function
  | Tuna_interp.Eval.Normal (t, _) as r ->
      print_typed_tree out_ty (Tuna.Canon.encode t);
      print_result r
  | r -> print_result r

let read_corpus path =
  let program = ref "" and args = ref [] and fuel = ref 1000 and cap = ref 1000 in
  (try
     let ic = open_in path in
     (try
        while true do
          let line = input_line ic in
          let line = String.trim line in
          if line <> "" && line.[0] <> '#' then (
            match String.index_opt line ' ' with
            | None -> ()
            | Some sp ->
                let key = String.sub line 0 sp in
                let val_ = String.trim (String.sub line (sp + 1) (String.length line - sp - 1)) in
                match key with
                | "program" -> program := val_
                | "arg" -> args := val_ :: !args
                | "fuel" -> fuel := int_of_string val_
                | "size_cap" -> cap := int_of_string val_
                | _ -> ())
        done
      with End_of_file -> close_in ic)
   with Sys_error msg -> prerr_endline msg; exit 2);
  (match Tuna.Canon.of_string !program with
  | Ok program -> (program, List.rev_map Tuna.Canon.parse !args, !fuel, !cap)
  | Error (off, msg) ->
      prerr_endline (Printf.sprintf "program parse error at %d: %s" off msg);
      exit 2)

(* compile a source string against the selected stdlib (`v1` default, or
   proof-carrying `v2`); answers the artifact and the lock (each std name
   the source resolved, with its sha256, sorted and deduplicated). *)
let compile_std ?(stdlib = "v1") src =
  let dict, all_rows =
    match stdlib with
    | "v1" -> (Tuna_stdlib.Std_dict.dictionary (), Tuna_stdlib.Std_dict.rows)
    | "v2" -> (Tuna_stdlib.Std_dict.dictionary_v2 (), Tuna_stdlib.Std_dict.rows_v2)
    | other -> prerr_endline ("unknown --stdlib " ^ other ^ " (expected v1 or v2)"); exit 2
  in
  let resolved = ref [] in
  try
    let art =
      Tuna_compiler.Bracket.compile_source
        ~dictionary:dict
        ~on_resolve:(fun name _off -> resolved := name :: !resolved)
        src
    in
    let lock =
      List.sort_uniq compare !resolved
      |> List.filter_map (fun name ->
             List.find_map
               (fun (n, h, _) -> if n = name then Some (n, h) else None)
               all_rows)
    in
    (art, lock)
  with
  | Tuna_compiler.Ir.Error (p, msg) ->
      prerr_endline (Printf.sprintf "compile error: %s" (Tuna_compiler.Ir.show_error (p, msg)));
      exit 1
  | Tuna_compiler.Bracket.Compile_failed msg ->
      prerr_endline (Printf.sprintf "compile failed: %s" msg);
      exit 1

let compile_cmd argv off =
  let stdlib = ref "v1" in
  let path = ref None in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--stdlib" when i + 1 < Array.length argv ->
          stdlib := argv.(i + 1); go (i + 2)
      | a when !path = None -> path := Some a; go (i + 1)
      | a -> prerr_endline ("compile: unexpected argument " ^ a); exit 2
  in
  go off;
  let p = match !path with Some p -> p | None -> prerr_endline "compile: missing source file"; exit 2 in
  let art, lock = compile_std ~stdlib:!stdlib (read_file p) in
  Printf.printf
    "hash %s\ntrihex 0t%s\nternary %s\nsize %d\nsteps %d\n"
    art.hash_hex (Tuna.Trihex.encode art.tree) art.ternary
    (Tuna.Tree.size art.tree) art.steps;
  List.iter (fun (n, h) -> Printf.printf "lock %s %s\n" n h) lock

(* the run's inputs: either source TERMS (no --in) or JSON values typed
   by the --in types, one value per type, in order *)
let run_inputs positional ins =
  match ins with
  | [] ->
      let compiled = List.map compile_std positional in
      (List.map (fun (a, _) -> a.Tuna_compiler.Bracket.tree) compiled,
       List.concat_map snd compiled)
  | types ->
      if List.length types <> List.length positional then (
        prerr_endline "input: one JSON value per --in TYPE"; exit 2);
      let types = List.map (codec_type "--in") types in
      (List.map2 (codec_value "--in") types positional, [])

(* run flags shared by eval-compiled, eval-source and run: argv from
   [first] on is positional args plus optional --fuel/--cap/--semantics
   (v0 canonical | v1 distinct-work | fast1-fast3 accelerated) and the
   typed-I/O flags --in TYPE / --out TYPE (L4). *)
let parse_run_flags argv first =
  let fuel = ref 10000 and cap = ref 10000 and rest = ref [] in
  let mode = ref Tuna_interp.Eval.Canonical in
  let accel = ref None in
  let ins = ref [] and out = ref None in
  let rec go i =
    if i >= Array.length argv then ()
    else
      match argv.(i) with
      | "--fuel" -> fuel := int_of_string argv.(i + 1); go (i + 2)
      | "--cap" -> cap := int_of_string argv.(i + 1); go (i + 2)
      | "--in" -> ins := argv.(i + 1) :: !ins; go (i + 2)
      | "--out" -> out := Some argv.(i + 1); go (i + 2)
      | "--semantics" ->
          mode :=
            (match argv.(i + 1) with
             | "v1" -> Tuna_interp.Eval.Sharing
             | _ -> Tuna_interp.Eval.Canonical);
          (* fast1 (borg/eval-modes.borg E2): v0 counting + accelerators *)
          accel := Tuna_interp.Accel.registry_of_semantics argv.(i + 1);
          go (i + 2)
      | arg -> rest := arg :: !rest; go (i + 1)
  in
  go first;
  (!fuel, !cap, !mode, !accel, List.rev !ins, !out, List.rev !rest)

let eval_compiled_cmd argv off =
  (* argv.(off) = program ternary or 0t<trihex>, then args and run flags *)
  let fuel, cap, mode, accel, ins, out, rest = parse_run_flags argv (off + 1) in
  let parse_arg s =
    match Tuna.Canon.parse_any s with
    | Ok p -> p
    | Error (off', msg) ->
        prerr_endline (Printf.sprintf "tree parse error at %d: %s" off' msg);
        exit 2
  in
  let program =
    match Tuna.Canon.parse_any argv.(off) with
    | Ok p -> p
    | Error (off', msg) ->
        prerr_endline (Printf.sprintf "program parse error at %d: %s" off' msg);
        exit 2
  in
  let args =
    match ins with
    | [] -> List.map parse_arg rest
    | _ -> fst (run_inputs rest ins)
  in
  let result =
    Tuna_interp.Eval.eval ~fuel ~size_cap:cap ~mode ?accel ~program args
  in
  match out with
  | None -> print_result result
  | Some t -> print_result_typed t result

let eval_source_cmd argv off =
  (* argv.(off) = source file; each positional arg is either a source
     TERM compiled against the same dictionary (a raw tree is
     %<ternary>) or, with --in, a JSON value typed by those types *)
  let fuel, cap, mode, accel, ins, out, rest = parse_run_flags argv (off + 1) in
  let art, lock = compile_std (read_file argv.(off)) in
  let args, arg_lock = run_inputs rest ins in
  (* one lock for the whole run: program and arg terms *)
  let lock = List.sort_uniq compare (lock @ arg_lock) in
  Printf.printf "hash %s\n" art.hash_hex;
  List.iter (fun (n, h) -> Printf.printf "lock %s %s\n" n h) lock;
  let result =
    Tuna_interp.Eval.eval ~fuel ~size_cap:cap ~mode ?accel ~program:art.tree args
  in
  match out with
  | None -> print_result result
  | Some t -> print_result_typed t result

(* tuna run: compile against std, run with the local prim host, print
   the outcome and the journal, seal the record into the local store and
   print where it is.  Exit 0 on any finished run (exhaustion is a
   normal result); 1 on a compile error; 2 on bad usage. *)
let run_cmd argv off =
  let dir = ref None and grants = ref [] and hosts = ref [] and rest = ref [] in
  let value i =
    if i + 1 < Array.length argv then argv.(i + 1)
    else (prerr_endline ("run: " ^ argv.(i) ^ " needs a value"); exit 2)
  in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--dir" -> dir := Some (value i); go (i + 2)
      | "--grant" -> grants := value i :: !grants; go (i + 2)
      | "--allow-host" -> hosts := value i :: !hosts; go (i + 2)
      | ("--fuel" | "--cap" | "--semantics" | "--in" | "--out") as f ->
          ignore (value i); rest := argv.(i + 1) :: f :: !rest; go (i + 2)
      | a -> rest := a :: !rest; go (i + 1)
  in
  go (off + 1);
  let flags = Array.of_list ("tuna" :: List.rev !rest) in
  let fuel, cap, _mode, _accel, ins, out, positional = parse_run_flags flags 1 in
  let semantics =
    let rec find = function
      | "--semantics" :: s :: _ -> s
      | _ :: r -> find r
      | [] -> "v0"
    in
    find (Array.to_list flags)
  in
  if not (Tuna_local.Local_run.semantics_ok semantics) then (
    prerr_endline ("run: unknown semantics " ^ semantics); exit 2);
  let st =
    try
      Tuna_local.Local_store.open_
        (match !dir with Some d -> d | None -> Tuna_local.Local_store.default_root ())
    with Failure msg | Sys_error msg -> prerr_endline ("run: " ^ msg); exit 2
  in
  let art, lock = compile_std (read_file argv.(off)) in
  let inputs, arg_lock = run_inputs positional ins in
  let lock = List.sort_uniq compare (lock @ arg_lock) in
  let cfg =
    { Tuna_local.Local_run.grants = List.rev !grants; allow_hosts = List.rev !hosts;
      semantics; fuel; size_cap = cap }
  in
  let r =
    Tuna_local.Local_run.execute st cfg ~tags:art.Tuna_compiler.Bracket.tags
      ~program:art.Tuna_compiler.Bracket.tree inputs
  in
  let d = r.Tuna_local.Local_run.record in
  let module D = Tuna_deriv.Deriv in
  Printf.printf "run %s\nprogram %s\n" d.D.d_run_id d.D.d_program_hash;
  List.iter (fun (n, h) -> Printf.printf "lock %s %s\n" n h) lock;
  List.iter
    (fun (j : D.Journal.t) ->
      Printf.printf "journal %d %s %s %s\n" j.D.Journal.j_seq j.D.Journal.j_prim
        (if j.D.Journal.j_callsite_path = "" then "-" else j.D.Journal.j_callsite_path)
        (match (j.D.Journal.j_result_hash, j.D.Journal.j_error) with
         | Some h, _ -> "ok " ^ h
         | None, Some e -> "error " ^ e
         | None, None -> "-"))
    d.D.d_journal;
  (match (out, d.D.d_result_ternary) with
   | Some t, Some ternary -> print_typed_tree t ternary
   | _ -> ());
  Printf.printf "%s %s %d\n" (D.status_to_string d.D.d_status)
    (Option.value d.D.d_result_ternary ~default:"-") d.D.d_step_count;
  Printf.printf "record %s\n"
    (Tuna_local.Local_store.value_path st r.Tuna_local.Local_run.record_hash);
  exit 0

(* tuna repl: one round per stdin line against the local store.  A
   failed round prints "error <msg>" and the session goes on; the exit
   status is 1 if any round failed, so a piped transcript is a check.
   Eval and def rounds answer prims under --grant/--allow-host, as
   `tuna run` does, and seal no record, so L2's op log is unchanged. *)
let repl_cmd argv off =
  let dir = ref None and identity = ref None and inputs = ref [] in
  let grants = ref [] and hosts = ref [] in
  let rest = ref [] in
  let value i =
    if i + 1 < Array.length argv then argv.(i + 1)
    else (prerr_endline ("repl: " ^ argv.(i) ^ " needs a value"); exit 2)
  in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--dir" -> dir := Some (value i); go (i + 2)
      | "--identity" -> identity := Some (value i); go (i + 2)
      | "--input" -> inputs := value i :: !inputs; go (i + 2)
      | "--grant" -> grants := value i :: !grants; go (i + 2)
      | "--allow-host" -> hosts := value i :: !hosts; go (i + 2)
      | ("--fuel" | "--cap" | "--semantics") as f ->
          ignore (value i); rest := argv.(i + 1) :: f :: !rest; go (i + 2)
      | a -> rest := a :: !rest; go (i + 1)
  in
  go off;
  let flags = Array.of_list ("tuna" :: List.rev !rest) in
  let fuel, cap, _mode, _accel, _ins, _out, positional = parse_run_flags flags 1 in
  let semantics =
    let rec find = function
      | "--semantics" :: s :: _ -> s
      | _ :: r -> find r
      | [] -> "v0"
    in
    find (Array.to_list flags)
  in
  if not (Tuna_local.Local_run.semantics_ok semantics) then (
    prerr_endline ("repl: unknown semantics " ^ semantics); exit 2);
  if positional <> [] then (
    prerr_endline ("repl: unexpected argument " ^ List.hd positional);
    exit 2);
  (* the server REPL's run defaults when no flag is given *)
  let has f = Array.exists (( = ) f) flags in
  let fuel = if has "--fuel" then fuel else 1_000_000 in
  let cap = if has "--cap" then cap else 1_000_000 in
  let st =
    try
      let root =
        match !dir with
        | Some d -> d
        | None -> Tuna_local.Local_store.default_root ()
      in
      Tuna_local.Local_store.open_ ?identity:!identity root
    with Failure msg | Sys_error msg -> prerr_endline ("repl: " ^ msg); exit 2
  in
  let inputs = List.rev_map (fun t -> (fst (compile_std t)).tree) !inputs in
  let opts =
    { Tuna_local.Local_repl.fuel; size_cap = cap; semantics;
      grants = List.rev !grants; allow_hosts = List.rev !hosts; inputs }
  in
  let tty = Unix.isatty Unix.stdin in
  let failed = ref false in
  let rec loop () =
    if tty then (print_string "tuna> "; flush stdout);
    match input_line stdin with
    | exception End_of_file -> if tty then print_newline ()
    | line ->
        let l = String.trim line in
        if l <> "" && l.[0] <> ';' then (
          (match Tuna_local.Local_repl.execute st opts l with
           | Ok o -> print_string (Tuna_local.Local_repl.render o)
           | Error msg -> failed := true; print_endline ("error " ^ msg));
          print_newline ();
          flush stdout);
        loop ()
  in
  loop ();
  exit (if !failed then 1 else 0)

(* tuna fed: the local directory as a federation peer (borg/local.borg
   L6).  push sends the local ops window into ns/<peer>/... with the
   values its effect rows cite; pull walks the owner's server dictionary
   and rehashes every value; check compares os/<peer>/dict/... with the
   owner's dictionary name by name.  A push writes shared state, so it
   asks on the terminal before each apply unless --yes is given (standing
   approval); the prompt is client guidance, the server's per-peer authz
   is the enforcement. *)
let fed_cmd argv off =
  match if off < Array.length argv then argv.(off) else "" with
  | "push" | "pull" | "check" as sub ->
      let dir = ref None and base = ref None and peer = ref None in
      let tokens = ref None and yes = ref false in
      let value i =
        if i + 1 < Array.length argv then argv.(i + 1)
        else (prerr_endline ("fed: " ^ argv.(i) ^ " needs a value"); exit 2)
      in
      let rec go i =
        if i < Array.length argv then
          match argv.(i) with
          | "--dir" -> dir := Some (value i); go (i + 2)
          | "--base" -> base := Some (value i); go (i + 2)
          | "--peer" -> peer := Some (value i); go (i + 2)
          | "--tokens" -> tokens := Some (value i); go (i + 2)
          | "--yes" -> yes := true; go (i + 1)
          | a -> prerr_endline ("fed: unexpected argument " ^ a); exit 2
      in
      go (off + 1);
      let base =
        match !base with
        | Some b -> b
        | None -> prerr_endline "fed: --base is required"; exit 2
      in
      let tokens =
        match !tokens with
        | Some t -> t
        | None -> prerr_endline "fed: --tokens is required"; exit 2
      in
      let st =
        try
          Tuna_local.Local_store.open_
            (match !dir with
             | Some d -> d
             | None -> Tuna_local.Local_store.default_root ())
        with Failure msg | Sys_error msg -> prerr_endline ("fed: " ^ msg); exit 2
      in
      let tk =
        try Tuna_local.Local_fed.read_tokens tokens
        with Sys_error msg -> prerr_endline ("fed: " ^ msg); exit 2
      in
      let fail msg = prerr_endline ("fed: " ^ msg); exit 1 in
      (match sub with
       | "pull" -> (
           match Tuna_local.Local_fed.pull st ~base ~tokens:tk with
           | Error e -> fail e
           | Ok rows ->
               Printf.printf "pull %d rows from %s\n" (List.length rows) base)
       | "check" -> (
           let peer =
             match !peer with
             | Some p -> p
             | None -> prerr_endline "fed check: --peer is required"; exit 2
           in
           match
             Tuna_local.Local_fed.divergence_report st ~base ~peer ~tokens:tk
           with
           | Error e -> fail e
           | Ok (ds, pushed) ->
               List.iter
                 (fun (d : Tuna_local.Local_fed.divergence) ->
                   print_endline (Tuna_local.Local_fed.render_divergence d))
                 ds;
               Printf.printf "divergences %d pushed %d\n" (List.length ds)
                 (List.length pushed))
       | _ ->
           let peer =
             match !peer with
             | Some p -> p
             | None -> prerr_endline "fed push: --peer is required"; exit 2
           in
           if not !yes then (
             if Unix.isatty Unix.stdin then (
               Printf.printf "fed: push this laptop's window to %s as ns/%s/? [y/N] %!"
                 base peer;
               let answer =
                 match input_line stdin with l -> String.trim l | exception End_of_file -> ""
               in
               if answer <> "y" && answer <> "Y" && answer <> "yes" then (
                 prerr_endline "fed: push declined"; exit 1))
             else
               (prerr_endline
                  "fed: push writes shared state and stdin is not a terminal; \
                   pass --yes for a standing approval for this laptop";
                exit 2));
           match Tuna_local.Local_fed.push st ~base ~peer ~tokens:tk with
           | Error e -> fail e
           | Ok a ->
               Printf.printf "push applied %d rows to ns/%s/\n" a.Tuna_local.Local_fed.ap_rows
                 peer;
               List.iter
                 (fun (run_id, h) ->
                   Printf.printf "push dropped %s (value %s above the size cap)\n"
                     run_id h)
                 a.Tuna_local.Local_fed.ap_dropped)
  | _ ->
      prerr_endline
        "usage: tuna fed push|pull|check --base URL --tokens FILE [--dir D] \
         [--peer NAME] [--yes]";
      exit 2

let native_cmd argv off =
  let mode = ref Tuna_compiler.Native_codegen.Aot in
  let fuel = ref 50_000_000L in
  let stdlib = ref "v1" in
  let rest = ref [] in
  let value i =
    if i + 1 < Array.length argv then argv.(i + 1)
    else (prerr_endline ("native: " ^ argv.(i) ^ " needs a value"); exit 2)
  in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--mode" ->
          (match value i with
           | "v0" -> mode := Tuna_compiler.Native_codegen.Canonical
           | "v1" -> mode := Tuna_compiler.Native_codegen.Sharing
           | "fast" -> mode := Tuna_compiler.Native_codegen.Supercompiled
           | "aot" -> mode := Tuna_compiler.Native_codegen.Aot
           | m -> prerr_endline ("native: unknown mode " ^ m); exit 2);
          go (i + 2)
      | "--fuel" -> fuel := Int64.of_string (value i); go (i + 2)
      | "--stdlib" -> stdlib := value i; go (i + 2)
      | a -> rest := a :: !rest; go (i + 1)
  in
  go (off + 1);
  let art, _lock = compile_std ~stdlib:!stdlib (read_file argv.(off)) in
  let args =
    List.rev_map
      (fun s ->
        match Tuna.Canon.parse_any s with
        | Ok t -> t
        | Error (pos, msg) ->
            prerr_endline (Printf.sprintf "native: arg parse error at %d: %s" pos msg);
            exit 2)
      !rest
  in
  let tmp_bin = Filename.temp_file "tuna_native_" ".bin" in
  let t0 = Unix.gettimeofday () in
  Tuna_compiler.Native_codegen.compile_to_binary ~out_bin:tmp_bin art.tree;
  let compile_ms = (Unix.gettimeofday () -. t0) *. 1000.0 in
  let res, run_s =
    try
      let r = Tuna_compiler.Native_codegen.run_binary ~mode:!mode ~fuel:!fuel ~bin:tmp_bin args in
      (try Sys.remove tmp_bin with _ -> ());
      r
    with exn ->
      (try Sys.remove tmp_bin with _ -> ());
      raise exn
  in
  let mode_str =
    match !mode with
    | Tuna_compiler.Native_codegen.Canonical -> "v0"
    | Sharing -> "v1"
    | Supercompiled -> "fast"
    | Aot -> "aot"
  in
  Printf.printf "mode %s\ncompile_ms %.2f\nrun_ms %.3f\n" mode_str compile_ms (run_s *. 1000.0);
  match res with
  | Tuna_compiler.Native_codegen.Normal (t, st) ->
      Printf.printf "normal %s %Ld\n" (Tuna.Canon.encode t) st
  | Loop st ->
      Printf.printf "loop - %Ld\n" st
  | Fuel_exhausted st ->
      Printf.printf "fuel_exhausted - %Ld\n" st

let opt_cmd argv off =
  let deep = ref false in
  let cert = ref false in
  let stdlib = ref "v1" in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--deep" -> deep := true; go (i + 1)
      | "--cert" -> cert := true; go (i + 1)
      | "--stdlib" when i + 1 < Array.length argv -> stdlib := argv.(i + 1); go (i + 2)
      | a -> prerr_endline ("opt: unexpected argument " ^ a); exit 2
  in
  go (off + 1);
  let art, _lock = compile_std ~stdlib:!stdlib (read_file argv.(off)) in
  if !cert then (
    let opt_t, cert_t, st = Tuna_compiler.Egraph_opt.optimize_with_proof art.tree in
    let h = Tuna.Hash.hex_of_tree opt_t in
    Printf.printf
      "mode intensional-safe+cert\nsize_before %d\nsize_after %d\nsaved %d\nrewrites %d\neclasses %d\nenodes %d\nhash %s\nternary %s\ncert_size %d\ncert_ternary %s\n"
      st.size_before st.size_after (st.size_before - st.size_after)
      st.rewrites st.eclasses st.enodes h (Tuna.Canon.encode opt_t)
      (Tuna.Tree.size cert_t) (Tuna.Canon.encode cert_t))
  else (
    let opt_t, st =
      Tuna_compiler.Egraph_opt.optimize ~intensional_safe:(not !deep) art.tree
    in
    let h = Tuna.Hash.hex_of_tree opt_t in
    Printf.printf
      "mode %s\nsize_before %d\nsize_after %d\nsaved %d\nrewrites %d\neclasses %d\nenodes %d\nhash %s\nternary %s\n"
      (if !deep then "deep" else "intensional-safe")
      st.size_before st.size_after (st.size_before - st.size_after)
      st.rewrites st.eclasses st.enodes h (Tuna.Canon.encode opt_t))

(* Exact in-process static analyzers mirroring proofs/IntensionalAnalysis.v,
   proofs/StepBounds.v, and proofs/SecurityAndGas.v *)
let analyze_cmd argv off =
  let stdlib = ref "v1" in
  let path = ref None in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--stdlib" when i + 1 < Array.length argv -> stdlib := argv.(i + 1); go (i + 2)
      | a when !path = None -> path := Some a; go (i + 1)
      | a -> prerr_endline ("analyze: unexpected argument " ^ a); exit 2
  in
  go off;
  let path = match !path with Some p -> p | None -> prerr_endline "analyze: missing source file"; exit 2 in
  let open Tuna.Tree in
  let rec is_prim_free = function
    | Leaf -> true
    | Stem (Stem (Stem (Stem Leaf))) -> false
    | Stem a -> is_prim_free a
    | Fork (l, r) -> is_prim_free l && is_prim_free r
  in
  let rec is_pure_tk = function
    | Leaf | Stem _ | Fork (Leaf, _) -> true
    | Fork (Stem _, _) -> false
    | Fork (Fork (_, b), c) ->
        is_pure_tk b
        && (match c with
            | Leaf | Stem Leaf -> true
            | Fork (Leaf, c1) -> is_pure_tk c1
            | _ -> false)
  in
  let rec static_bound = function
    | Leaf | Stem _ -> Some 0
    | Fork (Leaf, _) -> Some 1
    | Fork (Stem (Stem (Stem Leaf)), Leaf) -> Some 2
    | Fork (Stem (Fork (Leaf, f)), g) -> (
        match (static_bound f, static_bound g) with
        | Some bf, Some bg -> Some (2 + bf + bg)
        | _ -> None)
    | Fork (Fork (_, b), c) -> (
        match static_bound b with
        | None -> None
        | Some bb -> (
            match c with
            | Leaf -> Some (1 + max bb 1)
            | Stem Leaf -> Some (1 + max bb 1)
            | Fork (Leaf, c1) -> (
                match static_bound c1 with
                | Some bc1 -> Some (1 + max bb (1 + bc1))
                | None -> None)
            | _ -> None))
    | _ -> None
  in
  let rec exact_const_steps = function
    | Leaf | Stem _ -> Some 0
    | Fork (Leaf, _) -> Some 1
    | Fork (Stem (Stem (Stem Leaf)), Leaf) -> Some 2
    | Fork (Stem (Fork (Leaf, f)), g) -> (
        match (exact_const_steps f, exact_const_steps g) with
        | Some bf, Some bg -> Some (2 + bf + bg)
        | _ -> None)
    | Fork (Fork (_, b), Leaf) -> (
        match exact_const_steps b with
        | Some 0 -> Some 1
        | _ -> None)
    | _ -> None
  in
  let rec certify_ni = function
    | Stem Leaf | Fork (Leaf, Fork (Leaf, _))
    | Fork (Stem (Fork (Leaf, Stem Leaf)), _) -> true
    | Fork (Fork (Fork (Leaf, _), b), Fork (Leaf, c1)) ->
        certify_ni b && certify_ni c1
    | _ -> false
  in
  let rec certify_timing_ni t =
    if certify_ni t then true
    else
      match t with
      | Fork (Leaf, r) -> Option.is_some (exact_const_steps r)
      | Fork (Fork (a, b), Fork (Leaf, c1)) ->
          Option.is_some (exact_const_steps a)
          && certify_timing_ni b && certify_timing_ni c1
      | _ -> false
  in
  let art, _lock = compile_std ~stdlib:!stdlib (read_file path) in
  let t = art.tree in
  let opt_int = function Some n -> string_of_int n | None -> "none" in
  Printf.printf
    "hash %s\nsize %d\nprim_free %b\npure_tk %b\nstep_bound %s\nexact_const_steps %s\nfunctional_ni %b\ntiming_ni %b\n"
    art.hash_hex (size t) (is_prim_free t) (is_pure_tk t)
    (opt_int (static_bound t)) (opt_int (exact_const_steps t))
    (certify_ni t) (certify_timing_ni t)

let synth_cmd argv off =
  let max_size = ref 24 in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--max-size" when i + 1 < Array.length argv ->
          max_size := int_of_string argv.(i + 1);
          go (i + 2)
      | a -> prerr_endline ("synth: unexpected argument " ^ a); exit 2
  in
  go off;
  let t0 = Unix.gettimeofday () in
  let results = Tuna_compiler.Silicon_synth.synthesize_all ~max_size:!max_size () in
  let elapsed_ms = (Unix.gettimeofday () -. t0) *. 1000.0 in
  Printf.printf "synthesized %d/%d elapsed_ms %.2f\n"
    (List.length results)
    (List.length Tuna_compiler.Silicon_synth.builtin_specs)
    elapsed_ms;
  List.iter
    (fun (r : Tuna_compiler.Silicon_synth.synthesis_result) ->
      Printf.printf "%-14s size=%2d max_steps=%2d tot_steps=%2d s_free=%b ternary=%s\n"
        r.spec_name r.size r.max_steps r.total_steps r.s_free
        (Tuna.Canon.encode r.tree))
    results

let prove_cmd argv off =
  let use_aot = ref false in
  let files = ref [] in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--aot" -> use_aot := true; go (i + 1)
      | a when String.length a > 0 && a.[0] <> '-' ->
          files := a :: !files; go (i + 1)
      | a -> prerr_endline ("prove: unexpected argument " ^ a); exit 2
  in
  go off;
  match List.rev !files with
  | (_ :: _ as paths) ->
      let d2 = Tuna_stdlib.Std_dict.dictionary_v2 () in
      let kernel_tree = List.assoc_opt "tree-kernel" d2 in
      let t_all0 = Unix.gettimeofday () in
      let total_ok = ref 0 in
      let total_n = ref 0 in
      let any_fail = ref false in
      List.iter
        (fun path ->
          match
            Tuna_compiler.Proof_dsl.verify_source ~dictionary:d2 ?kernel_tree
              ~use_aot:!use_aot (read_file path)
          with
          | Error msg ->
              prerr_endline (Printf.sprintf "prove error (%s): %s" path msg);
              any_fail := true
          | Ok rep ->
              List.iter
                (fun (r : Tuna_compiler.Proof_dsl.theorem_report) ->
                  let ok = r.ref_ok && Option.value r.aot_ok ~default:true in
                  incr total_n;
                  if ok then incr total_ok else any_fail := true;
                  let extra =
                    match (r.aot_steps, r.aot_ms) with
                    | Some st, Some ms -> Printf.sprintf " aot_steps=%Ld aot_ms=%.2f" st ms
                    | _ -> ""
                  in
                  Printf.printf "%s %-40s nodes=%6d hash=%s%s\n"
                    (if ok then "QED " else "FAIL")
                    r.name r.proof_nodes (String.sub r.proof_hash 0 12) extra)
                rep.theorems;
              if List.length paths > 1 then
                Printf.printf "  -- %s: %d theorems (%s, %.1fms)\n"
                  path (List.length rep.theorems) rep.mode rep.elapsed_ms)
        paths;
      let total_ms = (Unix.gettimeofday () -. t_all0) *. 1000.0 in
      Printf.printf "proved %d/%d across %d file(s) mode=%s total_ms=%.2f\n"
        !total_ok !total_n (List.length paths)
        (if !use_aot then "aot-kernel" else "ref-kernel")
        total_ms;
      if !any_fail then exit 1
  | [] ->
  let module TK = Tuna_compiler.Tree_kernel in
  let t0 = Unix.gettimeofday () in
  let thms = TK.prove_core_laws () @ TK.prove_aot_soundness () @ TK.prove_alien_silicon2 () in
  let ok_ref = ref 0 in
  let emit_dt = (Unix.gettimeofday () -. t0) *. 1000.0 in
  let check_fn =
    if !use_aot && Sys.file_exists "scripts/dialect/tree-kernel.sabra" then (
      let std = Tuna_stdlib.Std_dict.dictionary () in
      let para_run =
        (Tuna_compiler.Bracket.compile_source ~dictionary:std
           (read_file "scripts/dialect/para-run.sabra")).tree
      in
      let eq_para =
        (Tuna_compiler.Bracket.compile_source
           ~dictionary:(("para-run", para_run) :: std)
           (read_file "scripts/dialect/eq-para.sabra")).tree
      in
      let kernel =
        (Tuna_compiler.Bracket.compile_source
           ~dictionary:(("para-run", para_run) :: ("eq-para", eq_para) :: std)
           (read_file "scripts/dialect/tree-kernel.sabra")).tree
      in
      let tmp_bin = Filename.temp_file "tuna_prove_kernel_" ".bin" in
      Tuna_compiler.Native_codegen.compile_to_binary ~out_bin:tmp_bin kernel;
      at_exit (fun () -> try Sys.remove tmp_bin with _ -> ());
      fun (thm : TK.theorem) ->
        let req = TK.encode_request thm.ctx thm.lhs thm.rhs thm.proof in
        match
          Tuna_compiler.Native_codegen.run_binary
            ~mode:Tuna_compiler.Native_codegen.Aot ~fuel:50_000_000L ~bin:tmp_bin [ req ]
        with
        | Tuna_compiler.Native_codegen.Normal (Tuna.Tree.Stem Tuna.Tree.Leaf, _), _ -> true
        | _ -> false)
    else fun (thm : TK.theorem) -> TK.check_proof thm.ctx thm.lhs thm.rhs thm.proof
  in
  let t1 = Unix.gettimeofday () in
  List.iter
    (fun (thm : TK.theorem) ->
      let ok = check_fn thm in
      if ok then incr ok_ref;
      let pf_tree = TK.encode_proof thm.proof in
      Printf.printf "%s %-42s proof_nodes=%4d hash=%s\n"
        (if ok then "QED " else "FAIL")
        thm.name (Tuna.Tree.size pf_tree)
        (String.sub (Tuna.Hash.hex_of_tree pf_tree) 0 12))
    thms;
  let chk_dt = (Unix.gettimeofday () -. t1) *. 1000.0 in
  Printf.printf "proved %d/%d mode=%s emit_ms=%.2f check_ms=%.2f\n"
    !ok_ref (List.length thms) (if !use_aot then "aot-kernel" else "ref-kernel")
    emit_dt chk_dt;
  if !ok_ref <> List.length thms then exit 1

let stdlib_cmd argv off =
  let ver = if off < Array.length argv then argv.(off) else "v2" in
  match ver with
  | "v1" ->
      Printf.printf "stdlib v1 (%d entries)\n" (List.length Tuna_stdlib.Std_dict.rows);
      List.iter
        (fun (n, h, tern) ->
          Printf.printf "%-22s size=%5d hash=%s\n" n (String.length tern) (String.sub h 0 12))
        Tuna_stdlib.Std_dict.rows
  | "v2" ->
      let entries = Tuna_stdlib.Std_dict.manifest_v2 in
      Printf.printf "stdlib v2 (%d entries, proof-carrying total Alien-Silicon)\n"
        (List.length entries);
      List.iter
        (fun (e : Tuna_stdlib.Std_dict.v2_entry) ->
          Printf.printf "%-20s %-13s size=%5d tot=%-5b pf=%-5b ptk=%-5b tni=%-5b hash=%s proof=%s\n"
            e.name e.tier e.size e.total e.prim_free e.pure_tk e.timing_ni
            (String.sub e.hash 0 12)
            (if e.proof_hash = "-" then "-" else String.sub e.proof_hash 0 12))
        entries
  | other ->
      prerr_endline ("stdlib: unknown version " ^ other ^ " (expected v1 or v2)");
      exit 2

let evolve_cmd argv off =
  let rounds = ref 2 in
  let max_size = ref 36 in
  let verify_aot = ref false in
  let stdlib = ref "v2" in
  let file = ref None in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--rounds" when i + 1 < Array.length argv ->
          rounds := int_of_string argv.(i + 1); go (i + 2)
      | "--max-size" when i + 1 < Array.length argv ->
          max_size := int_of_string argv.(i + 1); go (i + 2)
      | "--stdlib" when i + 1 < Array.length argv ->
          stdlib := argv.(i + 1); go (i + 2)
      | "--file" when i + 1 < Array.length argv ->
          file := Some argv.(i + 1); go (i + 2)
      | "--verify-aot" -> verify_aot := true; go (i + 1)
      | a -> prerr_endline ("evolve: unexpected argument " ^ a); exit 2
  in
  go off;
  let module EV = Tuna_compiler.Evolve in
  let module NC = Tuna_compiler.Native_codegen in
  let module TK = Tuna_compiler.Tree_kernel in
  let d2 = Tuna_stdlib.Std_dict.dictionary_v2 () in
  let verify_opt_cert_aot_opt =
    if not !verify_aot then None
    else
      let cop = List.assoc "check-opt-proof" d2 in
      let bin = Filename.temp_file "tuna_evolve_cop_" ".bin" in
      NC.compile_to_binary ~out_bin:bin cop;
      at_exit (fun () -> try Sys.remove bin with _ -> ());
      Some
        (fun (c : EV.compress_result) ->
          let req = Tuna.Tree.Fork (c.cert_tree, Tuna.Tree.Fork (c.orig_tree, c.opt_tree)) in
          match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin [ req ] with
          | NC.Normal (Tuna.Tree.Stem Tuna.Tree.Leaf, _), _ -> true
          | _ -> false)
  in
  let verify_kernel_aot_opt =
    if not !verify_aot then None
    else
      let tk = List.assoc "tree-kernel" d2 in
      let bin = Filename.temp_file "tuna_evolve_tk_" ".bin" in
      NC.compile_to_binary ~out_bin:bin tk;
      at_exit (fun () -> try Sys.remove bin with _ -> ());
      Some
        (fun ctx lhs rhs pf ->
          let req = TK.encode_request ctx lhs rhs pf in
          match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin [ req ] with
          | NC.Normal (Tuna.Tree.Stem Tuna.Tree.Leaf, _), _ -> true
          | _ -> false)
  in
  match !file with
  | Some path ->
      let art, _ = compile_std ~stdlib:!stdlib (read_file path) in
      let c = EV.evolve_tree ~rounds:!rounds path art.tree in
      let aot_ok =
        match verify_opt_cert_aot_opt with None -> true | Some f -> f c
      in
      Printf.printf
        "target %s\nsize_before %d\nsize_after %d\nsaved %d\nrewrites %d\ncert_size %d\nprim_free %b\ncert_verified_aot %b\nhash %s\n"
        c.target_name c.size_before c.size_after c.saved_nodes c.rewrites
        (Tuna.Tree.size c.cert_tree) c.prim_free aot_ok (Tuna.Hash.hex_of_tree c.opt_tree);
      if not aot_ok then exit 1
  | None ->
      let targets =
        List.filter (fun (_, t) -> Tuna.Tree.size t <= 12000) d2
      in
      let rep = EV.run_full ~rounds:!rounds ~max_size:!max_size targets in
      Printf.printf "=== tuna evolve report (elapsed=%.2fs, verify_aot=%b) ===\n"
        rep.elapsed_s !verify_aot;
      Printf.printf "\n[1] Proof-Carrying E-Graph Compressions (%d targets scanned, total_saved=%d nodes):\n"
        (List.length rep.compressions) rep.total_nodes_saved;
      List.iter
        (fun (c : EV.compress_result) ->
          if c.saved_nodes > 0 then (
            let aot_ok =
              match verify_opt_cert_aot_opt with None -> true | Some f -> f c
            in
            Printf.printf "  %-20s %5d -> %5d (-%d nodes, rw=%d, cert=%dn, aot_cert=%b)\n"
              c.target_name c.size_before c.size_after c.saved_nodes c.rewrites
              (Tuna.Tree.size c.cert_tree) aot_ok;
            if not aot_ok then exit 1))
        rep.compressions;
      Printf.printf "\n[2] Alien Silicon 3.0 Discoveries + Native Tree-Kernel Proofs (%d circuits):\n"
        (List.length rep.silicon_discoveries);
      List.iter
        (fun (d : EV.silicon_discovery) ->
          let aot_ok =
            match verify_kernel_aot_opt with
            | None -> true
            | Some f ->
                let th = List.hd d.theorems in
                f th.ctx th.lhs th.rhs th.proof
          in
          Printf.printf "  %-18s size=%2d max_steps=%2d s_free=%-5b proofs=%2d (%4dn) aot=%b ternary=%s\n"
            d.spec_name d.size d.max_steps d.s_free (List.length d.theorems)
            d.proof_nodes_total aot_ok (Tuna.Canon.encode d.tree);
          if not aot_ok then exit 1)
        rep.silicon_discoveries;
      Printf.printf "\n[3] Discovered Universal Rewrite Rules (%d rules proved natively):\n"
        (List.length rep.discovered_rules);
      List.iter
        (fun (r : EV.discovered_rule) ->
          let aot_ok =
            match verify_kernel_aot_opt with
            | None -> true
            | Some f -> f [] r.lhs r.rhs r.proof
          in
          Printf.printf "  %-24s saved=%2d expr_nodes  pf=%4dn  hash=%s  aot=%b\n"
            r.rule_name r.expr_nodes_saved r.proof_nodes
            (String.sub r.proof_hash 0 12) aot_ok;
          if not aot_ok then exit 1)
        rep.discovered_rules;
      Printf.printf "\nsummary compressions=%d saved_nodes=%d silicon3=%d rewrite_rules=%d proofs_verified=%d\n"
        (List.length rep.compressions) rep.total_nodes_saved
        (List.length rep.silicon_discoveries) (List.length rep.discovered_rules)
        rep.total_proofs_verified

let sandbox_cmd argv off =
  let stdlib = ref "v2" in
  let require_timing_ni = ref false in
  let opt = ref true in
  let fuel = ref 50_000_000L in
  let rest = ref [] in
  let value i =
    if i + 1 < Array.length argv then argv.(i + 1)
    else (prerr_endline ("sandbox: " ^ argv.(i) ^ " needs a value"); exit 2)
  in
  let rec go i =
    if i < Array.length argv then
      match argv.(i) with
      | "--stdlib" -> stdlib := value i; go (i + 2)
      | "--fuel" -> fuel := Int64.of_string (value i); go (i + 2)
      | "--require-timing-ni" -> require_timing_ni := true; go (i + 1)
      | "--no-opt" -> opt := false; go (i + 1)
      | a -> rest := a :: !rest; go (i + 1)
  in
  go (off + 1);
  let art, _ = compile_std ~stdlib:!stdlib (read_file argv.(off)) in
  let args =
    List.rev_map
      (fun s ->
        match Tuna.Canon.parse_any s with
        | Ok t -> t
        | Error (pos, msg) ->
            prerr_endline (Printf.sprintf "sandbox: arg parse error at %d: %s" pos msg);
            exit 2)
      !rest
  in
  let d2 = Tuna_stdlib.Std_dict.dictionary_v2 () in
  let module SB = Tuna_compiler.Sandbox in
  let verifiers =
    SB.create_verifiers
      ~check_total:(List.assoc "check-total" d2)
      ~certify_security:(List.assoc "certify-security" d2)
      ~check_opt_proof:(List.assoc "check-opt-proof" d2)
  in
  let policy =
    {
      SB.default_policy with
      require_timing_ni = !require_timing_ni;
      optimize_with_cert = !opt;
      fuel = !fuel;
    }
  in
  let outcome = SB.execute ~verifiers ~policy ~program:art.tree args in
  SB.cleanup_verifiers verifiers;
  match outcome with
  | Error rej ->
      Printf.printf "status %s\n" (SB.rejection_to_string rej);
      exit 1
  | Ok r ->
      Printf.printf
        "status ADMITTED\nprogram_hash %s\nopt_hash %s\ncert_hash %s\nsize %d -> %d\ntotal %b\nprim_free %b\ntiming_ni %b\ncert_ok %b\nsteps %Ld\nrun_ms %.3f\nresult_hash %s\nresult %s\n"
        r.program_hash r.opt_hash
        (Option.value r.cert_hash ~default:"-")
        r.size_before r.size_after r.total_ok r.prim_free_ok r.timing_ni_ok r.cert_ok
        r.steps r.run_ms r.result_hash (Tuna.Canon.encode r.result_tree)

let () =
  match Sys.argv.(1) with
  | "fed" -> fed_cmd Sys.argv 2
  | "eval" ->
      let program, args, fuel, cap = read_corpus Sys.argv.(2) in
      print_result (Tuna_interp.Eval.eval ~fuel ~size_cap:cap ~program args)
  | "compile" when Array.length Sys.argv > 2 -> compile_cmd Sys.argv 2
  | "eval-compiled" -> eval_compiled_cmd Sys.argv 2
  | "eval-source" when Array.length Sys.argv > 2 -> eval_source_cmd Sys.argv 2
  | "repl" -> repl_cmd Sys.argv 2
  | "run" when Array.length Sys.argv > 2 -> run_cmd Sys.argv 2
  | "native" when Array.length Sys.argv > 2 -> native_cmd Sys.argv 2
  | "opt" when Array.length Sys.argv > 2 -> opt_cmd Sys.argv 2
  | "analyze" when Array.length Sys.argv > 2 -> analyze_cmd Sys.argv 2
  | "synth" -> synth_cmd Sys.argv 2
  | "prove" -> prove_cmd Sys.argv 2
  | "stdlib" -> stdlib_cmd Sys.argv 2
  | "evolve" -> evolve_cmd Sys.argv 2
  | "sandbox" when Array.length Sys.argv > 2 -> sandbox_cmd Sys.argv 2
  | _ ->
      prerr_endline
        "usage: tuna eval <corpus-file> | tuna compile <source-file> [--stdlib v1|v2] | tuna eval-compiled <ternary> [args...] | tuna eval-source <source-file> [arg-terms...] [--in TYPE JSON]... [--out TYPE] | tuna run <source-file> [--grant P]... | tuna repl [--dir D] [--grant P]... [--allow-host H]... | tuna native <source-file> [--stdlib v1|v2] [--mode v0|v1|fast|aot] [--fuel N] [args...] | tuna opt <source-file> [--stdlib v1|v2] [--deep] [--cert] | tuna analyze <source-file> [--stdlib v1|v2] | tuna synth [--max-size N] | tuna prove [<file.tpf>...] [--aot] | tuna stdlib [v1|v2] | tuna evolve [--rounds N] [--verify-aot] [--file F] [--stdlib v1|v2] | tuna sandbox <source-file> [--stdlib v1|v2] [--require-timing-ni] [--no-opt] [--fuel N] [args...]";
      exit 2
