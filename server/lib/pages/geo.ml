(* Tuna_server.Pages.Geo — Midden CAS GeoJSON + derived PostGIS spatial
   projection & interactive Coverage Map (/coverage/map, /api/geo/...).

   Design:
   - Source of truth: canonical GeoJSON geometries are stored content-addressed
     in Midden CAS (`Notes.store_body_ref` -> `sha256:<hex>`).
   - Derived spatial index: `geo_boundaries` stores metadata + bbox/centroid +
     (when PostGIS is installed in PostgreSQL) a native `geometry(Geometry, 4326)`
     column with a `GIST` index for exact `ST_Contains` overlapping-government
     queries and `ST_SimplifyPreserveTopology` map rendering.
   - Portable upstream: when PostGIS is not installed, all routes degrade
     gracefully to CAS GeoJSON + bounding-box fallback so tests and non-PostGIS
     deployments never break. *)

open Tuna_store.Direct
module Db = Tuna_store.Db
module V = Pgx.Value
module L = Layout
module J = Yojson.Basic

let p_str s = V.of_string s
let p_int64 i = V.of_int64 i
let p_float_s f = V.of_string (Printf.sprintf "%.8f" f)

let col r i = List.nth r i
let str_col r i = match col r i with Some _ as v -> V.to_string_exn v | None -> ""
let int64_col r i = match col r i with Some _ as v -> V.to_int64_exn v | None -> 0L

let float_of_str s =
  match float_of_string_opt (String.trim s) with Some f -> f | None -> 0.0

(* -- per-pool lazy schema & PostGIS detection -------------------------- *)

type ready_state = {
  has_postgis : bool;
  postgis_version : string;
}

let ready_cache : (Db.pool * ready_state) list ref = ref []

let lookup_ready pool =
  let rec go = function
    | [] -> None
    | (p, st) :: rest -> if p == pool then Some st else go rest
  in
  go !ready_cache

let ensure_ready (pool : Db.pool) : ready_state =
  match lookup_ready pool with
  | Some st -> st
  | None ->
      Db.q_unit pool
        {|CREATE TABLE IF NOT EXISTS geo_boundaries (
            feature_id TEXT PRIMARY KEY,
            layer TEXT NOT NULL,
            jid TEXT NOT NULL DEFAULT '',
            county TEXT NOT NULL DEFAULT '',
            name TEXT NOT NULL DEFAULT '',
            unit_type TEXT NOT NULL DEFAULT '',
            geojson_ref TEXT NOT NULL,
            source_hash TEXT NOT NULL DEFAULT '',
            bbox_minx DOUBLE PRECISION NOT NULL DEFAULT 0,
            bbox_miny DOUBLE PRECISION NOT NULL DEFAULT 0,
            bbox_maxx DOUBLE PRECISION NOT NULL DEFAULT 0,
            bbox_maxy DOUBLE PRECISION NOT NULL DEFAULT 0,
            center_lat DOUBLE PRECISION NOT NULL DEFAULT 0,
            center_lon DOUBLE PRECISION NOT NULL DEFAULT 0,
            updated BIGINT NOT NULL DEFAULT 0
          )|};
      Db.q_unit pool
        "CREATE INDEX IF NOT EXISTS geo_boundaries_layer_idx ON geo_boundaries (layer)";
      Db.q_unit pool
        "CREATE INDEX IF NOT EXISTS geo_boundaries_jid_idx ON geo_boundaries (jid)";
      Db.q_unit pool
        "CREATE INDEX IF NOT EXISTS geo_boundaries_bbox_idx ON geo_boundaries (bbox_minx, bbox_miny, bbox_maxx, bbox_maxy)";
      let has_pg, ver =
        match
          try
            Db.q pool
              "SELECT extversion FROM pg_extension WHERE extname = 'postgis'"
          with _ -> []
        with
        | [ row ] ->
            let v = str_col row 0 in
            (true, v)
        | _ -> (false, "")
      in
      if has_pg then (
        Db.q_unit pool
          "ALTER TABLE geo_boundaries ADD COLUMN IF NOT EXISTS geom geometry(Geometry, 4326)";
        Db.q_unit pool
          "CREATE INDEX IF NOT EXISTS geo_boundaries_geom_gist ON geo_boundaries USING GIST (geom)");
      let st = { has_postgis = has_pg; postgis_version = ver } in
      ready_cache := (pool, st) :: !ready_cache;
      st

let boot pool =
  let st = ensure_ready pool in
  if st.has_postgis then
    Web.log "boot: geo spatial projection ready (PostGIS %s)" st.postgis_version
  else
    Web.log "boot: geo spatial projection ready (bbox fallback; PostGIS not installed)"

(* -- pure GeoJSON bbox / centroid helper ------------------------------- *)

let float_of_json = function
  | `Float f -> Some f
  | `Int n -> Some (float_of_int n)
  | _ -> None

let bbox_of_geometry (geom : J.t) : float * float * float * float * float * float =
  let minx = ref infinity in
  let miny = ref infinity in
  let maxx = ref neg_infinity in
  let maxy = ref neg_infinity in
  let seen = ref false in
  let add_pt x y =
    seen := true;
    if x < !minx then minx := x;
    if y < !miny then miny := y;
    if x > !maxx then maxx := x;
    if y > !maxy then maxy := y
  in
  let rec walk = function
    | `List (a :: b :: rest as xs) -> (
        match (float_of_json a, float_of_json b) with
        | Some x, Some y when rest = [] || Option.is_some (float_of_json (List.hd rest)) ->
            add_pt x y
        | _ -> List.iter walk xs)
    | `List xs -> List.iter walk xs
    | `Assoc fs ->
        List.iter
          (fun (k, v) ->
            if k = "coordinates" || k = "geometries" then walk v)
          fs
    | _ -> ()
  in
  walk geom;
  if not !seen then (0.0, 0.0, 0.0, 0.0, 0.0, 0.0)
  else
    let cx = (!minx +. !maxx) /. 2.0 in
    let cy = (!miny +. !maxy) /. 2.0 in
    (!minx, !miny, !maxx, !maxy, cy, cx)

(* -- county coverage rollup from Midden's jurisdiction_index ----------- *)

type county_rollup = {
  mutable total : int64;
  mutable covered : int64;
  mutable harvester_live : int64;
  mutable portal_mapped : int64;
  mutable needs_human : int64;
  mutable seeded : int64;
}

let empty_rollup () =
  {
    total = 0L;
    covered = 0L;
    harvester_live = 0L;
    portal_mapped = 0L;
    needs_human = 0L;
    seeded = 0L;
  }

let load_county_rollups pool : (string, county_rollup) Hashtbl.t =
  let tbl = Hashtbl.create 128 in
  let rows =
    try
      Db.q pool
        {|SELECT UPPER(COALESCE("county", '')), COALESCE("state", ''), COUNT(*)
          FROM "jurisdiction_index"
          GROUP BY 1, 2|}
    with _ -> []
  in
  List.iter
    (fun r ->
      let c = String.trim (str_col r 0) in
      let st = str_col r 1 in
      let n = int64_col r 2 in
      if c <> "" then (
        let cur =
          match Hashtbl.find_opt tbl c with
          | Some x -> x
          | None ->
              let x = empty_rollup () in
              Hashtbl.replace tbl c x;
              x
        in
        cur.total <- Int64.add cur.total n;
        match st with
        | "covered" -> cur.covered <- Int64.add cur.covered n
        | "harvester_live" ->
            cur.harvester_live <- Int64.add cur.harvester_live n
        | "portal_mapped" ->
            cur.portal_mapped <- Int64.add cur.portal_mapped n
        | "needs_human" -> cur.needs_human <- Int64.add cur.needs_human n
        | "seeded" -> cur.seeded <- Int64.add cur.seeded n
        | _ -> ()))
    rows;
  tbl

let rollup_fields (tbl : (string, county_rollup) Hashtbl.t) (county : string) =
  match Hashtbl.find_opt tbl (String.uppercase_ascii (String.trim county)) with
  | None ->
      [
        ("county_total", `Int 0);
        ("county_covered", `Int 0);
        ("county_harvester_live", `Int 0);
        ("county_portal_mapped", `Int 0);
        ("county_needs_human", `Int 0);
        ("county_seeded", `Int 0);
      ]
  | Some r ->
      [
        ("county_total", `Int (Int64.to_int r.total));
        ("county_covered", `Int (Int64.to_int r.covered));
        ("county_harvester_live", `Int (Int64.to_int r.harvester_live));
        ("county_portal_mapped", `Int (Int64.to_int r.portal_mapped));
        ("county_needs_human", `Int (Int64.to_int r.needs_human));
        ("county_seeded", `Int (Int64.to_int r.seeded));
      ]

(* -- core store operations --------------------------------------------- *)

let status_json pool : J.t =
  let st = ensure_ready pool in
  let rows =
    Db.q pool
      {|SELECT layer, COUNT(*),
               MIN(bbox_minx)::text, MIN(bbox_miny)::text,
               MAX(bbox_maxx)::text, MAX(bbox_maxy)::text
        FROM geo_boundaries
        GROUP BY layer
        ORDER BY layer ASC|}
  in
  let layers =
    List.map
      (fun r ->
        `Assoc
          [
            ("layer", `String (str_col r 0));
            ("count", `Int (Int64.to_int (int64_col r 1)));
            ( "bbox",
              `List
                [
                  `Float (float_of_str (str_col r 2));
                  `Float (float_of_str (str_col r 3));
                  `Float (float_of_str (str_col r 4));
                  `Float (float_of_str (str_col r 5));
                ] );
          ])
      rows
  in
  `Assoc
    [
      ("postgis", `Bool st.has_postgis);
      ("postgis_version", `String st.postgis_version);
      ("layers", `List layers);
    ]

let import_features pool (j : J.t) : (int * J.t) =
  let st = ensure_ready pool in
  let str_m k d obj =
    match J.Util.member k obj with `String s -> String.trim s | _ -> d
  in
  let layer = Notes.normalize_slug (str_m "layer" "" j) in
  let source_hash = str_m "source_hash" "" j in
  let feats =
    match J.Util.member "features" j with `List xs -> xs | _ -> []
  in
  if layer = "" then (400, `Assoc [ ("error", `String "missing \"layer\"") ])
  else if feats = [] then
    (400, `Assoc [ ("error", `String "missing non-empty \"features\" array") ])
  else
    let now = Int64.of_float (Unix.time ()) in
    let imported = ref 0 in
    let err = ref None in
    List.iter
      (fun f ->
        if !err = None then
          let fid = str_m "feature_id" "" f in
          let jid = str_m "jid" "" f in
          let county = String.uppercase_ascii (str_m "county" "" f) in
          let name = str_m "name" fid f in
          let unit_type = str_m "unit_type" "" f in
          let geom = J.Util.member "geometry" f in
          if fid = "" then err := Some "feature missing \"feature_id\""
          else if geom = `Null then
            err := Some ("feature " ^ fid ^ " missing \"geometry\"")
          else
            let geom_str = J.to_string geom in
            match Notes.store_body_ref pool geom_str with
            | Error m -> err := Some (fid ^ ": " ^ m)
            | Ok geojson_ref -> (
                let minx, miny, maxx, maxy, clat, clon =
                  bbox_of_geometry geom
                in
                try
                  if st.has_postgis then
                    Db.q_unit
                      ~params:
                        [
                          p_str fid;
                          p_str layer;
                          p_str jid;
                          p_str county;
                          p_str name;
                          p_str unit_type;
                          p_str geojson_ref;
                          p_str source_hash;
                          p_float_s minx;
                          p_float_s miny;
                          p_float_s maxx;
                          p_float_s maxy;
                          p_float_s clat;
                          p_float_s clon;
                          p_int64 now;
                          p_str geom_str;
                        ]
                      pool
                      {|INSERT INTO geo_boundaries
                          (feature_id, layer, jid, county, name, unit_type,
                           geojson_ref, source_hash,
                           bbox_minx, bbox_miny, bbox_maxx, bbox_maxy,
                           center_lat, center_lon, updated, geom)
                        VALUES
                          ($1, $2, $3, $4, $5, $6, $7, $8,
                           $9::double precision, $10::double precision,
                           $11::double precision, $12::double precision,
                           $13::double precision, $14::double precision,
                           $15, ST_SetSRID(ST_MakeValid(ST_GeomFromGeoJSON($16)), 4326))
                        ON CONFLICT (feature_id) DO UPDATE SET
                          layer = EXCLUDED.layer,
                          jid = EXCLUDED.jid,
                          county = EXCLUDED.county,
                          name = EXCLUDED.name,
                          unit_type = EXCLUDED.unit_type,
                          geojson_ref = EXCLUDED.geojson_ref,
                          source_hash = EXCLUDED.source_hash,
                          bbox_minx = EXCLUDED.bbox_minx,
                          bbox_miny = EXCLUDED.bbox_miny,
                          bbox_maxx = EXCLUDED.bbox_maxx,
                          bbox_maxy = EXCLUDED.bbox_maxy,
                          center_lat = EXCLUDED.center_lat,
                          center_lon = EXCLUDED.center_lon,
                          updated = EXCLUDED.updated,
                          geom = EXCLUDED.geom|}
                  else
                    Db.q_unit
                      ~params:
                        [
                          p_str fid;
                          p_str layer;
                          p_str jid;
                          p_str county;
                          p_str name;
                          p_str unit_type;
                          p_str geojson_ref;
                          p_str source_hash;
                          p_float_s minx;
                          p_float_s miny;
                          p_float_s maxx;
                          p_float_s maxy;
                          p_float_s clat;
                          p_float_s clon;
                          p_int64 now;
                        ]
                      pool
                      {|INSERT INTO geo_boundaries
                          (feature_id, layer, jid, county, name, unit_type,
                           geojson_ref, source_hash,
                           bbox_minx, bbox_miny, bbox_maxx, bbox_maxy,
                           center_lat, center_lon, updated)
                        VALUES
                          ($1, $2, $3, $4, $5, $6, $7, $8,
                           $9::double precision, $10::double precision,
                           $11::double precision, $12::double precision,
                           $13::double precision, $14::double precision,
                           $15)
                        ON CONFLICT (feature_id) DO UPDATE SET
                          layer = EXCLUDED.layer,
                          jid = EXCLUDED.jid,
                          county = EXCLUDED.county,
                          name = EXCLUDED.name,
                          unit_type = EXCLUDED.unit_type,
                          geojson_ref = EXCLUDED.geojson_ref,
                          source_hash = EXCLUDED.source_hash,
                          bbox_minx = EXCLUDED.bbox_minx,
                          bbox_miny = EXCLUDED.bbox_miny,
                          bbox_maxx = EXCLUDED.bbox_maxx,
                          bbox_maxy = EXCLUDED.bbox_maxy,
                          center_lat = EXCLUDED.center_lat,
                          center_lon = EXCLUDED.center_lon,
                          updated = EXCLUDED.updated|};
                  imported := !imported + 1
                with exn ->
                  err := Some (fid ^ ": " ^ Printexc.to_string exn)))
      feats;
    match !err with
    | Some m -> (400, `Assoc [ ("error", `String m); ("imported", `Int !imported) ])
    | None ->
        ( 200,
          `Assoc
            [
              ("ok", `Bool true);
              ("layer", `String layer);
              ("imported", `Int !imported);
              ("postgis", `Bool st.has_postgis);
            ] )

let features_geojson pool ~layer ?(county = "") ?(simplify = 0.0005) () : J.t =
  let st = ensure_ready pool in
  let layer = Notes.normalize_slug layer in
  let county = String.uppercase_ascii (String.trim county) in
  let rollups = load_county_rollups pool in
  let geom_expr =
    if st.has_postgis then
      if simplify > 0.0 then
        Printf.sprintf
          "COALESCE(ST_AsGeoJSON(ST_SimplifyPreserveTopology(g.geom, %.6f), 5), '')"
          simplify
      else "COALESCE(ST_AsGeoJSON(g.geom, 5), '')"
    else "''"
  in
  let rows =
    let sql_with_join =
      Printf.sprintf
        {|SELECT g.feature_id, g.layer, g.jid, g.county, g.name, g.unit_type,
                 g.geojson_ref, g.source_hash,
                 g.center_lat::text, g.center_lon::text,
                 %s,
                 COALESCE(j."state", ''), COALESCE(j."platform", ''),
                 COALESCE(j."meetings", 0), COALESCE(j."population", 0),
                 COALESCE(j."enrollment", 0), COALESCE(j."portal-url", ''),
                 COALESCE(j."website", '')
          FROM geo_boundaries g
          LEFT JOIN "jurisdiction_index" j ON j."jid" = g.jid
          WHERE g.layer = $1
            AND ($2 = '' OR UPPER(g.county) = $2)
          ORDER BY g.name ASC|}
        geom_expr
    in
    try Db.q ~params:[ p_str layer; p_str county ] pool sql_with_join
    with _ ->
      (* Fallback if jurisdiction_index does not exist yet in a fresh DB. *)
      let sql_plain =
        Printf.sprintf
          {|SELECT g.feature_id, g.layer, g.jid, g.county, g.name, g.unit_type,
                   g.geojson_ref, g.source_hash,
                   g.center_lat::text, g.center_lon::text,
                   %s,
                   '', '', 0::bigint, 0::bigint, 0::bigint, '', ''
            FROM geo_boundaries g
            WHERE g.layer = $1
              AND ($2 = '' OR UPPER(g.county) = $2)
            ORDER BY g.name ASC|}
          geom_expr
      in
      Db.q ~params:[ p_str layer; p_str county ] pool sql_plain
  in
  let feats =
    List.filter_map
      (fun r ->
        let fid = str_col r 0 in
        let lyr = str_col r 1 in
        let jid = str_col r 2 in
        let cty = str_col r 3 in
        let name = str_col r 4 in
        let utype = str_col r 5 in
        let gref = str_col r 6 in
        let shash = str_col r 7 in
        let clat = float_of_str (str_col r 8) in
        let clon = float_of_str (str_col r 9) in
        let pg_geom = str_col r 10 in
        let state = str_col r 11 in
        let platform = str_col r 12 in
        let meetings = int64_col r 13 in
        let pop = int64_col r 14 in
        let enr = int64_col r 15 in
        let portal_url = str_col r 16 in
        let website = str_col r 17 in
        let raw_geom =
          if pg_geom <> "" then pg_geom else Notes.resolve_body pool gref
        in
        match
          try Some (J.from_string raw_geom) with _ -> None
        with
        | None -> None
        | Some geom_json ->
            let base_props =
              [
                ("feature_id", `String fid);
                ("layer", `String lyr);
                ("jid", `String jid);
                ("county", `String cty);
                ("name", `String name);
                ("unit_type", `String utype);
                ("state", `String state);
                ("platform", `String platform);
                ("meetings", `Int (Int64.to_int meetings));
                ("population", `Int (Int64.to_int pop));
                ("enrollment", `Int (Int64.to_int enr));
                ("portal_url", `String portal_url);
                ("website", `String website);
                ("note_url", `String (if jid <> "" then "/notes/" ^ jid else ""));
                ("center_lat", `Float clat);
                ("center_lon", `Float clon);
                ("geojson_ref", `String gref);
                ("source_hash", `String shash);
              ]
            in
            let props =
              if utype = "county" then base_props @ rollup_fields rollups cty
              else base_props
            in
            Some
              (`Assoc
                 [
                   ("type", `String "Feature");
                   ("id", `String fid);
                   ("properties", `Assoc props);
                   ("geometry", geom_json);
                 ]))
      rows
  in
  `Assoc
    [
      ("type", `String "FeatureCollection");
      ("layer", `String layer);
      ("postgis", `Bool st.has_postgis);
      ("features", `List feats);
    ]

let contains_json pool ~lat ~lon : J.t =
  let st = ensure_ready pool in
  let rollups = load_county_rollups pool in
  let rows =
    if st.has_postgis then
      let sql_pg =
        {|SELECT g.feature_id, g.layer, g.jid, g.county, g.name, g.unit_type,
                 g.geojson_ref, g.source_hash,
                 COALESCE(j."state", ''), COALESCE(j."platform", ''),
                 COALESCE(j."meetings", 0), COALESCE(j."population", 0),
                 COALESCE(j."enrollment", 0), COALESCE(j."portal-url", ''),
                 COALESCE(j."website", ''),
                 ROUND((ST_Area(g.geom::geography) / 1000000.0)::numeric, 2)::text
          FROM geo_boundaries g
          LEFT JOIN "jurisdiction_index" j ON j."jid" = g.jid
          WHERE g.geom IS NOT NULL
            AND ST_Contains(
                  g.geom,
                  ST_SetSRID(ST_MakePoint($1::double precision, $2::double precision), 4326)
                )
          ORDER BY ST_Area(g.geom::geography) DESC, g.name ASC|}
      in
      try Db.q ~params:[ p_float_s lon; p_float_s lat ] pool sql_pg
      with _ ->
        Db.q ~params:[ p_float_s lon; p_float_s lat ] pool
          {|SELECT g.feature_id, g.layer, g.jid, g.county, g.name, g.unit_type,
                   g.geojson_ref, g.source_hash,
                   '', '', 0::bigint, 0::bigint, 0::bigint, '', '',
                   ROUND((ST_Area(g.geom::geography) / 1000000.0)::numeric, 2)::text
            FROM geo_boundaries g
            WHERE g.geom IS NOT NULL
              AND ST_Contains(
                    g.geom,
                    ST_SetSRID(ST_MakePoint($1::double precision, $2::double precision), 4326)
                  )
            ORDER BY ST_Area(g.geom::geography) DESC, g.name ASC|}
    else
      let sql_bbox =
        {|SELECT g.feature_id, g.layer, g.jid, g.county, g.name, g.unit_type,
                 g.geojson_ref, g.source_hash,
                 COALESCE(j."state", ''), COALESCE(j."platform", ''),
                 COALESCE(j."meetings", 0), COALESCE(j."population", 0),
                 COALESCE(j."enrollment", 0), COALESCE(j."portal-url", ''),
                 COALESCE(j."website", ''),
                 '0.0'
          FROM geo_boundaries g
          LEFT JOIN "jurisdiction_index" j ON j."jid" = g.jid
          WHERE $1::double precision BETWEEN g.bbox_minx AND g.bbox_maxx
            AND $2::double precision BETWEEN g.bbox_miny AND g.bbox_maxy
          ORDER BY g.unit_type ASC, g.name ASC|}
      in
      try Db.q ~params:[ p_float_s lon; p_float_s lat ] pool sql_bbox
      with _ -> []
  in
  let matches =
    List.map
      (fun r ->
        let fid = str_col r 0 in
        let lyr = str_col r 1 in
        let jid = str_col r 2 in
        let cty = str_col r 3 in
        let name = str_col r 4 in
        let utype = str_col r 5 in
        let gref = str_col r 6 in
        let shash = str_col r 7 in
        let state = str_col r 8 in
        let platform = str_col r 9 in
        let meetings = int64_col r 10 in
        let pop = int64_col r 11 in
        let enr = int64_col r 12 in
        let portal_url = str_col r 13 in
        let website = str_col r 14 in
        let area_sq_km = float_of_str (str_col r 15) in
        let base =
          [
            ("feature_id", `String fid);
            ("layer", `String lyr);
            ("jid", `String jid);
            ("county", `String cty);
            ("name", `String name);
            ("unit_type", `String utype);
            ("state", `String state);
            ("platform", `String platform);
            ("meetings", `Int (Int64.to_int meetings));
            ("population", `Int (Int64.to_int pop));
            ("enrollment", `Int (Int64.to_int enr));
            ("portal_url", `String portal_url);
            ("website", `String website);
            ("note_url", `String (if jid <> "" then "/notes/" ^ jid else ""));
            ("area_sq_km", `Float area_sq_km);
            ("geojson_ref", `String gref);
            ("source_hash", `String shash);
          ]
        in
        `Assoc (if utype = "county" then base @ rollup_fields rollups cty else base))
      rows
  in
  `Assoc
    [
      ("lat", `Float lat);
      ("lon", `Float lon);
      ("engine", `String (if st.has_postgis then "postgis" else "bbox"));
      ("postgis_version", `String st.postgis_version);
      ("matches", `List matches);
    ]

(* -- HTTP JSON handlers (shared by /api/geo and browser /coverage/map) *)

let json_status pool _req =
  return (200, status_json pool)

let json_features pool req =
  let q k d =
    match Web.query req k with Some s -> String.trim s | None -> d
  in
  let layer = q "layer" "" in
  let county = q "county" "" in
  let simplify =
    match float_of_string_opt (q "simplify" "0.0005") with
    | Some f when f >= 0.0 && f <= 0.1 -> f
    | _ -> 0.0005
  in
  if layer = "" then
    return (400, `Assoc [ ("error", `String "missing query parameter \"layer\"") ])
  else return (200, features_geojson pool ~layer ~county ~simplify ())

let json_contains pool req =
  let q k =
    match Web.query req k with
    | Some s -> float_of_string_opt (String.trim s)
    | None -> None
  in
  match (q "lat", q "lon") with
  | Some lat, Some lon
    when lat >= -90.0 && lat <= 90.0 && lon >= -180.0 && lon <= 180.0 ->
      return (200, contains_json pool ~lat ~lon)
  | _ ->
      return
        ( 400,
          `Assoc
            [ ("error", `String "provide valid \"lat\" and \"lon\" query parameters") ] )

let json_import pool j =
  return (import_features pool j)

(* Cookie-authed browser JSON proxies *)
let web_status pool _user req =
  json_status pool req >>= fun (code, j) -> Web.json ~code (J.to_string j)

let web_features pool _user req =
  json_features pool req >>= fun (code, j) -> Web.json ~code (J.to_string j)

let web_contains pool _user req =
  json_contains pool req >>= fun (code, j) -> Web.json ~code (J.to_string j)

(* -- interactive browser map page (/coverage/map) ---------------------- *)

let view_map pool user _req =
  let st = ensure_ready pool in
  let engine_badge =
    if st.has_postgis then
      Printf.sprintf
        {|<span class="badge ok">PostGIS %s &middot; GIST</span>|}
        (L.esc st.postgis_version)
    else {|<span class="badge muted">BBox Fallback</span>|}
  in
  let body =
    Printf.sprintf
      {|<link rel="stylesheet" href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css" crossorigin="">
<style>
.geo-head { display:flex; align-items:center; justify-content:space-between; flex-wrap:wrap; gap:.75rem; margin-bottom:.75rem; }
.geo-head h2 { margin:0; }
.geo-toolbar { display:flex; align-items:center; justify-content:space-between; flex-wrap:wrap; gap:.5rem; margin-bottom:.75rem; }
.geo-grid { display:grid; grid-template-columns: minmax(0, 1fr) 360px; gap:1rem; align-items:start; }
@media (max-width: 980px) { .geo-grid { grid-template-columns: 1fr; } }
#cov-map { height: 640px; width: 100%%; border-radius: 10px; border: 1px solid var(--border, #d8dee4); z-index: 1; background: #eef2f6; }
.geo-panel { background: var(--card-bg, #fff); border: 1px solid var(--border, #d8dee4); border-radius: 10px; padding: 1rem; max-height: 640px; overflow-y: auto; }
.geo-panel h3 { margin: 0 0 .4rem 0; font-size: 1rem; }
.geo-match { border: 1px solid var(--border, #d8dee4); border-radius: 8px; padding: .7rem .8rem; margin-bottom: .65rem; background: var(--bg-soft, #f8fafc); }
.geo-match-top { display:flex; justify-content:space-between; align-items:flex-start; gap:.4rem; margin-bottom:.3rem; }
.geo-match-meta { font-size:.82rem; color: var(--muted, #64748b); margin-bottom:.4rem; line-height:1.45; }
.geo-match-links { display:flex; flex-wrap:wrap; gap:.5rem; font-size:.83rem; align-items:center; }
.geo-legend { display:flex; flex-wrap:wrap; gap:.55rem; margin-top:.65rem; font-size:.82rem; align-items:center; }
.geo-swatch { display:inline-block; width:11px; height:11px; border-radius:3px; margin-right:.28rem; vertical-align:-1px; }
.geo-pill-btn { cursor:pointer; border:1px solid var(--border, #cbd5e1); background:var(--card-bg, #fff); color:inherit; padding:.3rem .65rem; border-radius:999px; font-size:.83rem; }
.geo-pill-btn.active { background: var(--accent, #2563eb); color:#fff; border-color: var(--accent, #2563eb); }
.geo-quick { display:flex; flex-wrap:wrap; gap:.35rem; margin-top:.6rem; }
</style>

<div class="geo-head">
  <div>
    <h2>Coverage Map %s</h2>
    <p class="muted" style="margin:.2rem 0 0 0">Click anywhere on the map to run a live PostGIS <code>ST_Contains</code> query and see every overlapping government at that spot.</p>
  </div>
  <div class="pill-bar" style="margin:0">
    <a class="pill" href="/coverage">Table View</a>
    <a class="pill active" href="/coverage/map">Map View</a>
  </div>
</div>

<div class="geo-toolbar">
  <div id="geo-layers" class="pill-bar" style="margin:0">
    <span class="muted" style="font-size:.85rem">Loading layers&hellip;</span>
  </div>
  <div style="display:flex;gap:.4rem;flex-wrap:wrap">
    <button type="button" class="geo-pill-btn" id="btn-focus-lake">Focus Lake County</button>
    <button type="button" class="geo-pill-btn" id="btn-focus-il">Illinois Statewide</button>
  </div>
</div>

<div class="geo-grid">
  <div>
    <div id="cov-map"></div>
    <div class="geo-legend">
      <span><i class="geo-swatch" style="background:#16a34a"></i>Covered</span>
      <span><i class="geo-swatch" style="background:#2563eb"></i>Harvester Live</span>
      <span><i class="geo-swatch" style="background:#0d9488"></i>Portal Mapped</span>
      <span><i class="geo-swatch" style="background:#d97706"></i>Needs Human</span>
      <span><i class="geo-swatch" style="background:#94a3b8"></i>Seeded / Untracked</span>
    </div>
  </div>
  <aside class="geo-panel" id="geo-inspector">
    <h3>Who governs this spot?</h3>
    <p class="muted" style="font-size:.88rem;margin-top:0">Click any point on the map (or try a Lake County test pin below) to inspect overlapping county, municipal, and school district governments.</p>
    <div class="geo-quick">
      <button type="button" class="geo-pill-btn" data-pin="42.2011,-87.8123">Highwood</button>
      <button type="button" class="geo-pill-btn" data-pin="42.2411,-87.9531">Vernon Hills</button>
      <button type="button" class="geo-pill-btn" data-pin="42.1711,-87.8445">Deerfield</button>
      <button type="button" class="geo-pill-btn" data-pin="42.3636,-87.8448">Waukegan</button>
      <button type="button" class="geo-pill-btn" data-pin="42.1817,-87.8003">Highland Park</button>
    </div>
    <div id="geo-results" style="margin-top:.85rem"></div>
  </aside>
</div>

<script src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js" crossorigin=""></script>
<script>
(function() {
  const STATE_COLOR = {
    covered: '#16a34a',
    harvester_live: '#2563eb',
    portal_mapped: '#0d9488',
    needs_human: '#d97706',
    seeded: '#94a3b8',
    triage: '#d97706',
    broken: '#dc2626',
    '': '#cbd5e1'
  };
  const STATE_LABEL = {
    covered: 'Covered',
    harvester_live: 'Harvester Live',
    portal_mapped: 'Portal Mapped',
    needs_human: 'Needs Human',
    seeded: 'Seeded',
    triage: 'Triage',
    broken: 'Broken',
    '': 'Untracked'
  };
  const LAYER_LABELS = {
    'lake-places': 'Lake County Places',
    'lake-schools': 'Lake County Schools',
    'il-counties': 'Illinois Counties (102)'
  };

  const map = L.map('cov-map', { zoomControl: true }).setView([42.32, -87.98], 10);
  L.tileLayer('https://{s}.basemaps.cartocdn.com/light_all/{z}/{x}/{y}{r}.png', {
    attribution: '&copy; OpenStreetMap &copy; CARTO',
    maxZoom: 18
  }).addTo(map);

  const loadedLayers = {};
  const activeLayers = new Set();
  let clickMarker = null;

  function esc(s) {
    return String(s || '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  }

  function styleForFeature(feat) {
    const p = feat.properties || {};
    if (p.layer === 'il-counties' || p.unit_type === 'county') {
      const cov = p.county_covered || 0;
      const live = p.county_harvester_live || 0;
      const mapped = p.county_portal_mapped || 0;
      const tot = p.county_total || 0;
      let fill = '#e2e8f0';
      let op = 0.22;
      if (cov > 0) { fill = '#16a34a'; op = 0.25; }
      else if (live > 0) { fill = '#2563eb'; op = 0.25; }
      else if (mapped > 0 || tot > 0) { fill = '#0d9488'; op = 0.2; }
      return { color: '#64748b', weight: 1.2, fillColor: fill, fillOpacity: op };
    }
    if (p.layer === 'lake-schools' || p.unit_type === 'school_district') {
      const c = STATE_COLOR[p.state || ''] || '#94a3b8';
      return { color: c, weight: 2, dashArray: '4 3', fillColor: c, fillOpacity: 0.14 };
    }
    const c = STATE_COLOR[p.state || ''] || '#94a3b8';
    return { color: c, weight: 1.8, fillColor: c, fillOpacity: p.state === 'covered' ? 0.42 : 0.28 };
  }

  function tooltipHtml(p) {
    if (p.unit_type === 'county') {
      const tot = p.county_total || 0;
      const cov = p.county_covered || 0;
      const live = p.county_harvester_live || 0;
      const mapped = p.county_portal_mapped || 0;
      return '<strong>' + esc(p.name) + '</strong><br>' +
        (tot > 0
          ? (cov + ' covered &middot; ' + live + ' live &middot; ' + mapped + ' mapped / ' + tot + ' tracked')
          : 'Not yet in active wave');
    }
    const st = STATE_LABEL[p.state || ''] || p.state || 'Untracked';
    const mtgs = p.meetings ? (' &middot; ' + p.meetings + ' mtgs') : '';
    return '<strong>' + esc(p.name) + '</strong><br>' + esc(st) + mtgs;
  }

  async function toggleLayer(layerName, btn, forceOn) {
    const turnOn = (typeof forceOn === 'boolean') ? forceOn : !activeLayers.has(layerName);
    if (!turnOn) {
      activeLayers.delete(layerName);
      if (loadedLayers[layerName]) map.removeLayer(loadedLayers[layerName]);
      if (btn) btn.classList.remove('active');
      return;
    }
    activeLayers.add(layerName);
    if (btn) btn.classList.add('active');
    if (loadedLayers[layerName]) {
      loadedLayers[layerName].addTo(map);
      if (layerName === 'il-counties') loadedLayers[layerName].bringToBack();
      return;
    }
    const simp = layerName === 'il-counties' ? '0.002' : '0.0003';
    const resp = await fetch('/coverage/map/features?layer=' + encodeURIComponent(layerName) + '&simplify=' + simp);
    const fc = await resp.json();
    const grp = L.geoJSON(fc, {
      style: styleForFeature,
      onEachFeature: (feat, lyr) => {
        lyr.bindTooltip(tooltipHtml(feat.properties || {}), { sticky: true });
        lyr.on('mouseover', () => {
          lyr.setStyle({ weight: 3 });
        });
        lyr.on('mouseout', () => {
          grp.resetStyle(lyr);
        });
        lyr.on('click', (e) => {
          L.DomEvent.stopPropagation(e);
          inspectPoint(e.latlng.lat, e.latlng.lng);
        });
      }
    });
    loadedLayers[layerName] = grp;
    if (activeLayers.has(layerName)) {
      grp.addTo(map);
      if (layerName === 'il-counties') grp.bringToBack();
    }
  }

  async function inspectPoint(lat, lon) {
    if (clickMarker) map.removeLayer(clickMarker);
    clickMarker = L.circleMarker([lat, lon], {
      radius: 7, color: '#111827', weight: 2, fillColor: '#ef4444', fillOpacity: 0.9
    }).addTo(map);

    const out = document.getElementById('geo-results');
    out.innerHTML = '<p class="muted" style="font-size:.86rem">Querying PostGIS at ' + lat.toFixed(4) + ', ' + lon.toFixed(4) + '&hellip;</p>';
    const resp = await fetch('/coverage/map/contains?lat=' + encodeURIComponent(lat.toFixed(6)) + '&lon=' + encodeURIComponent(lon.toFixed(6)));
    const data = await resp.json();
    const matches = data.matches || [];
    if (!matches.length) {
      out.innerHTML = '<p class="muted" style="font-size:.88rem">No loaded boundaries cover <code>' + lat.toFixed(4) + ', ' + lon.toFixed(4) + '</code>.</p>';
      return;
    }
    let html = '<div class="muted" style="font-size:.8rem;margin-bottom:.55rem">' +
      'Pin: <code>' + lat.toFixed(4) + ', ' + lon.toFixed(4) + '</code> &middot; ' +
      matches.length + ' overlapping ' + (matches.length === 1 ? 'body' : 'bodies') +
      ' (' + esc(data.engine) + ')</div>';
    for (const m of matches) {
      const st = m.state || '';
      const stCls = (st === 'covered' || st === 'harvester_live') ? 'ok' : (st === 'needs_human' ? 'warn' : 'muted');
      const stLbl = STATE_LABEL[st] || st || 'Untracked';
      const meta = [];
      if (m.unit_type) meta.push(m.unit_type.replace('_', ' '));
      if (m.platform && m.platform !== 'none') meta.push('platform: ' + m.platform);
      if (m.meetings > 0) meta.push(m.meetings + ' meetings');
      if (m.population > 0) meta.push('pop ' + m.population.toLocaleString());
      if (m.enrollment > 0) meta.push(m.enrollment.toLocaleString() + ' students');
      if (m.area_sq_km > 0) meta.push(m.area_sq_km.toFixed(1) + ' km&sup2;');
      const links = [];
      if (m.note_url) links.push('<a href="' + esc(m.note_url) + '"><strong>Open brief &rarr;</strong></a>');
      if (m.portal_url) links.push('<a href="' + esc(m.portal_url) + '" target="_blank" rel="noopener">Portal &#8599;</a>');
      else if (m.website) links.push('<a href="' + esc(m.website) + '" target="_blank" rel="noopener">Website &#8599;</a>');
      if (m.jid) links.push('<a class="muted" href="/coverage?county=' + encodeURIComponent(m.county || '') + '">Coverage</a>');
      html += '<div class="geo-match">' +
        '<div class="geo-match-top"><strong>' + esc(m.name) +
        (m.jid ? (' <button type="button" class="ask-btn" data-ask-schema="jurisdiction" data-ask-id="' + esc(m.jid) + '" data-ask-label="' + esc(m.name) + '" title="Ask about this jurisdiction">?</button>') : '') +
        '</strong><span class="badge ' + stCls + '">' + esc(stLbl) + '</span></div>' +
        '<div class="geo-match-meta">' + esc(meta.join(' · ')) +
        (m.geojson_ref ? ('<br><code style="font-size:.76rem">' + esc(m.geojson_ref.slice(0, 19)) + '&hellip;</code>') : '') +
        '</div>' +
        '<div class="geo-match-links">' + links.join(' &middot; ') + '</div>' +
        '</div>';
    }
    out.innerHTML = html;
  }

  map.on('click', (e) => inspectPoint(e.latlng.lat, e.latlng.lng));

  document.getElementById('btn-focus-lake').addEventListener('click', () => {
    map.flyTo([42.32, -87.98], 10);
  });
  document.getElementById('btn-focus-il').addEventListener('click', () => {
    map.flyTo([40.0, -89.2], 7);
  });
  document.querySelectorAll('[data-pin]').forEach(btn => {
    btn.addEventListener('click', () => {
      const [la, lo] = btn.getAttribute('data-pin').split(',').map(Number);
      map.flyTo([la, lo], 12);
      inspectPoint(la, lo);
    });
  });

  async function init() {
    const resp = await fetch('/coverage/map/status');
    const st = await resp.json();
    const bar = document.getElementById('geo-layers');
    const layers = st.layers || [];
    if (!layers.length) {
      bar.innerHTML = '<span class="muted" style="font-size:.86rem">No boundary layers imported yet. POST GeoJSON features to <code>/api/geo/import</code>.</span>';
      return;
    }
    bar.innerHTML = '';
    const order = ['lake-places', 'lake-schools', 'il-counties'];
    layers.sort((a, b) => {
      const ia = order.indexOf(a.layer);
      const ib = order.indexOf(b.layer);
      return (ia === -1 ? 99 : ia) - (ib === -1 ? 99 : ib);
    });
    for (const l of layers) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'geo-pill-btn';
      const label = LAYER_LABELS[l.layer] || l.layer;
      btn.textContent = label + ' (' + l.count + ')';
      btn.addEventListener('click', () => toggleLayer(l.layer, btn));
      bar.appendChild(btn);
      if (l.layer === 'lake-places' || l.layer === 'il-counties') {
        toggleLayer(l.layer, btn, true);
      }
    }
  }
  init();
})();
</script>|}
      engine_badge
  in
  L.page ~user ~title:"Coverage Map" body
