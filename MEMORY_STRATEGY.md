# Tuna Inferred Non-Escaping Region/Stack Strategy (Roadmap Steps 3–5)

Status: **pre-alpha specialized memory strategy with proof-carrying
certificates and a first scalar-replacement performance slice**. This document
records the implemented strategy, its structured certificate/trusted-checker
boundary (Roadmap Step 4), scalar replacement/unboxed immediate leaves (Roadmap
Step 5), safe GC fallback, proof obligations, and conformance/benchmark checks.
It builds directly on the strategy-neutral interface in
[`MEMORY_INTERFACE.md`](MEMORY_INTERFACE.md) and the baseline GC model in
`examples/memory_obligations.tpf`.

## 1. Scope of the implemented strategy

The specialized strategy targets **non-escaping local constructor temporaries**
in the AOT x86-64 compiler (`packages/core_aot_x64/aot_x64.tuna`). Ordinary Tuna
source programs need **no memory or lifetime annotations**.

Two syntactically checked local forms are recognized:

1. **Direct destructuring** (`e_let_pat`):

   ```text
   let <pattern> = <constructor-tree> in body
   ```

   where the value is a nested/chained constructor tree (`e_fork`, `e_cons`, or
   `e_stem`) with one or more nodes, the pattern consumes the tree immediately
   (`p_fork`, `p_cons`, non-empty `p_list`, `p_stem`), and every sub-pattern is
   region-pure (no literal-string/keyword/rose-tag matching that could allocate
   bytes while matching).

2. **Escaping-checked named local binding** (`e_let` with no parameters):

   ```text
   let tmp = <constructor-tree> in
   match tmp with
   | <pattern> -> body
   ...
   ```

   The compiler requires the binding body to be a local `match` on `tmp`; every
   arm pattern must be region-pure and consume the same constructor tree shape;
   no arm body or guard may reference `tmp` (conservative syntactic escape
   scan over variables, constructors, applications, lets, matches, guards, and
   function/lambda bodies). Thus `tmp` is not returned, stored in an escaping
   constructor, captured in a closure, or otherwise leaked from the local
   scope.

A certified site then gets one of three outcomes:

- **scalar / no-allocation** (`#scalar`): the pattern is scalar-safe
  (`p_wild`/`p_var` binders recursively through `p_fork`/`p_cons`/`p_stem`) and
  for named bindings the match has a single unguarded arm. The constructor tree
  is never materialised: leaf expressions are evaluated once and written to
  scalar frame slots, and pattern variables are bound directly to those slots.
  Leaves keep their AOT representation type, so immediate integer leaves
  (`e_num`) stay unboxed `#int` values and are never boxed with
  `_vm_alloc_int`; no temporary region nodes are written or rolled back.
- **region** (`#region`): the site is region-certified but not scalar-safe
  (for example a literal/refutable leaf pattern such as `p_num`, a guarded or
  multi-arm named match, or a `p_list` pattern). It uses the multi-node scoped
  region block described below.
- **GC baseline** (`#gc`): everything else, or any certificate-check failure /
  malformed certificate. Non-AOT execution always remains on the GC baseline.

## 2. Analysis, proof-carrying certificates, and trusted checking

The analysis and both trusted checkers live in the pure-Tuna package
`packages/core_memory_cert/cert.tuna`. The AOT compiler does **not** trust a
bare boolean eligibility flag: for each candidate site it constructs explicit
structured certificates and replays their obligations against the actual AST
before enabling either scalar or region emission.

Certificate shape:

```text
<"memcert" | kind, strategy, <"claims" | nonescape, bounded>, obligations>
```

- `kind` is a region kind (`#direct`, `#named`) or a scalar kind
  (`#scalar-direct`, `#scalar-named`); `strategy` is `#region`, `#scalar`, or
  `#gc`;
- every obligation is `<"obligation" | id, witness>`, where the witness is a
  deterministic digest/key derived from the program AST (`tree`, `consume`,
  `pure`, `window`, `body-match`, `arms-consume`, `no-escape`, `scalar-pattern`,
  `leaf-plan`, `scalar-body`);
- rejected region analysis sites emit `<"memcert-rejected" | kind, reason>`;
- scalar-ineligible sites emit `<"memcert-not-applicable" | kind>` so the AOT
  selector proceeds to the region certificate; malformed scalar certificates
  return `#gc`.

Region obligations:

- **direct** — `constructor-tree`, `consumes-tree`, `pure-pattern`,
  `region-window`;
- **named** — `constructor-tree`, `body-match`, `arms-consume-tree`,
  `no-escape`, `region-window`.

Scalar obligations:

- **direct** — `constructor-tree`, `region-window`, `scalar-pattern`,
  `leaf-plan`;
- **named** — `constructor-tree`, `region-window`, `scalar-pattern`,
  `leaf-plan`, `body-match`, `scalar-body`, `no-escape`.

`mc_verify_direct`, `mc_verify_named`, `mc_verify_direct_scalar`, and
`mc_verify_named_scalar` independently recompute the AST predicates and
witnesses, require the claimed strategy and `nonescape`/`bounded` bits to be
exact, reject unknown ids, duplicate obligations, malformed obligation entries,
malformed certificate shapes, and wrong certificate kinds, and return `#gc` on
**every** failure path. The AOT selection helpers do:

```text
# scalar cert not applicable -> checked region cert
# scalar cert present: valid -> #scalar, any check failure -> #gc baseline
# region cert: valid -> #region, any check failure -> #gc baseline
```

and `emit_expr` branches scalar -> region -> GC baseline. Thus even a buggy
analysis, tampered witness, missing obligation, or malformed certificate can
only fall back to the intact GC baseline. The abstract `mem_cert` /
`mem_select_strategy` boundary from `MEMORY_INTERFACE.md` is retained as the
strategy-neutral interface model.

## 3. Specialized emission contracts

### 3.1 Scalar replacement / unboxed immediate leaves

For a certified scalar site, `emit_scalar_leaves` evaluates leaves in order
with the same expression emitter but stores each result directly in its scalar
frame slot **without coercing to `#tree`**. `scalar_bind_tree` walks the static
constructor tree and pattern in lockstep, mapping each `p_var` directly to the
corresponding leaf slot plus its AOT type (`#int`, `#bool`, `#tree`, ...).
`emit_scalar_direct` / `emit_scalar_named` then emit the body/arm directly with
that binding environment. There are no calls to `_vm_alloc_fork`,
`_vm_alloc_int`, or `emit_region_ctor`, no writes to `vm_off_top` /
`nodes[]`, and no rollback. Because scalar-safe patterns are irrefutable over
the statically constructed tree shape, no runtime leaf literal test is needed;
sites with refutable leaf patterns stay on the region path instead.

### 3.2 Multi-node region block

For a certified region site, `emit_region_ctor` emits a scoped region block that:

1. flattens the nested/chained constructor tree into its leaf expressions and
   evaluates/coerces **all leaves first**, below the future region base, storing
   their handles in reserved frame slots so they remain valid after rollback;
2. saves the current `vm_off_top` as the region base in a frame slot;
3. builds the constructor tree bottom-up with `emit_region_build`: each
   `e_fork`/`e_cons`/`e_stem` node is written directly into
   `nodes[vm_off_top]` and bumps `vm_off_top` by one; if the node arena is full
   the builder calls `_vm_grow_nodes` (preserving all existing handle indices
   and already-built region nodes) rather than abandoning the AOT path;
4. stores the root handle in a scratch frame slot and performs the pure
   structural pattern match (and any pure guard) to bind child handles into
   frame slots;
5. restores `vm_off_top` to the saved region base exactly once before entering
   the selected arm/body, dropping **all** temporary nodes in the block together.

Because the allocation-to-rollback window contains no GC safepoint and every
pattern is pure, no collection or moving GC can happen while temporary nodes are
live. Existing heap slots below the base are untouched by rollback, and the
baseline GC path is preserved for every unpromoted site and for all
canonical/non-AOT execution.

Shape/pattern mismatch guards still use the existing AOT `-2` fallback to
canonical GC reduction, so even an unexpected runtime edge case preserves
semantics. Capacity exhaustion is handled by arena growth, preserving handle
indices.

## 4. Kernel-checked strategy, certificate, and scalar obligations

Three registries are wired into `test-memory-proofs`:

1. `examples/memory_strategy_obligations.tpf` / `.tsv` —
   **41 proved / 0 open** strategy obligations:

- scoped region allocation leaves the persistent heap unchanged and records
  only temporary nodes in the region stack;
- region reset drops temporary nodes, preserves the persistent heap, and
  restores the exact saved state in allocate→reset roundtrip;
- **multi-node region blocks**: chained allocation records temporary nodes
  newest-first; two- and three-node blocks preserve the persistent heap and
  roll back exactly to the saved state; nested constructor destructuring and
  leaf re-pairing agree;
- GC baseline allocation places the node at the persistent heap head and leaves
  any region stack unchanged;
- pure fork destructuring reads the exact child values and re-pairing preserves
  the node value;
- certificate safety and selection gates for stack/region;
- certified region/stack allocation dispatches to the scoped temporary
  allocator; unsafe/unknown certificates dispatch to GC allocation;
- GC fallback leaves any outer region stack unchanged;
- **escape-checked named bindings**: consumed named bindings select scoped
  region allocation, preserve the heap, and round-trip on rollback; returned,
  stored, closure-captured, and unknown escape shapes fall back to GC and keep
  the old heap as tail.

2. `examples/memory_certificate_obligations.tpf` / `.tsv` —
   **26 proved / 0 open** proof-carrying certificate obligations modelling the
   trusted checker:
   - valid direct and named certificates select region allocation and preserve
     the persistent heap / roll back exactly;
   - rejected direct sites and escaping named bindings fall back to GC and
     place the node at the persistent heap head;
   - missing, wrong-witness, duplicate, unknown, and malformed obligations all
     force GC fallback;
   - false `nonescape` / `bounded` claims, wrong strategy tags, malformed
     certificate trees, and direct/named kind confusion all force GC fallback;
   - GC fallback preserves any outer region stack, while region dispatch leaves
     the persistent heap unchanged.

3. `examples/memory_scalar_obligations.tpf` / `.tsv` —
   **25 proved / 0 open** scalar-replacement / unboxed immediate-leaf
   obligations:
   - nested constructor trees destructure into exact ordered leaf slots and
     immediate integer leaf sums preserve arithmetic values;
   - scalar allocation preserves the persistent heap and scoped region stack,
     writes leaf slots directly, and preserves nested slot sums;
   - scalar verdict leaves heap/region unchanged and writes slots; region
     fallback preserves the heap; GC and unknown verdicts append at heap head;
   - valid scalar certificates select the scalar fast path; false site/obs
     predicates, wrong strategy/claims/kind, and malformed certificates fall
     back to GC;
   - accepted scalar runs preserve heap/region, rejected/malformed runs use GC
     allocation.

`examples/memory_refinement_check.py` additionally checks the source-level
contracts of the region/scalar checkers (obligation replay and all fallback
branches), the scalar emitters' absence of heap/region allocation operations,
and that `core_aot_x64` selects scalar -> region -> GC baseline with verified
certificates at each gate. These are deterministic structural checks over the
emitted Tuna builders/source, not an independent binary proof.

## 5. End-to-end conformance and before/after benchmark

`examples/memory_strategy.tuna` is the annotation-free conformance workload:

- `stack`, `named`, `named_ints`, `scalar_ints`, `stem`, `nested`, `chained`,
  and `ints` exercise automatic inferred scalar/region allocation, including
  named local bindings, multi-node nested/chained constructor trees,
  tree-handle leaves, and unboxed immediate integer leaves;
- `gc`, `literal`, and `fallback` exercise safe GC fallback paths (including
  region-only literal patterns and literal/list patterns that remain GC);
- `store` stores a named local constructor in an escaping constructor and
  `escape` returns a named binding, exercising conservative escape rejection
  and the GC path.

`test-memory-strategy` runs the workload built both non-AOT (pure GC baseline)
and `--aot` under normal execution and under all `TCVM_GC_MODE=0|1|2` modes
with `TCVM_GC_STRESS=1`, asserting byte-for-byte identical observable outputs.

It also builds and runs `examples/memory_certificate_check.tuna` under both VM
and AOT. That workload constructs valid direct/named region certificates and
scalar certificates (asserted `#region` / `#scalar`) and deliberately
rejected/malformed ones (asserted `#gc`): rejected pattern, escaping/store/
closure-captured named bindings, wrong witness, missing obligation, duplicate
obligation, unknown obligation, malformed obligation, false claims, malformed
non-boolean claims, wrong strategy, malformed certificate, direct/named kind
mismatch, and scalar-ineligible/tampered/malformed scalar certificates.

It also performs a deterministic before/after three-way benchmark on a
2,200,000-iteration workload (all variants return the identical result):

- **baseline GC (`gc`)**: escaping named binding stays on the baseline GC path
  (one persistent fork + one boxed immediate integer per iteration):
  deterministic allocation-operation count `2N = 4,400,000`, measured GC events
  >0 (currently 2), slowest wall time;
- **region (`region`)**: certified region-only site with a refutable literal
  leaf pattern `p_num` writes one temporary region node and boxes the integer
  leaf per iteration (`N = 2,200,000` persistent box allocations and `N` scoped
  region node writes), triggers GC on the persistent boxes (currently 1 event),
  and avoids persistent fork allocation;
- **scalar (`scalar`)**: certified scalar-replaced named binding with a
  multi-node constructor tree performs zero persistent allocations, zero region
  node writes, and triggers zero GC events (`0`), with measured wall-time
  speedup (currently ~4x on the test machine; asserted only to be faster than
  both other variants to avoid timing flakiness).

GC events and wall time are measured directly. The benchmark's allocation
counts are the deterministic per-iteration emitted-path operation counts
multiplied by `N`, validated against the source refinement checks and the
runtime GC-event hierarchy; the runtime intentionally does not expose a global
allocation counter.

## 6. Honest limits / next work

This is a pre-alpha specialized strategy with proof-carrying certificates and a
first scalar/unboxing performance slice, not the full adaptive memory system:

- escape analysis is syntactic and intentionally local: it recognizes only
  direct destructuring and immediately matched named bindings of constructor
  trees; general interprocedural/control-flow escape and lifetime analysis, and
  arbitrary multi-statement region blocks, remain future work;
- scalar replacement is intentionally conservative: scalar-safe patterns are
  limited to irrefutable `p_wild`/`p_var`/`p_fork`/`p_cons`/`p_stem` binders;
  named scalar promotion requires a single unguarded arm; refutable patterns
  and guarded/multi-arm matches stay on the region path; unboxing is limited to
  scalar leaves whose AOT representation is already immediate/unboxed (notably
  `e_num`), not general scalar replacement of arbitrary expressions or
  vectorised/unboxed aggregate layouts;
- the trusted checker is small pure-Tuna code over compiler ASTs, while the
  proof kernel checks the abstract certificate/fallback/scalar laws in
  `examples/memory_certificate_obligations.tpf` and
  `examples/memory_scalar_obligations.tpf`; a formal refinement proof that the
  checker and emitters equal their abstract models remains future work
  (currently bridged by package spec cases, conformance workloads, and
  deterministic source contract checks);
- non-AOT execution remains on the GC baseline;
- stack/region/scalar laws are kernel-checked over the abstract model and the
  compiler emits the certified paths, while conformance/GC-stress tests and
  deterministic refinement checks bridge to implementation behavior; full
  emitted-code refinement for this strategy remains future work;
- any unsupported, uncertified, or malformed-certificate site intentionally
  remains on the intact GC baseline, preserving the "GC is the total fallback"
  invariant.
