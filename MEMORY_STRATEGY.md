# Tuna Inferred Non-Escaping Region/Stack Strategy (Roadmap Steps 3–4)

Status: **pre-alpha specialized memory strategy with proof-carrying
certificates**. This document records the implemented strategy, its structured
certificate/trusted-checker boundary (Roadmap Step 4), safe GC fallback, proof
obligations, and conformance/cost checks. It builds directly on the
strategy-neutral interface in [`MEMORY_INTERFACE.md`](MEMORY_INTERFACE.md) and
the baseline GC model in `examples/memory_obligations.tpf`.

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

All other cases — general named `let` bindings consumed later, escaping values,
literal/wildcard patterns, unknown shapes, unsupported patterns, and every
non-AOT execution — stay on the **GC baseline** path.

## 2. Analysis, proof-carrying certificates, and trusted checking

The analysis and checker live in the pure-Tuna package
`packages/core_memory_cert/cert.tuna`. The AOT compiler does **not** trust a
bare boolean eligibility flag: for each candidate site it constructs an
explicit structured certificate and then replays the certificate obligations
against the actual AST before enabling scoped region emission.

Certificate shape:

```text
<"memcert" | kind, strategy, <"claims" | nonescape, bounded>, obligations>
```

- `kind` is `#direct` or `#named`; `strategy` is `#region` or `#gc`;
- every obligation is `<"obligation" | id, witness>`, where the witness is a
  deterministic digest/key derived from the program AST (`tree`, `consume`,
  `pure`, `window`, `body-match`, `arms-consume`, `no-escape`);
- rejected analysis sites emit `<"memcert-rejected" | kind, reason>`.

Required obligations:

- **direct destructuring** — `constructor-tree`, `consumes-tree`,
  `pure-pattern`, `region-window`;
- **named local binding** — `constructor-tree`, `body-match`,
  `arms-consume-tree`, `no-escape`, `region-window`.

`mc_verify_direct` and `mc_verify_named` are small trusted checkers that
independently recompute the AST predicates and witnesses, require the claimed
strategy and `nonescape`/`bounded` bits to be exact, reject unknown ids,
duplicate obligations, malformed obligation entries, malformed certificate
shapes, and wrong certificate kinds, and return `#gc` on **every** failure path.
The AOT `emit_expr` branches do:

```text
let cert = mc_emit_direct_cert val pat in
let strat = mc_verify_direct val pat cert in
if strat == #region then <scoped region emission> else <GC baseline>
```

(and analogously for named bindings with `mc_emit_named_cert` /
`mc_verify_named`). Thus even a buggy analysis, tampered witness, missing
obligation, or malformed certificate can only fall back to the intact GC
baseline. The abstract `mem_cert` / `mem_select_strategy` boundary from
`MEMORY_INTERFACE.md` is retained as the strategy-neutral interface model.

## 3. Multi-node region block contract

For a certified site, `emit_region_ctor` emits a scoped region block that:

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

## 4. Kernel-checked strategy and certificate obligations

Two registries are wired into `test-memory-proofs`:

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

`examples/memory_refinement_check.py` additionally checks the source-level
contract of the trusted checker (obligation replay, all fallback branches) and
that `core_aot_x64` emits and verifies certificates before region emission while
retaining the GC baseline `else` path. These are deterministic structural checks
over the emitted Tuna builders/source, not an independent binary proof.

## 5. End-to-end conformance and before/after cost check

`examples/memory_strategy.tuna` is the annotation-free conformance workload:

- `stack`, `named`, `named_ints`, `stem`, `nested`, `chained`, and `ints`
  exercise automatic inferred region/stack allocation, including named local
  bindings, multi-node nested/chained constructor trees, tree-handle leaves, and
  boxed-integer leaves;
- `gc`, `literal`, and `fallback` exercise safe GC fallback paths;
- `store` stores a named local constructor in an escaping constructor and
  `escape` returns a named binding, exercising conservative escape rejection
  and the GC path.

`test-memory-strategy` runs the workload built both non-AOT (pure GC baseline)
and `--aot` under normal execution and under all `TCVM_GC_MODE=0|1|2` modes
with `TCVM_GC_STRESS=1`, asserting byte-for-byte identical observable outputs.

It also builds and runs `examples/memory_certificate_check.tuna` under both VM
and AOT. That workload constructs valid direct/named certificates (asserted
`#region`) and deliberately rejected/malformed ones (asserted `#gc`):
rejected pattern, escaping/store/closure-captured named bindings, wrong witness,
missing obligation, duplicate obligation, unknown obligation, malformed
obligation, false claims, wrong strategy, malformed certificate, and direct/named
kind mismatch.

It also performs a deterministic before/after allocation/GC-cost check on a
representative 2,200,000-iteration workload:

- the baseline variant (`gc`) stores a named local constructor into another
  named local (`hold`), so `tmp` escapes the direct-consumption analysis and
  allocates one persistent fork per iteration; it triggers GC at the AOT
  safepoint threshold;
- the promoted variant (`stack`) uses a locally consumed named binding whose
  value is a multi-node constructor tree; automatic escape analysis proves it
  does not escape and the scoped region block builds and rolls back all
  temporary nodes before each tail call;
- both produce the identical numeric result; the test asserts
  `gc_events(stack=0, gc>=1)` (currently `gc=2` for the 2,200,000-iteration
  workload).

## 6. Honest limits / next work

This is a pre-alpha specialized strategy with a proof-carrying certificate
checker, not the full adaptive memory system:

- escape analysis is syntactic and intentionally local: it recognizes only
  direct destructuring and immediately matched named bindings of constructor
  trees; general interprocedural/control-flow escape and lifetime analysis, and
  arbitrary multi-statement region blocks, remain future work;
- the trusted checker is small pure-Tuna code over compiler ASTs, while the
  proof kernel checks the abstract certificate/fallback laws in
  `examples/memory_certificate_obligations.tpf`; a formal refinement proof that
  the checker implementation equals its abstract model remains future work
  (currently bridged by package spec cases, conformance workloads, and
  deterministic source contract checks);
- non-AOT execution remains on the GC baseline;
- stack/region laws are kernel-checked over the abstract model and the compiler
  emits the certified path, while conformance/GC-stress tests and deterministic
  refinement checks bridge to implementation behavior; full emitted-code
  refinement for this strategy remains future work;
- any unsupported, uncertified, or malformed-certificate site intentionally
  remains on the intact GC baseline, preserving the "GC is the total fallback"
  invariant.
