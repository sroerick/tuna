# Tuna Inferred Non-Escaping Region/Stack Strategy (Roadmap Step 3)

Status: **pre-alpha first specialized memory strategy**. This document records
the implemented strategy, its automatic certificate/selection boundary, safe GC
fallback, proof obligations, and conformance/cost checks. It builds directly on
the strategy-neutral interface in [`MEMORY_INTERFACE.md`](MEMORY_INTERFACE.md)
and the baseline GC model in `examples/memory_obligations.tpf`.

## 1. Scope of the first strategy

The first specialized strategy targets **non-escaping local constructor
temporaries** in the AOT x86-64 compiler
(`packages/core_aot_x64/aot_x64.tuna`). Ordinary Tuna source programs need **no
memory or lifetime annotations**.

The compiler recognizes an expression of the form:

```text
let <pattern> = <constructor> in body
```

where:

- the value is a single-node tree constructor (`e_fork`, `e_cons`, or `e_stem`);
- the pattern consumes/destructures the root immediately (`p_fork`, `p_cons`,
  non-empty `p_list`, or `p_stem`);
- every sub-pattern is **region-pure** (`pat_region_pure`): it contains no
  literal-string/keyword/rose-tag matching that would allocate bytes while
  matching;
- the bound root node is not bound to a variable or returned; only its already
  evaluated children are visible to `body`.

All other cases — named `let` bindings consumed later, escaping values, literal
patterns, unknown shapes, unsupported patterns, and every non-AOT execution —
stay on the **GC baseline** path.

## 2. Automatic certificate and selection

The AOT compiler implements the certificate boundary from
`MEMORY_INTERFACE.md`:

```text
mem_cert strategy nonescape bounded = <strategy, <nonescape, bounded>>
```

`mem_site_cert val pat` emits a certificate for each `let <path> = val`
allocation site:

- eligible single-node non-escaping destructuring:
  `strategy = #region`, `nonescape = true`, `bounded = true`;
- everything else: `strategy = #gc`, `nonescape = false`, `bounded = false`.

`mem_cert_safe` accepts GC, stack-if-nonescape, and region-if-bounded;
`mem_select_strategy` returns the specialized strategy only when the relevant
safety bit is true and otherwise returns `#gc`. Unknown strategy tags also
return `#gc`. Thus any unsafe, failed, or unknown certificate has a mandatory
GC fallback.

## 3. Region/stack allocation contract

For a certified eligible site, `emit_region_ctor` emits code that:

1. evaluates and coerces the constructor's child values first, so child
   handles allocate below the saved region base and remain valid after rollback;
2. checks `vm_off_top < vm_off_cap`; if there is no capacity, jumps to the AOT
   fallback label (`rdx=1`, `rax=-2`) which transparently re-runs the canonical
   Tree Calculus path on the GC baseline;
3. writes the single constructor word directly into `nodes[vm_off_top]`, bumps
   `vm_off_top` by one, stores its handle in the scratch frame slot, and saves
   the old top as the region base;
4. runs the allocation-free, pure structural pattern match to bind the
   children into frame slots;
5. restores `vm_off_top` to the saved base, dropping the temporary root node
   before evaluating `body`.

Because the allocation-to-rollback window contains no GC safepoint and the
pattern is required to be pure, no collection or moving GC can happen while the
temporary node is live. Existing heap slots below the base are untouched by
rollback, and the baseline GC path is preserved for every unpromoted site and
for all canonical/non-AOT execution.

Shape/pattern mismatch and capacity guards use the existing AOT `-2` fallback to
canonical GC reduction, so even an unexpected runtime edge case preserves
semantics.

## 4. Kernel-checked strategy obligations

`examples/memory_strategy_obligations.tpf` / `.tsv` currently prove
**25 proved / 0 open** obligations, wired into `test-memory-proofs`:

- scoped region allocation leaves the persistent heap unchanged and records
  only a temporary node in the region stack;
- region reset drops temporary nodes, preserves the persistent heap, and
  restores the exact saved state in allocate→reset roundtrip;
- GC baseline allocation places the node at the persistent heap head and leaves
  any region stack unchanged;
- pure fork destructuring reads the exact child values and re-pairing preserves
  the node value;
- certificate safety and selection gates for stack/region;
- certified region/stack allocation dispatches to the scoped temporary
  allocator; unsafe/unknown certificates dispatch to GC allocation;
- GC fallback leaves any outer region stack unchanged.

## 5. End-to-end conformance and before/after cost check

`examples/memory_strategy.tuna` is the annotation-free conformance workload:

- `stack`, `stem`, `nested`, and `ints` exercise automatic inferred
  region/stack allocation (including children that are existing tree handles or
  boxed integers);
- `gc`, `literal`, and `fallback` exercise safe GC fallback paths;
- `escape` returns a heap value from a named binding to exercise the escaping
  GC path.

`test-memory-strategy` runs the workload built both non-AOT (pure GC baseline)
and `--aot` under normal execution and under all `TCVM_GC_MODE=0|1|2` modes
with `TCVM_GC_STRESS=1`, asserting byte-for-byte identical observable outputs.

It also performs a deterministic before/after allocation/GC-cost check on a
representative 2,200,000-iteration local-pair workload:

- the named-`let`/match variant (`gc`) is uncertified, allocates one fork per
  iteration on the baseline path, and triggers a full GC at the AOT safepoint
  threshold;
- the non-escaping `let <x,y> = ...` variant (`stack`) is automatically
  certified, rolls the scoped region back each iteration, and triggers zero GC
  events;
- both produce the identical numeric result; the test asserts
  `gc_events(stack=0, gc=1)`.

## 6. Honest limits / next work

This is the first specialized strategy, not the full adaptive memory system:

- it handles AOT `let <pattern> = <single-node constructor>` destructuring;
  multi-node/region blocks, general escape/lifetime analysis over arbitrary
  bindings, and non-AOT specialized execution remain future work;
- stack/region laws are kernel-checked over the abstract model and the compiler
  emits the certified path, while conformance/GC-stress tests and the
  deterministic refinement checks bridge to implementation behavior; full
  emitted-code refinement for this strategy remains future work;
- any unsupported or uncertified site intentionally remains on the intact GC
  baseline, preserving the "GC is the total fallback" invariant.
