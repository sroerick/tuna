# Tuna Memory Strategy Specification (pre-alpha)

Status: **pre-alpha design specification**. This document records the intended
long-term memory-management direction, the semantic contract every strategy must
preserve, what is currently proved, and what remains open. The implementation
and proof obligations are intentionally allowed to lag behind this specification;
gaps are listed explicitly rather than assumed away.

## 1. Goal

Tuna programs should not have to choose a memory-management ceremony in source
code. The **observable semantics of a Tuna value is fixed**; memory strategy is
an implementation decision that may be selected per program, module, function,
region, allocation site, or runtime policy.

The target is:

> **A language/runtime where memory strategy is an implementation decision, not
> a user-facing burden: tracing GC is the safe universal baseline, while
> analysis and runtime profiling promote allocations to stack, region/arena,
> reference-counted, or unboxed representations when profitable and provably
> sound — with no mandatory borrow checker.**

Rust-level performance is a long-term target, not a claim already achieved. It
requires both memory-strategy specialization and representation work such as
unboxing, static layout specialization, inlining, and elimination of descriptor
or tag overhead on fast paths.

## 2. Non-goals and invariants

- **No mandatory borrow checker.** Users are not required to write lifetimes,
  ownership annotations, or region annotations. Such annotations may be optional
  hints or guarantees, never the baseline language requirement.
- **GC remains the total fallback.** If an analysis cannot establish a
  specialized strategy's safety conditions, the allocation stays on the GC
  baseline rather than rejecting an otherwise valid program.
- **Dynamic does not mean unsound guessing.** Runtime adaptation may select among
  proven-safe policies or tune parameters, but a speculative specialization must
  have a safe guard/fallback and must preserve observable semantics.
- **One semantic contract.** Every memory strategy must simulate the same
  immutable-tree value semantics. Strategy selection cannot change program
  results, structural equality, sharing behavior expected by the tree model, or
  capability/effect behavior.
- **No user-facing manual allocator is required.** A low-level allocation API may
  exist internally or for systems code, but ordinary Tuna values are managed by
  the selected strategy or the GC baseline.

## 3. Semantic contract for strategies

Every strategy is an implementation of a common abstract memory interface:

```text
alloc(value) -> handle
read(handle) -> value
publish(handle, root)
release(handle)
collect(roots) -> roots'
```

A strategy is admissible only if it preserves:

1. **Value preservation** — a reachable value retains its tree constructor
   shape (`leaf` / `stem` / `fork`) and contents for its entire live lifetime.
2. **Reachability safety** — no reachable handle is freed, reused, or overwritten.
3. **Sharing preservation** — shared immutable subvalues remain observationally
   equivalent; copying strategies must preserve the graph's sharing/forwarding
   structure where the model relies on it.
4. **Root completeness** — every live handle reachable from VM state (registers,
   stack, pending/continuation fields, side-arena handles, extra roots, etc.) is
   treated as a root during collection or relocation.
5. **Determinism of observation** — memory strategy changes do not change program
   output or tree equality.

## 4. Candidate strategies

| Strategy | Intended use | Required safety facts | Status |
| --- | --- | --- | --- |
| Tracing Cheney GC | Universal baseline; arbitrary live graphs | Full root coverage, forwarding/remapping correctness | Implemented; model partially proved |
| Stack/frame allocation | Non-escaping local values | Escape/lifetime analysis certifies no escape | Future |
| Region/arena | Values with bounded lifetime; batch/phase-oriented work | Region outlives every stored handle; no use after region close | Future |
| Reference counting / acyclic DAG counting | Shared immutable values with deterministic release | Acyclicity/sharing accounting; atomic policy where needed | Future candidate |
| Unboxed/static AOT representation | Known layouts, numeric/record hot paths | Layout and representation refinement | Partial AOT work |
| No-allocation fast path | Read-only operations such as slice-literal comparison | Equivalence to general path; no handle/lifetime escape | Partial model proofs |

Tuna's immutable tree/DAG value model makes acyclic reference counting and
region reasoning more tractable than in a mutable graph language, but does not
by itself prove those strategies correct.

## 5. Selection model

The intended selection pipeline is:

```text
source / typed IR
  -> escape, lifetime, sharing, and cost analyses
  -> proof obligations / certificates (when a strategy needs justification)
  -> strategy assignment per allocation site or region
  -> specialized code + GC fallback
  -> runtime policy (GC mode, nursery/arena sizing, profiling)
```

Selection rules:

- Static analysis may prove a specialized strategy safe and emit a checkable
  obligation/certificate.
- If an obligation is open or fails, the compiler selects the GC baseline.
- Runtime policy may tune safe parameters (for example nursery size or GC mode)
  and may promote/demote between proven-safe strategies with guarded fallback.
- Strategy assignment must be observable only through performance/resource use,
  not through program semantics.

## 6. Verification architecture

The proof stack is split into three layers:

### 6.1 Strategy-internal model proofs

Kernel-checked algebraic/structural invariants for each memory component, such
as allocation preservation, forwarding lookup, descriptor remapping, and root
remapping. These live in `examples/memory_obligations.tpf` and related numeric
model files.

### 6.2 Strategy correctness and selection proofs

For each specialized strategy:

- an abstract machine model of the strategy,
- a simulation/refinement relation to the baseline tree semantics,
- certificates/proofs for escape/lifetime/sharing facts,
- soundness of runtime guards and deoptimization to GC.

### 6.3 Refinement to emitted code

Machine-checked connection between the model and the emitted x86-64/runtime
code, or proof-carrying primitives with independently checked contracts.
Differential tests and conformance suites are useful bridges but are **not**
refinement proofs.

## 7. Current implementation and proof status

Implemented today:

- `packages/core_tcvm_heap_x64/tcvm_heap_x64.tuna`: mmap-backed tagged tree heap,
  PackInt/PackBytes side arenas, lazy materialization, and tracing Cheney
  two-space GC with release/reuse/nursery modes.
- GC testing controls: `TCVM_GC_MODE`, `TCVM_GC_STATS`, `TCVM_GC_STRESS`.
- AOT slice fast paths that avoid byte-descriptor/heap copies for literal
  comparisons.
- Static advisory allocation/copy-site reporting via `tuna perf --memory`.

Memory/GC model obligations (`examples/memory_obligations.tpf/.tsv`) currently
have **38 proved / 2 open**:

Proved:

- tree-list/queue append identities, associativity, and length laws;
- allocation head visibility, shifted lookup, bump preservation of existing
  slots, and length increase by one per appended cell;
- tree-equality reflexivity;
- forwarding map miss/hit, shape-mismatched tail misses, newest-entry
  shadowing, first-copy recording, and no-double-copy;
- descriptor remapping identity, forwarded-head/handle lookup, constructor
  shape, fork distribution, nested shape preservation, shared-handle
  consistency, and a BFS-style heap scan pass preserving shape and length;
- root-list remapping identity, forwarded-head mapping, length preservation,
  stem distribution, and distribution over tree-list append for segmented root
  sets; descriptor remapping distributes structurally over fork children;
- stack-root modeling: single-handle slots, `k_stem_first` double-handle slots,
  tag preservation, stack-map length preservation, and append distribution;
- root-section composition: all five compact-BFS register roots are remapped,
  and register/stack/extra-root sections remap compositionally.

Open:

- `memory.gc.cheney-shape-preservation` — the local scan/remap/shape lemmas
  are proved, but the full Cheney traversal still needs a model of the growing
  destination heap, forwarding-map mutation, reachable-graph worklist, and
  side-arena/ext/prim descriptors.
- `memory.gc.root-remapping-complete` — register-bundle, stack-slot, extra-root,
  and segmented-root laws are proved, but the full VM state (continuation
  fields, side-arena object handles, and emitted-code root coverage) remains
  to be tied down.

Adjacent slice/sequence model obligations (`examples/numeric_obligations.tpf`)
currently prove 27 laws, including `take`/`drop` reassembly, raw direct byte
compare vs `take`/equality, clamp idempotence, and prefilter laws. AOT slice
obligations for full offset/width direct compare, clamping, and no-allocation
remain open.

Not yet proved:

- Full Cheney BFS graph traversal and complete root coverage.
- Side-arena/lazy-materialization lifetime and GC interaction.
- Refinement from the tree model to emitted x86-64 heap/GC/allocator code.
- Any non-GC strategy (stack, region, RC) or its selection certificate.
- General runtime strategy switching/deoptimization soundness.

`examples/allocator_laws.tpf` is a free-list allocator model; it is **not** the
production runtime heap, which is bump-allocation plus copying GC.

## 8. Roadmap

1. **Finish the GC baseline model**
   - Cheney BFS shape/sharing preservation for arbitrary live graphs.
   - Complete root/register/stack/pending/side-arena remapping coverage.
   - Model side arenas and lazy materialization.
2. **Define the strategy-neutral memory interface**
   - Formal allocation/root/liveness events and baseline equivalence.
3. **Implement one specialized strategy with GC fallback**
   - Candidate: inferred stack/region allocation for non-escaping values, or
     acyclic RC.
   - No mandatory user annotations.
4. **Proof-carrying analysis certificates**
   - Escape/lifetime/sharing analyses emit obligations checked by the proof
     kernel or a small trusted checker; failures fall back to GC.
5. **Performance realization**
   - Unboxed layouts, static specialization, stack promotion, inlining, and
     no-allocation fast paths; benchmark against Rust-level targets.
6. **Dynamic policy layer**
   - Profiling-guided GC/arena policy and guarded promotion/deoptimization,
     proven not to change observable semantics.

## 9. Acceptance criteria for "memory strategy is dynamic"

This goal is only met when all of the following hold:

- The baseline GC path remains available for every program.
- At least one specialized strategy is implemented and chosen automatically
  without mandatory user annotations.
- Unsafe/unproven specialization falls back safely rather than rejecting valid
  programs.
- Strategy selection is backed by kernel-checked obligations where applicable,
  and emitted-code claims are either refined or explicitly marked open.
- Performance measurements show the specialized path actually reduces
  allocation, copying, or GC cost on representative workloads.
- Documentation and the obligation registry accurately distinguish proved
  model laws, conformance tests, and unresolved refinement gaps.
