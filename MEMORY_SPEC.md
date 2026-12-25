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

The formal strategy-neutral interface model and its kernel-checked laws are in
[`MEMORY_INTERFACE.md`](MEMORY_INTERFACE.md) /
`examples/memory_interface_obligations.tpf`. A strategy is admissible only if
it preserves:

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
| Stack/frame allocation | Non-escaping local values | Escape/lifetime analysis certifies no escape | First AOT implementation: inferred non-escaping multi-node temporary region/stack allocation and locally consumed named bindings with GC fallback |
| Region/arena | Values with bounded lifetime; batch/phase-oriented work | Region outlives every stored handle; no use after region close | First AOT implementation: scoped rollback for multi-node pure-pattern destructured and locally consumed named constructor temporaries |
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
model files. The strategy-neutral interface/event/baseline/certificate laws
live in `examples/memory_interface_obligations.tpf`, specified in
[`MEMORY_INTERFACE.md`](MEMORY_INTERFACE.md) and checked by
`test-memory-proofs` (currently **53 proved / 0 open**).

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
have **100 proved / 0 open**:

Proved:

- tree-list/queue append identities, associativity, and length laws;
- allocation head visibility, shifted lookup, bump preservation of existing
  slots, and length increase by one per appended cell;
- tree-equality reflexivity;
- forwarding map miss/hit, shape-mismatched tail misses, newest-entry
  shadowing, first-copy recording, no-double-copy, and projected fresh/head
  copy-result handle/map invariants;
- descriptor remapping identity, forwarded-head/handle lookup, constructor
  shape, fork distribution, nested shape preservation, shared-handle
  consistency, and a BFS-style heap scan pass preserving shape and length;
- root-list remapping identity, forwarded-head mapping, length preservation,
  stem distribution, and distribution over tree-list append for segmented root
  sets; descriptor remapping distributes structurally over fork children;
- stack-root modeling: single-handle slots, `k_stem_first` double-handle slots,
  tag preservation, slot/total stack handle-count preservation, stack-map
  length preservation, and append distribution;
- root-section composition: all five compact-BFS register roots are remapped,
  pending_arg/res_h continuation fields are explicitly modeled, tag-2/tag-3
  single-handle stack slots are covered, root-field/stack handle counts are
  preserved, and register/stack/extra-root sections remap compositionally;
- copied-word scan modeling: leaf/stem/fork heap words preserve shape under
  scanning, fork words remap both child handles directly, and forwarded stems
  work under arbitrary non-empty map tails;
- BFS worklist growth modeling: enqueuing one handle or two fork children grows
  modeled worklist length by one or two and commutes with worklist remapping;
- BFS copy-step forwarding invariants: queue length grows by one, fresh maps
  resolve to the fresh handle, and forwarded heads keep resolving to their
  existing target;
- reachable-handle-tree relation: descriptor-node remapping remaps the node's
  handle tree consistently;
- side-arena/ext descriptor relocation: `ext_prim`, `ext_int`, and `ext_bytes`
  preserve kind/payload and expose no root handles; `ext_jet` scanning preserves
  kind/low bits and exposes/remaps exactly its canonical high handle;
- side-arena buffer and lazy-materialization models: byte-buffer growth preserves
  the existing prefix, bytes-entry relocation preserves offset/length/payload,
  lazy materialization for prim/int/bytes/jet yields the logical payload
  (with jet materialization commuting with GC handle remapping), and modeled
  subslice start/length clamps satisfy their base/available bounds;
- lazy bit encoding models: encoded single bits and encoded bit lists are
  canonical (leaf/stem-leaf bit trees), matching the coercible bit-list format;
- host/actor state separation: actor root components remap through
  `remap-roots` while non-handle actor state/meta is preserved unchanged;
- `_gc_remap_one` boundary/forwarding model: reserved/fixed-prefix and stale
  handles pass through unchanged, live handles apply `remap-handle`, and a
  forwarded live head resolves to the existing target;
- atomic GC install model: heap top and remapped root sections are installed as
  one state transition, while non-handle metadata (opcode/error/arena metadata
  envelope) is preserved unchanged;
- host/actor root mirroring: actor `prog`/`arg`/`res` fields remap through the
  root mirror, actor fields plus mailbox queues remap compositionally through
  the extra-roots/root-append machinery, and the start-once/terminal lifecycle
  laws model that stored `prog`/`arg` are replaced by live VM registers after
  start while results are published only at terminal done;
- emitted root-loop contract: the modeled `_gc_roots` live-handle loop via
  `_gc_remap_one` equals `remap-roots` over the root list.

Closed (previously open):

- `memory.gc.cheney-shape-preservation` — closed by
  `memory-gc-cheney-shape-sharing` and its `memory-gc-cheney-handle-tree`
  support theorem: the modeled BFS scan pass preserves heap descriptor shape
  and reachable handle-tree remapping for all modeled live heap lists. This is
  supported by the scan-heap shape/length, worklist enqueue, forwarding-copy
  step, shared-handle, and ext descriptor relocation/scanning laws.
- `memory.gc.root-remapping-complete` — closed by
  `memory-gc-root-remapping-complete` together with the register/continuation,
  stack-slot, extra-root, side-arena, boundary/forwarding, atomic-install,
  actor/mailbox, non-handle-meta, arena-bounds, and lazy-bit model laws, plus
  the deterministic refinement checker `examples/memory_refinement_check.py`
  invoked by `test-memory-proofs`. The checker validates the emitted x86-64
  instruction-list contracts (1581 ordered/absence checks total, including GC
  and certificate/AOT contracts for flat and bounded 2-hop scalar-helper
  certificate predicates with bounded local scalar bindings and scalar-pure
  conditional/nested-match branch and guard expressions, inline helper/
  chain emission/extras/guards/arms, branching helper-call arm dispatch into
  flat inner helpers (`mc_chain_call_target_allowed`/
  `mc_chain_branch_arm_region_ok`/`emit_scalar_chain_branch2`/`emit_scalar_chain_branch`
  with branch-chain summary keys and recursive nested branch-tail keys), bounded sequential call-binding composition
  (`mc_chain_seq_arm_region_ok`/`mc_chain_seq_matches_val`/`seq_call_scalar_ok`/
  `mc_chain_seq_call_keys` and `emit_scalar_chain_callseq` with call-chain keys
  for one, two, or three local calls), branching continuations over sequential
  call-binding results (`mc_chain_cont_call_keys` with recursive `<"branch-tail">`
  keys, continuation `cont` branch validation up to two branch levels, and
  `emit_scalar_chain_tail` dispatching branch continuations to
  `emit_scalar_chain_branch2`/`emit_scalar_chain_branch` for nested scalar calls),
  scalar branch result-type estimation
  (`quick_expr_ty`/`quick_arms_target_ty` peeling scalar lets/conditionals to
  avoid boxing immediate results), callseq slot sizing including outer plus
  inner chain extra slots, branch-call extra/temp slots, and local
  scalar-binding slots, and absence
  of heap/region/call-window instructions in the scalar inline path) in
  `core_tcvm_heap_x64`, `core_tcvm_vm_x64`, and `core_tcvm_rim_x64`:
  - `_gc_remap_one` reserved/live/stale bounds, forwarding shift/store, tag_ext
    dispatch, side-arena copy paths, and ret-same path;
  - `_gc_roots` five register roots, stack loop with `k_stem_first` 64-bit pair
    packing, extra-roots loop, BFS stem/fork/jet scanning, and atomic arena/top
    installation;
  - `_vm_ensure_b_buf` growth/copy prefix, `_vm_alloc_bytes_subslice` start/len
    clamp bounds, `_vm_encode_uint64_bits` canonical bit building,
    `_vm_materialize_one` prim/int/bytes/jet paths, and copy/BFS jet canonical
    handle remapping;
  - `_beam_spawn` mailbox extra-root mirror and prog/arg copy, `_beam_step_actor`
    start-flag/`_vm_start`/`_vm_continue` discipline, terminal result
    publication, mailbox send/recv sequencing, and absence of non-handle
    metadata fields from the GC remap loops.

No open model obligations remain in the memory registry. Future hardening
beyond this registry can add an independent binary/disassembly proof of the
assembler encoding itself; the current refinement checker proves the emitted
instruction-list builder contracts against the kernel-checked model.

Strategy-neutral interface registry (`examples/memory_interface_obligations.tsv`)
currently has **53 proved / 0 open** laws:

- allocation visibility, bump-append length, and heap projection laws;
- root publish/release membership and liveness laws;
- encoded alloc/publish/release/collect/live event transition and trace laws;
- baseline copying-GC collect equivalence: descriptor shape/length
  preservation, root remapping/length preservation, published-root liveness
  under the empty map, and empty-map state identity;
- certificate boundary for Step 3: GC/stack/region safety predicates,
  certified selection, unsafe/invalid fallback to GC, and common interface-step
  dispatch for certified/fallback specialized runs.

Strategy-specific registry (`examples/memory_strategy_obligations.tsv`) currently
has **41 proved / 0 open** laws covering the first specialized AOT strategy:
scoped non-escaping multi-node region/stack allocation for pure-destructured
and locally consumed named constructor temporaries, escape-checked named
binding fallback, region rollback preserving the persistent heap,
GC-baseline allocation laws, and certificate/fallback dispatch (see
[`MEMORY_STRATEGY.md`](MEMORY_STRATEGY.md)). The AOT compiler automatically
emits structured region/scalar certificates and selects scalar replacement,
scoped region allocation, or the GC baseline only after the small trusted
checker in `packages/core_memory_cert/cert.tuna` replays their obligations;
malformed, tampered, unsafe, or unknown sites and all non-AOT execution keep
the GC baseline. `test-memory-strategy` verifies parity under normal and
GC-stress modes, exercises valid and rejected/malformed region/scalar
certificate conformance (`examples/memory_certificate_check.tuna`, plus the focused branching-calllet fixture `examples/memory_calllet_branch_check.tuna`), and runs a
three-way baseline/region/scalar benchmark measuring GC events, deterministic
allocation-operation counts, and wall-time speedup.

Proof-carrying certificate registry
(`examples/memory_certificate_obligations.tsv`, with guarded-helper model laws
in `examples/memory_guard_obligations.tpf`, multi-arity helper laws in
`examples/memory_multi_arity_obligations.tpf`, bounded 2-hop chain laws in
`examples/memory_chain_obligations.tpf`, and loop/helper-call composition laws
in `examples/memory_loop_call_obligations.tpf`, and nested loop/helper-call
composition laws in `examples/memory_nested_loop_call_obligations.tpf`)
currently has **168 proved / 0 open** laws modelling the trusted checker: valid direct/named certificate
acceptance, rejected-site and escaping-binding fallback, missing/wrong-witness/
duplicate/unknown/malformed obligation rejection, false-claim/wrong-strategy/
malformed-certificate/kind-mismatch fallback, heap/region-stack behavior of
accepted vs fallback dispatch, multi-statement named blocks (valid zero/one/two
intervening lets keep region acceptance; escaping/capturing/shadowing
intervening lets, missing witness, and tampered witness force GC fallback and GC
heap allocation), branch-local control flow (both-consume, one-inert, and
nested valid branch plans preserve region heap/rollback; condition escape,
branch escape/capture/shadow, missing/tampered branch-flow witness force GC
fallback), and multi-arm match switch control flow (all-consume, guard+inert,
and nested arm plans preserve region heap/rollback; scrutinee/guard escape,
pattern-binder shadow, arm escape/capture/shadow, missing/tampered match-flow
witness force GC fallback), single-hop helper call summaries (safe simple/
nested calls select caller-scoped region allocation/rollback and preserve the
persistent heap; scalar-pure guarded helper arms select the same region window
and preserve heap/rollback; unknown, higher-order/recursive/nested-call,
escaping/storing/closure-capturing callees, impure/escaping/capturing/
shadowing guards, and missing/tampered callee-summary or guard-key witnesses
fall back to GC and GC heap allocation), bounded multi-arity helper summaries
(arity 1..3 plain/guarded calls preserve caller-scoped region heap/rollback;
extra-argument escape/store/capture/shadow, arity mismatches/over-arity,
helper extra-parameter escape/store/capture/shadow, and missing/tampered
arity/argument summary witnesses fall back to GC and GC heap allocation),
bounded 2-hop pure helper chains (arity 2/3 guarded/plain chains preserve
caller-scoped region heap/rollback and reject recursion, over-2-hop,
helper/pattern/plan-bound shadowing, extra-arg escape/store/capture/allocation,
and missing/tampered inner/outer summary witnesses to GC), helper
call-sequence composition with top-level/local self-tail loops (valid arity
1..3 and bounded 2-hop chain helper calls inside loop call-sequence result
bindings preserve per-iteration loop-region reset with zero persistent
allocation; recursion, over-2-hop, extra-arg escape/store/capture/allocation,
helper/param/plan-bound shadowing, rest escape, and missing/tampered loop
`callee-summary` witnesses fall back to GC), nested loop helper/chain-call
composition (valid outer/inner top-level and local self-tail loops with
outer/inner helper callseq preserve per-level base reset with zero persistent
allocation; cross-level escape/shadowing, inner recursion/over-2-hop, outer
extra-arg escape, and missing/tampered nested or `callee-summary` witnesses
fall back to GC), and
tail-recursive loop region reset (valid
simple/plan loops select loop-region reset and restore heap/region state
exactly with O(1) region and zero persistent allocation; loop-carried escapes,
stores, captures, shadowing, non-tail recursion, missing loop sites, and
missing/tampered loop-reset witnesses fall back to GC and GC heap allocation),
nested self-tail-recursive loop reset (valid top-level/local outer loops with
an inner local self-tail loop select per-level loop-region reset with separate
base slots and restore heap/region state with bounded O(1) region and zero
persistent allocation; cross-level escape/store/capture/shadow, non-tail/mutual
calls, and missing/tampered `loop-nested` witnesses fall back to GC), and
local self-tail-recursive loop reset (valid simple/plan local loops select
local loop-region reset and restore heap/region state exactly with O(1) region
and zero persistent allocation; captured/escaping/stored/shadowed local loop
handles, mutual recursion/missing outer call, loop-carried escapes/stores/
captures/non-tail recursion, and missing/tampered loop-reset or loop-handle
witnesses fall back to GC and GC heap allocation), and multi-site loop bodies
sharing one O(1) entry-base reset (valid two-site top-level/local loops select
loop-region reset and restore shared base/heap state exactly; cross-site
escapes/stores/captures/shadowing, allocating/non-tail recursion, and
missing/tampered `loop-sites` witnesses fall back to GC and GC heap
allocation).
`test-memory-proofs` kernel-checks this
registry and runs deterministic structural checks for the checker's obligation
replay and AOT verify-before-emit fallback wiring.

Scalar-replacement / unboxed-leaf registry
(`examples/memory_scalar_obligations.tsv`, with guarded-helper laws in
`examples/memory_scalar_guard_obligations.tpf`, multi-arity helper laws in
`examples/memory_scalar_multi_arity_obligations.tpf`, bounded 2-hop chain
fallback laws in `examples/memory_scalar_chain_obligations.tpf`, flat
scalar-pure helper-inline/fallback laws in
`examples/memory_scalar_helper_obligations.tpf`, loop/helper-call
composition fallback laws in
`examples/memory_scalar_loop_call_obligations.tpf`, nested loop/helper-call
composition fallback laws in
`examples/memory_scalar_nested_loop_call_obligations.tpf`, bounded 2-hop
scalar-inline laws in `examples/memory_scalar_chain2_obligations.tpf`, and
helper local scalar-binding laws in
`examples/memory_scalar_helper_let_obligations.tpf`, helper conditional/
branch/nested-match/guard-let laws in
`examples/memory_scalar_helper_branch_obligations.tpf`, and branching
helper-call composition laws in
`examples/memory_scalar_helper_branch_call_obligations.tpf`, and bounded
sequential callbinding laws in
`examples/memory_scalar_helper_callseq_compose_obligations.tpf`, three-call
sequential helper composition laws in
`examples/memory_scalar_helper_callseq_three_obligations.tpf`, and branching
continuation calllet laws in
`examples/memory_scalar_helper_calllet_branch_obligations.tpf`, nested
branching-continuation calllet laws in
`examples/memory_scalar_helper_calllet_nested_branch_obligations.tpf`, and
nested outer-branch helper-call laws in
`examples/memory_scalar_helper_branch_nested_call_obligations.tpf`, and
branch-arm sequential call-binding laws in
`examples/memory_scalar_helper_branch_seq_call_obligations.tpf`) currently
has **385 proved / 0 open** laws: nested leaf-slot order and immediate integer sum value preservation;
fixed-length `p_list` length/order/projections and slot writes; `p_num`
multi-arm dispatch and mismatch fallback; unboxed local/arithmetic integer-leaf
sums and heap/region preservation; guarded scalar arm dispatch (true guard,
false guard next arm, all-fail fallback) and guard run heap/region/GC behavior;
scalar allocation preserving heap/region and writing slots directly; scalar,
region, GC, and unknown verdict dispatch; and scalar/multi-arm/guard certificate
acceptance/fallback/run behavior (valid site/claims, false
site/obligations/claims/guards, missing int-leaf-plan/scalar-guards, tampered
guards, wrong strategy/kind, malformed certificate, multi-statement
intervening-let blocks (valid one/two chained lets preserve scalar heap/region/
slots; escape/capture/shadow/missing/tampered witnesses force GC allocation),
branch-local control flow (both-consume, one-inert, nested valid branch plans
preserve scalar heap/region/slots; condition escape, branch escape/capture/
shadow, missing/tampered branch-flow witness force GC allocation), and
multi-arm switch control flow (all-consume, guard+inert, nested arm plans
preserve scalar heap/region/slots; scrutinee/guard escape, pattern-binder
shadow, arm escape/capture/shadow, missing/tampered match-flow witness force GC
allocation), and single-hop/bounded 2-hop helper calls (flat scalar-pure
arity-1..3 helpers, scalar-pure guarded arms, callseq result bindings,
top-level/local loop callseq, nested flat-helper callseq, and bounded 2-hop
scalar-compatible chains including guarded inner arms, callseq, local-loop and
nested-loop mixed flat/chain sites, helper arms with up to four local
scalar bindings, scalar-pure conditional branches (`if`/match) with local
bindings in arms, scalar-pure guards with local scalar bindings, nested
scalar-pure matches (with non-shadowing binders), chain/loop-callseq branch
helpers, and outer helper arms whose scalar-pure conditional/match branch arms
directly call flat inner scalar helpers (or use pure scalar arms), or bind one
or two sequential local calls (`let r = inner(p, extras) in ...`) before a
scalar-pure continuation with result binders threaded into later callee extras
and the final expression (no heap constructors, closures, non-inner calls,
escapes, stores, or pattern/extra/plan/temp shadowing) are scalar-inlined with
no region-node write, no call-depth window, preserved heap/region and direct
leaf-slot writes with helper binding/branch-call/result temp slots; local
pattern/binder/plan/temp shadowing, inner scalar-binding budget overflow, and
shape-incompatible inner patterns fall back to the certified region call
window, while extra-param/helper shadowing, heap constructors, closures,
unknown/recursive/impure/escaping inner helpers or branch/calllet calls, more
than three sequential calls, escapes, stores, and missing/tampered (branch-chain
or call-chain keyed) witnesses fall back to GC;
impure/escaping/capturing/store/shadow/recursive helpers and extra-arg
escape/store/capture/shadow or arity mismatches fall back to GC/region;
over-2-hop chains and shape-incompatible chain patterns fall back to the
caller-scoped/loop-region path preserving heap/slots, while
recursive/shadowed/extra-arg-escaping/missing-tampered-summary chains fall back
to GC; nested loop flat-inner/outer and scalar-compatible chain sites preserve
per-level loop-region reset with zero temporary region-node writes;
missing/tampered helper summary witnesses fall back to GC), and
tail-recursive loop reset fallback (valid simple/plan loops restore state with
O(1) region and zero persistent allocation; loop-carried escapes, stores,
captures, shadowing, non-tail recursion, missing loop sites, and missing/
tampered loop-reset witnesses fall back to GC and GC heap allocation), and
local self-tail loop reset fallback (valid simple/plan local loops restore
state with O(1) region and zero persistent allocation; captured/escaping/
stored/shadowed local handles, mutual recursion/missing outer call, loop-
carried escapes/stores/captures/non-tail recursion, and missing/tampered
loop-reset or loop-handle witnesses fall back to GC and GC heap allocation),
multi-site loop bodies (valid two-site loops fall back to shared entry-base
loop-region reset and restore state with O(1) region and zero persistent
allocation; cross-site escapes/stores/captures/shadowing, allocating/non-tail
recursion, and missing/tampered `loop-sites` witnesses fall back to GC and GC
heap allocation), and nested self-tail loops (valid top-level/local outer +
inner local loops restore heap/region/slots state with bounded O(1) region and
zero persistent allocation; cross-level escape/store/capture/shadowing,
non-tail/mutual calls, and missing/tampered `loop-nested` witnesses fall back
to GC).
`test-memory-proofs`
kernel-checks this registry and runs source-contract checks that scalar emission
contains no heap/region allocation calls or temporary node stores/rollback,
while `test-memory-strategy` checks VM/AOT parity across `TCVM_GC_MODE=0|1|2`
with `TCVM_GC_STRESS=1` and measures the three-way benchmark (`gc_events`
2/1/0, deterministic allocation operations 4.4M/2.2M/0, scalar wall-time
speedup).

Adjacent slice/sequence model obligations (`examples/numeric_obligations.tpf`)
currently prove 27 laws, including `take`/`drop` reassembly, raw direct byte
compare vs `take`/equality, clamp idempotence, and prefilter laws. AOT slice
obligations for full offset/width direct compare, clamping, and no-allocation
remain open.

Beyond the closed memory obligation registry (future work):

- Independent binary/disassembly proof of the assembler encoding and final
  machine bytes (the current refinement checker proves the emitted
  instruction-list builder contracts against the kernel-checked model).
- Broader specialized strategy coverage (general/interprocedural escape and
  lifetime analysis beyond single-hop and bounded 2-hop pure non-escaping helper calls, control
  flow beyond certified local if/two-arm branches, multi-arm match switches,
  and simple non-escaping intervening let chains, tail-loop reset beyond top-
  level and local `let rec` self-tail-recursive functions with allocation-free
  loop/tail expressions, multiple sequential certified sites sharing one entry
  base reset, nested inner local self-tail loops with explicit `loop-nested`
  witnesses and separate per-level base slots, and no loop-carried/cross-site/
  cross-level handle escape; mutually recursive, loop-carried region-handle,
  deeper arbitrary nestings beyond the certified inner-local shape, and general
  loops over temporary regions remain
  future work), general
  scalar replacement/unboxed aggregate layouts beyond irrefutable leaf
  patterns, non-AOT execution) and full emitted-code refinement for the first
  AOT scalar/region strategy.
- Full formal refinement of the small trusted certificate checker against its
  kernel-checked abstract model (currently bridged by package spec cases,
  conformance workloads, and deterministic source contract checks) and
  kernel-constructed AST certificate proofs.
- Runtime-level allocation counters / independent measurements beyond the
  benchmark's deterministic emitted-path allocation-operation counts (the
  runtime currently exposes GC events, not a global allocation counter).
- Reference-counted/unboxed strategies and their selection certificates.
- General runtime strategy switching/deoptimization soundness.

`examples/allocator_laws.tpf` is a free-list allocator model; it is **not** the
production runtime heap, which is bump-allocation plus copying GC.

## 8. Roadmap

1. **GC baseline model and refinement (closed in the memory registry)**
   - Cheney BFS shape/sharing, root remapping, side-arena buffer/lazy models,
     and emitted instruction-list refinement checker are all wired into
     `test-memory-proofs`; no open obligation rows remain.
   - Future hardening: independent assembler/binary encoding proof.
2. **Define the strategy-neutral memory interface (formalized)**
   - `MEMORY_INTERFACE.md` + `examples/memory_interface_obligations.tpf`/`.tsv`
     define allocation/root/liveness events, baseline copying-GC equivalence,
     and the certificate/fallback boundary wired into `test-memory-proofs`.
3. **Implement one specialized strategy with GC fallback (first strategy implemented)**
   - Implemented inferred non-escaping region/stack allocation in the AOT
     compiler for pure-destructured multi-node constructor trees and locally
     consumed non-escaping named bindings, with automatic certificate selection
     and GC fallback (`MEMORY_STRATEGY.md`).
   - No mandatory user annotations; kernel-checked strategy obligations and
     conformance/cost checks are wired into `test-memory-proofs` and
     `test-memory-strategy`.
   - Future expansion: general escape/lifetime analysis, multi-statement blocks
     beyond simple non-escaping intervening let chains, general scalar/unboxed
     aggregate layouts, and non-AOT specialization.
4. **Proof-carrying analysis certificates (implemented with trusted checker)**
   - The AOT escape/region analysis emits structured certificates with
     deterministic AST witnesses and explicit obligations (`constructor-tree`,
     `consumes-tree`, `pure-pattern`, `region-window`, `body-match`,
     `arms-consume-tree`, `branch-flow`, `match-flow`, `intervening-lets`,
     `callee-summary`, `no-escape`); plus a separate `<"loopcert" |
     <"tail-region" |>, #region, <"claims" | true, true>, obligations>`
     family with `loop-tail`, `loop-site`, `loop-sites`, `callee-summary`, `loop-nested`,
     `loop-reset`, and `no-loop-carried-escape` obligations, plus `<"loopcert" |
     <"local-tail-region" |>, ...>` for local self-tail loops with those
     obligations plus `loop-handle`. `loop-sites` is the ordered list of all
     certified region-site keys in the loop body (each site key includes its
     plan key and ordered helper call summaries); `callee-summary` binds the
     composed per-site helper/chain summary entries; `loop-nested` lists ordered
     descriptors of certified inner local self-tail loops nested inside the
     loop body, each including the inner loop's ordered helper call summary
     entries so nested outer/inner helper and bounded 2-hop chain callseq
     windows compose with per-level base-slot reset; cross-level escape/
     shadowing, recursion/over-2-hop, outer extra-arg escape, and missing/
     tampered nested or `callee-summary` witnesses reject to `#gc`. Multi-site bodies share one loop entry-base reset while each
     consuming site retains its own rollback window; nested loops save and
     restore a separate base slot per level, with cross-level escape/store/
     capture/shadow and missing/tampered `loop-nested` witnesses rejected to
     `#gc`.
   - Named bindings may be interleaved with a chain of simple non-escaping
     intervening `let y = rhs` bindings, a certified boolean `if`/two-arm branch
     plan, or a multi-arm `match` switch plan (scrutinee, per-arm patterns,
     optional guards, arm-local lets, and nested if/match composition) before a
     consuming `match`; the trusted checker recomputes ordered binding,
     branch-flow, and conditional switch `match-flow` witnesses and rejects
     scrutinee/condition/guard/arm escape, capture, shadowing,
     pattern-shadowing, or tampered/missing witness. Leaves are evaluated
     before plan lets (preserving lexical scope); scrutinees, conditions,
     guards, and arm-local lets execute before any per-consuming-arm region
     window, and each consuming match saves/rolls back its own region base so
     rollback cannot clobber persistent heap allocations. Inert arms/branches
     allocate no region constructor at all. A single-hop direct helper call
     `f(x, e1, ..., ek)` (first argument bound `x`, total arity 1..3, with
     0..2 pure scalar extra arguments that never reference/shadow `x` or the
     callee and contain no lets/calls/constructors/closures/strings) is a
     shared plan node `<"call" | fname, extra-args>` certified by a
     deterministic `callee-summary` witness recomputed from a compiler-supplied
     local helper table (built by AOT from all eligible arity-1..3 local
     definitions via `make_aot_helper`, using `helper`/`helper2`/`helper3`
     entries; the checker validates the selected helper against
     `mc_callee_body_ok_params` or chain-aware `mc_callee_body_ok_helpers`):
     the helper must have distinct
     arity 1..3 parameters (first is the matched tree), be non-recursive, a
     local match on its first parameter with patterns that do not shadow any
     helper parameter/helper and pure/non-allocating scalar arms, optional
     scalar-pure guards over arm pattern binders and extra parameters that
     neither reference/bind the matched tree parameter/callee nor capture outer
     names, arm bodies that do not bind/shadow helper parameters and pure
     scalar uses of pattern binders + extra params, and all arm patterns must
     match the caller's constructor-tree value without binding internal
     subtrees. The summary is
     `<"callee-summary" | fname, params, <"pure-scalar" | guard-keys>,
     expr-key(body)>`, and each call-summary entry records ordered extra-arg
     keys in addition to the helper summary. A bounded 2-hop chain is certified
     when an outer helper arm body directly calls a known flat inner helper on
     the outer matched parameter plus 0..2 pure scalar extra arguments: the
     inner helper must be arity 1..3, non-recursive, not equal to the outer
     helper, distinct from outer params/pattern binders and any plan-bound
     name, and itself pass the flat `mc_callee_body_ok_params` predicate (so
     3-hop chains and mutual recursion are rejected); chain summaries use
     `<"pure-chain" | chain-keys>` nesting the inner flat summary. A
     call-sequence plan node `<"callseq" | fname, extras, result-name, rest>`
     represents `let r = helper(x, extras) in rest`: the helper call must pass
     the same flat/chain validation, `rest` must not reference or rebind `x`,
     and the AOT emitter rolls back the region window, stores `r` in a frame
     slot, extends the environment, and evaluates `rest`; this composes with
     loop `loop-tail`/`local-tail-region` reset for per-iteration helper calls
     (arity 1..3 and 2-hop chains) and rejects loop-param/site/plan shadowing,
     rest escapes, recursion, extra-arg escape, and missing/tampered
     `callee-summary` loop witnesses to GC. Escaping,
     storing, closure-capturing, higher-order, nested-call, unknown, mismatched,
     impure/escaping/capturing/shadowing-guard or extra-arg, arity mismatch/
     over-arity, helper extra-param/pattern/plan-bound shadow, recursive or
     over-2-hop chains, and missing/tampered-summary, inner-chain, branch-chain,
     or guard-key callees force GC. Outer helper arms may also be a scalar-pure
     conditional/match branch (non-binding leaf/bool/num patterns, scalar-pure
     scrutinee/guards, up to two nested branch levels) whose arms either evaluate pure scalar
     expressions or directly call a flat inner helper on the outer matched
     parameter with pure scalar extra arguments; region validation accepts
     matching inner shapes via `mc_chain_branch_matches_val`, scalar validation
     additionally requires scalar-compatible inner bodies/shapes, and chain
     summary keys record per-branch `<"chain-call">`/`<"pure-arm">` entries and
     recursive `<"branch-tail">` entries for nested branch levels; branch arms
     may also bind one to three sequential local calls to flat inner helpers
     followed by a pure scalar continuation, recorded as `<"seq-arm">` keys
     with ordered `<"chain-call">` entries (`emit_scalar_chain_branch_lets`
     emits them into result slots without region/call instructions). A
     bounded sequence of one, two, or three local call bindings
     `let r = inner(p, extras) in ...` before a scalar-pure continuation is
     accepted by the same region/scalar arm predicates (fresh non-shadowing
     result binders, later callee extras and final expressions may reference
     earlier scalar results, second-call/final slots budgeted within the
     fourteen-slot reserve), with `<"call-chain">` summary keys listing ordered
     `<"chain-call">` entries, continuation branch arms may nest up to two
     scalar-pure branch levels (recursive `<"branch-tail">` keys) whose leaves
     are pure scalar expressions or direct flat-inner scalar calls, and
     explicit region fallback on inner shape/budget mismatches (and nested
     branch-call depth beyond two levels) and GC fallback on extra-param/helper
     shadow, unknown/recursive/impure/escaping callees, binder shadow, or >2
     sequential calls. The AOT region call window builds the argument in the
     caller-scoped region, calls the pure helper, and rolls the region base back
     after return, preserving persistent allocations made before the window.
     For the scalar path, shadow-aware `mc_plan_scalar_ok` and
     `mc_callee_expr_scalar_inline_ok` additionally certify flat scalar-pure
     helper calls and bounded 2-hop scalar-compatible helper chains (arity 1..3,
     scalar-pure guarded arms, callseq nodes, and up to four nested local scalar
     `let` bindings per flat/inner arm with scalar RHS/body expressions and no
     constructor/closure/call/escape/store/pattern-extra-plan-temp shadowing)
     with a conditional scalar `callee-summary` obligation; eligible flat or
     2-hop chain helpers are scalar-inlined by
     `emit_scalar_helper_extras`/`emit_scalar_helper_body` plus
     `emit_scalar_chain_target`/`emit_scalar_chain_arm`/`emit_scalar_outer_helper_body`
     and `emit_scalar_chain_branch_body`/`emit_scalar_chain_branch` for
     branching inner calls plus `emit_scalar_chain_call_at`/
     `emit_scalar_chain_callseq`/`emit_scalar_chain_after_first`/
     `emit_scalar_chain_tail` for one/two/three sequential call bindings with
     branching continuations over their results (direct result coercion, nested
     scalar branch continuations up to two levels, or result slot plus
     continuation for callseq) with no region node, no call-depth window, and
     no rollback, while local pattern/temp-shadowing or budget-overflow
     bindings, inner shape/budget mismatches, over-two-level nested calllet
     continuations, and over-2-hop/shape-incompatible chains remain on the
     region window and
     extra-param/helper shadowing, heap constructors, closures, calls, escapes,
     stores, impure/escaping/capturing/recursive/extra-arg-unsafe helpers, and
     missing/tampered witnesses fall back to region or GC.
   - The small trusted pure-Tuna checker in `core/memory_cert` independently
     replays predicates/witnesses and rejects missing, duplicate, unknown,
     malformed, tampered, unsafe, or wrong-kind certificates with mandatory
     `#gc` fallback before region emission.
   - Kernel-checked certificate registry
     (`examples/memory_certificate_obligations.tpf`/`.tsv`, **168 proved / 0
     open**), conformance (`examples/memory_certificate_check.tuna` and `examples/memory_calllet_branch_check.tuna`), and
     source-contract refinement checks are wired into `test-memory-proofs` and
     `test-memory-strategy` (`MEMORY_STRATEGY.md`).
   - Honest limit: the checker implementation is bridged to its abstract model
     by spec/conformance/source checks; a full formal refinement proof and
     kernel-constructed AST certificates remain future work.
5. **Performance realization (extended scalar slice implemented)**
   - Implemented certified scalar replacement/no-allocation fast paths for
     non-escaping constructor/list trees: leaves go directly into typed frame
     slots, pattern variables bind leaf slots directly, temporary region node
     writes/rollback are eliminated, and immediate/local/arithmetic integer
     leaves stay unboxed instead of being boxed into heap `ext_int` nodes.
   - Extended scalar patterns to fixed-length `p_list` destructuring, no-
     allocation refutable `p_num`/`p_bool`/`p_leaf` leaf checks, multi-arm
     named matches, and scalar-pure guarded arms; guards containing calls/
     constructors stay on the region path (local scalar lets, conditionals, and
     scalar matches are permitted).
   - The trusted checker boundary emits `#scalar` certificates with
     `scalar-pattern`, `leaf-plan`, `int-leaf-plan`, `scalar-body`,
     `scalar-guards`, `branch-flow`, conditional switch `match-flow`, and
     `intervening-lets` obligations plus mandatory `#scalar` -> `#region` ->
     `#gc` fallback on any failed/malformed certificate; named scalar blocks
     support chains of simple non-escaping intervening lets, certified boolean
     branch plans, and multi-arm match switch plans with leaf-first evaluation,
     arm-local environment propagation, and zero constructor allocation/
     rollback; flat scalar-pure helper calls of arity 1..3 and bounded
     scalar-compatible 2-hop chains (scalar-pure guarded arms, direct/branch/
     switch calls, callseq result bindings in top-level/local/nested loops
     including mixed flat/chain sites, and up to four local scalar bindings in
     helper arms, including scalar-pure conditional branches, nested scalar
     matches with non-shadowing binders, scalar-pure guards with local scalar
     bindings, outer helper branch arms directly calling flat inner helpers
     with branch-chain summary keys, one/two/three sequential local call bindings
     with call-chain summary keys, and branching continuations over calllet
     result binders with pure/call arm dispatch and nested scalar branch
     continuations up to two levels) are scalar-inlined with no region node, no
     call-depth window, and no rollback, while local pattern/binder/plan/temp-
     shadowing or budget-overflow bindings, inner shape/budget mismatches, and
     over-2-hop/shape-incompatible chains stay on the certified
     region call window (or loop-region reset for loop callseq), and
     impure/escaping/capturing/store/recursive/extra-arg-unsafe helpers and
     missing/tampered witnesses fall back to region or GC; scalar-inlined loop
     callseq sites compose with the active loop reset (O(1) base store, zero
     temporary region-node writes). Tail-recursive loops
     with a certified loop-reset certificate reuse a per-iteration region
     base saved at loop entry and restored before the self-tail-call back-edge;
     this is verified in the scalar fallback model as O(1) region reset with
     zero persistent allocation, while rejected loops fall back to GC. Local
     `let rec` loops get the same reset with a local base slot and handle-use
     validation; captured/escaping/stored/shadowed loop handles, mutual/non-self
     calls, non-tail recursion, and allocating tail/loop expressions remain on
     the normal local-function/GC fallback. Multi-site loop bodies with
     sequential certified region sites use the same shared entry-base slot and
     back-edge reset; `loop-sites` witnesses bind the ordered site keys and
     cross-site escape/store/capture/shadow or tampering disables reset.
     Nested loops with an inner local self-tail loop get separate per-level
     base slots and an explicit `loop-nested` witness (including inner helper
     call summary entries); helper/chain callseq windows compose in both outer
     and inner loops while cross-level escape/store/capture/shadow, recursion/
     over-2-hop, outer extra-arg escape, and missing/tampered nested witnesses
     disable reset.
   - Kernel-checked scalar registry
     (`examples/memory_scalar_obligations.tpf`/`.tsv`, **385 proved / 0 open**),
     conformance, VM/AOT GC-stress parity, and three-way baseline/region/scalar
     benchmark (GC events 2/1/0, deterministic allocation operations
     4.4M/2.2M/0, scalar wall-time speedup) plus zero-region-write helper/chain
     inline benchmarks (`guard_call_benchmark`, `helper_let_call_benchmark`,
     `cond_let_call_benchmark`, `branch_call_call_benchmark`,
     `calllet_call_benchmark`, `calllet_three_call_benchmark`,
     `calllet_branch_call_benchmark`,
     `branch_seq_call_benchmark`, `calllet_nested_branch_call_benchmark`, `branch_nested_call_benchmark`,
     `multi_arity_call_benchmark`, `chain_call_benchmark`,
     `loop_call_benchmark`, `local_loop_call_benchmark`,
     `nested_loop_call_benchmark`, `local_nested_loop_call_benchmark` all
     reporting `region_writes=0`, `gc_events=0`, `allocs=0`) are wired into
     `test-memory-proofs` and `test-memory-strategy`.
   - Honest limits: scalar guards are restricted to scalar-pure expressions
     (local scalar lets, conditionals, and scalar matches are allowed; calls/
     constructors remain region/GC); scalar patterns cover fixed-length lists
     and no-allocation refutable literals but not variable-length lists or
     string/rose literal patterns; flat scalar-pure helper calls are inlined
     only for arity 1..3, local-match bodies with pure scalar guards/arm
     expressions (including scalar-pure conditionals and nested scalar matches)
     with up to four local scalar bindings per arm (no heap constructors/
     closures/calls/escapes/stores or pattern/extra/plan/temp shadowing),
     bounded 2-hop chains whose outer and inner helpers are both
     scalar-compatible, branching outer helper arm bodies with up to two nested
     branch levels of pure scalar expressions or direct flat-inner calls (non-binding branch
     patterns, pure scalar scrutinee/guards), bounded one/two/three sequential local
     call bindings with fresh result binders and branching continuations over
     result binders (up to two scalar-pure branch levels of pure scalar or
     direct flat-inner call arms, with recursive nested branch-tail keys; branch
     arms may also bind one to three sequential local calls followed by a pure
     scalar continuation with `<"seq-arm">` summary keys), and
     caller-shape-compatible
     patterns in shared plan positions (direct/branch/switch/callseq);
     bindings over the four-slot bound or shadowing pattern/plan/temp names
     stay region, while inner-helper-body constructors/closures/calls, chains
     deeper than 2 hops, shape-incompatible chain patterns, nested branch-call
     expressions beyond two branch levels in outer helper arm bodies or calllet
     continuations, more than three sequential call bindings in calllet or branch
     arms, and arbitrary call-expression inlining stay region/GC; unboxing covers
     leaves already represented by the AOT type (not general aggregate/unboxed
     layouts); benchmark allocation counts are deterministic emitted-path
     operation counts validated against GC events and source contracts rather
     than a runtime allocation counter; full unboxed layouts, static
     specialization, general inlining, and Rust-level target benchmarking
     remain future work.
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
