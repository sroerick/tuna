# Tuna Strategy-Neutral Memory Interface (Roadmap Step 2)

Status: **pre-alpha formal model and kernel-checked obligation set**. This
document defines the common abstract memory interface that every Tuna memory
strategy must implement, its allocation/root/liveness events, its baseline
equivalence laws against the copying-GC model, and the certificate boundary for
Roadmap Step 3 specialized strategies (inferred stack/region allocation with GC
fallback).

The executable obligations live in
`examples/memory_interface_obligations.tpf` and are registered in
`examples/memory_interface_obligations.tsv`. `test-memory-proofs` kernel-checks
both this registry and the existing GC registry.

## 1. Abstract state and value model

The model uses the existing Tuna tree encodings:

- `leaf` is the empty list, false, and Peano zero;
- `stem` is Peano successor and the `true` boolean is `(stem leaf)`;
- `fork h t` is a list cons/pair; `fork a b` is also a tree descriptor node;
- structural **tree-equality** is `iteq`, returning `(stem leaf)` for true and
  `leaf` for false; `iface-tree-eq-refl` proves `iteq x x = true`.

### State

A **state** is a pair `imkstate heap roots = fork heap roots`:

- `heap` is a descriptor list indexed by handle (`leaf` = handle 0, `stem` =
  successor; normal lists use `leaf`/`fork`);
- `roots` is a list of root obligations (handles);
- `iheap` and `iroots` project the state fields;
- the next fresh handle is `ilen heap`, so allocation is bump-style append.

### Heap operations (`allocation`)

- `happend2`/`heap-append obj h` appends one descriptor at the end of a heap
  list; `heap-ref i h` reads the descriptor at Peano index `i`.
- `ilen` counts list entries.
- `ialloc heap roots v` returns `<new-handle, state'>`:
  `new-handle = ilen heap` and `state' = imkstate (heap-append v heap) roots`.
- `heap-ref (ilen heap) (heap-append v heap) = v` is the allocation visibility
  law (`iface-alloc-new-read`), and appending increases length by one
  (`iface-heap-append-length`).

## 2. Root and liveness events

### Root list (`root-events`)

- `iroot-member h roots` returns true iff `h` structurally equals a root
  obligation in the list.
- `iroot-remove h roots` removes the first matching root obligation; removing a
  published head cancels the publish exactly even when older duplicate entries
  exist.
- Proved laws: publishing `h` makes `h` live
  (`iface-root-published-live`); releasing the published head restores the
  previous tail (`iface-root-release-published`); releasing the sole published
  root makes `h` not live (`iface-root-release-sole-not-live`).

### Liveness (`liveness`)

- `ilive h s = iroot-member h (iroots s)` is the liveness query on a state.
- Liveness is an observation, not a mutation: the corresponding event leaves
  the state unchanged.

## 3. Event trace semantics (`event-trace`)

Events are encoded as `<code, payload>` with Peano codes:

| Code | Constructor | Meaning |
| --- | --- | --- |
| `leaf` (0) | `ev-alloc v` | allocate descriptor `v` at fresh handle `ilen heap` |
| `stem leaf` (1) | `ev-publish h` | add root obligation `h` |
| `stem (stem leaf)` (2) | `ev-release h` | remove first matching root obligation `h` |
| `stem (stem (stem leaf))` (3) | `ev-collect fm` | run baseline copying-GC collection with forwarding map `fm` |
| `stem^4 leaf` (4) | `ev-live h` | read-only liveness query for `h` |

`ievent-alloc`, `ievent-publish`, `ievent-release`, `ievent-collect`, and
`ievent-live` define the individual state transitions; `iface-step` dispatches
on an event and `iface-run` folds a trace of events over a state.

Proved trace/event laws:

- allocation visibility and heap-append laws;
- publish makes the published handle live;
- publish followed by release restores the original root list;
- release of a sole published root makes it dead;
- collect exposes `iscan-heap fm heap` as the new heap;
- a live-query event is read-only (`iface-event-live-readonly`);
- empty traces are identities, live-query is stuttering, and an
  allocate→publish→read trace returns the allocated value
  (`iface-run-alloc-publish-read`).

## 4. Copying-GC baseline equivalence (`copying-gc-baseline`)

The baseline strategy is a copying collector modeled by the forwarding map and
remapping equations already shared with the GC obligations:

- `ifw-lookup`, `ifw-add`, `iremap-handle`, `iremap-node`, `iremap-roots`;
- `iscan-heap fm heap` remaps every descriptor in a heap list;
- collection is `imkstate (iscan-heap fm heap) (iremap-roots fm roots)`.

Baseline equivalence laws proved in the interface registry:

- **allocation/root event agreement** — the interface allocator is the
  bump-style baseline allocator, and publish/release are the baseline root list
  operations;
- **descriptor shape preservation** — `iface-baseline-collect-heap-shape`
  proves every collected heap has the same leaf/stem/fork shape as the input;
- **heap length preservation** — `iface-baseline-collect-heap-length`;
- **root remapping and length** — `iface-baseline-collect-roots-remap` and
  `iface-baseline-collect-roots-length` show roots are mapped by
  `iremap-roots` without changing root-list length;
- **published-root preservation** — with the empty forwarding map
  (`iface-baseline-collect-published-root`), a published root remains live
  after collection;
- **empty-map observational identity** — `iface-baseline-collect-empty-identity`
  proves collection with the empty forwarding map leaves a well-formed state
  unchanged, using the scan/remap identity laws;
- **forwarding primitives** — shape preservation, forwarding-map distribution,
  empty-node/empty-map identity, and empty-map length/root facts.

The baseline GC branch is therefore total: every certified or uncertified
program can execute the baseline event handlers and `collect` laws without
changing observable tree values. Full indexed read-after-relocation refinement
for arbitrary forwarding maps is intentionally left as Step 3/emitted-code
refinement work; the interface laws above are the model-level baseline
contract.

## 5. Certificate boundary for Step 3 (`certificate-boundary`)

Roadmap Step 3 introduces inferred stack/region allocation. The analyzer emits
a **certificate**:

```text
cert strategy nonescape bounded = <strategy, <nonescape, bounded>>
```

where:

- strategy `leaf` = GC baseline;
- strategy `stem leaf` = stack allocation;
- strategy `stem (stem leaf)` = region allocation;
- booleans are `leaf` = false and `stem leaf` = true;
- `nonescape` is the analyzer's escape-result fact for stack eligibility;
- `bounded` is the analyzer's lifetime-result fact for region eligibility.

The checker-facing boundary is:

- `cert-strategy`, `cert-nonescape`, `cert-bounded` extract fields;
- `cert-safe c` returns true for GC, `nonescape c` for stack, and `bounded c`
  for region;
- `cert-select c` returns the strategy only when the corresponding safety bit
  is true, otherwise it returns `leaf` (GC baseline);
- `strategy-event` dispatches an event through a strategy code;
  `cert-run-event` dispatches through `cert-select c`.

Kernel-checked boundary laws:

- GC certificates are always safe and always select GC;
- stack certificates are safe/selected iff `nonescape = true`, and unsafe
  certificates fall back to GC;
- region certificates are safe/selected iff `bounded = true`, and unsafe
  certificates fall back to GC;
- any unknown/non-strategy tag falls back to GC
  (`iface-select-unknown-fallback-gc`);
- certified and fallback stack/region runs are observationally the same
  abstract interface step as `iface-step`
  (`iface-cert-run-*-certified` / `iface-cert-run-*-fallback-gc`).

The first implemented strategy using this boundary is documented in
[`MEMORY_STRATEGY.md`](MEMORY_STRATEGY.md): the AOT compiler's inferred
non-escaping region/stack allocation for pure-destructured constructor
temporaries (`mem_site_cert`, `mem_select_strategy`, `emit_region_ctor`).

### Step 3 proof obligations (the certificate boundary)

When the compiler implements inferred stack/region allocation, it must discharge:

1. **Analysis soundness** — if the analysis emits `nonescape = true` for a stack
   site (or `bounded = true` for a region site), the value/region truly satisfies
   the corresponding safety predicate.
2. **Specialized handler refinement** — the stack and region event handlers
   refine the common `iface-step` observable value/root behavior for every run
   carrying a certified-safe certificate.
3. **Safe fallback** — any failed, open, or uncertified analysis disables the
   specialized handler and selects the GC baseline branch.
4. **No annotation requirement** — these facts are compiler-checked; source
   programs need no mandatory lifetime or ownership annotations.

This preserves the non-negotiable invariant: **GC is the total fallback** and a
specialized strategy is selected only through a certified-safe boundary.
