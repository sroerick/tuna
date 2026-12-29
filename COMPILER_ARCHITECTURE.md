# Tuna Native Compiler Architecture Specification

Status: **architectural blueprint (Phases 0–3)**. This document defines the
target compiler architecture for `tuna-native`: a whole-program, zero-jet,
proof-carrying native compiler written in pure Tuna that unifies representation
specialization, a 5-tier Tree-Calculus memory model, and dual-mode execution
(`Mode A` cold-materialized intensional native and `Mode B` closed-world pure
native) over a single typed SSA/ownership MIR.

This specification complements and extends:

- [`MEMORY_SPEC.md`](MEMORY_SPEC.md) — universal semantic contract for memory
  strategies (GC as total fallback, no mandatory borrow checker, proof-carrying
  selection).
- [`MEMORY_INTERFACE.md`](MEMORY_INTERFACE.md) — formal strategy-neutral memory
  interface and kernel-checked laws (`examples/memory_interface_obligations.tpf`).
- [`MEMORY_STRATEGY.md`](MEMORY_STRATEGY.md) — current syntactic AOT
  scalar/region certificate layer (`packages/core_memory_cert/cert.tuna`) that
  this architecture generalizes and subsumes.

---

## 1. Design Principles & Non-Negotiable Invariants

Every pass, IR node, representation rule, and runtime mechanism in this
architecture must uphold five non-negotiable invariants:

1. **One Tree Calculus Semantics.** Every Tuna program has a single canonical
   meaning defined by Tree Calculus reduction (`leaf` / `stem` / `fork` +
   primitive/capability semantics). Representation changes, memory strategies,
   and execution modes are *refinements* of that semantics, never dialects.
   For any program $P$ and mode $M \in \{A, B\}$, observable outputs and
   intensional queries (where reachable) must satisfy the abstraction relation
   $\alpha(\mathrm{eval}_M(P)) = \mathrm{eval}_{\mathrm{TC}}(P)$.
2. **Zero-Jet Philosophy.** C/Rust/LLVM `-O3`-class x86-64 performance is
   achieved exclusively through general-purpose compiler engineering—typed SSA
   IR, linear-scan register allocation, HM type-directed monomorphization,
   closure conversion/contification, flat memory layouts, ownership/FBIP reuse,
   loop optimizations, and SIMD—**never** by adding hardcoded per-function VM
   jets to `core_tcvm_jets_x64` or `core_tcvm_aot_jets_x64`. Existing jets are
   treated as legacy interpreter scaffolding to be retired, not expanded.
3. **No Mandatory Borrow Checker; Tracing GC Is Total Fallback.** Consistent
   with [`MEMORY_SPEC.md`](MEMORY_SPEC.md), source programs require zero
   lifetime, ownership, or region annotations. Compiler analyses promote values
   and allocations into unboxed scalars, stack/sret frames, lexical regions, or
   unique-owner RC/FBIP cells only when statically justified; any unverified,
   open, or cyclic/escaping case falls back silently and safely to the tracing
   GC baseline without rejecting valid programs.
4. **Proof-Carrying Specialization.** Every semantic-preserving optimization
   boundary that crosses representations, lifetimes, or execution modes is
   guarded by a small, independently replayed pure-Tuna checker
   (`core_mode_cert`, `core_layout_cert`, `core_memory_cert`) backed by
   kernel-checked `.tpf` proof obligations (`core_proof_kernel` / `core_tpf`).
   Any tampered, malformed, or incomplete certificate fails closed to the safe
   baseline (Mode A for mode selection; tagged `TreeHandle` for layout; GC for
   allocation).
5. **Pure-Tuna Fixed-Point Self-Hosting.** Every compiler package—parser,
   typechecker, MIR, optimizers, certificate checkers, x86-64 codegen,
   assembler (`core_asm`), and ELF emitter (`core_elf`)—is implemented in pure
   Tuna and verified by deterministic fixed-point bootstrap (`./bootstrap`:
   `cmp seed/tcvm first && cmp first second`).

### Empirical Grounding (Baseline Motivations)

Measured on AMD Ryzen 7 8745HS (x86-64) against GCC 16.2.1 `-O3` (hardware PMU
counters, zero VM jets firing):

| Workload | C `-O3` | Legacy `--aot` | Slowdown vs C | Root Architectural Cause |
|---|---:|---:|---:|---|
| B0: No-op startup | 0.49 ms | 0.39 ms | 0.79x | Static ELF beats glibc loader, despite eager TPK3 SHA-256 + dual-VM `mmap` |
| B1: Collatz (`N=500k`) | 51.30 ms | 194.99 ms | 3.80x (13.1x insns) | Stack-machine `push/pop`, 0 regalloc, 15-insn double-tested `if`, fuel dec |
| B2: Recursive `fib(36)` | 34.61 ms | 141.59 ms | 4.09x (6.2x insns) | `_aot_call_depth` global RMW on every call (20 insns/call), no regalloc |
| B3: Binary tree (`d=18`) | 43.99 ms (`malloc`) / 7.62 ms (arena) | 124.45 ms (76.5 MB RSS) | 2.83x / 16.3x | `_aot_call_depth == 2` locks out GC completely; 45% wall time in kernel page faults |
| B4: FNV-1a bytes (16.8 MB) | 16.94 ms | 50.83 ms | 3.00x (10.0x insns) | Loop-invariant `b_buf`/`b_off`/`b_len` reloaded per byte; safepoint in 0-alloc loop |
| `core/crypto` (`x25519_base`) | — | 531.1 ms imported (13.25 ms single-file) | **40.1x** loss | Single-file AOT blindness: `bin/tuna` compiles 0% of imported `.tpack`s |
| `core/json` (12 KB) | — | 96.8 ms imported / 119.4 ms single-file | Slower than VM | Missing `utf8_encode` sig poisons callers; VM/AOT boundary thrash (+500M insns) |
| `core/deflate` (11 KB) | — | 45.4 ms imported / 33.6 ms single-file | 94% in VM | `e_fn`/HOF rejection cliffs; `splice_byte` & `win_append` O(N) byte copies |

Additional systemic pathologies resolved by this design:

- **#tree top-initialization & 80-def cap** (`packages/core_aot_x64/aot_x64.tuna`):
  recursive return inference seeds with `#tree` instead of `#bot` and disables
  propagation above 80 definitions.
- **Silent 100M-step fuel cliff** (`aot_x64.tuna:4836`): tail loops decrement
  `r12` from `100_000_000` and abort via `-2` into the interpreter.
- **2,116 O(N^2) recursive prefix-copy (`acc ++ seg`) sites** logged in
  `benchmarks/memory/growth.tsv` across 431 repos, plus O(F) KV-list records
  and heap-allocated string tags on every `match` arm.
- **Bloated `core_asm` & RWX `core_elf`**: 7B `disp32`, 10B `movabs`, 5B
  `rel32`, `0x00`-padded `x_align`, and a single `PF_R|PF_W|PF_X` `PT_LOAD`.

---

## 2. End-to-End Compilation Pipeline

```mermaid
flowchart TD
  SRC["Multi-File Module Graph (.tuna + tuna.manifest + libraries.manifest)"] --> PARSE["Shared Parser (core_source_check_parse / core_compiler)"]
  PARSE --> HM["Extended HM Typing (core_typing_kernel + ty_tuple, closed ty_sum, i64, bytes)"]
  HM --> AUDIT["Static Profile & Capability Analysis (caps, core_audit, escape/intensional scan)"]
  HM --> LOWER["Whole-Program Lowering to Typed ANF/SSA MIR (core_mir)"]
  AUDIT --> LOWER

  LOWER --> OPT1["High-Level MIR Opts (Inline, Defunc/Closures, Contify, Monomorph, Worker/Wrapper, Maranget)"]
  OPT1 --> OPT2["Data & Loop Opts (Stream/TMC/DPS Fusion, High-Level SSA E-Graph, LICM, GVN, IV BCE)"]
  OPT2 --> MEM["5-Tier Ownership & Memory Pass (Escape, Region, Perceus/FBIP, Layout Selection)"]

  MEM --> CERTS["Proof-Carrying Cert Replay (core_mode_cert, core_layout_cert, core_memory_cert)"]
  AUDIT --> CERTS
  SRC -. "Canonical Tree Semantics & .tpf Verification" .-> TPK["Canonical .tpack + .tpf Proof Obligations (core_proof_kernel)"]
  CERTS -. "Refinement Obligations alpha(eval_M) = eval_TC" .-> TPK

  CERTS --> DISPATCH{"Execution Mode Policy"}
  DISPATCH -->|"Default (tuna build / --intensional):<br/>Keep runtime inspectability & crash snapshots"| BACKA["Mode A Backend (Flat Hot Path + Info Tables + Cold .rodata.intensional + Reifiers + Lazy tree.step)"]
  DISPATCH -->|"Opt-in (--native / --release) + verified ModeCert:<br/>Strip runtime inspectability for max raw perf"| BACKB["Mode B Backend (SysV Reg ABI, Flat Structs/ADTs, Direct core/linux_sys, Modular rt_*)"]

  BACKB --> RA["Linear-Scan RegAlloc + Branch/Flag Fusion + PC Stack Maps (core_x64_backend)"]
  BACKA --> RA
  RA --> ASM["Compact core_asm (disp8/imm8/LEA/CMOVcc/rel8/SSE2/AVX2/BMI2)"]
  ASM --> ELF["Split-Segment core_elf (RX .text + R .rodata/.rodata.intensional + RW .data/.bss)"]
```

### Package Ownership & Clean Separation

| Layer | Existing Packages Retained / Evolved | New Pure-Tuna Packages |
|---|---|---|
| Front-End & Typing | `core_source_check_parse`, `core_typing_kernel`, `core_typing_infer*`, `core_audit` | `core_module_graph` (replaces `bin/tuna` `awk` merge & single-file AOT loader) |
| MIR & Middle-End | `core_egraph_opt` (moved upstream onto SSA MIR) | `core_mir`, `core_mir_opt`, `core_mir_mem` |
| Certificates & Proofs | `core_memory_cert`, `core_proof_kernel`, `core_tpf` | `core_mode_cert`, `core_layout_cert` |
| Backend & Runtime | `core_asm`, `core_elf`, `core_linux_sys`, `core_tcvm_heap_x64`, `core_tcvm_rim_x64` (modularized) | `core_x64_backend`, `core_rt_min`, `core_rt_intensional` |

---

## 3. Concrete MIR Data Model Specification

The Whole-Program Typed SSA/Ownership MIR (`core_mir`) is represented as
ordinary Tuna rose trees so every pass, pretty-printer, verifier, and `.tpf`
extractor operates on first-class immutable Tuna values.

**Key design rule:** Physical representation (`Rep`) and lifetime/allocation
strategy (`AllocStrategy`) are **orthogonal first-class annotations** on every
SSA value, function signature, and allocation instruction from Day 1.

### 3.1 Program, Function, Block, and Value Schema (Tuna Rose-Tree Notation)

```text
-- Top-level compilation unit (whole closed or open module graph)
MirModule ::=
  <"mir_mod" |
    name,          -- root package name (bytes)
    profile,       -- <"profile" | intensional_code, dynamic_world, concurrency, host_caps>
    mode,          -- #mode_a | #mode_b
    types,         -- list of TypeDecl (closed records, rose ADTs, flat vectors)
    rodata,        -- list of <"ro" | ro_id, kind, bytes> (interned literals, cold TPK3 slices)
    globals,       -- list of <"glob" | g_id, rep, init_expr>
    funcs,         -- list of MirFunc
    entry          -- fn_id of program entry
  >

-- Type declarations inferred by extended HM + layout specialization
TypeDecl ::=
  <"ty_struct" | ty_id, fields>          -- fields = list of <field_name, field_idx, rep, byte_off>
| <"ty_union"  | ty_id, tag_bits, arms>  -- arms   = list of <ctor_tag_u16, rose_name, payload_reps>
| <"ty_vec"    | ty_id, elem_rep, fixed_len_opt>

-- Function with explicit calling convention, borrow mask, and optional cold intensional slice
MirFunc ::=
  <"mir_fn" |
    fn_id,
    name,
    abi,           -- #abi_sysv | #abi_closure | #abi_intensional
    params,        -- list of <vreg, rep, param_mode>   where param_mode = #owned | #borrowed
    ret_reps,      -- list of Rep (supports multi-register unboxed returns, e.g. [i64, i64])
    effects,       -- <"fx" | pure_bool, allocs_bool, diverges_bool, host_caps_mask>
    blocks,        -- list of MirBlock (blocks[0] is entry)
    intensional    -- <"none" |> | <"info" | merkle_hash_32b, tpk3_ro_id, tpk3_len>
  >

-- Basic block using block-parameter SSA (avoids brittle phi predecessor lists)
MirBlock ::=
  <"bb" |
    bb_id,
    params,        -- list of <vreg, rep, ownership_state>  (SSA join parameters)
    instrs,        -- ordered list of MirInstr
    term           -- MirTerm
  >

-- SSA virtual register definition
VReg ::= <"v" | id_int>
```

### 3.2 Orthogonal Representation (`Rep`) & Allocation Strategy (`AllocStrategy`)

```text
Rep ::=
  <"rep_i64"    |>                        -- unboxed 64-bit signed integer (GPR)
| <"rep_bool"   |>                        -- unboxed 0/1 boolean (GPR / CPU flags)
| <"rep_f64"    |>                        -- unboxed IEEE-754 f64 (XMM, Phase 3)
| <"rep_tval"   |>                        -- 64-bit tagged immediate/pointer (see §3.4)
| <"rep_struct" | ty_id, inline_bool>     -- flat packed record (inline in regs/stack or ptr)
| <"rep_union"  | ty_id, inline_bool>     -- u16-tagged closed rose ADT
| <"rep_buf"    | elem_rep>               -- owned growable buffer: {ptr, len, cap, rc}
| <"rep_slice"  | elem_rep>               -- borrowed/immutable fat view: {ptr, len}
| <"rep_clos"   | arity, env_ty_id>       -- flat closure: {code_ptr, env_fields...}
| <"rep_tree"   |>                        -- canonical TreeHandle (Mode A / polymorphic fallback)
| <"rep_reuse"  | size_bytes, align>      -- Perceus/FBIP nullable reuse token (0 = must alloc)

AllocStrategy ::=
  <"strat_scalar"   |>                    -- Tier 1: registers / zero heap allocation
| <"strat_stack"    | frame_slot_or_sret> -- Tier 2: caller/callee stack frame or sret buffer
| <"strat_region"   | region_id>          -- Tier 3: lexical bump-arena with O(1) rollback
| <"strat_rc_fbip"  | unique_hint_bool>   -- Tier 4: acyclic refcount + rc==1 reuse/mutate
| <"strat_gc"       |>                    -- Tier 5: universal fallback tracing GC (nursery/Immix)
```

### 3.3 MIR Instructions & Terminators

Every instruction carries its destination `VReg`, `Rep`, and purity/effect tag so
DCE, GVN, LICM, and escape analysis never need opcode whitelists.

```text
MirInstr ::=
  -- Pure scalar & constant ops
  <"i_const"       | dst, rep, lit>                   -- imm64, bool, ro_id slice, leaf
| <"i_binop"       | dst, rep, op, lhs, rhs>          -- add, sub, mul, sdiv, smod, band, bor, bxor, shl, shr, ashr
| <"i_unop"        | dst, rep, op, src>               -- neg, bnot, not
| <"i_cmp"         | dst, cc, lhs, rhs>               -- eq, ne, slt, sle, sgt, sge (fuses into t_br!)
| <"i_select"      | dst, rep, cond, t_val, f_val>    -- lowers to CMOVcc

  -- Representation conversions & Mode A cold boundaries
| <"i_box"         | dst, dst_rep, src, src_rep, strat>
| <"i_unbox"       | dst, dst_rep, src, src_rep>
| <"i_reify_tree"  | dst, src, src_rep>               -- Mode A cold boundary: flat T -> TreeHandle
| <"i_intensional" | dst, op, src, src_rep>           -- tree.hash (O(1) info-table) | tree.eq | tree.size | tree.step

  -- Flat struct / union / buffer / slice / closure ops (zero-indirection)
| <"i_alloc"       | dst, rep, strat, reuse_tok_opt, fields>  -- unified allocation site
| <"i_load_field"  | dst, rep, base, field_idx, byte_off>
| <"i_store_field" | base, field_idx, byte_off, val>          -- ONLY valid on fresh or rc==1 unique cell
| <"i_get_tag"     | dst, base>                               -- u16 tag load for Rep::TaggedUnion
| <"i_buf_at"      | dst, elem_rep, buf_or_slice, idx, checked_bool>
| <"i_buf_len"     | dst, buf_or_slice>
| <"i_buf_slice"   | dst, src, off, len>                      -- zero-copy SliceView
| <"i_buf_append"  | dst, buf, rhs_slice, strat>              -- rc==1 amortized O(1) push or CoW
| <"i_buf_set"     | dst, buf, idx, val, strat>               -- rc==1 O(1) in-place splice or CoW
| <"i_make_clos"   | dst, rep, fn_id, captures, strat>

  -- First-class 5-tier ownership & memory ops (Perceus / Regions / GC)
| <"i_dup"         | src, rep>                        -- rc++ (elided for scalars/borrowed/unique)
| <"i_drop"        | src, rep>                        -- rc--; if 0 free & cascade drops
| <"i_drop_reuse"  | dst_tok, src, rep>               -- if rc==1 return ptr as ReuseToken, else rc-- & return 0
| <"i_is_unique"   | dst_bool, src, rep>              -- fast test (rc == 1) for FBIP branch
| <"i_region_enter"| region_id, hint_bytes>           -- save bump ptr (stack or scratch arena)
| <"i_region_exit" | region_id>                       -- O(1) bump ptr restore
| <"i_safepoint"   | live_gc_roots>                   -- explicit GC poll (only in Tier-5 allocating loops)

  -- Calls & host effects
| <"i_call_direct" | dsts, fn_id, args, effects>      -- multi-return direct call
| <"i_call_clos"   | dsts, clos, args, effects>       -- indirect closure call via [clos + 0]
| <"i_syscall"     | dst, sys_nr, args, cap_id>       -- direct core/linux_sys syscall (Mode B & A)
| <"i_host_prim"   | dst, prim_name, args, cap_id>    -- modular runtime call (rt_fs, rt_net, rt_beam)

MirTerm ::=
  <"t_jmp"         | target_bb, bb_args>
| <"t_br"          | cond_vreg_or_cmp, true_bb, t_args, false_bb, f_args>
| <"t_switch"      | scrut_vreg, cases, default_bb, def_args> -- lowers to dense jump table / binary search
| <"t_tailcall"    | callee_direct_or_clos, args>             -- true sibling/mutual TCO (jmp)
| <"t_ret"         | vals>                                    -- multi-register return (rax, rdx, rcx)
| <"t_unreachable" |>
```

### 3.4 `TaggedVal` (`Rep::TaggedVal`) 64-Bit Bit Layout

When a value is polymorphic or crosses a generic boundary (lists of mixed trees,
polymorphic HOFs before monomorphization, Mode A generic terms), it uses a
compact 64-bit tagged word instead of heap-allocating `ints[]` or `b_buf[]`
descriptors:

| Low 2 Bits | Encoding | Payload Layout (62 bits) | Heap Allocs |
|---|---|---|---|
| `0b01` | **Immediate Signed Int (`i62`)** | Bits `[63:2]` = 62-bit two's-complement signed integer (arithmetic right-shift by 2; covers $\pm 2.3 \times 10^{18}$). Overflow promotes to boxed `i64` heap cell. | **0** |
| `0b11` | **Inline Small-Bytes (`0..7` bytes)** | Tag byte `[7:0] = (len << 5) \| 0b00011` (`len` in `0..7` in bits `[7:5]`, bits `[4:2] = 0`); payload bytes `0..6` packed in bits `[63:8]` (56 bits). | **0** |
| `0b10` | **Static `.rodata` Slice / Atom / Singleton** | Bit `2 = 0`: singleton (`leaf = 0x02`, `false = 0x02`, `true = 0x0A`, `stem_leaf = 0x0A`). Bit `2 = 1`: `(addr \| 0b110)` pointing to 8-byte-aligned immutable `.rodata` header `{len, hash_opt, bytes[]}` (pointer recovered via `and reg, -8`). Never traced or freed by GC/RC! | **0** |
| `0b00` | **8-Byte-Aligned Heap Pointer** | Direct pointer to 8-byte headered object (`FlatStruct`, `TaggedUnion`, `FlatBuf`, `FlatClosure`, boxed `i64`, or canonical `TreeNode`). Zero extra masking on dereference! | 1 (managed by Tier 2–5) |

**Impact of `0b11` Inline Small-Bytes:** Nearly every rose tag (`"ok"`, `"err"`,
`"some"`, `"none"`, `"lit"`, `"add"`, `"mul"`, `"var"`, `"num"`), single-byte
result (`byte_of`), and short record key fits in a single 64-bit register with
**zero heap allocations and 1-cycle equality (`cmp r1, r2`)**.

**Unified 8-Byte Heap Object Header (for `0b00` heap pointers):**

```text
Bit  [63:32]  rc_or_fwd   : u32  -- Tier 4 RC count (0 = static/immortal, 1 = unique/FBIP-eligible,
                                    0xFFFFFFFF = saturated -> pinned to Tier 5 GC);
                                    during Tier 5 GC copy: forwarding offset/mark bits
Bit  [31:16]  type_id     : u16  -- index into static TypeDesc table (size, pointer bitmap, Mode A reifier)
Bit  [15:8]   ctor_tag    : u8   -- ADT variant tag / TreeNode kind (leaf/stem/fork/buf/clos)
Bit  [7:0]    flags       : u8   -- [1:0]=tier(region/rc/gc), [2]=marked, [3]=has_hash_cache, [7:4]=reserved
```

### 3.5 Calling Convention & Multi-Register Returns

| Register Role | Mode B (`#abi_sysv`) & Mode A Hot Path |
|---|---|
| Integer / Pointer / `TVal` Args 0–5 | `rdi, rsi, rdx, rcx, r8, r9` (args 6+ on caller stack, 16B aligned) |
| Callee-Saved GPRs | `rbx, rbp, r12, r13, r14, r15` (`r15` = runtime thread/nursery ctx ptr only when allocating; free GPR in pure leaf functions!) |
| Caller-Saved Scratch | `rax, r10, r11` (+ arg regs) |
| Multi-Register Unboxed Returns | `rax` (ret 0), `rdx` (ret 1), `rcx` (ret 2); larger structs via hidden `sret` pointer in `rdi` |
| XMM Args / Returns (Phase 3) | `xmm0..xmm7` |

There is **no `_aot_call_depth` global**, **no dual-return `rdx` error flag**,
**no `-2` VM abort channel**, and **no `r12` fuel counter** in either Mode B or
Mode A normal execution.

---

## 4. The 5-Tier Tree-Calculus Memory Revolution

### 4.1 Why Tree Calculus Makes a 5-Tier Automatic Memory Model Uniquely Clean

General-purpose languages struggle to eliminate GC overhead without a mandatory
borrow checker because of four hazards: mutable reference cycles, aliasing
mutations, opaque dynamic code loading, and unbounded non-termination. Tuna's
Tree Calculus foundation eliminates or bounds every one of them:

1. **Strict Acyclicity by Construction.** Every Tuna value is an immutable
   finite tree/DAG (`leaf` / `stem` / `fork` and packed primitive leaves). It is
   **mathematically impossible** for pure Tuna values to form pointer cycles.
   Exact reference counting (Tier 4) therefore needs **zero cycle detector** and
   **zero weak-reference ceremony**.
2. **Pure Value Semantics Enable Safe In-Place Mutation (FBIP).** Because values
   are observationally immutable, checking `rc == 1` at a drop/update point
   guarantees the caller holds the *unique* reference to that memory cell.
   Mutating that cell in place preserves observational Tree Calculus semantics
   identically—delivering Rust `&mut` performance with **zero source
   annotations**.
3. **Transparent Code-as-Trees & Totality Proofs.** `core_audit` already inspects
   compiled trees to decide structural totality (`is_total`: absence of the
   53-node `fixpoint` combinator) and exact host capabilities (`pprims`). Total
   functions have statically bounded allocation shapes and cannot leak through
   hidden mutable globals.
4. **Total GC Fallback Preserves Ergonomics.** Whenever higher-order escape,
   dynamic polymorphism, or inter-actor sharing defeats static tiers, the
   allocation stays on Tier 5 (`Strat::FallbackGC`) transparently—fulfilling
   [`MEMORY_SPEC.md`](MEMORY_SPEC.md) §2 and [`MEMORY_INTERFACE.md`](MEMORY_INTERFACE.md) §5.

### 4.2 The 5-Tier Allocation Hierarchy

Every `i_alloc` in MIR is assigned the highest (cheapest) provably sound tier:

| Tier | MIR `AllocStrategy` | Trigger Condition / Safety Fact | Cost |
|---|---|---|---|
| **Tier 1: Scalar** | `strat_scalar` | Unboxed `i64`/`bool`/`f64`, `TVal` immediate (`i62`, 0–7B inline bytes, `.rodata` slice), or SROA-eliminated tuple/record/ADT whose fields live purely in registers. | **0 alloc, 0 free** |
| **Tier 2: Stack / `sret`** | `strat_stack` | Non-escaping local aggregate (or caller-bound return aggregate via hidden `sret` pointer) of statically bounded size. Subsumes `core_memory_cert` scalar/direct sites. | **0 heap, 1 `sub rsp`** |
| **Tier 3: Lexical Region** | `strat_region` | Temporaries whose lifetimes are bounded by a lexical scope or loop iteration (`i_region_enter` / `i_region_exit`), even when the loop *also* allocates escaping data into Tier 4/5! | **3-insn bump alloc, 1-insn bulk reset** |
| **Tier 4: Unique RC + FBIP** | `strat_rc_fbip` | Escaping acyclic heap values (records, trees, buffers, closures) managed by Perceus-style precise RC + borrowed parameters + `rc == 1` reuse/in-place mutation. | **Deterministic free, O(1) in-place update, 0 GC pauses** |
| **Tier 5: Fallback GC** | `strat_gc` | Universal fallback: unverified/open certificates, saturated RC (`rc == 0xFFFFFFFF`), cross-actor shared graphs, or Mode A dynamically materialized tree heaps. | **Unified nursery / Immix + PC stack maps** |

### 4.3 Perceus / FBIP Borrowing & `rc == 1` In-Place Mutation Rules

Tier 4 adopts the Perceus (Koka / Lean 4) reference-counting calculus adapted to
Tuna's MIR:

1. **Owned vs. Borrowed Parameter Inference (`#owned` / `#borrowed`).**
   - Read-only parameters (e.g., `bytes.len`, `bytes.at`, `kv_get`, `imap_get`,
     comparison operands, loop-invariant read structures) are inferred
     `#borrowed`: callers emit **zero `i_dup` / `i_drop`**.
   - Consuming/transforming parameters (e.g., `kv_set`, `imap_set`, `braun_set`,
     `splice_byte`, accumulator `acc` in `acc ++ seg`) are inferred `#owned`:
     when the caller's last use passes `x` directly, ownership transfers with
     **zero `i_dup`**, so `rc` remains `1` inside the callee!
2. **Drop Specialization & Reuse Pairing (`i_drop_reuse` + `i_alloc`).**
   - When a pattern match destructures an `#owned` heap cell `p` (e.g. a tree
     node in `imap_set` or `braun_set`, or a record struct in `kv_set`) and `p`
     is dead in the arm, MIR inserts `tok = i_drop_reuse p`.
   - Runtime fast path of `i_drop_reuse`:
     ```asm
     cmp dword ptr [rdi + 4], 1    ; rc == 1?
     jne .slow_dec                 ; if shared: dec rc, return tok = 0
     ; drop only overwritten child fields; keep untouched fields IN PLACE!
     mov rax, rdi                  ; return p as ReuseToken
     ```
   - A subsequent `i_alloc` of matching size class consumes `tok`: if `tok != 0`,
     it overwrites only the changed fields in place (0 allocator calls, 0
     cache-line misses); if `tok == 0`, it allocates a fresh cell.
3. **In-Place Record Updates (`kv_set` / Struct Update).**
   - Closed records compile to `Rep::FlatStruct`. Updating `{ r with k = v }` on
     an `#owned` record checks `rc == 1`: if unique, drops only the old field
     `r.k` and stores `v` at `[r + field_off]` in O(1); if shared, allocates a
     copy and bumps sibling field refcounts.
4. **In-Place Persistent Tree Updates (`imap_set` / `braun_set`).**
   - Path-copying updates on `core_intmap` / Braun trees pair each destructured
     internal node with its rebuilt replacement via `i_drop_reuse`. When the
     tree is uniquely owned, `imap_set` and `braun_set` execute with **zero
     allocations** (identical to an imperative tree) while still preserving full
     persistence whenever a snapshot is shared (`rc > 1`).
5. **Amortized O(1) Growable Byte Buffers (`splice_byte`, `win_append`, `acc ++ seg`).**
   - Owned buffers use `Rep::FlatBuf { ptr, len, cap, rc }` (distinct from
     zero-copy `Rep::SliceView { ptr, len }`).
   - For `acc ++ seg` (`i_buf_append`) and `splice_byte` (`i_buf_set`):
     - If `acc.rc == 1` and `acc.len + seg.len <= acc.cap`: `memcpy` `seg`
       directly at `acc.ptr + acc.len` and bump `acc.len` in **O(|seg|)** (0
       prefix copy!).
     - If `acc.rc == 1` and capacity is exceeded: geometrically grow
       (`cap' = max(2 * cap, len + seg.len)`) via `realloc`/`mremap` so total
       copy work across $N$ appends is **amortized O(N)** instead of O($N^2$).
     - If `acc.rc > 1` (shared): copy-on-write into a fresh `rc == 1` buffer.
   - **Direct impact:** Automatically upgrades all **2,116 recursive prefix-copy
     sites** in `benchmarks/memory/growth.tsv` (and `core_deflate`'s
     `splice_byte` / `win_append`) from O($N^2$) to amortized O(N) without
     changing a single line of user Tuna code.

### 4.4 Tier 5 Fallback GC: PC-Indexed Stack Maps & Unified Nursery / Immix

To eliminate the legacy `_aot_call_depth == 1` GC lockout (which caused 45%
kernel page-fault time and 76.5 MB RSS on Binary Tree B3) and dead-slot root
retention:

1. **Compact PC-Indexed Stack Maps (`.rodata.stackmaps`).**
   - At every `i_safepoint` and every `call` instruction that can trigger Tier 5
     allocation, the register allocator emits a compact record keyed by return
     address `RIP`:
     ```text
     StackMapEntry ::= {
       call_pc_rel32 : i32,   -- offset from .text base
       frame_size    : u16,   -- stack frame bytes for fast unwinding (no rbp walk needed if omitted)
       reg_root_mask : u16,   -- 16-bit mask of callee-saved GPRs holding live Tier-5 roots
       slot_count    : u16,   -- number of live Tier-5 stack slots
       slot_offsets  : [i16]  -- exact rbp/rsp offsets of LIVE roots ONLY (dead slots excluded!)
     }
     ```
   - Walking any call stack depth (`depth = 1..10000`) requires **zero per-call
     bookkeeping** in normal execution (0 instructions added to `fib` or
     non-allocating helpers!). Only when a GC actually triggers does the runtime
     binary-search `call_pc_rel32` per frame.
2. **Inline 3-Instruction Bump-Pointer Fast Path.**
   - Thread context register `r15` holds `{ nursery_ptr, nursery_end }` when
     allocating:
     ```asm
     mov rax, [r15]            ; ptr = nursery_ptr
     lea r10, [rax + SIZE]     ; next = ptr + SIZE
     cmp r10, [r15 + 8]        ; next > nursery_end?
     ja  .gc_slow_path         ; cold out-of-line stub
     mov [r15], r10
     ```
3. **Unified Nursery + Immix Old-Gen (Covering All Side Arenas).**
   - Replaces legacy `tcvm_heap_x64.tuna`'s separate uncollected `ints[]` and
     `b_buf[]` side arenas and double-copying minor GC.
   - All Tier-5 heap objects (boxed `i64`, `FlatBuf` backing stores, `FlatStruct`,
     `TaggedUnion`, `TreeNode`) live in a single bump-allocated nursery (e.g.
     2–4 MiB) and promote **directly** (single copy, no intermediate survivor
     bounce) into Immix 32 KiB blocks / 128 B lines for old-generation objects.
   - Because Tuna values are immutable, generational write barriers are only
     needed on FBIP in-place mutations that store a nursery pointer into an
     old-gen cell (impossible when Tier-4 RC objects only reference Tier-4/static
     or guarded via a 1-bit remembered-set card mark when mixing Tier 4 & Tier 5).

### 4.5 Explicit Rule Against Hot-Path Hash-Consing

> [!WARNING]
> **No Hot-Path Hash-Consing.** Do **not** hash-cons or content-deduplicate
> values during normal allocation (Tiers 1–5). Per-allocation hashing + table
> probing turns a 3-instruction (~1 ns) bump allocation into 30–100 ns of cache
> misses and destroys B3/tree/compiler throughput.
>
> Content-addressed deduplication and Merkle hashing belong strictly at **cold
> boundaries**: compile-time `.rodata` / `.tpack` packing, `store.put`
> persistence, Mode A `tree.hash` (O(1) info-table lookup for code, memoized
> `has_hash_cache` bit on demand for data), and cross-process image promotion.

---

## 5. Dual-Mode Execution Contract (`Mode A` vs `Mode B` + Auto-Promotion)

### 5.1 Mode A (`--intensional`): Cold-Materialized Intensional Native

Mode A delivers **~90% of Mode B's hot-path performance** while preserving 100%
of Tree Calculus intensionality (`tree.hash`, `tree.eq`, `tree.size`,
`tree.step`, `match` on functions, `core_audit`, `store.put`, `image.resolve`):

1. **Zero Startup TPK3 Decode.** Canonical TPK3 DAG slices for every reachable
   compiled function are placed in a read-only cold section
   `.rodata.intensional` (never touched or SHA-256-hashed at `_start`). `_start`
   jumps straight into compiled native `main`.
2. **GHC/V8-Style Info Tables Immediately Before Every Function Entry.**
   For any function `f` with entry address `addr(f)`, its fixed-size 64-byte
   aligned info table sits at `[addr(f) - 64]`:

   ```text
   Offset  Size  Field                    Purpose
   ------  ----  -----------------------  -----------------------------------------------------
   -64     32B   merkle_hash[32]          Precomputed canonical Tree Calculus SHA-256 hash!
                                          -> tree.hash(f) is O(1) (32B read, 0 hydration!)
   -32      4B   tpk3_slice_off           Offset into .rodata.intensional (0 = leaf/synthetic)
   -28      4B   tpk3_slice_len           Byte length of canonical TPK3 slice for lazy decode
   -24      4B   tree_size                Precomputed canonical tree.size(f) -> O(1) query!
   -20      2B   arity_and_flags          Bits [7:0]=arity, [8]=is_total, [9]=is_closure_entry
   -18      2B   cap_mask                 Static capability bitmask (for O(1) core_audit!)
   -16      8B   reify_fn_ptr             Type-directed cold closure reifier (env -> TreeHandle)
    -8      8B   stackmap_hdr_ptr         Pointer to function's PC-indexed stack map table
     0      ...  <entry instruction>      16-byte aligned native x86-64 entry point of f
   ```

   - **Closed functions:** `tree.hash(f)` and `tree.size(f)` read `[f - 64]` and
     `[f - 24]` in O(1) with zero allocation.
   - **Open closures `clos = { code_ptr, env... }`:** `tree.hash(clos)` and
     `reify(clos)` call `[code_ptr - 16]` (`reify_fn_ptr`) only if `clos`
     crosses an intensional boundary, splicing the reified `env` values into the
     cold TPK3 template lazily.
3. **Type-Directed Cold Data Reifiers (`hash_T`, `eq_T`, `reify_T`).**
   Hot code operates on unboxed `i64`, `FlatStruct`, `TaggedUnion`, and
   `FlatBuf`. For every specialized type `T` that can reach an intensional sink,
   the compiler emits three cold functions in `.text.cold`:
   - `reify_T(x) -> TreeHandle`: materializes the exact canonical Tree Calculus
     representation (`leaf`/`stem`/`fork` encoding) on demand.
   - `hash_T(x) -> bytes32`: computes the exact canonical Tree Calculus Merkle
     hash directly over flat fields (zero intermediate tree allocation!).
   - `eq_T(x, y) -> bool`: structural equality agreeing identically with
     canonical tree equality.
4. **Isolated `tree.step` Stepper.** The canonical Tree Calculus single-step
   reducer (`core_step` / VM stepper) is linked into the binary **only** if
   `tree.step` is statically reachable. Normal compiled calls never check fuel
   or step counters.

### 5.2 Mode B (`--native` / `--release`): Closed-World Pure Native

In Mode B, **Tree Calculus is the compile-time source semantics and proof IR,
not the runtime memory layout**:

- **Stripped completely:** `_emb_bundle`, `.rodata.intensional`, TPK3 codec,
  VM interpreter, BEAM actor scheduler (unless `actor.*` is in `host_caps`),
  `-2` fallback stubs, `_aot_call_depth`, `r12` fuel counters, and `vm->nodes` /
  `ints[]` / `b_off[]` indirection tables.
- **Emitted:** ~10–30 KiB standalone static Linux x86-64 ELFs (for pure/CLI/FS
  programs) using SysV register ABI, flat structs/ADTs, direct `core/linux_sys`
  syscalls, and Tiers 1–4 memory management (linking Tier 5 GC only if any
  allocation site falls back to `strat_gc`).
- **Zero startup overhead:** `_start` parses `argc`/`argv` directly off the
  Linux stack and jumps to `main` (target B0 startup < 0.25 ms).

### 5.3 Static `Profile(Program)` Lattice & Automatic Sound Promotion

The compiler computes a static whole-program profile tuple using existing
`caps [...]` declarations, `core_audit` primitive classification, and extended
HM typing:

```text
Profile(Program) ::=
  <"profile" |
    intensional_code,   -- #none | #data_only | #code_inspect | #step
    dynamic_world,      -- #closed | #open_image
    concurrency,        -- #single | #actors
    host_caps           -- bitmask: {cli, fs, env, time, net, proc, gpu, store, ...}
  >
```

#### Lattice Ordering & Promotion Tiers

| Dimension | Lattice Order (bottom → top) | How Computed Statically |
|---|---|---|
| `intensional_code` | `#none` $\sqsubset$ `#data_only` (`tree.hash`/`eq`/`size` on data types only) $\sqsubset$ `#code_inspect` (function values reach `tree.hash`/`eq`/`size`/`match`/`store.put`) $\sqsubset$ `#step` (`tree.step` reachable) | Extended HM type flow + `core_audit` primitive reachability over closed module graph |
| `dynamic_world` | `#closed` $\sqsubset$ `#open_image` (`image.resolve`, `tuna.compile`, dynamic plugin load) | Reachable capability primitives (`caps [...]` + `pprims`) |
| `concurrency` | `#single` $\sqsubset$ `#actors` (`actor.*` reachable) | Reachable capability primitives |

**Default Mode & Opt-In Raw Perf Policy:**

For general OS work (where shipping a frozen Tree Calculus runtime snapshot as a
reproducible bug report is a first-class feature), **Mode A (Inspectable Native)
is the default** for `tuna build`. Raw stripped performance mode (**Mode B**) is
explicitly **opt-in** via `--native` / `--release` (ideal for compilers,
parsers, linters, perfers, and hot batch utilities), and is verified fail-closed
by `core_mode_cert` using the static `Profile(Program)` lattice:

- **Default (`tuna build` / `--intensional`):** Always compiles in **Mode A**
  (fast compiled x86-64 hot path + cold `.rodata.intensional` info tables &
  reifiers so crash snapshots, `tree.step` debugging, and `core_audit` remain
  available). Links `tree.step` / TPK3 runtime slices lazily on demand.
- **Opt-In Raw Perf (`tuna build --native` / `--release`):**
  - **Tier 0 (`intensional_code == #none && dynamic_world == #closed`):**
    Certified by `core_mode_cert` → compiles in pure **Mode B** (zero
    intensional tables, zero VM, minimal runtime slices matching `host_caps` +
    `concurrency`, ~1–30 KiB W^X static ELF).
  - **Tier 1 (`intensional_code == #data_only && dynamic_world == #closed`):**
    Certified by `core_mode_cert` → compiles in **Mode B + generated cold
    `hash_T`/`eq_T` data helpers** (no function info tables, no VM).
  - **Tier 2 (`intensional_code >= #code_inspect || dynamic_world == #open_image`):**
    **Rejected fail-closed at compile time** with exact source-span diagnostics
    naming the offending expression/capability, instructing the user to use
    default Mode A (`tuna build`).

### 5.4 Proof-Carrying `core_mode_cert` & `core_layout_cert`

Mode promotion and layout specialization are **never** trusted to an unchecked
flag in the optimizer. Two small, pure-Tuna trusted checkers mirror the proven
design of `packages/core_memory_cert/cert.tuna`:

```text
-- Mode promotion certificate verified by packages/core_mode_cert/mode_cert.tuna
ModeCert ::=
  <"modecert" |
    claimed_mode,      -- #mode_b | #mode_a
    profile,           -- Profile(Program)
    obligations        -- list of <"obligation" | id, witness>
  >
  -- Required obligations for Mode B promotion:
  --   1. closed-module-graph : every import resolved to hashed source AST in graph
  --   2. no-open-image       : no reachable image.resolve / tuna.compile primitive
  --   3. no-code-intensional : no function-typed term flows to tree.hash/eq/size/step/match/store.put
  --   4. caps-soundness      : reachable host primitives subset of declared caps [...]

-- Layout specialization certificate verified by packages/core_layout_cert/layout_cert.tuna
LayoutCert ::=
  <"layoutcert" |
    ty_id,
    rep,               -- FlatStruct | TaggedUnion | FlatBuf | UnboxedI64
    alpha_witness,     -- structural encoding map alpha_T: Rep(T) -> CanonicalTree
    obligations        -- exhaustive-tags, field-disjointness, closed-escape-or-reifier
  >
```

**Fail-Closed Guarantees & `.tpf` Refinement Obligations:**

- `examples/mode_cert_obligations.tpf` and `examples/layout_cert_obligations.tpf`
  (checked by `core_proof_kernel`) establish:
  1. **Mode selection soundness:** if `mode_cert_verify(prog, cert)` accepts
     `#mode_b`, then $\alpha(\mathrm{eval}_B(P)) = \mathrm{eval}_{\mathrm{TC}}(P)$;
     any malformed, tampered, or missing obligation falls back to `#mode_a`.
  2. **Representation abstraction soundness:** for every certified type `T` with
     abstraction function $\alpha_T$, every primitive operation `op_flat`
     commutes with canonical Tree Calculus operation `op_tc`:
     $\alpha_T(\mathrm{op}_{\mathrm{flat}}(x)) = \mathrm{op}_{\mathrm{tc}}(\alpha_T(x))$.
  3. **Mode A cold-reifier identity:** `reify_T(x) = alpha_T(x)` and
     `hash_T(x) = tree.hash(alpha_T(x))`.

### 5.5 CLI Flag Semantics & Modular Runtime Slices

| CLI Command / Flag | Behavior |
|---|---|
| `tuna build app.tuna out` | **Default: Mode A (Inspectable Native).** Keeps full runtime intensionality and crash-snapshot / `core_step` debuggability while compiling hot code natively. |
| `tuna build --native app.tuna out` (alias `--release`) | **Opt-in fail-closed Mode B (Raw Perf).** Requires `core_mode_cert` to certify Tier 0/1; strips all tree-inspection side-tables and VM for tiny (~1–30 KiB) C/Rust-speed binaries. Fails at compile time if runtime code-reflection/`tree.step` is used. |
| `tuna build --intensional app.tuna out` | Explicit alias for **Mode A** (default), guaranteeing cold info tables and `.rodata.intensional` are emitted. |
| `tuna build --explain-mode app.tuna` | Prints the computed `Profile(Program)`, Mode B eligibility, linked runtime slices, and any blockers if `--native` were requested. |
| `tuna build --aot` (legacy transition) | Retained as an alias during Phases 0–2 so existing `./test-aot*` and scripts pass unchanged; deprecated once Mode A MIR replaces `core_aot_x64`. |

**Modular Runtime Slices (splitting `packages/core_tcvm_rim_x64/tcvm_rim_x64.tuna`):**

| Runtime Slice | Linked When | Approx. Size |
|---|---|---:|
| `rt_min` | Always (`_start`, `core/linux_sys` `exit`/`write`/`mmap`, panic, RC/region bump) | ~4–8 KiB |
| `rt_gc` | Any site uses Tier 5 `strat_gc` (PC stack-map walker + nursery/Immix) | ~12–18 KiB |
| `rt_fs` / `rt_cli` | `host_caps` includes `fs.*` / `cli.*` / `env.*` / `time.*` | ~6–12 KiB |
| `rt_net` | `host_caps` includes `tcp.*` / `http.*` / `tls.*` | ~20–40 KiB |
| `rt_beam` | `concurrency == #actors` (`actor.*` scheduler) | ~25 KiB |
| `rt_intensional` | Mode A (`tree.hash` SHA-256 helper, cold TPK3 decoder, `reify_*`) | ~15–25 KiB |
| `rt_vm_step` | `intensional_code == #step` or `dynamic_world == #open_image` | ~60–120 KiB |

---

## 6. Middle-End & x86-64 Backend Pipeline

### 6.1 Ordered Optimization Pass Schedule

Passes execute in a strict deterministic order with explicit IR invariants:

| # | Pass | Input → Output Invariant | Primary Payoff |
|---|---|---|---|
| **1** | **Module-Graph Closure (`core_module_graph`)** | Resolves `tuna.manifest` / `libraries.manifest` / imports into a single typed AST graph (retiring `bin/tuna`'s `awk` merge and single-file AOT blindness). | Compiles 100% of stdlib (`core/crypto` 40x, `core/json`, `core/deflate`). |
| **2** | **Extended HM Typing (`core_typing_kernel` + `ty_tuple`, closed `ty_sum`, `i64`, `bytes`)** | Annotates every binder, call, and pattern with principal HM types + closed/open row & sum tags; seeds recursive return lattices at `#bot` (never `#tree`), no 80-def cap. | Eliminates `#tree` boxing poisoning across all recursive functions. |
| **3** | **ANF / Block-Param SSA Lowering (`core_mir`)** | Converts typed AST to explicit basic blocks, SSA `VReg`s, and tail calls. | Decouples optimization completely from x86-64 emission. |
| **4** | **Inlining & Beta-Reduction** | Cost-model inliner (size threshold + guaranteed inline for 1-use locals, wrappers, and HOF bodies like `list_fold`/`list_map`). | Exposes HOF bodies and leaf helpers (`core_bytes`, `core_crypto`) to specialization. |
| **5** | **Closure Conversion, Defunctionalization & Lambda Lifting** | Compiles 100% of `e_fn` lambdas and HOFs: lifts non-escaping/known closures to direct functions; lowers escaping closures to `Rep::FlatClosure`. | Retires `e_fn`/HOF rejection cliffs and `-2` fallback completely. |
| **6** | **MLton-Style Contification** | Converts non-escaping local `let rec`s and mutually recursive functions returning to a single continuation (parsers, lexers, `core_typing`) into intra-procedural SSA loops. | Zero call overhead on state machines (`core_json`, `core_deflate`). |
| **7** | **HM Monomorphization + Worker/Wrapper Tuple Flattening** | Specializes polymorphic functions per concrete `Rep` tuple; uncurries tuple-packed loop states (`go (<a, b, c>)` → `go_flat(a, b, c)`) and multi-reg returns (`<"ok" | v>` → `(rax, rdx)`). | Eliminates loop-carried tuple allocations in `core_float`, `core_crypto`, `core_intmap`. |
| **8** | **Maranget Decision-Tree Match Compilation** | Compiles structural `match` to minimal decision trees (each scrutinee unpacked once; integer tag `t_switch` jump tables; `.rodata` inline-byte comparisons). | Eliminates O(K) redundant unpacks and per-arm `_vm_alloc_bytes_copy`. |
| **9** | **Stream/List Fusion, Tail-Modulo-Cons (TMC) & Buffer DPS** | Fuses `map`/`fold`/`filter` pipelines; rewrites `f x :: map f xs` into O(1)-stack tail loops via destination pointer; transforms chained `a ++ b ++ c` into single-buffer Destination-Passing Style. | Eliminates intermediate lists, `list_rev`, and temp concat buffers. |
| **10** | **High-Level SSA E-Graph Rewriting (`core_egraph_opt` v2)** | Runs algebraic, strength-reduction, division-by-constant magic-multiply, bit-twiddling, and constant-folding rewrites on **typed SSA MIR** (scalable per-function e-class budget, replacing the 96-class post-erasure combinator e-graph). | Recovers LLVM-class arithmetic identities (`n / 10`, `n % 2`, shift/mask idioms). |
| **11** | **5-Tier Ownership, Escape, Region & Perceus/FBIP Pass (`core_mir_mem`)** | Runs interprocedural escape + lifetime + borrow inference; assigns `AllocStrategy` (Tier 1→5); inserts `i_region_enter/exit`, `i_dup`, `i_drop`, `i_drop_reuse`, and `i_safepoint` (only where Tier 5 allocates). | Eliminates 80–95% of heap allocs; turns 2,116 `acc ++ seg` sites into O(N). |
| **12** | **Certificate Generation & Trusted Replay** | Emits `ModeCert`, `LayoutCert`, and `MemoryCert`; replays trusted checkers; demotes any unverified site to safe baseline (Mode A / `TVal` / Tier 5 GC). | Enforces proof-carrying soundness invariant. |
| **13** | **SSA Loop Opts (LICM, GVN/CSE, IV & Range BCE)** | Hoists loop-invariant loads (`buf.ptr`, `buf.len`, globals); deduplicates expressions; proves `0 <= i < len` to flip `i_buf_at` `checked_bool = false`. | Collapses `bytes.at` from 15 insns to 1 `movzbl`; removes loop-invariant reloads. |
| **14** | **Linear-Scan Register Allocator + Branch/Flag Fusion (`core_x64_backend`)** | Allocates live ranges across all 14–15 GPRs + XMM; coalesces block-param phis; fuses `i_cmp` + `t_br` directly into `cmp + jcc`; emits compact PC-indexed stack maps. | Cuts `sum_top`/`collatz` from 19 mem ops/iter to 0; 15-insn `if` → 2 insns. |
| **15** | **Compact `core_asm` + Split-Segment `core_elf`** | Peephole & encoding selection (`disp8`/`disp0`, `0x83 imm8`, `xor r32,r32`, `mov r32,imm32`, `LEA`, `CMOVcc`, `rel8` relaxation, multi-byte NOP `x_align_code`, SSE2/AVX2/BMI2); emits `PF_R|PF_X` `.text` + `PF_R` `.rodata` + `PF_R|PF_W` `.data/.bss`. | 40–60% smaller code, clean W^X security, hardware `f64`/SIMD throughput. |

### 6.2 Concrete Before/After Codegen Comparison

**Example 1 — Tail-Recursive Sum Loop (`if n <= 0 then acc else sum_top (n - 1) (acc + n)`):**

- **Legacy `core_aot_x64`:** 36 dynamic instructions, 19 memory/stack ops, 174
  bytes per iteration, 100M-step fuel cliff, `_vm_alloc_int` on return.
- **New MIR + `core_x64_backend` (Phase 1+):** 4 instructions, 0 memory ops, 12
  bytes per iteration, unbounded iterations, unboxed `rax` return:

```asm
; Params: rdi = n (rep_i64), rsi = acc (rep_i64) -> returns rax (rep_i64)
sum_top:
  mov    rax, rsi          ; acc -> rax
  test   rdi, rdi
  jle    .done
.loop:
  add    rax, rdi          ; acc += n
  dec    rdi               ; n -= 1 (sets ZF!)
  jne    .loop             ; 2-byte rel8!
.done:
  ret
```

**Example 2 — Byte Hashing Loop (`fnv1a`: `bytes.at buf i` over `0 <= i < len`):**

- **Legacy `core_aot_x64`:** 15 instructions per byte (reloading `b_buf`,
  `b_off`, `b_len` every iteration + safepoint check in 0-alloc loop).
- **New MIR + LICM + IV BCE + `core_x64_backend`:** 5 instructions per byte, 1
  `movzx` load, 0 bounds checks inside loop, 0 safepoints:

```asm
; rdi = buf.ptr (hoisted), rsi = buf.len (hoisted), rdx = idx, rax = hash, r8 = FNV_PRIME
.loop:
  movzx  ecx, byte ptr [rdi + rdx]   ; BCE proved 0 <= idx < len
  xor    rax, rcx
  imul   rax, r8
  inc    rdx
  cmp    rdx, rsi
  jb     .loop
```

---

## 7. Phased Migration Plan (Phase 0 → Phase 3) & Verification Gates

Every phase preserves green `./bootstrap` (deterministic fixed-point
`cmp seed/tcvm first && cmp first second`) and the full `./test` suite
(`test-aot`, `test-aot-proofs`, `test-memory-proofs`, `test-memory-strategy`,
`test-typing-proofs`, `test-gc`, `test-stdlib`, `test-intensional-port`).

### Phase 0: High-ROI Surgical Quick Wins (Legacy Stabilizer — Days)

**Deliverables (minimal surgical edits before MIR cutover):**
- Multi-file source closure in `bin/tuna` / `core_module_graph` so `tuna build --aot`
  compiles imported stdlib packages (retiring single-file blindness and the
  `awk` merge hack).
- Fix `#bot` return-type lattice initialization and remove the 80-def cap in
  `packages/core_aot_x64/aot_x64.tuna`.
- Zero-alloc `.rodata` inline-byte comparisons for `p_str` / `p_rose` patterns.
- Skip `_aot_call_depth` RMW in pure/non-allocating functions, skip safepoints
  in 0-alloc loops, and remove the silent 100M-step fuel abort in non-actor
  standalone builds.
- Add compact encodings (`disp8`/`disp0`, `0x83 imm8`, `xor r32,r32`, `LEA`,
  `CMOVcc`, `rel8`, multi-byte NOP `x_align_code`) to `packages/core_asm/asm.tuna`
  and split `RX` / `RW` `PT_LOAD` segments in `packages/core_elf/elf.tuna`.

**Phase 0 Exit Gates:**
- `core/crypto` (`x25519_base`) imported build drops from `531 ms` to **< 15 ms** (>= 35x).
- `core/json` imported build beats VM (eliminating the 119.4 ms regression).
- `collatz(800k)` completes linearly in native code (no 100M-step cliff).
- `readelf -l` on emitted ELFs shows zero `RWE` segments; `./bootstrap` and
  `./test` pass 100%.

### Phase 1: Whole-Program Typed SSA MIR + Register Allocator + PC Stack Maps (Weeks)

**Deliverables:**
- New pure-Tuna packages: `core_mir`, `core_mir_opt`, `core_x64_backend`.
- Extended HM typing (`core_typing_kernel` + `ty_tuple`, closed `ty_sum`,
  `i64`, `bytes`) wired into MIR lowering.
- Inlining, full closure conversion (`e_fn` + HOFs), contification, Maranget
  decision trees, LICM/GVN/IV-BCE, linear-scan regalloc + branch/flag fusion.
- PC-indexed `.rodata.stackmaps` + live-root filtering + 3-insn bump alloc fast
  path (retiring `_aot_call_depth` and the depth-2 GC lockout).
- Legacy `core_aot_x64` kept behind `--aot-legacy` until Phase 1 passes full
  differential equivalence on all test suites, then retired.

**Phase 1 Exit Gates:**
- **Compute perf vs GCC `-O3`:** B1 Collatz $\le 1.3\times$, B2 `fib(36)`
  $\le 1.3\times$, B4 FNV-1a $\le 1.2\times$.
- **Coverage:** 100% of `core/crypto`, `core/json`, `core/deflate`, and
  `core_compiler` compile natively with **zero `-2` VM fallbacks**.
- **GC correctness:** B3 Binary Tree (`d=18`) triggers minor GC cleanly at any
  call depth (RSS drops from 76.5 MB to **< 12 MB**, kernel page-fault time < 5%);
  `TCVM_GC_STRESS=1 ./test-gc` and `./test-aot` pass 100%.
- **Self-hosting:** `./bootstrap` reaches bit-for-bit fixed point with MIR backend.

### Phase 2: 5-Tier Memory Model, `TaggedVal`, Flat Layouts & Perceus/FBIP (Weeks–Months)

**Deliverables:**
- 64-bit `TaggedVal` (`i62`, 0–7B inline small-bytes, `.rodata` slices, 8B
  headered heap pointers).
- HM monomorphization + worker/wrapper tuple flattening + multi-reg returns.
- `FlatStruct` closed records, `TaggedUnion` closed rose ADTs, contiguous
  unboxed `FlatBuf` / `SliceView` vectors.
- `core_mir_mem` implementing Tiers 1–5: general SSA escape/lifetime/`sret`
  analysis, lexical regions (subsuming syntactic `core_memory_cert` AST plans
  while retaining the trusted-checker architecture), and Perceus/FBIP borrow
  inference + `rc == 1` in-place mutation for records, trees, and growable byte
  buffers.
- Stream/list fusion, TMC, and buffer DPS.
- `core_layout_cert` + `examples/layout_cert_obligations.tpf` + extended
  `examples/memory_interface_obligations.tpf` (adding Tier-4 RC/FBIP laws).

**Phase 2 Exit Gates:**
- **Memory & allocation perf:** B3 Binary Tree (`d=18`) beats C `malloc`
  (< 40 ms, within 1.5x of C arena); `core/deflate` & `core/json` match C `-O3`
  within **1.5–2.0x**; Curve25519 `fe` limbs pack into flat 80B arrays (zero
  linked-fork overhead).
- **O(N^2) prefix-copy elimination:** benchmark suite drawn from
  `benchmarks/memory/growth.tsv` verifies linear O(N) time and O(N) total bytes
  allocated on `acc ++ seg` and `splice_byte` loops.
- **Proof gates:** `./test-memory-proofs`, `./test-memory-strategy`, and new
  `./test-layout-proofs` pass with **0 open obligations**; randomized
  differential tests confirm bit-identical outputs across Tier 1–4 vs forced
  Tier 5 GC (`--force-gc`).

### Phase 3: Dual-Mode Execution (`Mode A` / `Mode B`), Auto-Promotion & SIMD/E-Graph (Months)

**Deliverables:**
- Modularize `packages/core_tcvm_rim_x64/tcvm_rim_x64.tuna` into linkable slices
  (`rt_min`, `rt_gc`, `rt_fs`, `rt_net`, `rt_beam`, `rt_intensional`, `rt_vm_step`).
- Implement `core_mode_cert` + `examples/mode_cert_obligations.tpf` and automatic
  Tier 0/1/2 promotion (`tuna build`, `--native`/`--release`, `--intensional`,
  `--explain-mode`).
- Implement Mode A 64-byte pre-entry info tables, `.rodata.intensional` lazy
  TPK3 slices, cold `reify_T`/`hash_T`/`eq_T`, and on-demand `tree.step`.
- Add SSE2/AVX2 (hardware `f64`, vectorized byte scan/compare/copy) and BMI2 to
  `core_asm` + `core_x64_backend`.
- Move `core_egraph_opt` upstream onto typed SSA MIR with scalable budgets.
- Complete unified nursery / Immix old-gen for Tier 5 fallback.

**Phase 3 Exit Gates:**
- **Mode B standalone ELFs:** Pure/CLI/FS binaries measure **10–30 KiB** on disk,
  B0 startup **< 0.25 ms**, zero TPK3/VM symbols in `nm`/`objdump`.
- **Mode A intensional parity:** 100% of `./test-inspect`,
  `./test-intensional-port`, `core_audit`, `tree.hash`, and `tree.step` pass on
  Mode A binaries; `tree.hash(f)` executes in O(1) (< 50 ns) with zero TPK3
  hydration; hot-path throughput stays within **1.1x** of Mode B.
- **Differential equivalence:** For every program in the test suite that passes
  `core_mode_cert`, `eval(Mode B) == eval(Mode A) == eval(canonical VM)`
  bit-for-bit.
- **Proof & bootstrap gates:** All `.tpf` registries (GC, memory interface,
  memory certificates, layout certificates, mode certificates, numeric, typing)
  report **0 open obligations**, and `./bootstrap` compiles the entire new
  toolchain to a deterministic pure-Tuna fixed point.

### Transition Strategy for Legacy Components

| Legacy Component | Phase 0–1 Status | Phase 2–3 Disposition |
|---|---|---|
| `packages/core_aot_x64/aot_x64.tuna` | Maintained & patched in Phase 0; shadowed by `core_x64_backend` in Phase 1 | Retired once `core_x64_backend` passes 100% of `./test-aot*` and `./bootstrap` |
| `packages/core_memory_cert/cert.tuna` | Active for legacy AOT; its trusted-checker pattern is mirrored into MIR | Upgraded from syntactic AST plans to MIR-level `core_memory_cert` (covering Tiers 1–4) |
| `packages/core_tcvm_jets_x64` & `core_tcvm_aot_jets_x64` | Frozen (**zero new jets added**) | Removed from Mode B entirely; retained only if needed by legacy interpreter |
| `packages/core_tcvm_rim_x64/tcvm_rim_x64.tuna` | Unchanged for seed VM compatibility | Split into modular `rt_*` slices; `rim` composes all slices for the `tcvm` driver |
| `bin/tuna` `awk` source merger | Replaced in Phase 0 by `core_module_graph` | Deleted |

---

## 8. Shipped Implementation Status (Pure-Tuna Mode B + Agentic Tooling)

The core Mode B pipeline and opt-in dual-mode CLI contract are live in pure Tuna
(zero host compilers, zero new VM jets):

- **Pure-Tuna SSA MIR & Optimizer** (`packages/core_mir/mir.tuna`,
  `packages/core_mir_opt/mir_opt.tuna`): multi-module `"MIR1"` lazy lowering +
  reachability tree-shaking, records/`.field`, rose trees, `when` guards, `cond`,
  `let?`, closures & partial application, Loop-Carried Tuple Scalar Replacement
  (`opt_loop_sroa_fn`), IV bounds-check elimination, Tier-3 loop bump-regions,
  Tier-4 static single-block FBIP reuse (`i_reuse_fork`), trivial jump-block
  merging, and DCE using O(log V) bit-trie maps.
- **Register-Allocating x86-64 Backend** (`packages/core_x64_backend/x64_backend.tuna`,
  `packages/core_x64_backend/cli.tuna`): linear-scan register allocation,
  unlimited (>6) stack argument passing, stripped `W^X` static ELFs, demand-paged
  O(N) persistent monotonic byte buffers (`_rt_bytes_concat`/`_rt_bytes_repeat`),
  direct Linux syscalls (`cli.*`, `host.env_get`), and static `--explain-mode`
  reporting.
- **Opt-In Mode B CLI (`bin/tuna`):** `tuna build` defaults to inspectable Mode A;
  `tuna build --native` (alias `--release`), `tuna run --native`, and
  `tuna build --explain-mode` invoke cached `bin/.cache/tuna-mir-cc`.
- **Verified Mode B Benchmark Speedups (vs canonical VM, zero jets):**
  - `core/deflate` 54 KB gzip round-trip: **1,976×** (2.60 ms)
  - `core/crypto` 50× X25519: **486×** (52.7 ms)
  - `core/json` 1,000× parse + serialize: **249×** (8.1 ms)
  - `core/source_check_parse` on 5,500-line `aot_x64.tuna`: **136×** (17.16 ms)
  - `core/hash` CRC32: **171 MB/s**; 100K sequential `++` concats: **1.25 ms**
- **Verification Suites:** `./test-mir` (Mode B compiler parity, W^X, syscalls,
  RFC 7748 X25519, JSON Unicode, `--explain-mode`), `./test-agentic` (`core/agentic`,
  `slice`, `caps --diff --strict`, `budget`, `holes`, `equiv`, `capsule`,
  hash-cached incremental `check`/`test`), and `./test` (full regression suite).
