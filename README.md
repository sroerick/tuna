# Tuna

[![Platform: Linux x86-64](https://img.shields.io/badge/platform-linux%20x86__64-0ea5e9?style=flat-square)](#install)
[![Self-Hosted](https://img.shields.io/badge/compiler-self--hosted-10b981?style=flat-square)](#compiler)
[![License: Source-Available](https://img.shields.io/badge/license-Source--Available%20(No%20AI%20Training)-f59e0b?style=flat-square)](LICENSE)

Tuna is a pure functional programming language built on **Barry Jay’s Tree Calculus** rather than Lambda Calculus — an ML that is also secretly a Lisp, compiling through Trees to standalone static Linux x86-64 executables with BEAM-style actors, built-in formal proofs, intensional performance analysis, and first-class continuations.

> Looking for the live web OS & agent habitat built on Tuna? See **[Pricklypear OS](https://github.com/sroerick/pricklypear)**.

## Install

Currently targets **Linux x86-64** (zero runtime dependencies — `tcvm` is a ~293 KB static ELF).

```sh
curl -fsSL https://raw.githubusercontent.com/sroerick/tuna/main/install.sh | sh
```

Or download a release tarball directly from [GitHub Releases](https://github.com/sroerick/tuna/releases):

```sh
tar -xzf tuna-v0.3.0-linux-x86_64.tar.gz
cd tuna
./bin/tuna build examples/hello.tuna ./hello && ./hello world
./bin/tuna prove examples/core_laws.tpf
./bin/tuna perf examples/hello.tuna
```

## Architecture

```mermaid
flowchart LR
  SRC[".tuna source<br/>(ML or Lisp syntax)"] --> COMP["Self-hosted Compiler<br/>(core/compiler)"]
  COMP --> TPACK[".tpack bundle<br/>(content-addressed Tree Calculus DAG)"]
  TPACK --> VM["tcvm (293 KB static ELF)<br/>BEAM actors · tree.step · CAS store"]
  TPACK --> AOT["tuna build [--native | --aot]<br/>Mode A (inspectable) · Mode B (--native x86-64)"]
  TPACK --> TOOLS["Intensional & Agentic Tools<br/>prove · check · perf · audit · opt · slice · caps · budget · holes · equiv · capsule"]
```

## Tree Calculus

Tuna is a pure functional programming language built on Tree Calculus rather
than Lambda Calculus. It is an ML, but it is also secretly a Lisp, and code can
be written in either syntax. We use Triage Calculus, with rules suggested by
Johannes Bader, as the basis for computation.

Both surfaces compile to the same Tree Calculus: a `.tuna` source file whose
first form after comments starts with `(` is read as Lisp S-expressions and
lowered to the ML surface before lexing. The choice is per file, and both
styles can be mixed across a package graph:

```tuna
(import "core/std" (bytes_trim))
(export def main (name) (++ "hello, " (bytes_trim name)))
```


## Compiler & Execution Modes

The compiler is self-hosted. Currently, it is only available for Linux. Its
runtime uses a BEAM-style architecture for concurrency. Programs are first
compiled to Trees, and secondarily compiled to x86-64 Assembly code. x86-64 is
currently the only compilation target.

Tuna provides two explicit compilation modes so you never have to trade away
debuggability silently:

- **Mode A (default — `tuna build`):** Full intensionality. Compiled binaries
  retain live Tree Calculus inspectability (`tree.step`, `core/step`
  continuations, `core/audit`, and replayable `.tcapsule` bug capsules).
- **Mode B (opt-in — `tuna build --native` or `--release`):** Pure-Tuna SSA MIR
  register-allocating x86-64 compiler (`core/mir`, `core/mir_opt`,
  `core/x64_backend`) emitting stripped static `W^X` ELF binaries with zero VM
  jets. Includes Loop-Carried Tuple Scalar Replacement (Loop SROA), IV bounds
  check elimination, static single-block FBIP reuse, demand-paged O(N)
  persistent monotonic byte buffers, and direct Linux syscalls (`cli.*`,
  `host.env_get`). Use `tuna build --explain-mode` to inspect static Mode B
  eligibility before building. See [`COMPILER_ARCHITECTURE.md`](COMPILER_ARCHITECTURE.md)
  for full compiler internals.

```sh
./bin/tuna build examples/hello.tuna ./hello             # Mode A: inspectable default
./bin/tuna build --native examples/hello.tuna ./hello    # Mode B: opt-in native x86-64
./bin/tuna build --explain-mode examples/hello.tuna      # static Mode B eligibility report
./bin/tuna run --native examples/hello.tuna -- world     # build & run directly in Mode B
```

**Implementation note:** The BEAM-style actor scheduler is part of the runtime.
The SDK’s bootstrap starts from pinned seed artifacts and checks successive
native rebuilds for byte equality; this qualifies how the self-hosted compiler
is bootstrapped, rather than whether it is self-hosted.

## The Perfer

Tuna features a perfer — this is like a linter for performance. You can run
`tuna perf` on a file and it will return performance analytics on functions.
It supports Big-O notation. x86 machine code is still intensional, and can be
inspected like a regular tree. You can use it like so:

```sh
./bin/tuna perf examples/hello.tuna
./bin/tuna perf --big-o examples/hello.tuna
./bin/tuna inspect hello.tpack
```

For the bundled greeting example, `tuna perf` reports one definition and
attributes a linear estimate to `bytes_trim`:

```text
$ ./bin/tuna perf examples/hello.tuna
summary defs=1 loc=9/6 ast=28 exports=1 accepts=1 findings=0 high=0 warn=0 big_o=O(1):0,O(logN):0,O(N):1,O(NlogN):0,O(N^2):0,O(N^3+):0,O(2^N):0,O(?):0
  big-o main : O(N)  -- calls O(N) bytes_trim
```

## Typing

Tuna uses Hindley–Milner typing. Types are inferred, and checking is available
per file or package graph with `./bin/tuna check`; it is optional rather than
a mandatory compiler gate. As an inherent property of Tree Calculus, types are
simply Tuna functions.

## Inspectability

Tuna functions can be paused, branched, and altered, delivering concurrent
results. This is useful for debugging and inspectability.

The VM's `tree.step` primitive runs a computation for a fuel budget and returns
either a normal value or the paused VM state as an ordinary rose tree. A paused
state can be inspected, resumed, copied, or rewritten. [`examples/inspect.tuna`](examples/inspect.tuna)
pauses a function at a pending host operation, then branches the same paused
state with two different values:

```tuna
def guest _ = prim("host.now_ns", <>) + 1

def deliver v state =
  match state with
  | <"vm" | "pending", _, _, stack, dirty> ->
      <"vm" | "deliver", v, <>, stack, dirty>
  | _ -> state

def finish state =
  match prim("tree.step", 1000, state) with
  | <"vm" | "normal", v, _, _, _> -> prim("int.to_bytes", v)
  | <"vm" | mode, _, _, _, _> -> "stopped: " ++ mode
  | _ -> "invalid state"

export def main _ =
  let paused = prim("tree.step", 100, <"vm" | "run", guest, <>, <>, <>>) in
  finish (deliver 41 paused) ++ " / " ++ finish (deliver 99 paused)
```

```sh
./bin/tuna build examples/inspect.tuna ./inspect
./inspect
# 42 / 100
```

The runtime also provides BEAM-style actors (`actor.spawn`, `actor.send`,
`actor.recv`) with fuel-sliced preemptive scheduling.

## Proofs

Tuna has a proof engine built in. Statements about the compiler and memory
management are formally provable. Proofs are just Tuna functions.

Bundled examples prove the Tree Calculus core laws (`examples/core_laws.tpf`),
the AOT lowering laws (`examples/aot_laws.tpf`), named AOT helper obligations
(`examples/aot_obligations.tpf`), typing-kernel model obligations
(`examples/typing_obligations.tpf`), memory/GC tree-model obligations
(`examples/memory_obligations.tpf`), numeric/boolean/slice-preparation
obligations (`examples/numeric_obligations.tpf`), and free-list allocator
invariants (`examples/allocator_laws.tpf`). Proof scripts use `.tpf` syntax and are checked
into proof objects by the native kernel. `examples/aot_obligations.tsv`,
`examples/typing_obligations.tsv`,
`examples/memory_obligations.tsv`, and
`examples/numeric_obligations.tsv` map rules to theorem names and record
still-open obligations; `tuna build --aot` verifies the AOT proof scripts before
compiling.

`.tpf` supports macro-style `(def name expr)`, function definitions
`(defn name (params...) body)` / `(defn rec name (params...) body)`,
structural `match` over `leaf` / `stem` / `fork` arms, and
`(using (lemma ...) tactic)` to use previously proved theorem equations as
kernel-checked rewrite rules during `reduce`. Definitions elaborate to named
function symbols and match expressions; the proof kernel checks unfolding with
explicit `delta`, `match_reduce`, `cong_match`, and binder-free `cong_match_branches` rules against the script's
definition table, so recursive definitions reduce directly under structural
induction without a trusted evaluator.

For example, a recursive identity map such as
`(defn rec map-id (x) (match x (leaf leaf) (stem a (stem (map-id a))) (fork l r (fork (map-id l) (map-id r)))))`
can be proved equal to `x` by `(ind x (a l r) (reduce) (reduce) (reduce))`.
Proved unfold lemmas and `(using ...)` remain available when a proof needs
explicit rewrite equations. `(cases v (a l r) tactic)` and
`(ind v (a l r) tactic)` repeat a single tactic across all three branches;
the four-argument form supplies distinct leaf/stem/fork tactics. Kernel
rejections include the failing rule or subgoal path and the rendered goal
(for example `kernel_rejected_proof: cases: branch variables must be fresh`).
Match-branch congruence is intentionally restricted to
branches whose bound variables do not occur in their bodies, keeping the rule
capture-safe.

## Memory

Tuna programs do not allocate or free memory directly: every value is an
immutable tree in the VM heap, with integers and bytes in side arenas. A
tracing Cheney two-space collector reclaims unreachable trees and preserves
shared subtrees. The runtime selects an internal collection mode (space
release, space reuse, or nursery) for its workload; these policies are not
exposed as a user-facing memory API.

The long-term design goal is an adaptive memory strategy: tracing GC remains
the universal fallback, while escape/lifetime/sharing analyses can promote
allocations to stack, region/arena, reference-counted, or unboxed
representations when provably safe — without requiring a mandatory borrow
checker or user-facing lifetime annotations. Dynamic policy changes operate
only among proven-safe strategies with GC fallback. See
[`MEMORY_SPEC.md`](MEMORY_SPEC.md) for the semantic contract, strategy taxonomy,
current proof status, open obligations, and roadmap; the first implemented
specialized strategy is described in [`MEMORY_STRATEGY.md`](MEMORY_STRATEGY.md).

Use `tuna perf --memory` for static allocation and copying analysis (see
above). `examples/allocator_laws.tpf` proves free-list allocator invariants in
the proof kernel, while `examples/memory_obligations.tpf` records the current
heap/GC model obligations, `examples/memory_interface_obligations.tpf` records
the strategy-neutral interface, `examples/memory_strategy_obligations.tpf`
records the inferred region/stack strategy with GC fallback, and
`examples/memory_certificate_obligations.tpf` records the proof-carrying
certificate checker laws for Roadmap Step 4, and
`examples/memory_scalar_obligations.tpf` records the scalar-replacement /
unboxed immediate-leaf fast-path laws for Roadmap Step 5.

For testing the collector, the runtime reads three environment variables:
`TCVM_GC_MODE=0|1|2` selects release, space-reuse, or nursery mode for newly
created VMs; `TCVM_GC_STATS=1` writes one line per collection to stderr
(`gc mode=<m> full=<n> minor=<n> top=<n> cap=<n>`); and `TCVM_GC_STRESS=1`
forces a collection at the next allocation or loop safepoint.

## First Class Trees

Tuna values and compiled programs can be represented and inspected as trees.
Tree forms include binary trees and tagged rose trees, and Tuna supports
pattern matching over them. See [TUNA_STYLE.md](TUNA_STYLE.md) for examples.

## Getting started

The native SDK includes the Tuna compiler, `tcvm`, core libraries, and tools
for building, packaging, checking, proving, inspecting, and analyzing Tuna
programs. It currently targets Linux x86-64. Keep the directory together and
invoke the bundled launcher, which requires Bash and GNU coreutils.

```sh
./bin/tuna build examples/hello.tuna ./hello
./bin/tuna build --native examples/hello.tuna ./hello-fast
./hello world
./bin/tuna pack app/hello examples/hello.tuna hello.tpack
./bin/tuna verify hello.tpack
./bin/tuna test [--changed] examples/hello.tuna
./bin/tuna prove examples/core_laws.tpf
./bin/tuna check examples/hello.tuna
./bin/tuna inspect hello.tpack
./bin/tuna audit --pure hello.tpack
./bin/tuna opt hello.tpack hello.opt.tpack
./bin/tuna perf examples/hello.tuna
./bin/tuna slice packages/core_crypto/crypto.tuna x25519_base
./bin/tuna caps packages/core_cli/cli.tuna
./bin/tuna budget --strict path/to/file.tuna
./bin/tuna holes path/to/project
./bin/tuna equiv old.tuna new.tuna my_fn
./bin/tuna capsule capture buggy.tuna my_fn 42 bug.tcapsule
./bin/tuna capsule patch --distill bug.tcapsule fixed.tuna
./test
```

The entry point for a build is `main`, and the output executable runs
independently. Pass additional dependency `.tpack` files after the output path
when building or packing projects. Installed Tuna commands may use a different
compiler.

## Manual

## Filesystem stdlib

`core/path` (`caps []`) provides pure POSIX path split/normalize/join,
dirname/basename/extension, validation (NUL, overlong, trailing slash) and a
lexical root-containment helper. `core/fs` (`caps [fs]`) wraps the minimal
host primitive slice `fs.open`, `fs.close`, `fs.read`, `fs.write`, `fs.stat`,
`fs.fstat`, `fs.list`, `fs.mkdir`, `fs.rmdir`, `fs.unlink`, `fs.rename`,
`fs.truncate`, and `fs.sync`, plus high-level helpers such as
`fs_read_file_range`, bounded `fs_read_file`, `fs_write_file_atomic`,
`fs_mkdir_p`, `fs_remove_tree`, `fs_copy_file`, and `fs_mkstemp`.

Filesystem effects use a dedicated handle table (separate from TCP fds),
`pread64`/`pwrite64` offsets with a 64 MiB per-call cap, and return normal OS
failures as `<"err" | code>` values (for example `<"err" | "enoent">`) rather
than rim actor crashes. Setting `TCVM_FS_ROOT=/some/dir` confines path-based
operations beneath that root with Linux `openat2` (`RESOLVE_IN_ROOT` +
`RESOLVE_NO_MAGICLINKS`). Run `./test-fs` for the path/fs regression suite.

## Local byte slices in AOT builds

`./bin/tuna build --aot source.tuna ./program` can compare a temporary
slice directly with a literal. For example, `bytes_slice grid pos 5 == "10101"`
reads the five bytes from the original grid. It needs neither a new slice
descriptor nor a heap copy of the literal. The grid may be shared.

This rule applies to a variable sliced by `core/std.bytes_slice` (including
aliases) or `prim("bytes.slice", ...)`, immediately followed by `==` or `!=`
with a nonempty string literal. The requested width must be a numeric
literal equal to the string length. Returning the slice, binding it for later
use, or passing a dynamic width keeps the ordinary allocation path.

The native comparison clamps negative starts to zero. For width `w > 0`
and base length `n`, a start above `n - w` produces a shorter slice and
therefore cannot match. Checking this before computing an address also
avoids overflow for very large offsets. No pointer into the byte arena
survives the comparison. Regression tests cover this specific rule.
General ownership analysis and machine-checked proofs remain open work.

Run `./test-aot-slices` to check the emitted calls and compare the native
results with the VM. The AOT package and parser are part of `native.manifest`
and rebuilt by `./bootstrap`.

## Verify formal proofs

```bash
./bin/tuna prove examples/core_laws.tpf
./bin/tuna prove examples/aot_laws.tpf
./bin/tuna prove examples/allocator_laws.tpf
./bin/tuna prove examples/aot_obligations.tpf
./bin/tuna prove examples/typing_obligations.tpf
```

Runs `core/tpf.verify_tpf` and `core/proof_kernel` natively (zero OCaml/Rocq), printing `QED <theorem>` for each proved theorem and failing with exit code 1 and the failing theorem/diagnostic on rejection. Parse failures include a `line L, col C` location, and `normal_forms_differ` errors print both reduced normal forms for debugging.

When changing the proof stack (`core/proof_kernel`, `core/prover`, or `core/tpf`), run `./bin/tuna repack-core` to rebuild those bundles in dependency order, refresh `libraries/bundles.order`, and drop stale proof-tool caches. Cached tools also rebuild automatically when any library bundle they depend on is newer.

## Check a source file or project

```bash
./bin/tuna check examples/hello.tuna
./bin/tuna check --no-cache examples/hello.tuna
./bin/tuna check path/to/tuna.manifest
./bin/tuna check path/to/repo_dir
./bin/tuna test [--changed] [--no-cache] [DIR | tuna.manifest | FILE.tuna]
```

The native Hindley-Milner checker prints inferred types by definition and reports type errors with file/package and definition context. It supports single `.tuna` files, `tuna.manifest` package graphs, and package directories, including lists, `::`, records and `.field` access, binary/rose trees, general `match` with `when` guards and §3.9 arm columns, `let` destructuring, `let?`, forward `spec` references, `core/*` stdlib imports, common primitives, and large files (> 128 KB). Built helper binaries and content-addressed check/test results are cached under `bin/.cache/` (`check_v1/` and `test_v1/`) for instant incremental feedback; pass `--no-cache` to force re-execution, or `--changed` to `tuna test` to verify only git-modified packages.

## Static intensional performance analysis (`tuna perf`)

```bash
./bin/tuna perf examples/hello.tuna
./bin/tuna perf --big-o examples/hello.tuna
./bin/tuna perf hello.tpack
./bin/tuna perf --strict path/to/repo_dir
```

Runs `core/perf` natively (zero OCaml) to diagnose source-level blowup anti-patterns with exact `file:line` (`EQ-PYRAMID`, `MATCH-PYRAMID`, `QUAD-APPEND`, `QUAD-CONCAT`, `WIDE-RECORD`, `HOT-KV-LOOP`, `GUARD-SPINE`, `GIANT-LITERAL`, `S-COMB-ARITY`, `BIG-O`), symbolic Big-O complexity classes (`O(1)`, `O(log N)`, `O(N)`, `O(N log N)`, `O(N^2)`, `O(N^3+)`, `O(2^N)`, `O(?)`), and compiled `.tpack` Merkle DAG metrics (DAG mass, expanded tree duplication ratio, depth, S-combinator %, triage counts). Pass `--big-o` to print per-definition complexity attributions, and `--strict` to exit non-zero on `HIGH` findings or compiled blowups.

### Find potential allocations and repeated copying

```sh
./bin/tuna perf --memory examples/hello.tuna
./bin/tuna perf --memory --strict path/to/package
./bin/tuna perf --memory --big-o path/to/tuna.manifest
```

`--memory` reports static sites in parsed definition bodies. Each source
has a header, a row for each definition with tracked operations, and a
summary. A site in a loop counts once regardless of the number of iterations.
Patterns, comments and acceptance specs are excluded. The parser expands
alternative patterns into separate arms, so shared arm bodies can count
more than once. The report does not measure runtime allocations, retained
bytes, GC activity, stack lifetime or unique ownership.

| Column | What one site represents |
| --- | --- |
| `candidate` | A slice expression matching the direct AOT comparison rule above. The enclosing function must also qualify for AOT compilation. |
| `slice` | Another full call to `bytes_slice` or `prim("bytes.slice", ...)`. A slice can share its backing store. |
| `concat` | Byte concatenation with `++` or `prim("bytes.concat", ...)`. |
| `append` | A full `list_append` call. Its first list can be copied. |
| `update` | A full `kv_set` call that can rebuild part of a record. |
| `list` | A cons expression or nonempty list literal. |
| `record` | A nonempty record literal. |
| `tree` | A stem, fork or tagged tree expression. |
| `growth` | A subset of concat and append sites that feed a parameter back into its own position in a recursive call. |

For example, `go rest (acc ++ chunk)` can recopy all prior chunks on
each iteration. `[HIGH COPY-GROWTH]` flags this shape for review. Check
whether the accumulator grows with the input. Benchmark collecting chunks
in reverse and joining once, or consing list items and reversing once.
Bounded loops and doubling algorithms can be efficient despite this flag.

The pass follows `core/std` imports and aliases. It recognizes direct
calls, including local recursion, and does not trace through wrappers or
temporary variables. Untracked operations can still allocate. Use
`--strict` to fail on `COPY-GROWTH`. Adding `--big-o` also runs the
ordinary source analyzer and includes its high findings in strict mode.
Memory analysis skips bundled artifacts in directories and requires
source when invoked on a single input.

## Intensional auditing, continuations, and superoptimization

```bash
./bin/tuna audit hello.tpack
./bin/tuna audit --pure hello.tpack
./bin/tuna opt hello.tpack
./bin/tuna opt hello.tpack hello.opt.tpack
./bin/tuna opt --evolve hello.tpack hello.evolved.tpack
./bin/tuna prove examples/superopt_laws.tpf
./test-intensional-port
```

Four pure-Tuna (`caps []`) stdlib packages expose Tree Calculus intensionality
both programmatically and via `bin/tuna`:

- **`core/step`** (`packages/core_step/step.tuna`): portable continuations over
  `tree.step` (`step_init`, `step_once`, `step_deliver`, `step_patch_run`,
  `trace_checkpoints`, `rewind_checkpoint`, `multiverse_fork`, `with_handler`,
  `measure_steps`).
- **`core/audit`** (`packages/core_audit/audit.tuna`, CLI `tuna audit`): live
  DAG-deduplicated auditing of any compiled Tuna function value for `[TOTAL]` vs
  `[REC]`, pure vs. host capabilities, runtime admission gating (`admit_tree`),
  and derived OS sandbox manifests (`pledge`/`unveil`/`seccomp`/`landlock`).
- **`core/superopt`** (`packages/core_superopt/superopt.tuna`, CLI `tuna opt`):
  intensional-safe (`SafeCong`) combinator rewriter and Motzkin peepholes with
  per-rewrite witness certificates (`superopt_with_cert`) and 31 kernel-checked
  soundness theorems in `examples/superopt_laws.tpf`.
- **`core/egraph_opt`** (`packages/core_egraph_opt/egraph_opt.tuna`, CLI
  `tuna opt --evolve`): pure-Tuna equality saturation (with B-associativity)
  and closed-loop `evolve_tree` combining `core/superopt`, `core/egraph_opt`,
  and `core/audit` purity/totality preservation.

## Agent-First Verification, Contracts, & Bug Capsules

Tuna ships a pure-Tuna (`caps []`) **`core/agentic`** standard library package
(`packages/core_agentic/agentic.tuna`) and matching CLI tools built for
high-trust human + AI-agent development workflows:

### `core/agentic` Standard Library (`caps []`)

- **Property-based testing with automatic shrinking:** `forall_int`,
  `forall_nat`, `forall_pair`, `forall_bytes`, `forall_list_int`, and
  `forall_ok` run boundary corpora plus deterministic PRNG trials and shrink
  any failing input to a minimal counterexample (preventing weak unit-test
  gaming inside `spec ... accept` blocks).
- **Inline checked contracts & first-class synthesis holes:** `require`,
  `ensure`, and `contract` enforce runtime preconditions/postconditions with
  structured `<"contract_err" | "requires"|"ensures", msg>` values;
  `synth_hole name { sig = ...; requires = ...; ensures = ... }` declares
  checked specification holes for targeted synthesis.
- **Zero-container proof-carrying sandboxing:** `run_sandboxed require_total max_size allowed_caps fuel fn_tree arg`
  statically gates untrusted functions via `core/audit.admit_tree` before
  running them with a strict fuel bound via `core/step`.
- **Speculative multiverse best-world search:** `fork_best fuel paused_state candidates score_fn`
  branches a paused `core/step` continuation across candidate values via
  `multiverse_fork` and selects the highest-scoring completed world.
- **Replayable bug capsules & equivalence:** `capsule_capture`,
  `capsule_rewind`, `capsule_test_patch`, `capsule_distill_int_spec`,
  `capsule_distill_str_spec`, `equiv_check_int`, and `equiv_check_str`.

### Agentic CLI Workflows

```bash
# 1. Semantic Context Slicing: extract only the minimal reachable defs, imports,
#    specs, capabilities, totality, allocation, and Mode B status for a symbol
./bin/tuna slice packages/core_crypto/crypto.tuna x25519_base

# 2. Transitive Capability Auditing & PR Capability Diffs (CI gate with --strict)
./bin/tuna caps path/to/file.tuna
./bin/tuna caps new.tuna --diff old.tuna --strict   # exits 1 on capability escalation

# 3. Compile-Time Resource & Termination Budgets
#    Declare @total, @pure, @zero_alloc, and/or @mode_b in a `spec` docstring:
./bin/tuna budget --strict path/to/file.tuna

# 4. Synthesis Hole Discovery (extracts `synth_hole` contracts + callers)
./bin/tuna holes path/to/file.tuna
./bin/tuna holes path/to/tuna.manifest

# 5. Semantic Equivalence Verification (Merkle hash -> differential shrinking -> superopt/e-graph proof)
./bin/tuna equiv old.tuna new.tuna my_fn
./bin/tuna equiv --str old.tuna new.tuna parse_tag

# 6. Replayable Bug Capsules (.tcapsule): capture, time-travel rewind, hot-patch & distill regression
./bin/tuna capsule capture buggy.tuna inc 42 bug.tcapsule
./bin/tuna capsule replay --rewind 0 bug.tcapsule
./bin/tuna capsule patch --distill bug.tcapsule fixed.tuna
# -> prints old vs patched outcome + auto-shrunk `accept "regression: ..." = ...` line
```

Run `./test-agentic` to verify `core/agentic` and all agentic CLI workflows,
and `./test-mir` to verify Mode B (`--native` / `--explain-mode`) compilation.

## Rebuild

Run ./bootstrap to reproduce this release from the pinned seed and packages/ sources. It takes several minutes. The script checks both compiler bundles for byte equality, builds the VM graph, emits two successive native executables, compares them to the seed, recompiles both compilers, rebuilds libraries and runs ./test. It stops on differences. Changing the compiler or VM requires reviewing and updating the seed separately.

The initial trusted inputs came from the existing native SDK executable and two compiled Tuna packages. Their earlier production history includes a host bootstrap. This is a seeded self-hosting build. Byte equality verifies reproducibility within that trust boundary. The release includes no host compiler. SEED.sha256 detects changes to the seed files relative to this copy.

See TUNA_STYLE.md for language syntax and LICENSE for distribution terms.

## Verify acceptance cases

Run `./bin/tcvm verify FILE.tpack` to check a bundle. The verifier reports each
case by name on stderr and continues after a failed case. Reports distinguish
assertion failures, fuel exhaustion, VM traps, stack overflow, and cases
skipped because they require host capabilities. A successful run keeps the
`ok NAME VERSION ROOT` summary on stdout.

The default budget is 50 million VM steps per case. Set `TCVM_VERIFY_FUEL` to
a positive integer when invoking `./bin/tcvm` directly to change the budget.
When a larger source package needs more compilation steps, set
`TCVM_SELFHOST_FUEL` for `./bin/tuna pack` or `./bin/tcvm pack`.
