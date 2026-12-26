---
name: tuna
description: Write, build, and test Tuna programs with the native TCVM SDK. Use for .tuna source, .tpack packages, tuna.manifest dependencies, typing, Tree Calculus proofs in .tpf files, and self-hosted TCVM builds.
---

# Native Tuna and TCVM

Use pure Tuna for compiler, typing, and proof logic. Use the native Linux x86-64 SDK at `$HOME/repomaxx/tuna-native` or the native SDK directory explicitly supplied by the user. Invoke tools by their SDK paths. Never use OCaml, OxCaml, OPAM, Dune, or a host compiler for this workflow. Never look for compiler substitutes on PATH, in caches, in other projects, or in earlier releases.

## Select the SDK

Run these checks in Bash before using the compiler. Keep the same SDK path for subsequent commands.

```bash
set -euo pipefail
sdk="$HOME/repomaxx/tuna-native"
(
  cd "$sdk"
  sha256sum -c SEED.sha256
  cmp seed/tcvm bin/tcvm
)
"$sdk/bin/tuna" verify "$sdk/seed/compiler.tpack"
"$sdk/bin/tuna" verify "$sdk/seed/compiler-package.tpack"
```

If a check fails, report the path and failing check. Resolve the native SDK issue before compiling. The launcher selects its sibling VM, supplies the pinned toolchain and bundled dependencies explicitly, and runs the VM with an empty environment.

Read `$sdk/TUNA_STYLE.md` before editing Tuna. Use it for language syntax and style. Follow the native commands below for builds and tests. Use `match` for branching, `--` for comments, and `export def` with `spec` and `accept` cases for public APIs. Declare `caps []` for pure code.

## Package and build

The launcher supports `pack`, `verify`, `prove`, `check`, `inspect`, `audit`, `opt`, `perf`, and `build`. Run this smoke test in a subshell to keep outputs temporary.

```bash
(
  set -euo pipefail
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  "$sdk/bin/tuna" pack app/hello "$sdk/examples/hello.tuna" "$work/hello.tpack"
  "$sdk/bin/tuna" verify "$work/hello.tpack"
  "$sdk/bin/tuna" build "$sdk/examples/hello.tuna" "$work/hello"
  [[ $("$work/hello" world) == "hello, world" ]]
)
```

For a project, substitute its source and requested output paths. Build expects an exported `main`. Both pack and build take extra dependency `.tpack` paths after the output. The launcher supplies core packages from `$sdk/libraries/bundles.order`.

Read `tuna.manifest` rows as `name version source comma-separated-deps-or-dash`. Pack local dependencies in order and pass their paths explicitly. The launcher assigns version `0.1.0`. To preserve another version, use the native VM directly with explicit paths for every required core and local dependency.

```bash
env -i "$sdk/bin/tcvm" pack --no-stdlib --toolchain "$sdk/seed" \
  --dep "$sdk/libraries/core_std.tpack" "$name" "$version" "$source" "$output"
```

## Check typing and formal proofs

Run `"$sdk/bin/tuna" check FILE.tuna`, `"$sdk/bin/tuna" check path/to/tuna.manifest`, or `"$sdk/bin/tuna" check DIR` for the native Hindley-Milner source checker. It supports single files and multi-package manifests, full core stdlib signatures, common primitives, lists/records/trees/general `match`, `let?`, forward `spec` references, and large files (> 128 KB).

Run `"$sdk/bin/tuna" prove FILE.tpf` to verify Tree Calculus `.tpf` proof scripts natively via `core/tpf` and `core/proof_kernel` (printing `QED <name>` per theorem and exiting non-zero on failure).

Run `"$sdk/bin/tuna" perf [--strict] [--big-o] [--memory] FILE.tuna | FILE.tpack | tuna.manifest | DIR` for static intensional performance analysis (source-level `file:line` blowup findings, symbolic Big-O inference, static allocation sites, and compiled `.tpack` Merkle DAG anatomy).

Use `core/typing` for programmatic inference and checking, and `core/tpf.verify_tpf` / `core/proof_kernel.check_proof` for programmatic proofs inside `.tuna` programs. Package verification alone establishes no theorem.

## Intensional auditing, continuations, and superoptimization

### CLI commands

```bash
# Inspect live capabilities, totality ([TOTAL]/[REC]), and derived OS sandbox
# manifest (pledge/unveil/seccomp/landlock) of a compiled .tpack
"$sdk/bin/tuna" audit app.tpack
"$sdk/bin/tuna" audit --pure app.tpack   # exits non-zero if any host cap is present

# Superoptimize compiled Tree Calculus definitions (or run closed-loop e-graph
# saturation with --evolve) and optionally emit a canonical verified .tpack
"$sdk/bin/tuna" opt app.tpack
"$sdk/bin/tuna" opt app.tpack app.opt.tpack
"$sdk/bin/tuna" opt --evolve app.tpack app.evolved.tpack
"$sdk/bin/tuna" verify app.opt.tpack

# Verify all 31 superoptimizer rewrite soundness theorems in core/proof_kernel
"$sdk/bin/tuna" prove "$sdk/examples/superopt_laws.tpf"
```

### Pure-Tuna stdlib packages (`caps []`, auto-resolved via `bundles.order`)

- **`core/step`** — portable continuations, time-travel checkpointing, multiverse branching, and offline effect mocking on top of `prim("tree.step", ...)`:
  - `step_init fn arg`, `step_once fuel state`, `step_deliver ans state`, `step_value state`, `step_patch_run new_fn new_arg state`
  - `trace_checkpoints slice_fuel max_slices state` + `rewind_checkpoint ckpts idx` (fuel-sliced history with per-checkpoint `tree.hash`, ready for CAS `store.put`)
  - `multiverse_fork fuel paused_state [ans1; ans2; ...]` (branch a paused host effect across candidate answers)
  - `with_handler fuel max_effects handler_fn state` (mock host effects offline without touching host I/O)
  - `measure_steps gran max_slices fn arg` (deterministic fuel-bracket step measurement)
- **`core/audit`** — live intensional inspection of **any compiled Tuna function value** at runtime (no source code required):
  - `audit_tree fn` → `<"audit" | hash, tree_size, dag_nodes, max_depth, is_total, is_pure, host_caps, pure_prims>`
  - `is_total_tree fn`, `is_pure_tree fn`, `tree_caps fn`
  - `admit_tree require_total max_size allowed_caps fn` (runtime admission gate for untrusted UDFs/plugins)
  - `derive_sandbox_manifest caps`, `format_audit_report label report`
- **`core/superopt`** — intensional-safe (`SafeCong`) Tree Calculus superoptimizer keeping data payloads (`K payload`, triage leaf branches, `Stem` payloads) and `cprim_gate` primitives opaque:
  - `superopt fn` / `superopt_with_cert fn` → `<"opt" | opt_tree, <"stats" | before, after, saved, rewrites>, <"cert" | orig_hash, opt_hash, rules>>`
- **`core/egraph_opt`** — pure-Tuna equality saturation (with B-associativity) + closed-loop self-improvement:
  - `egraph_optimize tree` / `egraph_optimize_with_stats max_iters assoc tree`
  - `evolve_tree max_rounds tree` (alternates `core/superopt` + `core/egraph_opt` while enforcing `core/audit` purity and totality preservation)

## SDK maintenance

Run `"$sdk/test"` for the native build, typing, and proof smoke tests, and `"$sdk/test-intensional-port"` for the `core/step`, `core/audit`, `core/superopt`, `core/egraph_opt`, `tuna audit`, and `tuna opt` suite. For a requested full rebuild, run `"$sdk/bootstrap"`. It uses a pinned native VM and two compiled Tuna packages as the seed, checks byte equality across stages, rebuilds the libraries, and runs the tests. Report any fixed-point mismatch.
