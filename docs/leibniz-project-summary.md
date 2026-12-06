# Tuna & the Leibniz Project: `eval`, `infer`, `compile`, and `cost` in Tree Calculus

*A concise overview of **tuna** (https://tuna.town) and our implementation + formal verification of all four milestones of Barry Jay's Leibniz Project (`eval @ eval`, `infer @ infer`, `compile @ compile`, `cost @ cost`).*

---

## 1. What is `tuna`?

**tuna** is a standalone **tree-calculus evaluator habitat** built in OCaml around the single binary tree datatype:

```ocaml
type t = Leaf | Stem of t | Fork of t * t
```

Everything — programs, inputs, compiled artifacts, capabilities, journals, and public verification claims — is built on top of that one datatype:

- **Canonical serialization & content addressing:** Every tree has a canonical ternary encoding (`0` = `Leaf`, `1`+child = `Stem`, `2`+left+right = `Fork`) and a lowercase SHA-256 hash.
- **Exact `v0` / `v1` semantics:** The core evaluator ([interpreter/lib/flat.ml](../interpreter/lib/flat.ml)) is a pure, explicit-stack (CEK-style) abstract machine implementing the three tree-calculus triage rules. Wrapper applications (`Leaf @ x`, `Stem a @ x`) cost `0` steps; every triage firing (`K`, `S`, 3-way dispatch) costs `1` step and `1` fuel. `v0` is pure unmemoized evaluation; `v1` adds sound hash-consed sharing/memoization.
- **Shape acceleration (`fast1`–`fast3`):** Host OCaml jets accelerate recognized closed tree shapes (exact hashes, partial skeletons, and `Leaf`/`K` families such as Jay's `infer[O]`, cutting `infer @ infer` from `5.2M` `v0` steps to `31k` `fast3` steps) while staying replay-checkable against `v0`.
- **Sabra surface language:** A minimal S-expression dialect ([compiler/lib/sexp.ml](../compiler/lib/sexp.ml), [compiler/lib/bracket.ml](../compiler/lib/bracket.ml)) supporting `lambda`, sequential `let`, `cond`, and native structural `match` (`leaf` / `stem` / `fork` compiling directly to tree-calculus triage), compiled to normal-form trees via star bracket abstraction with η-reduction.
- **Public, replay-verifiable claims (`https://tuna.town/claims`):** Any prim-free run can be minted as a public claim citing its program hash, input hashes, fuel/size caps, semantics (`v0`), result hash, and exact step count. Any third party can independently re-execute the computation from those hashes and verify that the result hash and step count agree.

---

## 2. Milestones Accomplished Across the Leibniz Project

### Rung 1 & 2: `eval @ eval` and `infer @ infer`
- **`eval @ eval`:** Core `v0`/`v1` evaluator habitat (`flat.ml` + differential test corpus).
- **`infer @ infer`:** Barry Jay's Rocq Theorem 44 type-inference trees verified in [tests/jay_tests.ml](../tests/jay_tests.ml) (`5.2M` `v0` steps -> `31k` `fast3` steps).

### Rung 3: `compile @ compile` (Futamura Projections, Optimizer, Self-Hosting, Totality)

1. **All 3 Futamura projections pinned & claimed ([tests/futamura_tests.ml](../tests/futamura_tests.ml), 18/18):**
   - Fixed composition `'C = S2[K1 f, g]` (`Fork (Stem (Fork (Leaf, f)), g)`) to match Jay's definition.
   - Verified 1st (`mix @ (interp @ source_s) = target_s`, 42 nodes, calls `391 -> 14`), 2nd (`compiler @ source_s = target_s`), and 3rd (`cogen @ interp = compiler`, exact hash match) projections on `v0`, plus `mix @ mix == mix` (`146,003` `v0` steps).

2. **Pure Sabra tree-to-tree optimizer ([scripts/dialect/compile-opt.sabra](../scripts/dialect/compile-opt.sabra), 6,537 nodes; [tests/compile_self_tests.ml](../tests/compile_self_tests.ml), 26/26):**
   - Respects tree-calculus data vs. function positions (preserving `K` payloads and triage leaf-data slots like `label[K]`), folds `wait[f, b]` (including Jay's `wait[K, K] -> K1 K`), simplifies `S`/`I`/`K` redexes, and unpacks `wait[sa-k, body]` (`rec-fix`) + `Stem (Stem (K f))` to optimize *inside* live recursive loops (`parity_rec` shrinks `94 -> 76` nodes, cutting runtime `313 -> 233` `v0` steps on `n = 10`).
   - Deep self-application `compile-opt @ compile-opt == compile-opt` completes as a verified fixed point in `6,698,098` `v0` steps.

3. **Structural-recursion (`para-run`) total subset ([scripts/dialect/para-run.sabra](../scripts/dialect/para-run.sabra), [eq-para.sabra](../scripts/dialect/eq-para.sabra), [check-total.sabra](../scripts/dialect/check-total.sabra), [compile-total.sabra](../scripts/dialect/compile-total.sabra); [tests/total_compile_tests.ml](../tests/total_compile_tests.ml), 20/20):**
   - `para-run` (`442` nodes) is a single sanctioned lazy tree paramorphism combinator (`wait[para-run, spec]`) whose recursive thunks strictly descend to direct children.
   - `check-total` (`4,015` nodes, written with `para-run`) walks any closed tree, allows `para-run`, and rejects raw `sa-k` (`rec-fix`) and `S I I` (`self_apply`) anywhere else.
   - Self-certifying: `check-total @ check-total ==> true`, `check-total @ compile-total ==> true`, `check-total @ bracket-compile ==> true`, and `check-total @ cost-static ==> true`.

4. **Real Stage 1 == Stage 2 self-hosting bracket compiler ([scripts/dialect/bracket-compile.sabra](../scripts/dialect/bracket-compile.sabra), 5,894 nodes; [tests/self_host_tests.ml](../tests/self_host_tests.ml), 13/13):**
   - Ports [compiler/lib/bracket.ml](../compiler/lib/bracket.ml) (star abstraction + η-reduction + prim-gate protection) into pure Sabra built strictly on `para-run` (zero raw `rec-fix`).
   - Uses an all-`Fork` 4-constructor AST (`Lit`, `Var`, `Lam`, `App` with De Bruijn levels) and eagerly folds closed `Lit @ Lit` applications via native tree calculus reduction.
   - Compiles `para-run.sabra`, `eq-para.sabra`, `check-total.sabra`, and `compile-total.sabra` **bit-for-bit identically** to OCaml `bracket.ml`.
   - **Stage 1 == Stage 2:** Compiling `bracket-compile.sabra` with OCaml `bracket.ml` yields `B1` (`5,894` nodes, hash `b9b32f1bb78d05fd…`). Running `B1 @ B_ast` inside `tuna`'s pure `v0` evaluator yields **`B2 == B1` bit-for-bit** in `10,208,893` `v0` steps.

### Rung 4: `cost @ cost` (Static & Dynamic Complexity in Tree Calculus)
- **[scripts/dialect/cost-static.sabra](../scripts/dialect/cost-static.sabra)** (`8,211` nodes, built strictly on `para-run` with canonical LSB-first binary counters):
  - Statically computes `(nodes, (s-nodes, triage-nodes))` — measuring tree size, `S`-combinator duplication sites (Jay §11.5), and triage dispatches.
  - Detects `compile-total`'s effect on `parity_rec` statically (`94 -> 76` nodes, `16 -> 12` `S`-nodes).
  - **`cost-static @ cost-static`** computes its own exact profile: `(8211, (1186, 44))` in `9,019,054` `v0` steps.
- **[scripts/dialect/cost-eval.sabra](../scripts/dialect/cost-eval.sabra)** (`7,655` nodes; [tests/cost_tests.ml](../tests/cost_tests.ml), 17/17):
  - Exact in-calculus `v0` step-counting evaluator mirroring `flat.ml` rule-for-rule, returning `(value, steps)` in canonical binary.
  - Matches host `v0` step counts **to the exact single step** on `parity_rec @ 10` (`313 -> 233`), `cost-static @ I` (`3,504 == 3,504`), and **itself**: `cost-eval @ (cost-eval, (not, true))` returns `((false, 2), 1491)`, matching the exact `1,491` host `v0` steps of `cost-eval @ (not, true)`.

---

## 3. Formal Proofs in Rocq 9.1.1 (`proofs/`, 12 Axiom-Free Theorems)

All proofs are checked by `coqc`, verified by Rocq's independent kernel checker (`rocq check`), and confirmed `Closed under the global context` (zero extra axioms, zero `Admitted`s) via `bash proofs/verify.sh`:

| Module | Key Theorems | What They Establish |
| --- | --- | --- |
| [TreeCalc.v](../proofs/TreeCalc.v) | `Eval_det` | Determinism of `v0` big-step tree calculus semantics |
| [ParaTotal.v](../proofs/ParaTotal.v) | `para_run_total`, `eq_para_total_and_correct`, `omega_diverges` | Every `para-run` instance with a semantically valid spec terminates on all finite trees; `eq-para` is total & exact; `S I I @ S I I` diverges (showing why semantic `ValidSpec` is needed beyond first-order syntax) |
| [BracketEquiv.v](../proofs/BracketEquiv.v) | `bracket_self_implies_host`, `bracket_self_eq_host`, `stage1_eq_stage2` | Self-hosting single-pass `abs-step` + eager `Lit` folding compiles every pure Sabra IR program to the exact same tree as OCaml `bracket.ml` (`self-hosting == host`) |
| [CostEquiv.v](../proofs/CostEquiv.v) | `EvalCost_det`, `EvalCost_iff_Eval`, `canon_bin_inj`, `cost_static_total_and_exact`, `cost_eval_exact` | Exact `v0` step semantics, canonical binary uniqueness, totality/exactness of `cost-static`, and exact single-step parity of `cost-eval` with `v0` |

---

## 4. Publicly Verifiable Claims on `https://tuna.town/claims`

All claims below are publicly readable without logging in and were independently re-executed and verified with `scripts/claims.sh verify`:

| Milestone | Assertion | `v0` Steps | Public Claim URL |
| --- | --- | ---: | --- |
| Futamura 1st | `mix @ (interp @ source_s) = target_s` | 246,221 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-05.computed.futamura.proj1-target-s.audit-b2e7a0a6a1d0 |
| Futamura 2nd | `compiler @ source_s = target_s` | 246,326 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-05.computed.futamura.proj2-compiler-source-s.audit-739a37877796 |
| Futamura 3rd | `cogen @ interp = compiler` | 229,254 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-05.computed.futamura.proj3-cogen-interp.audit-ccb17904e5ac |
| Optimizer | `compile-opt @ parity_rec` (`94->76`n) | 108,894 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-05.computed.leibniz.compile-opt-recfix-loop.audit-6717f94e8be1 |
| Optimizer | `compile-opt @ wait[K,K] -> K1 K` | 7,264 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-05.computed.leibniz.compile-opt-wait-kk.audit-d00c7c7ee408 |
| Self-Hosting | **Stage 1 == Stage 2 (`B1 @ B_ast == B1`)** | 10,208,893 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-06.computed.leibniz.bracket-compile-stage1-eq-stage2.audit-db4f667cd7a7 |
| Totality | `check-total @ check-total ==> true` | 1,096,317 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-05.computed.leibniz.check-total-self.audit-d78950e79da6 |
| Totality | `check-total @ compile-total ==> true` | 2,400,051 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-05.computed.leibniz.check-total-compile.audit-4697a5f9081d |
| Totality | `check-total @ bracket-compile ==> true` | 1,732,551 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-06.computed.leibniz.check-total-bracket-compile.audit-a45b949dc0eb |
| Totality | `check-total @ cost-static ==> true` | 1,882,803 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-06.computed.leibniz.check-total-cost-static.audit-ba698a32bc8a |
| `cost @ cost` | Static `cost-static @ cost-static` | 9,019,054 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-06.computed.leibniz.cost-static-self.audit-e0d4b940beae |
| `cost @ cost` | Dynamic `cost-eval @ (cost-eval, not@true)` | 1,705,889 | https://tuna.town/claims/u.agy-leibniz.claim.2026-12-06.computed.leibniz.cost-eval-self.audit-22ecd470703a |

---

## 5. Honest Scope & Open Frontiers

- **Syntactic vs. semantic totality:** `check-total.sabra` enforces syntactic first-order structural totality inside `tuna` (no raw `rec-fix`/`sa-k` or `S I I` outside `para-run`). Closing higher-order loopholes inside an untyped calculus still requires a semantic or typed proof (`ValidSpec` in `ParaTotal.v`, or an in-calculus proof checker).
- **Parser boundary:** `bracket-compile.sabra` self-hosts the IR-to-tree bracket-abstraction compiler (`bracket.ml`), while S-expression parsing/desugaring (`sexp.ml`) still runs in OCaml.
- **Prim-gate edge case caught by Rocq:** `bracket.ml` checks `is_gate_lit` syntactically before reduction, whereas `bracket-compile.sabra` checks eagerly folded `Lit` trees — identical on all prim-free Sabra programs and normal prim calls, differing only if a compile-time redex evaluates into a `Stem^4 Leaf` prim gate.
- **Next frontier:** **Arbor** (small-step machine state as a tree) and an in-calculus derivation checker so proofs themselves become trees checked by a tree.
