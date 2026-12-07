# How to Write Proofs in Tree Calculus (Coming from Rocq)

*A practical guide for Rocq / Coq practitioners moving to Tuna's native Tree-Calculus proof kernel (`tree-kernel`).*

---

## 1. The Big Mental-Model Shift

In **Rocq**, you work inside the Calculus of Inductive Constructions (CIC): a rich dependent type theory with universes (`Prop`, `Set`, `Type`), inductive families, positivity checks, and a guard condition for recursive proofs.

In **Tree Calculus**, there are **no types, no universes, no λ-binders in the kernel, and no external theorem prover at verification time**. Everything — programs, data, open expressions, contexts, and proof objects — is an unlabeled binary tree:

```
t ::= Leaf | Stem t | Fork t t       (written in ternary: 0 | 1 t | 2 a b)
```

With just **five operational reduction rules** (call-by-value `v0` semantics):

| Rule | Redex | Result | Kernel Rule |
| :--- | :--- | :--- | :--- |
| Leaf application | `Leaf @ x` | `Stem x` | `(beta-leaf)` |
| Stem application | `Stem a @ x` | `Fork a x` | `(beta-stem)` |
| K-rule (constant) | `Fork Leaf b @ x` | `b` | `(beta-k)` |
| S-rule (distribute) | `Fork (Stem a) b @ x` | `(a @ x) @ (b @ x)` | `(beta-s)` |
| Triage (pattern match) | `Fork (Fork a b) c @ Leaf` | `a` | `(beta-tri)` |
| | `Fork (Fork a b) c @ (Stem u)` | `b @ u` | `(beta-tri)` |
| | `Fork (Fork a b) c @ (Fork u v)` | `(c @ u) @ v` | `(beta-tri)` |

### Where Rocq still sits (the one-time trust anchor)

Tuna uses Rocq **once** — to prove `kernel_sound` axiom-free in `proofs/KernelSound.v`. That theorem establishes that whenever the proof checker accepts a binary-tree proof object `pf` for a sequent `ctx |- lhs = rhs`, then `SemEq ctx lhs rhs` holds under exact CBV operational semantics for **all** tree valuations of the free variables.

The checker itself (`scripts/dialect/tree-kernel.sabra`, shipped inside `stdlib/v2` as `tree-kernel`) is a **total, prim-free Tree-Calculus program** (`para-run` structural recursion, zero `Stem^4 Leaf` prims), compiled to native C via `--aot`. After that one-time bootstrap, **all new proofs are written, checked, hashed, and shared natively inside Tree Calculus — zero Rocq required.**

---

## 2. Rocq → Tree-Calculus Rosetta Stone

| Rocq Concept / Tactic | Tree-Calculus `.tpf` Equivalent | Kernel Constructor |
| :--- | :--- | :--- |
| `Inductive tree := Leaf \| Stem \| Fork` | `0` / `(leaf)`, `(stem a)`, `(fork a b)` | `EConst`, `EStem`, `EFork` |
| `Definition f := ...` | `(def f <sabra-term>)` or `(def-eval f fn arg)` | closed `EConst` |
| `Theorem T : forall x y, lhs = rhs.` | `(theorem T (forall (x y) (= lhs rhs)) ...)` | `theorem` (free vars implicitly `forall`) |
| `H1 : a = b -> H2 : c = d -> lhs = rhs` | `(forall (...) (assume (= a b) (= c d)) (= lhs rhs))` | `ctx` |
| `reflexivity.` | `(refl)` | `P_Refl` |
| `symmetry.` | `(sym p)` | `P_Sym` |
| `etransitivity. (* mid *)` | `(trans mid p1 p2)` or `(chain p1 mid1 p2 ...)` | `P_Trans` |
| `assumption.` / `exact H.` | `(hyp)` | `P_Hyp` |
| `f_equal.` (on `Stem` / `Fork` / `@`) | `(cong-stem p)`, `(cong-fork p1 p2)`, `(cong-app p1 p2)` | `P_CongStem/Fork/App` |
| `simpl.` (folding closed `Stem`/`Fork`) | `(const-stem)`, `(const-fork)` | `P_ConstStem`, `P_ConstFork` |
| 1-step CBV reduction | `(beta-leaf)`, `(beta-stem)`, `(beta-k)`, `(beta-s)`, `(beta-tri)` | `P_Beta*` |
| `cbv; reflexivity.` | `(reduce)` or `(reduce <max-steps>)` | emits explicit `P_Beta*` + `P_Cong*` + `P_Trans` |
| `destruct x as [\| a \| b c].` | `(cases x (a b c) p-leaf p-stem p-fork)` | `P_Cases` |
| `destruct x; cbv; reflexivity.` | `(auto-cases x)` or `(auto-cases x 2)` | emits nested `P_Cases` + `prove_by_reduce` |
| `induction x as [\| a IHa \| b IHb c IHc].` | `(ind x (a b c) p-leaf p-stem p-fork)` | `P_Ind` |
| `cbv; rewrite IH; cbv; reflexivity.` | `(auto)` (freezes IH calls, rewrites via `ctx`, reduces) | emits `P_Cong*` + `P_Hyp` + `P_Beta*` |
| `pose proof (lemma ...) as H.` | `(subst x rep lhs0 rhs0 proof-of-lemma)` | `P_Subst` |

> **Key rule:** Every tactic (`reduce`, `auto`, `auto-cases`, `chain`) is strictly **proof-producing**. It never bypasses the kernel; it emits a concrete binary-tree `Tree_kernel.proof` object that `tree-kernel` checks from scratch.

---

## 3. Built-in Vocabulary & Combinator Forms

When writing `.tpf` scripts in Tuna (CLI or `/proofs` workbench), the entire `stdlib/v2` dictionary (66 prim-free total combinators) is in scope, plus standard combinator shorthands:

- **Combinators:** `K` (`%10`), `I` (`%21100`, 2-step identity `S K Leaf`), `B` (composition), `S`, `T` / `true` (`%10`), `F` / `false` (`%0`), `pair` / `cons` (`%0`), `id` (`%22000`, extensional triage identity), `first`, `second`, `swap`, `is-leaf`, `is-stem`, `is-fork`, `half-adder`, `bool-xor`, `tree-tag`, `para-run`, `eq-para`, `nat-add`, `nat-pred`, etc.
- **Structural node builders** (handy for direct 1-step `beta-*` proofs):
  - `(k-node x)` = `(fork 0 x)` — reduces `((k-node x) y)` to `x` via `(beta-k)`
  - `(s-node x y)` = `(fork (stem x) y)` — reduces `((s-node x y) z)` to `((x z) (y z))` via `(beta-s)`
  - `(b-node f g)` = `(fork (stem (fork 0 f)) g)` — 3-node static composition combinator
  - `(tri-node a b c)` = `(fork (fork a b) c)` — 3-way triage dispatcher for `(beta-tri)`
- **Closed Sabra constants:**
  - `(def name <sabra-expr>)` compiles any closed Sabra expression to a tree constant.
  - `(def-eval name <fn> <arg>)` compiles and evaluates `fn @ arg` once (essential for instantiating `para-run` recursive functions like `tree-id`).
  - `(const <sabra-expr>)` inline-compiles a closed Sabra expression inside a theorem.

---

## 4. The #1 Gotcha for Rocq Users: Call-by-Value & `is_val_expr`

In Rocq, every term terminates, so `K x y = x` holds for *any* `y` — even an unreduced function application.

In untyped Call-by-Value Tree Calculus, **non-termination exists** (e.g. `Omega`). Under CBV Kleene equivalence (`SemEq`), `K @ x @ Omega` **diverges**, whereas `x` terminates! Therefore:

1. **`(beta-k)`, `(beta-s)`, `(beta-tri)` require value expressions** (`is_val_expr = true`, meaning built only from `EConst`, `EVar`, `EStem`, `EFork` — **no** unreduced `EApp`).
   - Because free variables in `forall (x y)` range over **values** (binary trees), `((k-node x) y) = x` IS valid by `(beta-k)`!
   - By contrast, `((k-node x) (f y)) = x` is **rejected** unless you first reduce or prove `(f y)` equals a value!
2. **`(subst x rep lhs0 rhs0 p)` requires `is_val_expr rep = true`** for the exact same reason: instantiating a universally quantified variable `x` with an arbitrary unreduced `EApp` could smuggle `Omega` into a sound theorem.

If `tree-kernel` rejects a `beta-k` or `subst` step, check whether one of the arguments is an unreduced application (`EApp`) rather than a value expression.

---

## 5. Worked Examples (All Verified by `tree-kernel` AOT)

### Example 1 — Combinator Identities (Manual Rules vs `(reduce)`)

```tpf
;; Direct 1-step kernel rule (6 proof nodes!)
(theorem k-node-beta
  (forall (x y)
    (= ((k-node x) y) x))
  (beta-k))

;; Manual equational chain using transitivity + congruence + beta rules
(theorem k-combinator-manual
  (forall (x y)
    (= (K x y) x))
  (chain
    (cong-app (trans ((stem 0) x) (cong-app (sym (const-stem)) (refl)) (beta-stem)) (refl))
    ((k-node x) y)
    (beta-k)))

;; Same proof, automated via (reduce) — still emits a complete binary-tree proof
(theorem b-compose-universal
  (forall (f g x)
    (= ((b-node f g) x) (f (g x))))
  (reduce))
```

### Example 2 — Case Analysis (`destruct`) & Nested 2-Level Splits

In Rocq you write `destruct x as [| a | b c]`. In Tree Calculus you write `(cases x (a b c) p-leaf p-stem p-fork)`.

Notice how `id` (`%22000`, the extensional triage identity) needs a 1-level `cases`, while `(B first swap x) = (second x)` needs a 2-level `cases` on the inner pair element `c` (because `second` uses `id` on the second component of a `Fork`):

```tpf
;; 1-level case split (triage identity)
(theorem id-22000-universal
  (forall (x)
    (= (id x) x))
  (cases x (a b c)
    (reduce)
    (reduce)
    (reduce)))

;; Explicit 2-level case split
(theorem b-first-swap-is-second
  (forall (x)
    (= (B first swap x) (second x)))
  (cases x (a b c)
    (reduce)
    (reduce)
    (cases c (d e f)
      (reduce)
      (reduce)
      (reduce))))

;; Automated 2-level case split tactic (emits the exact same P_Cases tree!)
(theorem b-second-swap-is-first
  (forall (x)
    (= (B second swap x) (first x)))
  (auto-cases x 2))
```

### Example 3 — Full Binary-Tree Structural Induction (`P_Ind`)

In Rocq you write `induction x as [| a IHa | b IHb c IHc]`. In Tree Calculus you write:

```lisp
(ind x (a b c)
  <leaf-proof>
  <stem-proof>   ;; ctx automatically gains: lhs[x:=a] = rhs[x:=a]
  <fork-proof>)  ;; ctx automatically gains: lhs[x:=b] = rhs[x:=b], lhs[x:=c] = rhs[x:=c]
```

Two soundness side-conditions checked by `tree-kernel`:
- Freshness: `a`, `b`, `c` must be distinct and fresh (not already free in the goal or `ctx`).
- Context independence: the induction variable `x` must **not** appear free in any existing hypothesis in `ctx` (otherwise you would be quantifying over a variable constrained by `ctx` — just like forgetting `revert H` before `induction x` in Rocq!).

Here is a complete inductive proof over a real `para-run` recursive function:

```tpf
(def-eval tree-id para-run
  (pair (pair %0 (lambda (a rec-a) (%0 (rec-a %0))))
        (lambda (l r rec-l rec-r) ((%0 (rec-l %0)) (rec-r %0)))))

(theorem tree-id-universal
  (forall (x)
    (= (tree-id x) x))
  (ind x (a b c)
    (auto)
    (auto)
    (auto)))
```

Behind the scenes, `(auto)` symbolically reduces `tree-id (Stem a)` until it reaches the frozen recursive call `(tree-id a)`, folds closed subtrees via `const-stem`/`const-fork`, rewrites `(tree-id a)` to `a` using `P_Hyp` (the inductive hypothesis), and finishes the reduction to `(stem a)` — emitting a genuine `P_Ind` proof tree verified directly by `tree-kernel` AOT!

### Example 4 — Instantiating Lemmas (`subst`) & Context Hypotheses (`assume` / `hyp`)

```tpf
;; Instantiate `forall x, id x = x` at a concrete tree value `Fork (Stem Leaf) Leaf`
(theorem id-instantiated
  (= (id (fork (stem 0) 0)) (fork (stem 0) 0))
  (subst x (fork (stem 0) 0) (id x) x
    (cases x (a b c)
      (reduce)
      (reduce)
      (reduce))))

;; Conditional theorem using (assume ...) and (hyp)
(theorem sym-trans-lemma
  (forall (x y z)
    (assume (= x y) (= z y))
    (= x z))
  (trans y (hyp) (sym (hyp))))
```

### Example 5 — Verifying `stdlib/v2` Alien Silicon Circuits

```tpf
(theorem half-adder-truth-table-11
  (= (half-adder T T) (fork F T))
  (reduce))

(theorem tree-tag-fork-universal
  (forall (a b)
    (= (tree-tag (fork a b)) %110))
  (reduce))
```

---

## 6. Running Proofs in Tuna (CLI, Web Workbench, & Permissions)

### From the CLI

```bash
# Fast OCaml reference kernel check (milliseconds)
tuna prove my_proof.tpf

# Zero-trust native AOT check inside stdlib/v2's `tree-kernel` binary
tuna prove my_proof.tpf --aot
```

### In the Tuna Web Workbench (`/proofs`)

1. **Sign in** at `/login` with your Tuna identity (an admin can mint an account with username + password at `/identities`, e.g. `barry-jay`).
2. Open **`/proofs`** to browse:
   - **My Proofs** — your own drafts and verified proof documents
   - **Shared With Me** — proofs other members explicitly shared with your identity
   - **Public Proofs** — proofs published for everyone
3. Click any **starter template** or create a new proof slug, edit `.tpf` source, and click:
   - **Save & Verify (Ref)** — instant sub-millisecond verification
   - **Save & Certify (AOT tree-kernel)** — runs every theorem's binary-tree proof object directly inside `stdlib/v2`'s embedded `tree-kernel` AOT C binary and records the `proof_hash` and `kernel_hash`.

### Setting Proof Permissions (`private` / `shared` / `public`)

Every proof document in Tuna has explicit, Midden-audited visibility and collaborator permissions (controlled by the proof's **owner** or an **admin**):

| Visibility | Who can view & verify? | Who can edit & save? |
| :--- | :--- | :--- |
| **`private`** (default) | Owner & admins only (returns 404 to everyone else — no existence leak) | Owner & admins |
| **`shared`** | Owner, admins, and explicitly listed members in `shared_with` | Owner, admins, and members granted `:edit` (e.g. `barry-jay:edit`) |
| **`public`** | Anyone (logged-in members at `/proofs/:slug`, and anonymous visitors at `/p/proofs/:slug` when `TUNA_PUBLIC=1`) | Owner, admins, and members granted `:edit` |

Any member with read access (`view` or `public`) can also click **Fork to My Proofs** to clone the proof into their own workspace and build on it without touching the original.

### JSON API Parity (for Agents & Scripts)

All `/proofs` actions are available over Bearer token or session cookie:

- `GET /api/proofs` — list proofs visible to caller
- `POST /api/proofs/verify` — stateless verify (`{"source": "...", "aot": true}`)
- `GET /api/proofs/:slug` — fetch proof metadata + source (404 if not visible)
- `PUT /api/proofs/:slug` — create/update & verify (`{"title", "source", "visibility", "shared_with", "aot"}`)
- `POST /api/proofs/:slug/permissions` — owner/admin-only update of `visibility` and `shared_with` (`"barry-jay:edit,alice:view"`)
- `POST /api/proofs/:slug/fork` — fork a visible proof into caller's own slug
- `DELETE /api/proofs/:slug` — owner/admin-only delete

---

## 7. Quick Troubleshooting Checklist (Coming from Rocq)

- **"`(beta-k)` failed"** → One of the subexpressions is an `EApp` instead of a value (`is_val_expr = false`), or the head is `K` (`%10`) rather than `(k-node x)` (`Fork (Leaf, x)`). Use `(reduce)` for `(K x y) = x` or `(k-node x)` for 1-step `(beta-k)`.
- **"`P_Ind` failed"** → Check that the induction variable `x` is not free in any `(assume ...)` hypothesis, and that `(a b c)` are three distinct fresh names.
- **"`def-eval` vs `def`"** → Use `(def name ...)` for ordinary combinators, and `(def-eval name para-run <spec>)` when instantiating a `para-run` recursive function so the recursive `self` matches the closed `tree-id` in inductive hypotheses.
- **Need to fold a closed `Stem`/`Fork`?** → `(const-stem)` proves `(stem %t) = %(1t)` and `(const-fork)` proves `(fork %a %b) = %(2ab)` (going the other direction uses `(sym (const-stem))`).
