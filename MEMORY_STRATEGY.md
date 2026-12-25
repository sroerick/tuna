# Tuna Inferred Non-Escaping Region/Stack Strategy (Roadmap Steps 3–5)

Status: **pre-alpha specialized memory strategy with proof-carrying
certificates and an extended scalar-replacement performance slice**. This
document records the implemented strategy, its structured certificate/trusted-
checker boundary (Roadmap Step 4), scalar replacement/unboxed leaves (Roadmap
Step 5), safe GC fallback, proof obligations, and conformance/benchmark checks.
It builds directly on the strategy-neutral interface in
[`MEMORY_INTERFACE.md`](MEMORY_INTERFACE.md) and the baseline GC model in
`examples/memory_obligations.tpf`.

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

A certified site then gets one of three outcomes:

- **scalar / no-allocation** (`#scalar`): scalar-safe patterns cover
  irrefutable binders (`p_wild`/`p_var` recursively through
  `p_fork`/`p_cons`/`p_stem`), fixed-length `p_list` destructuring, fixed
  list-literal values (`e_list`), and refutable leaf tests with no allocation
  (`p_num`, `p_bool`, `p_leaf`). Named bindings promote multi-arm matches where
  every arm has a scalar-safe pattern, non-escaping body, and either no guard
  or a scalar-pure guard (immediate/leaf/local-variable arithmetic/boolean/
  comparison expressions with no calls, lets, constructors, lists, or string
  concatenation); arm guard/pattern failure jumps to the next scalar arm
  without materialising nodes. The
  constructor/list tree is never materialised: scalar leaf expressions are
  evaluated once into typed frame slots and pattern variables bind those slots
  directly. Leaves keep their AOT representation type, so immediate `e_num`,
  local `#int` variables, and `#int` arithmetic expressions (`+ - * / %`, unary
  negation) stay unboxed `#int` values and are never boxed with
  `_vm_alloc_int`; no temporary region nodes are written or rolled back. Flat
  scalar-pure helper calls (arity 1..3, including scalar-pure guarded arms and
  `let r = helper(tmp, extras) in rest` call-sequence sites, including inside
  certified self-tail loops) are additionally **scalar-inlined** when the
  trusted checker validates the flat helper body and extra arguments: the
  helper's extra arguments are evaluated into caller frame slots, its pattern
  binds the caller's leaf slots directly, its scalar-pure guard/arm body is
  emitted inline (no call, no call-depth window, no region node write, and no
  rollback), and a call-sequence result is stored directly into a frame slot
  before the continuation (including a tail self-call) is emitted. A direct
  refutable pattern mismatch uses the existing AOT `-2` canonical fallback.
- **region** (`#region`): the site is region-certified but not scalar-safe
  (for example a guard containing a call/let/constructor, a string-literal/rose
  pattern, a chain deeper than 2 hops or shape-incompatible chain pattern, or a
  structurally non-scalar site). It uses
  the multi-node scoped region block described below.
- **GC baseline** (`#gc`): everything else, or any certificate-check failure /
  malformed certificate. Non-AOT execution always remains on the GC baseline.

## 2. Analysis, proof-carrying certificates, and trusted checking

The analysis and both trusted checkers live in the pure-Tuna package
`packages/core_memory_cert/cert.tuna`. The AOT compiler does **not** trust a
bare boolean eligibility flag: for each candidate site it constructs explicit
structured certificates and replays their obligations against the actual AST
before enabling either scalar or region emission.

Certificate shape:

```text
<"memcert" | kind, strategy, <"claims" | nonescape, bounded>, obligations>
```

- `kind` is a region kind (`#direct`, `#named`) or a scalar kind
  (`#scalar-direct`, `#scalar-named`); `strategy` is `#region`, `#scalar`, or
  `#gc`;
- every obligation is `<"obligation" | id, witness>`, where the witness is a
  deterministic digest/key derived from the program AST (`tree`, `consume`,
  `pure`, `window`, `body-match`, `arms-consume`, `no-escape`, `scalar-pattern`,
  `leaf-plan`, `int-leaf-plan`, `scalar-body`, `scalar-guards`,
  `branch-flow`, `match-flow`, `intervening-lets`, `callee-summary`,
  `scalar-tree`, `scalar-window`); loop-reset certificates use a separate
  `<"loopcert" | <"tail-region" |>, ...>` or `<"loopcert" |
  <"local-tail-region" |>, ...>` family with `loop-tail`, `loop-site`,
  `loop-sites`, `callee-summary`, `loop-nested`, `loop-reset`,
  `no-loop-carried-escape`, and (local) `loop-handle` obligations;
- rejected region analysis sites emit `<"memcert-rejected" | kind, reason>`;
- scalar-ineligible sites emit `<"memcert-not-applicable" | kind>` so the AOT
  selector proceeds to the region certificate; malformed scalar certificates
  return `#gc`.

Region obligations:

- **direct** — `constructor-tree`, `consumes-tree`, `pure-pattern`,
  `region-window`;
- **named** — `constructor-tree`, `body-match`, `arms-consume-tree`,
  `branch-flow`, `match-flow` (conditional on a multi-arm switch plan),
  `intervening-lets`, `callee-summary` (conditional on a helper call plan,
  including call-sequence continuations), `no-escape`, `region-window`.

Scalar obligations:

- **direct** — `constructor-tree`, `region-window`, `scalar-pattern`,
  `leaf-plan`, `int-leaf-plan`;
- **named** — `constructor-tree`, `region-window`, `scalar-pattern` (all arm
  patterns), `leaf-plan`, `int-leaf-plan`, `body-match`, `scalar-body`,
  `scalar-guards`, `branch-flow`, `match-flow` (conditional on a multi-arm
  switch plan), `callee-summary` (conditional on a `<"call">` or `<"callseq">`
  plan node), `intervening-lets`, `no-escape`. Scalar helper validation
  (shadow-aware `mc_plan_scalar_ok` and `mc_callee_expr_scalar_inline_ok`) accepts only flat
  arity-1..3 helpers from the helper table whose body is a local match on the
  first parameter with scalar-safe, caller-shape-compatible patterns, arms
  whose guards satisfy `mc_callee_guard_ok_params`, and pure inline arm
  expressions over pattern binders plus extra parameters
  (`mc_callee_expr_scalar_inline_ok` also accepts up to four nested local
  scalar `let` bindings, scalar-pure conditional branches and nested scalar
  matches with recognized patterns, non-shadowing binders, and scalar-pure
  guards/bodies; guards may also contain local scalar bindings via the extended
  `mc_scalar_guard_ok`, and pattern-branch guards use the same scalar-pure
  inline check. It rejects constructors, closures, calls, escapes, stores, and
  local binders that shadow pattern binders, helper parameters, plan-bound
  names, or the consumed caller temp); extra arguments pass the same
  `mc_call_extras_ok` pure scalar checks as region calls. The plan predicate is
  shadow-aware (`mc_plan_scalar_ok` rejects a callee shadowed by any plan-bound
  let/pattern binder), callseq requires a fresh result binder and a
  continuation that neither references nor rebinds the consumed temp, and
  over-2-hop chains, helper bodies containing heap constructors/closures/calls
  or more than four local scalar bindings (including branch/nested-match
  budgeted subexpressions), impure/escaping/capturing helpers, recursion,
  shadowing, or missing/tampered `callee-summary` witnesses reject scalar and
  fall back through the region certificate (for local pattern/binder/plan/temp
  shadowing, inner shape/budget mismatch, or binding-budget overflow) or to GC.
  Outer helper arm bodies may also be a bounded one-level scalar-pure
  conditional/match branch (non-binding leaf/bool/num/num patterns, scalar-pure
  scrutinee/guards) whose arms either contain pure scalar expressions or
  directly call a flat inner scalar-compatible helper on the outer matched
  parameter with pure scalar extra arguments; branch-chain summary keys record
  each call/pure arm, region validation checks matching inner shapes, and
  unknown/recursive/impure/escaping inner helpers, bad extra arguments, branch
  scrutinee/guard/extra-param shadowing, and missing/tampered witnesses fall
  back to GC. Sequential local call bindings (one, two, or three
  `let r = inner(p, extras) in ...` before a scalar-pure continuation, with
  fresh non-shadowing result binders, result binders usable in later callee
  extras/final expressions, and `<"call-chain">` summary keys listing ordered
  `<"chain-call">` entries) are accepted by the same region/scalar arm
  predicates; the continuation after call bindings may be a scalar-pure
  conditional/match over result binders whose arms are pure scalar expressions
  (including nested pure matches) or single direct calls to flat inner scalar
  helpers, with continuation branch arms recorded as `<"pure-arm">`/
  `<"chain-call">` keys in the `<"call-chain">` witness and emitted through
  `emit_scalar_chain_tail`/`emit_scalar_chain_branch`; >2 sequential calls,
  binder/extra-param/guard shadowing, unknown/recursive/impure/escaping
  callees, invalid continuation branch shapes, and missing/tampered
  call-chain/continuation witnesses fall back to GC, while inner shape/budget
  mismatches fall back to region.

`leaf-plan` records leaf count plus immediate integer/scalar counts;
`int-leaf-plan` records leaf count, immediate integer count, and syntactic
local/arithmetic integer-leaf count (`e_num`, local `e_var`, unary/binary
integer arithmetic). `scalar-guards` records the ordered arm guard expressions
and binds the verifier to their scalar-pure check. `intervening-lets` records
the ordered intervening `let y = rhs` bindings between a named constructor
binding and its consuming `match x`; the shared plan decoder rejects any rhs
that references/captures `x`, any intervening binder that shadows `x`, and
non-simple intervening forms (`let rec`, function-bind, `let <pat>`, `let try`),
and the match arms must not bind `x` either. `branch-flow` records the complete
decoded consumer plan tree — ordered intervening `let` bindings (including
branch/arm-local ones), boolean `if`/two-arm branch conditions, multi-arm match
switch nodes (scrutinee, per-arm patterns, optional guards, nested arm plans),
nested branch/switch plans, consuming `match x` nodes, and inert branch/arm
expressions that neither reference nor shadow `x`. The decoder requires branch
conditions, switch scrutinees, arm guards, and inert arms to neither
reference/capture nor shadow `x`, and rejects pattern binders that shadow `x`;
each consuming arm must locally match `x` with pure/region-safe or scalar-safe
patterns and arms that do not reference or bind `x`. `match-flow` is a
mandatory obligation whenever the plan contains a multi-arm switch node,
carrying its deterministic AST plan witness; missing or tampered `match-flow`
(or `branch-flow`) witnesses force `#gc`.

Single-hop helper calls are represented in the shared plan decoder by a
`<"call" | fname, extra-args>` node, recognized for an application
`f(x, e1, ..., ek)` with total arity `1..3` where the first argument must be
the bound variable `x` (`fname != x`), and each `0..2` extra argument must be a
pure non-allocating scalar expression over literals, caller variables (not
`x` or `fname`), unary neg/not, and scalar binary operators (no lets,
constructors, closures, calls, or string/keyword literals). The certificate's
`callee-summary` obligation carries a deterministic witness listing, for every
call node in the plan, either
`<"call-summary" | fname, extra-arg-keys, summary>` or
`<"call-summary-unknown" | fname, extra-arg-keys>`, where `summary` is
`<"callee-summary" | fname, params, <"pure-scalar" | guard-keys>, expr-key(body)>`.
`params` is the ordered helper parameter list (arity `1..3`, distinct names,
none equal to the helper name); `guard-keys` is the ordered arm guard digest
list (`<"no-guard" |>` or `<"guard" | expr-key(g)>`), making guard contents
explicit in the witness as well as in `expr-key(body)`. The helper table is
part of the trusted checker's input (the AOT compiler builds it from all
eligible local top-level arity-1..3 definitions via `make_aot_helper`, using
`<"helper" | name, p0, body>`, `<"helper2" | name, p0, p1, body>`, and
`<"helper3" | name, p0, p1, p2, body>` entries; the checker validates the
selected helper body itself); it is **not** reconstructed from the call node
or trusted on name alone. A call plan is region-certified
only when (for the region fallback path; flat scalar-pure calls are also
scalar-inlined when `mc_plan_scalar_ok` succeeds) the helper is known, its arity matches the call's total argument
count, its body is a local `match` on its first parameter with arm patterns
that neither shadow any helper parameter/helper name nor bind a helper
parameter internally, every arm guard is absent or scalar-pure over the arm's
pattern binders and extra parameters and neither references/binds the matched
tree parameter or callee name nor captures an outer variable (no calls, lets,
constructors, strings, or other non-scalar guard forms), every arm body
references neither the matched tree parameter nor the callee name, does not
bind/shadow any helper parameter or helper name, and is pure/non-allocating
scalar code over the arm's pattern binders and extra parameters (literals,
local variables, unary neg/not, scalar binary operators, and simple
non-recursive intervening lets), and every arm pattern is compatible with the
caller's constructor-tree value shape (leaf destructuring/wildcards only;
binding an internal subtree is rejected). Unknown helpers, higher-order/
recursive callees, callees that call another function, escaping/storing/
closure-capturing bodies, impure/escaping/capturing/shadowing guards, extra
arguments escaping/storing/capturing/shadowing `x` or `fname`, arity
mismatches/over-arity calls, pattern mismatches, and missing or tampered
summaries all force `#gc`. AOT additionally checks that `fname` is not shadowed
by a local environment variable or local function before trusting the call
plan; it evaluates the `0..2` extra arguments left-to-right with `#int`/
`#bool`/`#tree` coercion, pushes `rdi`/`rsi`/`rdx` in contract order, calls the
helper, and rolls back the caller-scoped region window after return.

Loop-reset certificate obligations:

- **loop-reset** — `loop-tail` (deterministic witness over function name,
  parameter arity/body key), `loop-site` (a certified region named binding in
  tail position), `loop-sites` (ordered list of keys for every certified
  region site in the loop body, supporting sequential multi-site /
  multi-statement loop bodies), `callee-summary` (ordered per-site helper call
  summary entries composed from the same flat/chain helper table),
  `loop-reset` (matching per-iteration region reset witness), and
  `no-loop-carried-escape` (no temp/pattern-derived handle crosses a
  tail-call argument/return, no store/capture/shadow, no non-tail recursion).
  Missing, duplicate, unknown, malformed, or tampered loop obligations —
  including missing/tampered `loop-sites` or `callee-summary` — force
  `#gc`/disable loop reset.

The trusted loop checker `mc_loop_body_ok_helpers` / `mc_verify_loop_helpers`
accepts self-tail-recursive `f(params)` loop bodies (used by both top-level
`def rec` and local `let rec` certificates) where every
reference to `f` is a direct tail-position self-call with exact arity, at
least one such call is reached through a certified region named-binding site,
and the site is consumed by any existing certified plan (match/branch/switch/
pure helper call/call-sequence). Helper call plans and call-sequence
continuations are validated with the same helper table, extra-argument,
pattern-match, shadow, and deterministic summary checks as named certificates
(callee must not equal the loop function or shadow loop params/site names;
non-tail callee recursion is rejected); the loop's `callee-summary` obligation
binds the per-site summaries. Multiple sequential certified region sites are accepted in
the same loop body (for example nested inside consuming match/branch/switch/
helper plan arms); each site is independently region-certified and recorded in
the ordered `loop-sites` witness, while the loop shares one entry-base reset.
Cross-site or cross-iteration shadowing of any site temporary or
pattern-derived binder is rejected (`loop-shadow`), and all site/derived
handles remain subject to the escape/store/capture restrictions below. The
loop body's other expressions are restricted to
allocation-free scalar/branch/tail expressions: no constructors/lists/records/
stems (stores), no closures (captures), no calls/primitive allocations outside
a certified pure helper plan and direct self-tail call, no shadowing of the
loop function or parameter names by lets/patterns, no tail-call arguments or
base return values carrying a bare site/pattern binder (scalar operators on
binders are allowed), and no non-tail recursive reference. Any violation makes
`mc_verify_loop_helpers` return `#gc`, so the AOT compiler leaves the normal
per-site/GC emission path unchanged and never enables the loop-reset
specialization.

Local self-tail-recursive loops (`let rec f(params) = fbody in outer`) are
certified by `mc_emit_local_loop_cert_helpers` / `mc_verify_local_loop_helpers`
(shape `<"loopcert" | <"local-tail-region" |>, #region, obligations>`). The
checker reuses the loop-body predicates above for `fbody` and separately scans
`outer` (`mc_local_outer_scan`): the local loop handle name may appear only as
the callee of a direct call in `outer` (at least one direct call is required);
a bare handle reference, storing it in a constructor/list/record, passing it
as an argument, capturing it in a closure or nested local function, or
shadowing it with any let/pattern/function parameter rejects the certificate
(`loop-handle-escape`, `loop-handle-store`, `loop-handle-capture`,
`loop-handle-shadow`). Mutual/non-self calls inside the loop body, non-tail
recursion, loop-carried escapes/stores/captures/shadowing, missing loop sites,
and missing/tampered `loop-reset` or `loop-handle` witnesses all force `#gc`
(no local-loop-reset activation). The local certificate binds five
deterministic witnesses (`loop-tail`, `loop-site`, `loop-reset`,
`no-loop-carried-escape`, `loop-sites`, `callee-summary`, `loop-handle`) over the function name,
parameter arity, inner body key, inner site keys, and outer continuation key.

`mc_verify_direct`, `mc_verify_named`, `mc_verify_direct_scalar`, and
`mc_verify_named_scalar` independently recompute the AST predicates and
witnesses, require the claimed strategy and `nonescape`/`bounded` bits to be
exact, reject unknown ids, duplicate obligations, malformed obligation entries,
malformed certificate shapes, and wrong certificate kinds, and return `#gc` on
**every** failure path. The AOT selection helpers do:

```text
# scalar cert not applicable -> checked region cert
# scalar cert present: valid -> #scalar, any check failure -> #gc baseline
# region cert: valid -> #region, any check failure -> #gc baseline
```

and `emit_expr` branches scalar -> region -> GC baseline. Thus even a buggy
analysis, tampered witness, missing obligation, or malformed certificate can
only fall back to the intact GC baseline. The abstract `mem_cert` /
`mem_select_strategy` boundary from `MEMORY_INTERFACE.md` is retained as the
strategy-neutral interface model.

## 3. Specialized emission contracts

### 3.1 Scalar replacement / unboxed leaves

For a certified scalar site, `emit_scalar_leaves` evaluates scalar leaf
expressions in order (including `e_list` elements and numeric/arithmetic
expressions) with the same expression emitter but stores each result directly
in its scalar frame slot **without coercing to `#tree`**. `scalar_bind_tree`
walks the static constructor/list tree and one or more patterns in lockstep,
mapping each `p_var` directly to the corresponding leaf slot plus its AOT type
(`#int`, `#bool`, `#tree`, ...). Refutable `p_num`/`p_bool`/`p_leaf` leaves emit
inline checks against the typed slot (or existing no-allocation coercion helpers
for `#tree` leaves) that jump to the next arm or canonical fallback on mismatch.
Fixed `p_list` patterns traverse the fixed `e_list` or explicit fork-list spine
with exact length matching. `emit_scalar_direct` / `emit_scalar_named` emit the
body/arm directly with that binding environment and multi-arm dispatch labels.
There are no calls to `_vm_alloc_fork`, `_vm_alloc_int`, or
`emit_region_ctor`, no writes to `vm_off_top` / `nodes[]`, and no rollback.
Guarded named arms with scalar-pure guards are scalar-certified and emit
`emit_coerce ... #bool; x_jz next_arm` dispatch without allocation; guards with
calls/lets/constructors remain on the region path. A flat scalar-pure helper
call is emitted by `emit_scalar_plan`'s `<"call">`/`<"callseq">` branches using
`emit_scalar_helper_extras` and `emit_scalar_helper_body`: the `0..2` extra
arguments are evaluated in the caller environment into sequential frame slots
and bound to the helper's extra parameters, the helper's first parameter
pattern is bound against the caller's scalar leaf slots with `scalar_bind_tree`
(no node construction), optional scalar-pure guards use `plan_guard_code`, and
the selected arm body is emitted inline with `emit_e` and coerced to the helper
signature's representation type. Neither the helper entry nor any call-depth
increment (`_aot_call_depth`) or region window is emitted. For `<"callseq">`
the helper result is stored in the result slot, the caller environment is
extended with the fresh result binder (not helper parameter names), and `rest`
is emitted from the next slot with the caller's `is_tail` flag, so a tail
self-call loops through the certified loop reset without allocating a region
node or opening a call window. `named_plan_max_slots` reserves the extra-call
sequence slots (conservatively reserving fourteen slots for up to four outer
plus inner chain extra arguments, up to four local scalar-binding temp slots,
branch-call scrutinee/continuation slots, and up to three sequential result slots).
Local scalar `let` bindings, conditional branches, and nested scalar-pure
matches in a helper arm (and scalar-pure guards with local bindings) are
emitted by the normal `emit_e` scalar `e_let`/`e_match`/branch path into
sequential frame slots with no heap/region/call instructions and no leaf-slot
clobber; outer chain arm branch bodies with direct inner helper calls are
emitted by `emit_scalar_chain_branch_body`/`emit_scalar_chain_branch`, which
evaluates the scalar-pure scrutinee into a frame slot, dispatches non-binding
leaf/bool/num patterns with `emit_pat`/`plan_guard_code`, inlines the selected
flat inner helper via `emit_scalar_chain_target`, and emits pure scalar arms
with `emit_e`; sequential one/two/three call-binding arms are emitted by
`emit_scalar_chain_call_at`/`emit_scalar_chain_callseq`/
`emit_scalar_chain_after_first`/`emit_scalar_chain_after_second` and
`emit_scalar_chain_tail`, storing each call
result in its reserved result slot, extending the environment for later callee
extras, and emitting the scalar-pure or branching continuation
(`emit_scalar_chain_tail` dispatches branch continuations to
`emit_scalar_chain_branch2`/`emit_scalar_chain_branch` so nested branch levels
with inner calls in result arms inline without region allocation); bindings over the four-slot
bound or shadowing
pattern/binder/plan/temp names, and shape/budget-incompatible inner helpers,
fall back to the region call window. Over-2-hop chains,
shape-incompatible chain patterns, helper bodies with heap constructors/
closures/calls or more than four local scalar bindings, impure or escaping
arms, plan-bound/environment shadowing, recursion, and missing/tampered
certificates remain on the region or GC paths. Scalar-inlined extras/guards/bodies still use the normal AOT
runtime coercion helpers on unexpected runtime type mismatches and fall back
to canonical GC via the existing `-2` fallback path.

A bounded 2-hop interprocedural chain is certified when a helper arm body
(possibly under a scalar-pure guard) consists solely of a direct call
`inner(p, e1, ..., ek)` to another known non-recursive flat helper from the
helper table: the first argument is the outer helper's matched tree parameter,
there are 0..2 pure scalar extra arguments over pattern binders and outer extra
parameters (never the outer/inner names, `x`, constructors, lets, calls,
closures, or string/keyword literals), arity matches (`1..3`), and the inner
helper itself passes the flat `mc_callee_body_ok_params` predicate (so a third
hop is rejected). Direct/mutual recursion (`inner == outer`, or an inner body
that is not flat), over-2-hop chains, helper names shadowed by parameters or
pattern binders, and callees shadowed by any plan-bound let/pattern name
(`mc_plan_bound_names`) are rejected; the summary witness nests the inner flat
summary in `chain-keys`, so missing or tampered inner/outer witnesses force
GC fallback. The region fallback path invokes the outer compiled helper, which
calls the inner helper, and rolls back the caller's region base once after the
outer return; when both outer and inner helpers are flat scalar-compatible and
the caller shape matches the inner patterns, the scalar path inlines both
helpers using `emit_scalar_chain_arm`/`emit_scalar_chain_target` with no region
node writes and no call window. Inner helpers may also contain up to four local
scalar bindings. An outer chain arm may be a direct sole call to the inner
helper or a bounded one-level scalar-pure conditional/match branch whose arms
are direct calls to (possibly different) flat inner helpers or pure scalar
expressions; a branch arm may also bind one to three sequential local calls to
flat inner helpers followed by a pure scalar continuation, emitted by
`emit_scalar_chain_branch_lets`/`emit_scalar_chain_branch_lets1`/
`emit_scalar_chain_branch_lets2` into frame slots with `<"seq-arm">` summary
keys; the selected branch arm's inner helper is inlined by the same
`emit_scalar_chain_target` loop with no region node or call window, and
branch-chain summary keys record per-arm `<"chain-call">`/`<"pure-arm">`
entries and recursive `<"branch-tail">` entries for nested branch levels (up to
two scalar-inlined branch levels; deeper nested branch-call chains fall back to
the certified region window). A sequential call-binding arm (`let r1 = inner1(p, extras) in
let r2 = inner2(p, extras) in scalar_continuation`, up to three calls) inlines
each selected flat inner helper in order, stores its result in a reserved
frame slot, threads result binders into later callee extras and the scalar
continuation, and records ordered `<"call-chain">`/`<"chain-call">` summary
keys with no region node or call window. A branching continuation over result
binders is emitted by `emit_scalar_chain_tail` into
`emit_scalar_chain_branch2` (outer branch level) and
`emit_scalar_chain_branch` (nested inner branch level), accepting up to two
scalar-pure branch levels of pure scalar or direct flat-inner call arms with
recursive `<"branch-tail">` summary keys; unsupported nested branch-call
expressions beyond two levels in a calllet continuation or outer helper arm
body, more than three sequential calls in a calllet or branch-arm sequence, inner-helper calls inside inner helper
bodies, and branch/calllet shape/budget mismatches remain region/GC.

A helper call-sequence plan node `<"callseq" | fname, extras, result-name, rest>`
is decoded from `let r = f(x, e1, ..., ek) in rest` when `f` consumes the bound
constructor-tree variable `x`, the result binder `r` is fresh, `rest` does not
reference or rebind `x`, and total arity is 1..3. The same `callee-summary`
helper/chain validation as `<"call">` applies to the call; eligible flat or
bounded 2-hop scalar-compatible chains are scalar-inlined directly, while the
region fallback emitter rolls back the region window, stores the helper result
in the result frame slot, extends the environment with `r`, and evaluates
`rest` (including tail self-calls). A caller-scoped region call sequence
therefore composes with the self-tail-recursive loop reset: each iteration
allocates its temporary pair in the region, invokes a certified arity-1..3
helper or bounded 2-hop chain on it, stores the scalar/leaf-derived result, and
the loop back-edge resets the entry region base with zero persistent GC
allocation; scalar-inlined flat and 2-hop chain callseq sites write no region
node at all. `rest` may not reference/rebind the consumed temp and the callee
may not be shadowed by loop parameters, site/derived names, or any plan-bound
name; missing/tampered helper/chain witnesses or loop `callee-summary`
witnesses force GC.

For a certified named multi-statement block (`let x = ctor(...) in let y1 = rhs1
in ... match x ...` or a branch-flow plan), `emit_scalar_named` evaluates the
constructor leaves into their frame slots using the surrounding environment
first, then runs the decode plan (`emit_scalar_plan`): ordered intervening lets
extend the frame environment; consuming `match` nodes bind pattern variables to
the reserved leaf slots with zero node writes/rollback; boolean branch nodes
emit the condition with the normal GC-capable expression emitter, dispatch
`x_test_rr rax rax; x_jz else_lbl` to recursively emitted branch plans, and
join both branch results; multi-arm `match` switch nodes evaluate the
scrutinee, run normal pattern/guard dispatch per arm, and recursively emit each
arm's plan; inert branch/arm expressions are emitted normally and coerced to
the join representation type. This preserves lexical scope if an intervening
let shadows a variable used by a leaf expression, supports branch/arm-local
lets and nested if/match plans, and still introduces no heap/region allocation
for the promoted constructor/leaf binding itself (the condition, scrutinee,
guards, or inert branches/arms may still allocate normally with the GC
baseline).

### 3.2 Multi-node region block and branch planning

For a certified region site, `emit_region_ctor` / `emit_region_named` emits a
scoped region block that:

1. flattens the nested/chained constructor tree into its leaf expressions and
   evaluates/coerces **all leaves first** in the surrounding environment,
   storing their handles in reserved frame slots so they remain valid across
   branch/rollback;
2. runs the decoded named plan (`emit_region_plan`): top-level and branch/arm-
   local intervening `let y = rhs` bindings are emitted sequentially into frame
   slots before any consuming match in that path; boolean branch conditions,
   multi-arm switch scrutinees, and arm guards are evaluated by the normal
   emitter (persistent GC allocations safe below any later region window) and
   dispatch to recursively emitted branch/arm plans; pattern matching for
   switch arms uses the normal frame-slot pattern emitter; inert branches/arms
   that do not reference/shadow `x` are emitted without allocating any region
   tree;
3. at each consuming `match x` node (one per consuming branch/arm path), saves
   the current `vm_off_top` as the region base in a frame slot **after** all
   preceding lets/scrutinee/guard allocations have completed;
4. builds the constructor tree bottom-up with `emit_region_build`: each
   `e_fork`/`e_cons`/`e_stem` node is written directly into
   `nodes[vm_off_top]` and bumps `vm_off_top` by one; if the node arena is full
   the builder calls `_vm_grow_nodes` (preserving all existing handle indices
   and already-built region nodes) rather than abandoning the AOT path;
5. stores the root handle in a scratch frame slot and performs the pure
   structural pattern match (and any pure guard) to bind child handles into
   frame slots;
6. restores `vm_off_top` to the saved region base exactly once before entering
   the selected arm/body, dropping **all** temporary nodes in that match window
   together, so persistent allocations made by preceding lets/conditions or by
   other branches are never clobbered;
7. for a certified `<"call" | fname>` plan node, saves the caller-scoped region
   base after the preceding leaves/lets, builds the constructor argument in
   that region window, invokes the certified pure local helper through the
   normal AOT function-call sequence with the region-built argument handle
   loaded directly from its frame slot (never allocating a persistent copy),
   and restores `vm_off_top` to the saved base immediately after the
   call returns, preserving all persistent allocations made before the window
   and leaving the helper's pure scalar result in the return register. On any
   callee/caller fallback (`rdx != 0`) control jumps to the function's canonical
   GC fallback label before rollback, so fallback remains total.

Because each allocation-to-rollback window contains no GC safepoint and every
pattern is pure, no collection or moving GC can happen while temporary nodes are
live. Existing heap slots below the base are untouched by rollback, and the
baseline GC path is preserved for every unpromoted site and for all
canonical/non-AOT execution.

Shape/pattern mismatch guards still use the existing AOT `-2` fallback to
canonical GC reduction, so even an unexpected runtime edge case preserves
semantics. Capacity exhaustion is handled by arena growth, preserving handle
indices.

### 3.3 Tail-recursive loop per-iteration region reset (top-level and local)

For a top-level self-tail-recursive function whose loop-reset certificate
verifies (`mc_verify_loop_helpers ... == #region`), `emit_fn_asm` reserves one
frame slot (`arity`) for the per-iteration region base and starts the body at
`arity + 1`. The prolog saves `vm_off_top` into that slot at the loop entry
label (`_aot_loop_<id>`), **before** leaf evaluation, lets/guards, or temporary
region construction in that iteration. The self-tail-call path in `emit_call`
inserts a region rollback (`vm_off_top = saved_base`) immediately after tail
arguments are popped into parameter slots and **before** the safepoint/fuel
check and the jump back to `_aot_loop_<id>`. This restores the exact region
boundary each iteration, so a certified loop with only tree-handle/static
leaves runs in constant region space and performs zero persistent GC
allocations; any loop-resistant/unsafe/tampered case keeps the ordinary
per-site/GC path (no loop-reset activation), preserving total fallback.

For a local `let rec f(params) = fbody in outer` (`is_rec == true`), `emit_expr`
verifies the local loop certificate before lowering the local function. On
acceptance it reserves a frame slot `base_slot + params` for the local loop's
region base (parent frame slot sizing always reserves one extra slot for local
function lowering), starts the local function body at `base_slot + params + 1`,
records `<"active" | loop_base_slot>` in the local-function environment entry,
and emits a save of `vm_off_top` at the local loop entry label (`_al_<id>_<lid>`,
after entry/`sub rsp 8`). The local self-tail-call branch in `emit_call`
restores that base slot before the safepoint/fuel check and local back-edge
(`x_jmp` to the local loop label), while a call from the outer body enters the
local function normally. Rejected local loops (mutual/non-self calls, handle
escape/store/capture/shadow, missing outer call, non-tail recursion, allocating
loop/tail expressions, or tampered witnesses) keep the normal local-function
path and do not enable local loop reset, preserving GC fallback.

For multi-site / multi-statement loop bodies (multiple sequential certified
region bindings consumed by match/branch/switch/helper plans before the
self-tail back-edge), the entry-base reset is shared: the loop entry label
saves `vm_off_top` **once** into the reserved loop-base slot, and the back-edge
restores that same slot **once** before the safepoint/fuel check. Each
individual consuming match preserves its own per-site rollback window for the
temporary tree it consumes, while all temporary region writes from sequential
sites in one iteration lie above the shared entry base and are reclaimed by the
shared O(1) entry-base reset. The `loop-sites` obligation records all site keys
and rejects missing/tampered site-list witnesses; cross-site handle escape,
store, capture, or shadowing (including an inner site or arm pattern binder
shadowing an outer site temp/derived binder) forces `#gc` and disables reset for
that loop.

Nested self-tail-recursive loop region reset extends the same per-level
discipline to an inner local `let rec` self-tail loop defined inside an outer
top-level `def rec` or local `let rec` self-tail loop. Each loop level owns a
distinct frame base slot: the outer loop entry saves `vm_off_top` into its base
slot and restores it on the outer back-edge, while the inner local loop entry
saves its own entry base into its own base slot and restores that slot on every
inner back-edge. Inner iterations therefore reclaim only their own temporary
region nodes above the inner entry base without clobbering the outer saved
base; after the inner loop returns, the outer continuation still tail-calls
the outer loop and restores the outer base. Both certificate levels carry an
explicit `loop-nested` obligation listing ordered nested-loop descriptors
(inner loop name, arity, body key, continuation key, and ordered inner helper
call summary entries) plus the existing
`loop-tail`, `loop-site`, `loop-sites`, `loop-reset`, and
`no-loop-carried-escape` (and local `loop-handle`) obligations. The outer
checker accepts a nested local definition only when the inner local-loop
certificate predicate succeeds (inner self-tail body plus direct handle use in
the continuation), no inner body reference escapes to the outer loop
function/site handles, and inner loop names/params/binders do not shadow outer
loop/site names; the outer continuation is then rechecked with the inner handle
in scope so only direct calls to the certified inner handle and the outer
self-tail call are permitted. Cross-level handle escape, store, capture,
shadowing, mutual/non-tail calls, and missing or tampered `loop-nested`/local
nested witnesses reject to `#gc` and disable the outer reset. Both the outer
and inner loops may additionally consume their temporary region sites through
certified helper call plans or call-sequence result bindings (`call`/`callseq`)
for arity 1..3 helpers and bounded 2-hop chains; each helper call runs in its
own caller-scoped region call window while each loop level saves and restores
its own entry-base slot, so per-level reset reclaims both outer and inner
temporary nodes with zero persistent GC allocation. When a loop site's helper
is flat scalar-pure or a bounded 2-hop chain whose outer and inner helpers are
both scalar-compatible, the site itself is scalar-inlined as above and writes
no region node; the loop reset remains active (an O(1) base-slot/top store),
and only over-2-hop or shape-incompatible chain sites use their caller-scoped
region call windows.
Inner-loop helper/chain
summaries are nested in the `loop-nested` descriptor and also bound by the
outer loop `callee-summary` witness; cross-level temp/pattern escape, inner
parameter/binder shadowing of outer site names, recursive or over-2-hop helper
calls, outer extra-arg escape/allocation, and missing or tampered nested/
callee-summary witnesses all reject to `#gc`. Rejected nested
cases fall back to the ordinary/GC path; live region depth stays bounded
(constant for a fixed nesting depth, depth 1 for the benchmark shape), with
zero persistent allocations and zero GC events. To keep certified nested
tail arguments unboxed and avoid discarding a live tail-argument handle at the
outer reset, the AOT type inference propagates local call-argument hints into
outer parameter types and infers a local self-tail loop's scalar return type
(int/bool) instead of defaulting it to `#tree`; the refinement checks pin
these hint-propagation and local-return-type paths alongside the per-level
base-slot save/reset wiring.

## 4. Kernel-checked strategy, certificate, and scalar obligations

Three registries are wired into `test-memory-proofs`:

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

2. `examples/memory_certificate_obligations.tpf` / `.tsv` (with focused
   helper-guard laws in `examples/memory_guard_obligations.tpf`, bounded
   multi-arity helper laws in `examples/memory_multi_arity_obligations.tpf`,
   bounded 2-hop chain laws in `examples/memory_chain_obligations.tpf`,
   loop/helper-call composition laws in
   `examples/memory_loop_call_obligations.tpf`, and nested loop/helper-call
   composition laws in `examples/memory_nested_loop_call_obligations.tpf`) —
   **168 proved / 0 open** proof-carrying certificate obligations modelling the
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
     the persistent heap unchanged;
   - multi-statement local blocks: zero/one/two chained non-escaping intervening
     lets select and preserve region allocation/rollback; escaping, closure-
     capturing, or shadowing intervening lets, missing witness, and tampered
     witness all fall back to GC and place the node at the persistent heap head;
   - branch-local control flow: both-consume, one-consume/one-inert, and nested
     branch plans select region allocation/rollback; condition reference/capture,
     branch escape/capture/shadow, missing branch-flow witness, and tampered
     witness all fall back to GC and GC heap allocation;
   - multi-arm match switch control flow: all-consume, guard+inert, and nested
     arm plans select region allocation/rollback; scrutinee/guard escape/
     capture, pattern-binder shadowing, arm escape/capture/shadow, missing or
     tampered `match-flow` witness all fall back to GC and GC heap allocation;
   - single-hop helper calls: safe simple and nested helper calls with matching
     pure non-escaping callee summaries select caller-scoped region allocation/
     rollback and preserve the persistent heap; scalar-pure guarded helper arms
     (simple and multi-arm) select the same caller-scoped region window and
     preserve heap/rollback, while impure guards (calls/allocations), guards
     escaping/capturing the helper parameter or outer names, guard-local
     shadowing, pattern mismatches, unknown helpers, higher-order/recursive/
     nested-call callees, escaping/storing/closure-capturing bodies, and
     missing or tampered callee-summary or guard-key witnesses fall back to GC
     and GC heap allocation; bounded multi-arity (arity 1..3) plain/guarded
     helper calls select caller-scoped region allocation/rollback and preserve
     heap, while extra-argument escape/store/capture/shadow, arity
     mismatches/over-arity, helper extra-parameter escape/store/capture/shadow,
     and missing/tampered arity/argument summary witnesses fall back to GC and
     GC heap allocation; bounded 2-hop pure helper chains (arity 2/3, guarded
     or plain) select caller-scoped region allocation/rollback and preserve the
     persistent heap, while direct/mutual recursion, chain depth >2, helper
     param/pattern/plan-bound shadowing, chain extra-argument escape/store/
     capture/allocation, and missing/tampered inner or outer chain witness
     values fall back to GC and GC heap allocation; helper call-sequence plans
     (`let r = helper tmp ... in rest`) compose with loop-tail/local-tail
     loops (arity 2/3 and 2-hop chains) to preserve per-iteration region reset
     while rejecting loop helper recursion, over-2-hop, extra-arg escape/
     allocation, helper/param/plan-bound shadowing, and missing/tampered loop
     `callee-summary` witnesses to GC and GC heap allocation; nested outer/
     inner self-tail loops with outer/inner helper callseq (arity 2/3 and
     bounded 2-hop chains) preserve per-level base reset without heap writes,
     while cross-level escape/shadowing, inner recursion/over-2-hop, outer
     extra-arg escape, and missing/tampered nested or loop `callee-summary`
     witnesses fall back to GC and GC heap allocation;
   - tail-recursive loop region reset: valid simple and plan-consuming loops
     select loop-region reset, preserve the persistent heap, restore the
     per-iteration region window and heap/region state exactly (O(1) region,
     zero persistent allocation); loop-carried escapes, stores, captures,
     shadowing, non-tail recursion, missing loop sites, and missing/tampered
     loop-reset witnesses fall back to GC and GC heap allocation;
   - local self-tail-recursive loop reset: valid simple and plan loops select
     local loop-region reset, preserve the persistent heap, restore the
     per-iteration region window/state exactly (O(1) region, zero persistent
     allocation); captured/escaping/stored/shadowed loop handles, mutual
     recursion/missing outer call, loop-carried escapes/stores/captures/
     non-tail recursion, and missing/tampered loop-reset or loop-handle
     witnesses fall back to GC and GC heap allocation;
   - multi-site loop bodies sharing one entry-base reset: valid two-site
     top-level and local loops select loop-region reset, preserve the persistent
     heap, restore the shared region base/state exactly (O(1) region, zero
     persistent allocation); cross-site/cross-iteration escapes, stores,
     captures, site/derived-binder shadowing, allocating tail/non-tail
     recursion, and missing/tampered `loop-sites` witnesses fall back to GC and
     GC heap allocation;
   - nested self-tail-recursive loops: valid top-level-outer/local-inner and
     local-outer/local-inner nested loops select per-level loop-region reset,
     preserve the persistent heap, restore each level's own base and exact
     heap/region state (bounded O(1) region, zero persistent allocation);
     cross-level handle escape, store, capture, shadowing, non-tail/mutual
     calls, and missing/tampered `loop-nested` witnesses fall back to GC and
     GC heap allocation.

3. `examples/memory_scalar_obligations.tpf` / `.tsv` (with focused guarded
   helper laws in `examples/memory_scalar_guard_obligations.tpf`, bounded
   multi-arity laws in
   `examples/memory_scalar_multi_arity_obligations.tpf`, bounded 2-hop chain
   fallback laws in `examples/memory_scalar_chain_obligations.tpf`, flat
   scalar-pure helper-inline/fallback laws in
   `examples/memory_scalar_helper_obligations.tpf`, and loop/helper-call
   composition fallback laws in
   `examples/memory_scalar_loop_call_obligations.tpf`, and nested loop/helper
   call fallback laws in
   `examples/memory_scalar_nested_loop_call_obligations.tpf`, bounded 2-hop
   scalar-inline law proofs in `examples/memory_scalar_chain2_obligations.tpf`,
   pure-helper local scalar-binding laws in
   `examples/memory_scalar_helper_let_obligations.tpf`, and helper conditional/
   branch/nested-match/guard-let laws in
   `examples/memory_scalar_helper_branch_obligations.tpf`, and branching
   helper-call composition laws in
   `examples/memory_scalar_helper_branch_call_obligations.tpf`, and sequential
   call-binding composition laws in
   `examples/memory_scalar_helper_callseq_compose_obligations.tpf`, three-call
   sequential helper composition laws in
   `examples/memory_scalar_helper_callseq_three_obligations.tpf`, branch-arm
   sequential call-binding laws in
   `examples/memory_scalar_helper_branch_seq_call_obligations.tpf`, and
   branching continuation calllet laws in
   `examples/memory_scalar_helper_calllet_branch_obligations.tpf`, and nested
   branching continuation calllet laws in
   `examples/memory_scalar_helper_calllet_nested_branch_obligations.tpf`, and
   nested outer-branch helper-call laws in
   `examples/memory_scalar_helper_branch_nested_call_obligations.tpf`) —
   **385 proved / 0 open** scalar-replacement / unboxed-leaf / guarded-arm /
   multi-statement-block / branch-flow / switch-flow / scalar-helper-inline /
   helper-chain-fallback / loop-reset obligations:
   - nested constructor trees destructure into exact ordered leaf slots and
     immediate integer leaf sums preserve arithmetic values;
   - fixed-length `p_list` values preserve length/order and slot projections;
     `p_num` first/second/mismatch multi-arm dispatch selects the right arm or
     falls back; local/arithmetic integer leaves preserve sums;
   - scalar allocation preserves the persistent heap and scoped region stack,
     writes leaf slots directly, and preserves nested/list/arithmetic slot
     values;
   - guarded scalar arm dispatch: true guard selects first arm, false guard
     moves to next arm, all-fail falls back to GC marker; guarded scalar run
     preserves heap/region on success and uses GC head on fallback; missing
     guard-plan/malformed guard certificates fall back to GC;
   - scalar verdict leaves heap/region unchanged and writes slots; region
     fallback preserves the heap; GC and unknown verdicts append at heap head;
   - valid scalar and multi-arm certificates select the scalar fast path; false
     site/obs predicates, guarded arms, wrong strategy/claims/kind, and
     malformed/missing-int-plan certificates fall back to GC;
   - multi-statement scalar blocks: one/two chained non-escaping intervening
     lets preserve scalar heap/region/slot behavior; escaping/capturing/
     shadowed intervening lets, missing witness, and tampered witness force GC
     allocation;
   - scalar branch flow: both-consume, one-consume/one-inert, and nested branch
     plans preserve scalar heap/region/slots; condition escape, branch escape/
     capture/shadow, missing branch-flow witness, and tampered witness force GC
     allocation;
   - scalar multi-arm switch flow: all-consume, guard+inert, and nested arm
     plans preserve scalar heap/region/slots; scrutinee/guard escape/capture,
     pattern-binder shadow, arm escape/capture/shadow, missing or tampered
     `match-flow` witness force GC allocation;
   - flat scalar-pure helper calls (arity 1..3, including scalar-pure guarded
     arms, callseq result bindings, top-level/local loop callseq and nested
     loop flat-helper callseq, and helper arms with up to four local scalar
     bindings, scalar-pure conditional branches with local bindings,
     scalar-pure guards with local scalar bindings, nested scalar-pure matches
     with non-shadowing binders, chain/loop-callseq branch helpers, and outer
     helper branch arms directly calling flat inner helpers with branch-chain and
     nested branch-tail summary keys, branch-arm sequential call-binding seq-arm
     keys, and one/two/three sequential local call bindings with call-chain
     summary keys) are scalar-inlined: scalar selection writes no region node,
     opens no call-depth window, preserves heap/region, writes leaves directly
     to frame slots, and composes with loop reset (flat outer helper and
     bounded 2-hop chain scalar-inlined; >2-hop chains and shape-incompatible
     chain patterns stay region); local scalar bindings that shadow pattern
     binders, nested-match binders, or plan/temp names, or exceed the
     four-binding/branch budget, fall back to the certified region call window,
     while extra-parameter/helper shadowing, heap constructors, closures,
     non-inner calls, escapes, stores, >2 sequential calls, missing/tampered
     (including branch-chain/call-chain keyed) witnesses, and impure branches
     or helpers fall back to GC;
     escaping/capturing/store/shadow/recursive helpers reject scalar and fall
     back to GC or region as applicable; bounded 2-hop scalar-compatible chains
     (arity 2/3, including local loop and nested loop mixed flat/chain sites)
     select scalar inline with zero region-node writes and preserved heap/slots,
     while over-2-hop and shape-incompatible chains stay on the caller-scoped
     region path; missing/tampered helper summary
     witnesses fall back to GC and GC heap allocation; extra-argument escape/
     store/capture/shadow and arity mismatches fall back to GC;
   - tail-recursive loop reset fallback: valid simple/plan loops use the
     loop-region reset path and preserve heap/slots and exact state (O(1)
     region, zero persistent allocation); loop-carried escapes, stores,
     captures, shadowing, non-tail recursion, missing loop sites, and missing/
     tampered loop-reset witnesses fall back to GC and GC heap allocation;
   - local self-tail loop reset fallback: valid simple/plan local loops use the
     local loop-region reset path and preserve heap/slots/exact state (O(1)
     region, zero persistent allocation); captured/escaping/stored/shadowed
     loop handles, mutual recursion/missing outer call, loop-carried escapes/
     stores/captures/non-tail recursion, and missing/tampered loop-reset or
     loop-handle witnesses fall back to GC and GC heap allocation;
   - multi-site loop bodies: valid two-site top-level/local loops fall back to
     shared entry-base loop-region reset and restore heap/region/slots state
     (O(1) region, zero persistent allocation); cross-site escapes, stores,
     captures, shadowing, allocating/non-tail recursion, and missing/tampered
     `loop-sites` witnesses fall back to GC and GC heap allocation;
   - nested self-tail loops: valid top-level-outer/local-inner and
     local-outer/local-inner nested loops fall back to per-level loop-region
     reset and restore heap/region/slots state exactly (bounded O(1) region,
     zero persistent allocation); cross-level escape/store/capture/shadow,
     non-tail/mutual calls, and missing/tampered `loop-nested` witnesses fall
     back to GC and GC heap allocation;
   - accepted scalar runs preserve heap/region, rejected/malformed runs use GC
     allocation.

`examples/memory_refinement_check.py` additionally performs **1581**
ordered/absence source-contract checks covering the region/scalar checkers
(obligation replay and all fallback branches), the scalar emitter's absence of
heap/region allocation operations, the flat/bounded 2-hop scalar-helper
certificate predicate (`mc_callee_expr_scalar_inline_ok` with its four-binding
budget, scalar-pure conditional/nested-match branch support, guard local
bindings, and pattern/extra/plan/temp shadow checks, and shadow-aware
`mc_plan_scalar_ok`), branching helper-call target/region/plan/key contracts
(`mc_chain_call_target_allowed`/`mc_chain_branch_arm_region_ok`/
`branch_scalar_ok`/`mc_chain_branch_arm_keys`/`mc_chain_branch_matches_val`),
AOT `find_aot_helper`/`emit_scalar_helper_extras`/
`emit_scalar_helper_body`/`emit_scalar_chain_target`/`emit_scalar_chain_arm`/
`emit_scalar_chain_branch_body`/`emit_scalar_chain_branch`/
`emit_scalar_chain_call_at`/`emit_scalar_chain_callseq`/
`emit_scalar_chain_after_first`/`emit_scalar_chain_tail`/
`emit_scalar_outer_helper_body`/callseq inline emission with no heap/region/
call-window instructions, sequential calllet target/region/scalar/key contracts
(`mc_chain_seq_arm_region_ok`/`mc_chain_seq_matches_val`/
`seq_call_scalar_ok`/`mc_chain_seq_call_keys`/`mc_chain_cont_call_keys` and
branch-continuation validation),
scalar branch result-type estimation
(`quick_expr_ty`/`quick_arms_target_ty` peeling scalar lets/conditionals so
immediate branch results are not boxed), callseq slot sizing including outer/
inner chain extra slots, branch-call temp slots, and four local scalar-binding
slots, and that `core_aot_x64`
selects scalar -> region -> GC baseline with verified certificates at each
gate. These are deterministic structural checks
over the emitted Tuna builders/source, not an independent binary proof.

## 5. End-to-end conformance and before/after benchmark

`examples/memory_strategy.tuna` and the focused helper-call fixture
`examples/memory_call_strategy.tuna` (split out so the full parity matrix fits
the self-hosted AOT build fuel budget) are the annotation-free conformance
workloads:

- `stack`, `named`, `named_ints`, `scalar_ints`, `stem`, `nested`, `chained`,
  `ints`, `list_ints`, `list_num`, `num_leaf`, and `arith_leaf` exercise
  automatic inferred scalar/region allocation, including named local bindings,
  multi-node nested/chained constructor trees, tree-handle leaves, fixed-length
  `p_list` destructuring, `p_num` literal leaf checks, multi-arm scalar matches,
  and unboxed immediate/local/arithmetic integer leaves;
- `guard_scalar` and `guard_next` exercise scalar-certified guarded arms
  (guard true selects first arm; false guard falls through to the next arm);
- `guard_region` exercises a guarded named match whose guard contains a function
  call, stays non-scalar-certified, and falls through to the inferred region
  path;
- `multi_scalar`, `multi_scalar_shadow`, `multi_region`, `multi_escape`, and
  `multi_shadow` exercise multi-statement local blocks: valid chained
  intervening lets for scalar and region paths, lexical preservation when an
  intervening let shadows a variable captured by the constructor leaves,
  escaping intervening rhs fallback to GC, and shadowing of the bound name
  fallback to GC;
- `branch_scalar_*`, `branch_region_*`, `branch_nested_*`,
  `branch_scalar_alloc_*`, and `branch_region_alloc_*` exercise certified
  if/else branch plans: both branches consuming `x`, one consuming and one inert
  branch, nested branches, branch-local lets with heap allocations that must
  survive per-branch region rollback, and lexical scope preservation; negative
  modes `branch_cond_escape`, `branch_escape_*`, `branch_capture_*`, and
  `branch_shadow_*` exercise rejection of condition/branch reference, capture,
  or shadowing back to GC;
- `switch_scalar_*`, `switch_region_*`, `switch_region_alloc_*`,
  `switch_scalar_nested`, and `switch_arm_*` exercise certified multi-arm match
  switch plans with guards, arm-local lets, nested if/match composition,
  per-arm region rollback with persistent arm-local allocations, inert arms,
  and negative scrutinee/guard/arm escape, capture, and shadowing fallback;
- `call_sum`, `call_big`, `call_preserve_t`/`call_preserve_f`, `call_branch`,
  `call_switch_1`/`call_switch_2`/`call_switch_inert`, `call_guard`, and
  `call_guard_false` exercise flat scalar-pure helper calls (simple and nested
  helper patterns, scalar-pure guarded arms, branch/switch arms): these are
  scalar-inlined with no region node write and no call window, while preserving
  an outer persistent allocation across the surrounding named binding; negative
  modes `call_escape`, `call_store`, `call_capture`, `call_guard_impure`,
  `call_guard_escape`, `call_guard_capture`, `call_guard_store`, and
  `call_guard_shadow` exercise rejected helper summaries and impure/escaping/
  capturing/storing/shadowing guards falling back to GC/region/fallback with
  parity; `call_nested` exercises a scalar-compatible 2-hop chain that is
  scalar-inlined with zero region-node writes; `call_arity2_true`/`call_arity2_false`/
  `call_arity3_true`/`call_arity3_false` exercise flat arity-2/3 guarded helper
  calls that are scalar-inlined, while negative modes
  `call_arity2_impure`/`call_arity2_capture`/`call_arity2_shadow`/
  `call_arity2_extra_escape`/`call_arity2_extra_store` exercise rejected
  multi-arity summaries and extra-argument escapes/stores/captures/shadowing
  with parity; `call_chain_true`/`call_chain_false` exercise the certified
  bounded 2-hop arity-2 guarded scalar-compatible helper chain (scalar-inlined
  with zero region-node writes), and negative modes
  `call_chain_bad_arg`, `call_chain_param_escape`, `call_chain_capture`,
  `call_chain_too_long`, `call_chain_direct_rec`, `call_chain_impure`,
  `call_chain_shadow_t`/`call_chain_shadow_f` exercise rejected extra-arg
  allocation/escape/capture, over-2-hop, direct-recursion, impure-guard, and
  plan-bound helper shadowing fallback with parity;
  `examples/memory_loop_call_strategy.tuna` exercises top-level/local loop
  bodies with call-sequence helper result bindings: `loop_call_region` and
  `loop_call_arity3_region` flat utilities are scalar-inlined per iteration
  (zero region node writes), while `loop_call_chain_region`,
  `local_loop_call_region`, and `local_loop_call_chain_region` cover flat and
  bounded 2-hop scalar-compatible chain loop callseq sites, all scalar-inlined
  per iteration; negative
  modes
  negative modes `loop_call_impure`, `loop_call_rec`, `loop_call_capture`,
  `loop_call_extra_escape`, `loop_call_too_long`, `loop_call_shadow`, and
  `loop_call_rest_escape` exercise rejected helper/guard/recursion/capture/
  extra-arg/over-2-hop/shadow/rest-escape composition with VM/AOT parity;
  `examples/memory_nested_call_strategy.tuna` extends parity to nested outer/
  inner loops with `nested_call_valid` and `local_nested_call_valid`
  (mixed outer flat + inner 2-hop chain and local outer 2-hop chain + inner
  flat helper callseq, both scalar-inlined with zero region-node writes), while
  negative modes `nested_call_cross_escape`,
  `nested_call_shadow`, `nested_call_recursion`, `nested_call_rest_escape`,
  `nested_call_outer_escape`, and `nested_call_over2hop` exercise cross-level
  escape/shadow/recursion/rest-escape/outer-extra/over-2-hop rejection parity;
- `loop_region`, `loop_branch`, `loop_switch`, and `loop_helper`/
  `loop_helper_base` exercise certified top-level tail-recursive loops with
  match/branch/switch/helper consuming plans, guarded scalar-pure region
  consumption, per-iteration region reset and zero persistent GC allocation;
  negative modes `loop_escape`, `loop_store`, `loop_capture`, `loop_shadow`,
  and `loop_nontail` exercise loop-carried escape/store/capture/shadow/
  non-tail rejection with parity;
- `local_region`, `local_branch`, `local_switch`, and `local_helper`/
  `local_helper_base` exercise local `let rec` self-tail-recursive loops with
  per-iteration local loop-reset and zero persistent GC allocation; negative
  modes `local_escape`, `local_store`, `local_capture`,
  `local_capture_helper`, `local_shadow`, `local_nontail`, `local_alloc`, and
  `local_mutual` exercise loop-carried escape/store/capture/helper-capture/
  shadow/non-tail/allocating-tail/non-self-call rejection with parity;
- `multisite` and `local_multisite` exercise two sequential temporary region
  sites per iteration (consumed by guarded region plans) sharing the loop
  entry-base reset for top-level and local loops; negative modes
  `multisite_escape`, `multisite_store`, `multisite_capture`, and
  `multisite_shadow` exercise cross-site/cross-iteration escape, store,
  capture, and shadow rejection with parity;
- `nested_loop_region` and `local_nested_loop_region` exercise an inner local `let rec` self-tail loop
  nested inside a top-level or local outer self-tail loop with per-level
  region-base save/reset; negative modes `nested_escape`, `nested_store`,
  `nested_capture`, and `nested_shadow` exercise cross-level escape, store,
  capture, and parameter shadowing rejection with parity;
- `gc`, `literal`, and `fallback` exercise safe GC fallback paths;
- `store` stores a named local constructor in an escaping constructor and
  `escape` returns a named binding, exercising conservative escape rejection
  and the GC path.

`test-memory-strategy` runs the workload built both non-AOT (pure GC baseline)
and `--aot` under normal execution and under all `TCVM_GC_MODE=0|1|2` modes
with `TCVM_GC_STRESS=1`, asserting byte-for-byte identical observable outputs.

It also builds and runs `examples/memory_certificate_check.tuna` under both VM
and AOT. That workload constructs valid direct/named region certificates and
scalar certificates (asserted `#region` / `#scalar`) and deliberately
rejected/malformed ones (asserted `#gc`): rejected pattern, escaping/store/
closure-captured named bindings, wrong witness, missing obligation, duplicate
obligation, unknown obligation, malformed obligation, false claims, malformed
non-boolean claims, wrong strategy, malformed certificate, direct/named kind
mismatch, fixed-list length mismatch, scalar-pure guarded arm acceptance,
call-guard scalar rejection, missing `int-leaf-plan`/`scalar-guards`, tampered
guard expressions, scalar-ineligible/tampered/malformed scalar certificates,
valid intervening-let scalar/region certificates (including chained lets),
escaping/capturing/shadowing/pattern-shadowing intervening lets, valid branch
flow scalar/region/inert certificates, condition/branch escape, capture,
binding shadow, pattern shadow, valid multi-arm switch scalar/region/nested
certificates, scrutinee/guard escape, pattern-binder shadow, arm escape/capture/
shadow, valid flat scalar-pure helper scalar certificates (direct calls,
scalar-pure guarded arms, arity-2/3 helpers, callseq result bindings, scalar
inline checks returning `#scalar`, valid helper local scalar bindings
(single/multiple/chain/callseq/loop), scalar-pure helper conditional branches,
guard local bindings, nested scalar matches/binders, chain and loop-callseq
branch helpers, branching helper-call arms (if/guard/match/callseq/loop,
shape/budget region fallback, unknown/impure/shadow/extra-escape/witness GC
fallback), sequential one/two/three-call helper arms (one/two/three/guard/second-extra/
callseq/loop, shape/budget region fallback, unknown/impure/shadow/escape/
four-call/witness GC fallback), and a focused calllet-branch fixture
(`examples/memory_calllet_branch_check.tuna`) for branching continuations
over call-binding results (one/two/three-call, nested pure arms, nested call arms up
to two branch levels, depth-three region fallback, guard, callseq/loop,
shape/budget region fallback, unknown/impure/shadow/escape/witness GC
fallback), nested outer helper branch-call arms (two-level scalar inline,
three-level region fallback, guard/callseq/loop, shape/budget region fallback,
impure/shadow/witness GC fallback), and branch-arm sequential calllet arms
(two/three-call scalar, guard/nested/loop scalar, shape/budget region fallback,
four-call/impure/shadow/witness GC fallback), pattern/temp/binder/plan-shadow and
binding-budget/branch-budget region fallback, extra-param shadow/constructor/
call/impure/escape/witness-tamper GC fallback, valid scalar 2-hop chain
acceptance,
shape-incompatible chain region fallback, and rejected scalar shadow/
recursive/impure/escaping/capturing/store/missing-witness/tampered-witness/
rest-escape cases returning `#gc`), valid single-hop
helper call region certificates (simple, nested, branch/switch arms,
scalar-pure guarded single- and multi-arm helpers) and rejected unknown/
recursive/escaping/storing/capturing/higher-order/internal-binding/impure-
guard/guard-escape/guard-capture/guard-store/guard-shadow/missing-summary/
tampered-summary helper calls, valid arity-2/3 plain and guarded multi-argument
helper call certificates, and rejected multi-arity extra-arg escape/allocation/
capture/shadow, arity mismatch, helper param shadow, guard escape, and
missing/tampered summary witnesses, valid 2-hop arity-2/3 chain certificates
and rejected direct/mutual recursion, over-2-hop, helper/pattern/plan-bound
shadowing, extra-arg escape/allocation, and missing/tampered chain witnesses,
valid scalar 2-hop chain acceptance and shape-incompatible region fallback,
scalar shadow/recursive/impure/store/missing/tampered rejection, valid
top-level/local loop-tail
certificates composed with arity-2/3 helper and chain call-sequence summaries,
and rejected loop helper recursion, over-2-hop, missing helpers, extra-arg
escape/allocation, loop-param callee shadow, rest escape, and missing/tampered
loop `callee-summary` witnesses, valid nested outer/inner loop helper-callseq
and chain certificates and rejected cross-level escape/shadowing, inner
recursion/over-2-hop, rest/outer-extra escape, missing helpers, and missing/
tampered nested or inner local `callee-summary`/`loop-nested` witnesses,
valid loop-region/branch/switch/helper loop certificates, loop-carried escape/
store/capture/shadow/non-tail/arity/no-site rejection, missing/tampered
`loop-reset` witnesses, valid local loop-region/branch/switch/helper loop
certificates, local loop handle escape/store/capture/shadow, missing outer
call, mutual recursion, helper capture, local non-tail/carried escape,
missing/tampered `loop-sites`/`loop-reset`/`loop-handle` witnesses, valid
two-site top-level/local loop certificates with ordered site-list witness,
cross-site escape/store/capture/shadow and non-tail rejection, and missing or
tampered `intervening-lets`/`branch-flow`/`match-flow`/`callee-summary`
witnesses, plus valid nested top-level/local and local/local loop certificates
with ordered `loop-nested` descriptors, missing/tampered `loop-nested` (top and
local) witnesses, and cross-level escape/store/capture/shadow rejection.

It also performs a deterministic before/after three-way benchmark on a
2,200,000-iteration workload (all variants return the identical result):

- **baseline GC (`gc`)**: escaping named binding stays on the baseline GC path
  (one persistent fork + one boxed immediate integer per iteration):
  deterministic allocation-operation count `2N = 4,400,000`, measured GC events
  >0 (currently 2), slowest wall time;
- **region (`region`)**: certified region-only named binding with a nested
  pattern over a tree leaf writes one temporary region node and boxes the
  integer leaf per iteration (`N = 2,200,000` persistent box allocations and `N`
  scoped region node writes),
  triggers GC on the persistent boxes (currently 1 event), and avoids
  persistent fork allocation;
- **scalar (`scalar`)**: certified scalar-replaced multi-arm named match with a
  fixed `p_list`, refutable `p_num` literal arm, and unboxed arithmetic leaf
  performs zero persistent allocations, zero region node writes, and zero GC
  events (`0`), with measured wall-time speedup (currently ~3.8x on the test
  machine; asserted only to be faster than both other variants to avoid timing
  flakiness).

GC events and wall time are measured directly. The benchmark's allocation
counts are the deterministic per-iteration emitted-path operation counts
multiplied by `N`, validated against the source refinement checks and the
runtime GC-event hierarchy; the runtime intentionally does not expose a global
allocation counter.

The same benchmark also runs a separate **loop region-reset** workload over
`N = 2,200,000` tail-recursive iterations (larger than the default region node
arena capacity). Each iteration allocates one temporary region fork
(`region_writes = 2,200,000`), matches it through a guarded region-only plan,
and resets the iteration region window before the self-tail-call back-edge, so
the live region depth is constant (`region_depth = 1`, O(1) region space),
persistent allocation operations are `0`, and measured GC events are `0`; the
result is `2200000` with wall time reported alongside the three-way benchmark.
A matching `local_loop_work` benchmark runs the same 2,200,000-iteration
workload as a local `let rec` self-tail loop; the local loop-reset path also
reports `region_writes = 2,200,000`, `region_depth = 1`, `gc_events = 0`, and
`allocs = 0`. Two additional 2,200,000-iteration benchmarks
(`multisite_loop_benchmark` for top-level and
`local_multisite_loop_benchmark` for local loops) create and consume **two**
sequential certified temporary region sites per iteration across both branch
arms; both report `region_writes = 4,400,000` (two per iteration),
`region_depth = 1` (shared O(1) entry-base reset), `gc_events = 0`, and
`allocs = 0`. Two nested-loop benchmarks (`nested_loop_benchmark` top-level
outer with inner local loop, and `local_nested_loop_benchmark` local outer with
inner local loop) run 1,100,000 outer iterations each with 2 inner iterations,
i.e. 3,300,000 total loop iterations and 3,300,000 temporary region writes,
with each level saving/restoring its own base slot; both report
`region_writes = 3,300,000`, `region_depth = 1`, `gc_events = 0`, `allocs = 0`,
and identical result `3300000`. A zero-alloc guarded-helper inline
benchmark (`guard_call_benchmark`) runs 2,200,000 iterations, each creating a
temporary pair and scalar-inlining a scalar-pure guarded flat helper whose arm
uses a local scalar binding; it reports `region_writes = 0`,
`region_depth = 0`, `gc_events = 0`, `allocs = 0`, and identical result
`2200000` (observed ~13 ms). A zero-alloc local scalar-binding helper benchmark
(`helper_let_call_benchmark`) runs 2,200,000 iterations of a guarded flat
helper with two local scalar let bindings, reporting `region_writes = 0`,
`region_depth = 0`, `gc_events = 0`, `allocs = 0`, and identical result
`2200000` (observed ~16 ms). A zero-alloc scalar conditional/branch helper
benchmark (`cond_let_call_benchmark`) runs 2,200,000 iterations whose guarded
flat helper evaluates a local scalar-binding guard, an if branch with local
bindings, and a nested scalar match with local bindings; it reports
`region_writes = 0`, `region_depth = 0`, `gc_events = 0`, `allocs = 0`, and
identical result `2200000`. A zero-alloc branching scalar helper-call benchmark
(`branch_call_call_benchmark`) runs 2,200,000 iterations whose guarded outer
helper arm branches to direct calls of flat inner scalar helpers; it reports
`region_writes = 0`, `region_depth = 0`, `gc_events = 0`, `allocs = 0`, and
identical result `2200000`. A zero-alloc sequential multi-call scalar helper
benchmark (`calllet_call_benchmark`) runs 2,200,000 iterations whose guarded
outer helper arm binds two sequential direct calls of an inner flat helper and
sums them; it reports `region_writes = 0`, `region_depth = 0`, `gc_events = 0`,
`allocs = 0`, and identical result `4400000`. A zero-alloc three-call sequential
helper benchmark (`calllet_three_call_benchmark`) runs 2,200,000 iterations
whose guarded outer arm binds three sequential flat inner calls then branches on
the third result to another scalar-inlined inner call; it reports
`region_writes = 0`, `region_depth = 0`, `gc_events = 0`, `allocs = 0`, and
identical result `2200000`. A zero-alloc branching-continuation call-binding
benchmark (`calllet_branch_call_benchmark`) runs 2,200,000 iterations whose
guard-driven outer arm binds two sequential inner calls and branches on the
result to another scalar-inlined inner call; it reports `region_writes = 0`,
`region_depth = 0`, `gc_events = 0`, `allocs = 0`, and identical result
`2200000`. A zero-alloc branch-arm sequential calllet benchmark
(`branch_seq_call_benchmark`) runs 2,200,000 iterations of a guarded outer
helper whose branch arm binds three sequential flat inner calls then sums them
purely; it reports `region_writes = 0`, `region_depth = 0`, `gc_events = 0`,
`allocs = 0`, and identical result `8800000`. A zero-alloc nested outer-branch helper-call benchmark
(`branch_nested_call_benchmark`) runs 2,200,000 iterations of a guarded flat
outer helper whose arm body branches through two nested scalar-pure
conditionals to a leaf scalar-inlined inner helper call; it reports
`region_writes = 0`, `region_depth = 0`, `gc_events = 0`, `allocs = 0`, and
identical result `2200000`. A zero-alloc nested branching-continuation calllet benchmark
(`calllet_nested_branch_call_benchmark`) runs 2,200,000 iterations whose
guarded calllet arm branches through two nested scalar-pure conditionals to a
leaf scalar-inlined inner call; it reports `region_writes = 0`,
`region_depth = 0`, `gc_events = 0`, `allocs = 0`, and identical result
`2200000`. A bounded multi-arity guarded-helper inline
benchmark (`multi_arity_call_benchmark`) runs 2,200,000 iterations of an
arity-3 guarded flat helper call with two extra caller arguments, reporting
`region_writes = 0`, `region_depth = 0`, `gc_events = 0`, `allocs = 0`, and
identical result `2200000` (observed ~15 ms). A bounded 2-hop helper-chain
benchmark (`chain_call_benchmark`) runs 2,200,000 iterations creating a
temporary scalar pair and calling an outer certified helper that tail-calls an
inner flat scalar-pure helper whose arms contain local scalar bindings; both
helpers are scalar-inlined, reporting `region_writes = 0`, `region_depth = 0`,
`gc_events = 0`, `allocs = 0`, and identical result `2200000` (observed ~16 ms). Certified
helper-call loop benchmarks (`loop_call_benchmark` and
`local_loop_call_benchmark`) run 2,200,000 tail-recursive iterations each:
every iteration creates a temporary pair and runs a call-sequence helper
result binding. `loop_call_benchmark` uses a flat arity-2 helper and
`local_loop_call_benchmark` uses a bounded scalar-compatible 2-hop chain;
both sites are scalar-inlined with `region_writes = 0`, `region_depth = 0`,
`gc_events = 0`, `allocs = 0` (observed ~15-16 ms) while the certified loop
reset still runs; the count `region_writes` reports temporary region-node
writes, not the O(1) loop-base reset store. Nested helper-call loop benchmarks
(`nested_loop_call_benchmark` and `local_nested_loop_call_benchmark`) run
1,100,000 outer iterations with 2 inner local self-tail iterations each
(3,300,000 total loop iterations). Both mix flat and bounded 2-hop
scalar-compatible chain callseq sites and scalar-inline every site:
`region_writes = 0`, `region_depth = 0`, `gc_events = 0`, `allocs = 0`
(observed ~24 ms during the last run), and identical result `3300000`.

## 6. Honest limits / next work

This is a pre-alpha specialized strategy with proof-carrying certificates and a
first scalar/unboxing performance slice, not the full adaptive memory system:

- escape analysis is syntactic and intentionally local: it recognizes direct
  destructuring and named constructor bindings consumed by a match either
  immediately, after a bounded chain of simple non-recursive intervening
  `let y = rhs` bindings, or through certified branch/switch plans (boolean
  `if`/two-arm branches and multi-arm `match` switches, including arm guards,
  arm-local lets, and nested if/match composition) where scrutinees, guards,
  and inert arms neither reference/capture nor shadow the bound name and every
  consuming arm locally matches it; single-hop helper calls are certified only
  for a direct sole-variable call `f(x)` to a known non-recursive local arity-1
  helper whose body is a local match on its parameter with pure/non-allocating
  scalar arms (including scalar-pure guards over arm pattern binders and
  extra parameter binders) for arity 1..3, bounded pure scalar extra arguments
  (no lets/calls/constructors/closures/strings), and caller-compatible leaf
  patterns; helpers with impure/escaping/capturing/shadowing guards, extra
  argument escape/store/capture/shadow, arity mismatches or arity >3, nested
  matches, calls, closures, recursion, internal subtree bindings, straight-line
  chains deeper than 2 hops, or mutual recursion remain rejected; bounded
  2-hop chains are certified only when the outer arm directly calls a known
  flat inner helper on the matched parameter with pure scalar extra arguments
  or uses a bounded one-level scalar-pure branch whose arms directly call flat
  inner helpers or pure scalar expressions, while helper/pattern/plan-bound
  shadowing, extra-arg escape/store/capture/allocation, recursive or over-2-hop
  inner targets, invalid branch-call shapes/guards, and missing/tampered
  (including branch-chain/call-chain keyed) witnesses fall back to GC/region;
  flat
  scalar-pure helper calls of arity 1..3 and bounded 2-hop chains whose outer
  and inner helpers are both scalar-compatible (including scalar-pure guarded
  inner arms, callseq sites in loops, branching outer arm inner calls, and
  one/two/three sequential local call bindings before scalar continuations) are
  scalar-inlined only when every helper body is a local match with pure scalar
  guards/arm expressions (including scalar-pure conditionals and nested scalar
  matches), at most four nested local scalar bindings/branch-budgeted
  subexpressions with scalar RHS/body expressions and no pattern/binder/
  extra/plan/temp shadowing (no heap constructors/closures/calls/escapes/
  stores), and caller-shape-compatible patterns; local bindings over the
  four-slot bound/branch budget or shadowing pattern/binder/plan/temp names,
  inner shape/budget mismatches, chains deeper than 2 hops, shape-incompatible
  chain patterns, over-2-hop chains, nested branch-call expressions beyond one
  branch level, inner-helper-body calls, and missing/tampered certificates
  remain on the region or GC fallback; scalar inlining covers only the shared
  plan positions (direct/branch/switch/callseq) rather than arbitrary call
  expressions; tail-recursive loop
  region reset is certified for self-tail-recursive loop bodies (top-level
  `def rec` and local `let rec`) with a certified region named site consumed by
  a match/branch/switch/pure helper plan, allocation-free loop/tail
  expressions, multiple sequential certified region sites sharing the entry-base
  reset, and no loop-carried or cross-site temp/pattern-handle escape, store,
  capture, shadowing, or non-tail recursion; local loops additionally require
  the outer body to call the local loop directly with no handle escape/store/
  capture/shadow or mutual/non-self calls; nested self-tail loops (an inner
  local `let rec` loop inside a certified top-level or local loop) are
  certified with separate per-level base slots and an explicit `loop-nested`
  witness (including nested inner helper/chain summary keys), and both outer
  and inner loops may use certified arity-1..3/2-hop helper callseq windows
  while rejecting cross-level escape/store/capture/shadow, recursion,
  over-2-hop chains, outer extra-arg escape, and missing/tampered witnesses;
  deeper arbitrary
  nestings beyond this certified inner-local shape, mutually recursive
  functions, loops carrying region handles across iterations, general
  interprocedural/control-flow escape and lifetime analysis, arbitrary loops
  over temporary regions, call/cc-style control flow, and exceptions remain
  future work);
- scalar replacement is intentionally conservative: patterns cover irrefutable
  binders, fixed-length `p_list`, and no-allocation refutable
  `p_num`/`p_bool`/`p_leaf` leaves; named scalar promotion covers multi-arm
  matches with scalar-pure guards (local scalar lets, conditionals, and scalar
  matches are allowed; calls/constructors remain region-only), and flat
  scalar-pure helper calls of arity 1..3 (including scalar-pure guarded arms,
  branching outer-arm calls to flat inner helpers, and callseq result bindings)
  are scalar-inlined with no region node/call window when the helper body is a
  flat pure local-match expression over pattern binders and extra parameters
  (with scalar-compatible inner calls bounded to up to two nested branch
  levels in outer helper arms and calllet continuations, and branch-arm
  sequences of up to three inner calls followed by a pure scalar continuation;
  deeper nested branch-call chains and over-three-call branch-arm sequences
  stay region/GC),
  with scalar-compatible
  patterns and no plan/environment shadowing; bounded 2-hop chains whose outer
  and inner helpers are both scalar-compatible are also scalar-inlined, while
  helper bodies containing `e_let`/calls/constructors/closures, chains deeper
  than 2 hops, shape-incompatible chain patterns, impure/escaping/capturing/
  store/shadow/recursive helpers, extra-arg escapes, arity mismatches, and
  missing/tampered witnesses fall back to the certified region call window or
  GC, while string-literal/rose patterns and variable-length lists stay on the
  region/GC paths; loop-reset certification
  is region-strategy evidence (scalar loops may still be selected by the
  scalar cert when scalar-eligible, but the loop reset contract and laws are
  proved against the region-reset path and fallback); unboxing covers scalar
  leaves whose AOT representation is already immediate/unboxed (immediate
  `e_num`, local `e_var` typed `#int`, arithmetic integer expressions), not
  general unboxed aggregate layouts or vectorisation;
- the trusted checker is small pure-Tuna code over compiler ASTs, while the
  proof kernel checks the abstract certificate/fallback/scalar laws in
  `examples/memory_certificate_obligations.tpf`,
  `examples/memory_guard_obligations.tpf`,
  `examples/memory_multi_arity_obligations.tpf`,
  `examples/memory_chain_obligations.tpf`,
  `examples/memory_loop_call_obligations.tpf`,
  `examples/memory_nested_loop_call_obligations.tpf`,
  `examples/memory_scalar_obligations.tpf`,
  `examples/memory_scalar_guard_obligations.tpf`,
  `examples/memory_scalar_multi_arity_obligations.tpf`,
  `examples/memory_scalar_chain_obligations.tpf`,
  `examples/memory_scalar_helper_obligations.tpf`,
  `examples/memory_scalar_loop_call_obligations.tpf`,
  `examples/memory_scalar_nested_loop_call_obligations.tpf`,
  `examples/memory_scalar_chain2_obligations.tpf`,
  `examples/memory_scalar_helper_let_obligations.tpf`,
  `examples/memory_scalar_helper_branch_obligations.tpf`, and
  `examples/memory_scalar_helper_branch_call_obligations.tpf`, and
  `examples/memory_scalar_helper_callseq_compose_obligations.tpf`, and
  `examples/memory_scalar_helper_callseq_three_obligations.tpf`, and
  `examples/memory_scalar_helper_branch_seq_call_obligations.tpf`, and
  `examples/memory_scalar_helper_calllet_branch_obligations.tpf`, and
  `examples/memory_scalar_helper_calllet_nested_branch_obligations.tpf`, and
  `examples/memory_scalar_helper_branch_nested_call_obligations.tpf`; a formal refinement proof that the
  checker and emitters equal their abstract models remains future work
  (currently bridged by package spec cases, conformance workloads, and
  deterministic source contract checks); the helper summary is passed as a
  trusted input table built by the compiler from its eligible local arity-1..3
  definitions, with the checker itself validating the selected helper/guard/
  chain predicates, and the refinement checks separately verify that table
  construction, guard-key/chain summary witnesses, call-sequence plan/result-
  slot emission and loop callee-summary witnesses, plan-bound shadow
  rejection, caller-scoped allocation/call/rollback ordering, strategy
  selection, loop certificate gating, loop-entry base save, reset-before-
  back-edge ordering, and nested per-level base-slot save/reset separation match
  the certified contract;
- non-AOT execution remains on the GC baseline;
- stack/region/scalar laws are kernel-checked over the abstract model and the
  compiler emits the certified paths, while conformance/GC-stress tests and
  deterministic refinement checks bridge to implementation behavior; full
  emitted-code refinement for this strategy remains future work;
- any unsupported, uncertified, or malformed-certificate site intentionally
  remains on the intact GC baseline, preserving the "GC is the total fallback"
  invariant.
