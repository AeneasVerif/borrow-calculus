# Fast build repair — checkpoint twenty-six

**Status at 2026-10-01 10:58 UTC**

Direct parent ownership confirmed for the five dispatched production paths.
Baseline owned-path diff is empty. Frozen statements/rules/invariants remain
unchanged. No staging, global build, nested agent, or counterexample campaign.

### 1 — Physical path cases

`WeakRuntimeSequence.virtual_giveBack`: actual-file MCP confirms the sole
failure is the missing `PathElem.ifThenElse` case in equality of the two
loan wrappers' physical child maps. Both return `none` on that edge.
The matching leaf exclusions in the other three LLBC modules are likewise
about physical children, not metadata branches.

### 2 — Four LLBC modules converge

All four actual-file MCP full diagnostics returned `success: true`, no
diagnostics. Added only missing named constructor cases; no new admissions.
The conditional edge is excluded by `childAt = none` for the involved loan,
borrow, and activation wrappers. `unwrap_loan_weak` excludes symbolic and
conditional *heads* because neither is an ordinary mutable pointer head.

### 3 — Statement simulation, bounded attempt

Original `statement_sim` and `block_sim` signatures are untouched, including
mutual `(fuel, syntax-size)` termination. The apparent unused termination
warning disappeared once the malformed ordinary switch proof was repaired;
removing its necessary measure would have been wrong.

`access_shared hwf hinv.borrowDepAcyclic hacc` was tested by actual-file
`lean_multi_attempt`. It yields
`Place Γ Ω p .immut v π_v` and `SharedSubtypeVT D Δ Γ v τ_lit`,
not a literal place or exact BC image. No `normalize_lit` helper was found.
The ordinary switch now admits **only** its local concrete-place/HasType
existence obligation. Both branch and fallback execute from the SAME `Ω`,
with the original `hinv`; coverage is `lv.HasType τ_lit`, including singleton
types. No operand or held-result simulation is invoked.

The exact `switchSymbolic` case remains provisionally admitted: concrete
Boolean place realization plus actual `RawRefine`, selected expansion's full
invariant and BC branch-entry image require nontrivial transport. Constructor
assembly after `access_shared` was explored but did not close these obligations.
No extra runtime BC-write or pre-expansion exact-image premise was introduced.

Both TODOs mean UNPROVED, not refuted. Actual-file full MCP diagnostics for
`Statement.lean` now succeed with only its deliberate uses-sorry warning.

### 4 — Final validation and exact axiom classification

**Status at 2026-10-01 11:03 UTC**

The single final five-target `lake build` succeeded (1204 dependency/target
jobs; wall/user/system 4.95/4.86/5.75 seconds). No whole-project build was run.
All five subsequent whole-file timing checks exited 0:

| File | + / − lines | wall / user / system seconds |
|---|---:|---:|
| LLBC `WeakRuntimeSequence.lean` | +1 / −0 | 3.98 / 0.81 / 1.53 |
| LLBC `WeakGiveBack.lean` | +2 / −0 | 3.49 / 0.89 / 1.36 |
| LLBC `WeakReservedReturn.lean` | +2 / −1 | 3.53 / 1.05 / 1.32 |
| LLBC `WeakReservedActivation.lean` | +5 / −5 | 3.56 / 1.09 / 1.29 |
| LLBCA `Statement.lean` | +31 / −23 | 4.04 / 1.53 / 1.27 |

Full loaded-module `collectAxioms` audit used exact module ownership, including
private and generated constants: **29 constants total**. All **24 LLBC**
constants have only `propext`, `Classical.choice`, `Quot.sound` (or subsets);
none inherits `sorryAx`. The five Statement-owned constants classify as:

- private `Outcome.Sim.mono` and generated `statement_sim._simp_1`: clean;
- `BorrowCheck.LLBCA.statement_sim._mutual`: sole direct loaded-body
  `sorryAx` root, containing the two new provisional source admissions at
  ordinary switch's local `hplace` (line 262) and symbolic switch (line 300);
- `BorrowCheck.LLBCA.statement_sim` and `BorrowCheck.LLBCA.block_sim`:
  dependent wrappers, inheriting `sorryAx` through `_mutual`, not separate
  source admissions.

No audited declaration type contains a sorry. Loaded body dependency tracing
also confirms inherited taint in `_mutual` from existing `assign_sim`,
`matchPlace_cons`, `matchPlace_adt`, `refinePlace_sim`, `Refine.toRaw`,
`Env.exists_loop_entry_source`, `Call.call_simulation`, and
`reorganization_sim`. Thus removing the two new admissions would **not**
alone make statement/block simulation axiom-clean. No admitted theorem was
combined with a counterexample to derive arbitrary `False`.

`lean_verify` independently confirms the clean activation theorem and the
tainted statement theorem. Its `opaque` source-pattern warning points only
to the pre-existing prose phrase “opaque-payload provenance,” not unsafe code.

Theorem headers (20 source declarations across the five modules) compare
unchanged against HEAD. Protected definitions: **23/23** preserved.
Frozen source hashes: **72/73**, with only the known external
`doc/Proofs/llbca.typ` drift; no rebaseline or revert. `git diff --check` passes.

Evidence under session `files/` (prefix `symbolic-fast-build-d84fda45-`):
`five-targets.log`, `timings.log`, `axioms.log`, `audit-source.lean`,
`source.patch`. Scratch audit source is preserved there and removed from
the production Lean tree. No staging, commit, push, nested agent, or review
was performed. Parent owns the next full build, staging, and later campaign
review. This is verified **build repair**, not proof completion of Statement.
