# Initial-view preparation foundations

**Status at 2026-09-30 09:52 UTC**

**Final outcome:** all four owned foundation modules repaired and fully
standard-axiom-only. Exactly the authorized auxiliary conditional-child
extension was made; all frozen invariants and language rules are unchanged.

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: `InitialViews.lean`, `InitialViewsEnv.lean`, `InitialViewsPlace.lean`,
`InitialViewsInvariant.lean` under `Sim/Refinement/Initial/`, this report and
optional `lean/SymbolicInitialViewsScratch.lean`. No Local/Transport expansion,
aggregator changes, staging/commits, reviewers or skill edits.
All73 frozen hashes and23 protected declarations match at entry.

### 1 — Authorized auxiliary representation repair

The root explicitly documents `InitialViews` as a proof-only pointwise
initial-shared-type transformation, not a frozen language relation or simulation
invariant. The owner's authorization applies: extend it to follow a conditional's
ACTUAL physical child while fixing its guard ID, bit and alternative BC
annotation exactly. Symbolic literals continue to use exact equality, preserving
ID, transparency and raw literal. Env.InitialViews keeps every binder/position
fixed and will not be altered.

The existing catch-all equality cannot establish `InitialViews.of_write`
below physical `.ifThenElse` when the nested initial shared type changes.
The faithful structural extension is:
```lean
| .ifThenElse s b v τ, .ifThenElse t c w σ =>
    (s, b, τ) = (t, c, σ) ∧ InitialViews D Δ Γ v w
```
Only this auxiliary case is to be added. The auxiliary inversion views must
expose the same unchanged header and related actual child, as they already do
for every other runtime wrapper. Public exact-current-view, read/path, graph,
place and full WF/ClosedCycles guarantees remain unchanged.

Baseline sizes: root997, Env218, Place253, Invariant164 lines.
**Status:** complete source inspection; no proof edits yet.

### Checkpoint 1 — Root relation and all root proofs repaired

**Status:** root actual-file MCP `success:true`, no diagnostics.
Added exactly the authorized conditional auxiliary case, keeping guard ID,
bit and alternate type equal and relating only the actual payload.
Symbolic values remain exact equality. Refl, arbitrary physical `of_write`,
identifier/child/read transport, exact `toBC_eq`, monotonicity and specialized
shared-subtype transport now handle conditionals. No new admission.

New `InitialViews.ifThenElse_inv` exposes the fixed header and related actual
payload for consumers. The old shared-subtyping proof is preserved; its added
conditional clauses recurse on the actual child with target local WF, while
the alternative BC shared relation is reused literally:
```lean
| ifThenElseElim hv hs hBC ih =>
    rw [hv] at hrel
    obtain ⟨w', rfl, hr⟩ := hrel.ifThenElse_inv
    exact .ifThenElseElim rfl (ih hr hw.1) hBC
```
This is true initial-view-specific transport, not the false arbitrary
ordinary-subtype shared-view preservation helper.

**Editing caution:** `split`'s old catch-all case18 became19. Mechanical
replacement must distinguish generic conditional case18 from contradiction
case18 under a known nonconditional source; whitespace-fuzzy patch matching
initially hit two generic cases, then was corrected with full context.
No proof/tactic bug or semantic blocker was inferred from that editing error.

**Saved:** yes. **Next:** explicit root import refresh, Env recognizer repair,
then conditional inversion/Place and full WF agreement transport.

### Checkpoint 2 — Environment/borrow graph transport repaired

**File:** InitialViewsEnv.lean. **Status:** actual-file MCP clean.
Only recognizer exhaustiveness was changed: the new conditional root case has
neither a current-borrow head nor mutable/cyclic loan head, so both recognizers
return None; the equality catch-all is now case19.
Env.InitialViews itself, binder/position preservation, lookup/read directions,
uniqueness and all counted borrow graph statements are unchanged.
The root dependency was explicitly refreshed once (8.7s elaboration).
**Saved:** yes. **Next:** faithful conditional constructor inversion interfaces.

### Checkpoint 3 — Inversion and exact Place transport repaired

**File:** InitialViewsPlace.lean. **Status:** actual-file MCP clean.
The two auxiliary inversion views now explicitly expose a conditional with
unchanged guard/bit/alternative and a related actual child, matching the
owner-authorized structural extension. Symbolic literals remain in the exact
equality branch. All old constructor guarantees are unchanged.
The public `Env.InitialViews.placeEval` proof needed no semantic change:
it transports the same finite actual PlaceEval derivation and exact path,
including runtime jumps. Conditional roots are handled only by the existing
Base rule; no new source-place projection was introduced.
**Saved:** yes. **Next:** preserve both global physical agreement fields in WF.

### Checkpoint 4 — Full WF/ClosedCycles and physical-write regression

**Status:** all four owned actual-file MCP checks are clean.
`Env.InitialViews.wellFormed` now reconstructs both symbolic agreement fields
through exact same-path `read_back`. Symbolic reads invert to the identical
symbol ID and complete Literal; conditional reads invert to the identical
guard/bit/alternative and a related old actual payload. The original source WF
then discharges agreement directly. Every old linkage/uniqueness field remains
present; no generic relocation or arbitrary shared-view oracle is used.
`Env.InitialViews.closedCycles` retains its exact original contract.

Added two positive root results:
`InitialViews.symbolic_iff` states exact ID and entire Literal equality;
`InitialViews.conditional_write_regression` performs a REAL physical
`.ifThenElse` write, lowering the contained shared borrow's initial type from
`bool` to the singleton `true`. It proves the source/target values differ while
their entire current BC views are equal:
```lean
have h := InitialViews.of_write hread hsub
  (.ifThenElse rfl rfl rfl (.base rfl rfl))
exact ⟨h, by simp, h.toBC_eq⟩
```
The conditional header and alternate branch are literally unchanged. This
regression would not be supported by the old conditional catch-all equality.

**Saved:** yes. **Next:** headline axiom checks, final bounded four-target build,
exhaustive audits including compiler companions, timing/freeze checks and cleanup.

### Checkpoint 5 — Full build and exhaustive standard-only audit

The final explicit four-target build passed, 789 jobs, **20.03s wall**.
Target elaboration: root9.4s, Env2.4s, Place2.8s, Invariant2.7s.
Only inherited warnings were replayed from unrelated admitted modules.

Actual-file ownership-based `Lean.collectAxioms` audit:

| Module | All constants | Nonstandard closures |
|---|---:|---:|
| InitialViews | 139 | 0 |
| InitialViewsEnv | 55 | 0 |
| InitialViewsPlace | 48 | 0 |
| InitialViewsInvariant | 45 | 0 |
| **Total** | **287** | **0** |

Every private/public/generated companion is included. No new or inherited
admission taints any owned result. Exact-view, Place transport, whole-WF and
ClosedCycles headlines separately passed `lean_verify`, with only standard
axioms. Root source scan flags the existing word “opaque” in two documentation
comments; these are not proof-valued opaque declarations or compiler warnings.

**Saved:** yes. **Next:** per-file timing, preservation checks and final
scratch/report handoff. InitialViewsLocal/Transport remain untouched and untested.

### Checkpoint 6 — Complete validated foundation handoff

**Status at 2026-09-30 10:01 UTC**

**Outcome:** all four assigned modules compile without errors or warnings,
with no new or inherited admission dependencies. Every current-view/read/back-
read/lookup/update, identifier/graph/Place transport and full WF/ClosedCycles
guarantee is retained.

**Explicit auxiliary-only definition/interface delta:**

- `InitialViews` gains one conditional case:
  `(s,b,τ)=(t,c,σ) ∧ InitialViews D Δ Γ v w`.
  It preserves the exact constructor, guard, bit and alternative annotation;
  only the ACTUAL child can recursively change initial shared types.
- Symbolic literals still use exact equality: ID, transparency and concrete
  literal cannot change (`InitialViews.symbolic_iff` proves this).
- `InitialViews.invert` and `invert_back` gain the corresponding explicit
  conditional-header/related-child alternatives. These are the faithful
  auxiliary representation views authorized in the task, not changed
  simulation or language rules. All previous constructor guarantees remain.
- `InitialViewsList`, `Env.InitialViews`, all graph predicates, all local/global
  WF/invariant declarations and all language definitions are unchanged.
- Existing public semantic theorem hypotheses/conclusions were not weakened
  or strengthened. Both new WF agreement proofs use exact physical origins.

**Positive regression:** a strict initial-type decrease from `bool` to
singleton `true` under the physical conditional edge is realized by actual
Read and Write derivations. The values differ while the complete current BC
conversion remains exactly equal, including the fixed false bit and alternative.

**Final per-file definitive checks/benchmarks:**

| File | Wall | User | System |
|---|---:|---:|---:|
| InitialViews.lean | 9.15s | 8.30s | 1.41s |
| InitialViewsEnv.lean | 3.40s | 1.37s | 1.31s |
| InitialViewsPlace.lean | 3.59s | 2.08s | 1.26s |
| InitialViewsInvariant.lean | 3.35s | 1.31s | 1.23s |

All are silently successful and below60s. The final four-target build and
the **287/287 standard-only** owning-module axiom audit are in Checkpoint5.
No global build loops; only explicit dependency refreshes after repaired
upstream files and the final bounded build.

All **73 frozen hashes** and **23 protected declarations** still match.
`git diff HEAD --check` passes. No manifests, reference, generator, aggregator,
skills or unowned proof files were edited. No staging/commits/pushes; owner
index/work preserved. No reviewer dispatch or review wait.

**Per-file deltas:**

| File | Added | Removed |
|---|---:|---:|
| InitialViews.lean | 155 | 46 |
| InitialViewsEnv.lean | 4 | 4 |
| InitialViewsPlace.lean | 14 | 6 |
| InitialViewsInvariant.lean | 20 | 3 |

This report is new. `lean/SymbolicInitialViewsScratch.lean`, containing only
the exhaustive axiom-check harness, was removed after validation.

**Audit reproduction:** use the owning-module `Lean.collectAxioms` loop
preserved in the preceding reports, with exactly:
```text
BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViews
BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsEnv
BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsPlace
BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsInvariant
```
Import `InitialViewsInvariant`, iterate every `env.constants` entry, select
`Environment.getModuleIdxFor?`, and reject any axiom beyond
`propext`, `Classical.choice`, `Quot.sound`; reject a zero checked count.
All four modules returned zero nonstandard closures.

**Saved state:** all source on disk, no open proof goals or admissions.
InitialViewsLocal/Transport were deliberately left for later batches; consumers
using numerical split cases must distinguish new conditional case18 and
equality catch-all case19. No claim that those unowned modules build was made.
