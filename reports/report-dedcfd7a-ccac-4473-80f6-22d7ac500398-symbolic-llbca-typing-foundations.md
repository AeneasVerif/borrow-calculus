# Symbolic LLBCα independent typing prerequisites

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 01:45 UTC

Owned: thirteen supervisor-listed modules under `LLBCA/Proofs/Typing/`,
this report, optional reserved scratch. Previous sources/reports are read-only.
No user questions, nested agents, git mutations, or frozen-source changes.

### 1 — Baseline and isolation

Complete source import closures exclude BorrowCurrent,
ReservedInitialProjection, InitialLoanPath, and ReservedCurrent, so the six
preceding extraction admissions cannot contaminate this slice. All73 frozen
hashes match the approved presentation baseline. Re-read proof/MCP instructions.

Proceed from backward forgettability and BC conversion to strictification
and ending, with small independently validating helpers left unchanged.
Only faithful auxiliary datatype cases may change; no formal invariant or
meaningful theorem statement will be weakened.

**Saved:** report only.

### Checkpoint 1 — Both directions of forgettability conversion verified

TransportForgettableBackward and ForgettableToBC both pass full actual-file
MCP, no diagnostics/admissions. Added a private BC conditional-forgettability
inversion with explicit constructor contradictions, then reconstructed the
LLBCα conditional from its actual and alternative premises. The actual
premise is the right BC branch when the stored Boolean is false and left
when true; both cases are explicit.

Forward conversion's exact reconstruction is `.ifThenElse rfl hτ hv` for
false and `.ifThenElse rfl hv hτ` for true. Symbolic values use the matching
forgettable leaf. All old BC inversion cases now explicitly reject symbolic
and conditional heads.

No invariant/spec or theorem hypothesis changed. Sources saved.

### Checkpoint 2 — Strictification verified; small modules unchanged

StrictIslands now follows a conditional's actual payload, preserving its
existing technical support meaning and not inspecting the alternative BC
annotation. The strict-source proof and subtype preservation have explicit
new cases. The size IH required `(v := v)` to select the payload rather than
the enclosing conditional; the initial unannotated application produced a
wrong `sizeOf conditional = sizeOf payload` obligation.

`strictView` recursively strictifies the actual payload and preserves guard,
Boolean and alternative type. Exact BC image, lifetime validity, strict WF,
and local subtype all close:
```lean
obtain ⟨hw', hs⟩ := ih (sizeOf v) (by simp at hsize; omega) hw.1 hl.1 hi rfl
refine ⟨⟨hw', hw.2.1, ?_⟩,
  fun Λ => .ifThenElse rfl rfl (hs Λ) (.refl rfl)⟩
simpa only [CompatType, Value.strictView_toBC] using hw.2.2
```
Both complete modules pass MCP without diagnostics/admissions.
SubtypeTrans, LoanWrapper, and ReadProperty pass actual-file MCP unchanged.
EndableGate's first MCP result was UNKNOWN; still awaiting retry.
Sources saved.

### Checkpoint 3 — Ordinary ending/typing compatibility verified

HasTypeEndLifetimes passes complete actual-file MCP without diagnostics.
Migrated the literal expected BC ending from removed `l.ty` to `l.toBC`;
removed the stale raw-literal simp arguments. Added BC conditional-ending
inversion and both symbolic/conditional cases of BC ending existence.

In `Value.EndLifetimes.toBCSubtype`, symbolic views use the reviewed
`EndLifetimes.related` theorem. Conditional conversion splits the stored
Boolean: the actual payload's IH handles its side, and the alternative
annotation uses `ht.related` to compare its two BC endings. Both branches are
retained; no deterministic-equality assumption about arbitrary bottom endings.

EndableGate now passes MCP unchanged as well. No new admission or invariant
change. Source saved; shared ending transport next.

### Checkpoint 4 — Shared ending transport verified

SharedSubtypeEndLifetimes passes complete actual-file MCP with no diagnostics.
Added exact private ending inversions for symbolic/conditional LLBCα values
and BC views, plus the new shape-preservation cases.

The revised SharedSubtypeVT-Literal rule's BC shared-subtyping premise is
transported with reviewed `BC.SharedSubtype.endLifetimes`; it is not discarded
or treated as literal equality. Symbolic subtype/elimination transport their
underlying literal derivation while preserving IDs. Conditional true/false
rules each transport the actual-value premise with the IH and the alternative
BC premise with BC ending transport; both target branches remain present.
Conditional elimination transports both checks to the common ended target.

Completed the explicit new impossible cases in all reserved/activated ending
inversions. `SharedEndCtx` and every other invariant/spec definition remain
unchanged. No admission or mathematical blocker. Source saved.

### Checkpoint 5 — Latest-view liveness and supported normalization verified

LatestFuture's `toBC_allLive` now handles symbols and actual/alternative
conditional liveness in the correct Boolean orientation. Its existing
counterexample explaining why hereditary WeakWF is needed is preserved;
the actual theorem's assumptions were not changed. Removed its obsolete
raw-literal simp argument.

SupportedNormalization adds faithful cases to WeakWF→BCWellFormed,
BC validity→noLifetimeFor, and regular-ending reflexivity. The conditional
reflexivity case ends the actual payload recursively and the alternative BC
annotation with `bc_end_self`, retaining guard and Boolean.

Both complete files pass actual-file MCP with zero diagnostics.
ReservedSharedHidden passes unchanged. All thirteen targets have now
converged, with no admissions or newly false claims. Preserved the main
shared-ending theorem's docstring when inserting its new private inversions.
Sources saved; final build/axiom-isolation audit/timings next.

### Checkpoint 6 — Thirteen-target build and complete clean axiom audit

Final targeted build succeeded (767 dependency jobs, 10.661s wall). Its sole
warning is replayed from the unchanged, unused foundation `box_right_peel`;
none of this batch's modules emitted a warning.

The reserved scratch imported all thirteen targets and used `Lean.collectAxioms`
on every constant defined by an owned module. Actual-file MCP:
```text
Audited 349 constants across thirteen modules; sorryAx dependents: []
Excluded extraction modules imported: []
```
The exclusion check covers BorrowCurrent, ReservedInitialProjection,
InitialLoanPath, ReservedCurrent in the actual compiled import closure.
All results in this batch are independently admission-free, not merely true
claims depending on admitted support.

Explicit axiom checks for `transportForgettableBackward`, `Value.strictify`,
and `SharedSubtypeVT.endLifetimesCtx` list exactly `propext`,
`Classical.choice`, `Quot.sound`. The latter two also pass `lean_verify`
without source-scan warnings. Scratch now removed; findings retained here.
Sources saved; final timings/freeze/diff review remain.

### Checkpoint 7 — Final independent typing-prerequisite handoff

**Status at 2026-09-30 01:59 UTC:** thirteen-target objective complete,
ready for independent review. No admissions, false targets, or tainted support
in this slice.

All files are under `lean/BorrowCheck/LLBCA/Proofs/Typing/`:

| File | Final wall time | LoC delta |
| --- | ---: | ---: |
| `TransportForgettableBackward.lean` | 7.337 s | +38/−0 |
| `ForgettableToBC.lean` | 3.178 s | +21/−0 |
| `EndableGate.lean` | 3.101 s | unchanged |
| `SubtypeTrans.lean` | 3.031 s | unchanged |
| `HasTypeEndLifetimes.lean` | 3.632 s | +42/−3 |
| `SharedSubtypeEndLifetimes.lean` | 4.492 s | +111/−4 |
| `StrictIslands.lean` | 3.250 s | +17/−0 |
| `Strictify.lean` | 3.638 s | +11/−0 |
| `LatestFuture.lean` | 3.286 s | +11/−1 |
| `LoanWrapper.lean` | 3.004 s | unchanged |
| `ReadProperty.lean` | 3.027 s | unchanged |
| `ReservedSharedHidden.lean` | 3.024 s | unchanged |
| `SupportedNormalization.lean` | 6.124 s | +10/−0 |

Every actual-file MCP check succeeds without diagnostics; final targeted build
and all thirteen individual `lake env lean` benchmarks exit 0. No benchmark
diagnostics; all below 60 seconds. The complete **349-constant** owned-module
audit finds zero `sorryAx` dependencies, and no excluded extraction module is
imported.

**Closed results:** backward/forward forgettability conversion, ordinary/shared
ending transport, conditional strictification preserving BC image and real
local subtyping, latest-view liveness, and supported ending reflexivity.
Five small modules validate unchanged. All meaningful theorem statements and
formal invariant/spec predicates remain unchanged; only faithful
actual-payload cases were added to strictification's proof-only auxiliaries.

**Integrity:** complete changed-file diffs reviewed; whitespace and repository
admission checks pass; all73 frozen hashes match approved presentation
exceptions; scratch removed. No previous report, released source, reference,
generator, skills, or git index/history changed. No advanced backward typing
or simulation work was attempted; no full-repository-build claim.

**Saved:** eight edited sources and this incremental report.
