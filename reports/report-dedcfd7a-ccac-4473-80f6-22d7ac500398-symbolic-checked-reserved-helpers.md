# Symbolic checked/refinement and reserved typing helpers

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 01:22 UTC

Owned: LLBC `Proofs/Subtyping.lean`; LLBCα
`Proofs/{CheckedCyclicRefinement,CheckedRefinement,CheckedViewUpdate}.lean`,
`Proofs/Typing/{BorrowCurrent,ReservedInitialProjection,InitialLoanPath,ReservedCurrent}.lean`,
this report, optional reserved scratch. No other edits or nested agents.

### 1 — Initial isolation and authority checks

All 73 frozen hashes match approved presentation exceptions. Complete source
closure has 58 module names and excludes every pending foundation module
specified by the supervisor. Checked* contracts/invariants remain frozen:
fallback cases already make their definitions total, so compiling unchanged
is preferable to inventing semantic extensions.

Re-read proof/MCP conventions. Work actual files topologically; any false
target must be independently refuted and TODO-admitted, not weakened.
Report saved; no proof source edits yet.

### Checkpoint 1 — Unchanged checks and conditional-root observer limitation

LLBC.Subtyping, CheckedCyclicRefinement, and CheckedViewUpdate pass actual-file
MCP unchanged. CheckedRefinement's first empty response is UNKNOWN; retry is
pending. No Checked* invariant/spec definition is edited.

The borrowed/reserved helpers contain **single-spine** observers:
`Value.borrowCurrent` follows only type-level loan wrappers and otherwise
returns none; CurrentObservation/InitialBorrowView/FutureObservation/
LiveInitialLoan/CurrentReservedRoot likewise reject conditional roots.
Frozen Subtype/SharedSubtype-IfThenElse-Elim permits a conditional with two
identical borrow/loan branches to subtype to that branch. Thus the old
unrestricted source-classification/backward-observer claims are genuinely
false under their existing meanings.

I will not silently choose the first branch for `borrowCurrent` or introduce
a synthetic physical/spine projection through conditional types. Such a
choice would not justify the stronger current-replacement lens when the two
branches have distinct currents. Preserve these definitions and precisely
document/refute the failed elimination cases instead, per the false-theorem
policy. The lower projection lemmas themselves remain true under their
existing observer hypotheses.

Next: independent minimal counterexamples and explicit constructor repairs.
Sources unchanged so far.

### Checkpoint 2 — Borrow-current counterexamples and bounded repairs

`BorrowCurrent.lean` elaborates with two direct TODO-documented admissions:
`SubtypeTF.borrowCurrent` and `CurrentObservation.backward`, only in the
conditional-elimination cases. All symbolic cases are either impossible by
target shape, or (symbolicLeft) its literal continuation's IH would claim
`none = some c`, contradiction. Ordinary structure/statement definitions are
unchanged.

**Counterexample (inline, for any live β):**
```text
source = ifThenElse ⟨0⟩
           (mutBorrow (some β) (lit bool) (lit bool))
           (mutBorrow (some β) (lit bool) (lit bool))
target = mutBorrow (some β) (lit bool) (lit bool)
```
The source is WF; `.ifThenElseElim rfl (.refl rfl) (.refl rfl)` derives
TF/shared subtyping to the target. `source.borrowCurrent = none`, while the
target satisfies CurrentObservation and the source does not.

**Exact failed statements:**
```lean
SubtypeTF D Δ Γ Α source (.mutBorrow (some β) promise current) →
LftLive Γ β →
∃ c, source.borrowCurrent = some c ∧
  SubtypeTF D Δ Γ Α source (.mutBorrow (some β) promise c) ∧
  SubtypeTF D Δ Γ ∅ c current

SharedSubtype D Δ Γ source target →
CurrentObservation D Δ Γ observer promise current target →
CurrentObservation D Δ Γ observer promise current source
```
Missing condition: exclude a conditional on the single loan-only observation
spine, or introduce a separately designed conditional-current/lens interface.
No such restriction or observer change is silently added.

Private `conditionalBorrowCurrentCounterexample` proves source WF, the TF
premise, and impossibility of **every** `some c` observation. Private
`conditionalCurrentObservationCounterexample` proves the shared premise,
target observation, and negative source observation. Both `lean_verify`
results contain only standard axioms, no sorryAx. A concrete live context
is `live={β}, frozen=∅, constraints=∅`; proof fields are `by simp`.

Removed the actionable unnecessary-simpa warning. Source saved. Public
wrappers depending on the admitted helpers will be exhaustively audited,
not claimed proved.

### Checkpoint 3 — Reserved-initial single-spine blocker

`ReservedInitialProjection.lean` elaborates with exactly one new direct
admission: `InitialBorrowView.backward`, in `ifThenElseElim`.
Exact unchanged statement:
```lean
SharedSubtype D Δ Γ source target →
InitialBorrowView D Δ Γ reservation observer future current target →
InitialBorrowView D Δ Γ reservation observer future current source
```
Counterexample: source is
```text
ifThenElse ⟨0⟩
  (resBorrow none (lit bool) (some β) (lit bool))
  (resBorrow none (lit bool) (some β) (lit bool))
```
and target is its displayed branch, with β live. Reflexivity on both branches
gives IfThenElse-Elim. The target satisfies the observer and its source is
definitionally False. Private `conditionalInitialBorrowViewCounterexample`
proves the entire package; `lean_verify` confirms standard-only axioms.

Symbolic/conditional source cases of project/replace/realize and the
nonloan-source classification now explicitly eliminate their observer
hypotheses. These are true local implications; the unguarded public wrappers
that obtain the observer from `backward` inherit its taint. No definition or
public theorem statement was changed. Source saved.

### Checkpoint 4 — Refined separation: logical branch observations vs physical extraction

On further analysis, leaving the *backward* observer lemmas admitted would
unnecessarily taint true endpoint-component results. A faithful auxiliary
extension exists without inventing a physical path: logical observers hold
on **both** conditional branches. Added conjunction cases to private
CurrentObservation/InitialBorrowView and proof-only BorrowReady; old cases
remain identical. Their backward proofs now genuinely close via
`⟨ih₀ ho.1, ih₁ ho.2⟩` for congruence and `⟨ih₀ ho, ih₁ ho⟩` for elimination.

This supersedes the provisional backward-helper admissions in Checkpoints 2–3.
The genuine single-spine blockers are now localized to:
- `SubtypeTF.borrowCurrent` (unchanged);
- `CurrentObservation.project`;
- `InitialBorrowView.project`;
- public `SharedSubtype.resBorrow_nonloan_source`.

The projection counterexample declarations were correspondingly changed to
prove positive branchwise source observations and `borrowCurrent = none`;
they no longer assert the obsolete negative logical observer claim.
`CurrentObservation.ready`, InitialBorrowView realization, and reserved
component/deadness facts are now standard proofs. Current replacement's
conditional case is impossible from its explicit `borrowCurrent = some`
premise, not admitted. Realization rebuilds conditional elimination from both
branches and their existing source WF.

**Import-cache dead end:** ReservedInitialProjection initially saw the old
BorrowReady conditional clause as False. A targeted BorrowCurrent olean refresh
was required; the open LSP file retained its imported snapshot until the
first command was invalidated by adding the relevant module documentation.
The final actual-file MCP then passed with only the two intentional extraction
admission warnings. No fallback/oracle tactic was added to accommodate stale
imports. All source saved.

### Checkpoint 5 — Initial-loan logical transport vs path extraction

FutureObservation and LiveInitialLoan now have faithful conjunction cases for
conditionals. Their backward transport and realization into SharedSubtype are
proved branchwise with unchanged WF assumptions. `InitialLoanPath` itself
remains exactly the four-constructor loan-only path; no conditional branch
selection or semantic oracle is introduced.

The genuine blocker is private `LiveInitialLoan.extract`:
```lean
LiveInitialLoan D Δ Γ observer promise current future source →
∃ α p c β f, InitialLoanPath Γ source (.resLoan α p c β f) ∧
  LftGe Γ α (some observer) ∧ LftDead Γ β ∧ Compat D p promise ∧
  SharedSubtype D Δ Γ c current ∧ SharedSubtype D Δ Γ f future
```
Counterexample source:
```text
ifThenElse ⟨0⟩
  (resLoan (some β) (lit bool) (lit bool) none (lit bool))
  (resLoan (some β) (lit bool) (lit bool) none (lit bool))
```
with β live. Both branches satisfy LiveInitialLoan and the source shared-subtypes
to the displayed branch, but **no** InitialLoanPath reaches any reserved-loan
root: reflexivity would equate different constructors and each other path rule
requires a loan at the source root.

`conditionalInitialLoanCounterexample` proves all these facts; its axiom
closure is standard-only. Full InitialLoanPath MCP passes with the one
TODO-documented extraction admission. `project_observation`, logical
backward/realization and concrete reserved-root cases remain proved.
Source saved; tainted projection/lens wrappers will be enumerated.

### Checkpoint 6 — Reserved-root classification and precise final blocker sites

CurrentReservedRoot likewise gains a conjunction case for conditional
alternatives; backward logical observation is proved with no admission.
`SharedSubtype.live_reserved_current` (concrete reserved endpoints) therefore
remains proved. Public `SharedSubtype.live_reserved_source` is genuinely
false and has a directly preceding TODO in its conditional case:
```lean
SharedSubtype D Δ Γ source (.resLoan (some α) p c β f) →
LftLive Γ α →
  (∃ a p c b f, source = .resLoan a p c b f) ∨
  (∃ a c, source = .mutLoan a c) ∨
  (∃ a c, source = .shrLoan a c)
```
`conditionalReservedRootCounterexample` proves the premises and negation of
all three root shapes using two identical live reserved-loan branches.
Its axiom closure is standard-only.

Added a full-hypothesis `conditionalNonloanSourceCounterexample` for
`SharedSubtype.resBorrow_nonloan_source`: two identical reserved borrows with
**live** reservation/future lifetime under a conditional give a WF source,
the required shared subtype, all four excluded-root hypotheses, and no
mutable-borrow root. This independently refutes the exact root-extraction
conclusion rather than relying only on the earlier observer test.
`lean_verify` also confirms standard-only axioms for the final
conditionalCurrentProjectionCounterexample and
conditionalInitialProjectionCounterexample.

**Final direct admission sites (six):**
1. `SubtypeTF.borrowCurrent`.
2. `CurrentObservation.project`.
3. `InitialBorrowView.project`.
4. `SharedSubtype.resBorrow_nonloan_source`.
5. `LiveInitialLoan.extract`.
6. `SharedSubtype.live_reserved_source`.

The pure logical backward and realization lemmas now all close. No Checked*
contract, InitialLoanPath rule, borrowed-current selector, or existing
observer clause was weakened. Only auxiliary logical observations/readiness
gain faithful both-branch conjunctions. All eight files now elaborate, with
only these intended admission warnings. Four files remain unchanged.
Next: final eight-target build, full axiom/isolation audit, timings and hashes.

### Checkpoint 7 — Complete admission-dependency and isolation audit

Final eight-module build passed (745 dependency jobs, 5.840s wall), with only
the six intended admission warnings and replay of the inherited unused
foundation admission. The reserved scratch audited all constants defined in
the eight owned modules via `Lean.collectAxioms`:
```text
Audited 411 affected-module constants
16 sorryAx-dependent constants
Pending-foundation modules imported: []
```

The **13 source-level affected declarations** are the six direct sites plus:
- `BorrowCheck.BC.Subtype.borrowCurrent`;
- `BorrowCheck.BC.SharedSubtype.borrowCurrent`;
- `BorrowCheck.BC.SharedSubtype.resBorrow_initial_projection`;
- `BorrowCheck.BC.SharedSubtype.resBorrow_nonloan_to_mutBorrow`;
- `BorrowCheck.BC.SharedSubtype.resLoan_initial_projection`;
- `BorrowCheck.BC.SharedSubtype.resLoan_initial_lens`;
- `BorrowCheck.BC.SharedSubtype.resLoan_future_lens`.

The remaining **three compiled helpers** are the `._unary` declarations for:
- `_private.BorrowCheck.LLBCA.Proofs.Typing.BorrowCurrent.0.BorrowCheck.BC.CurrentObservation.project`;
- `_private.BorrowCheck.LLBCA.Proofs.Typing.ReservedInitialProjection.0.BorrowCheck.BC.InitialBorrowView.project`;
- `_private.BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath.0.BorrowCheck.BC.LiveInitialLoan.extract`.

No other affected-module constant depends on sorryAx. In particular independent
axiom prints show standard-only closures for `resBorrow_view`,
`resBorrow_components`, `resBorrow_to_mutBorrow`, and `live_reserved_current`.
The logical-observer extension avoided contaminating these true results.

The scratch also constructs an actual `LftCtx` with `live={⟨"β"⟩}`,
`frozen=∅`, `constraints=∅` and proves β live, standard-axiom-only, confirming
that the counterexamples' live-observer premise is satisfiable. A first inline
structure literal failed to parse at the proof fields; writing the fields on
separate lines fixed this syntax-only scratch issue.

Actual scratch MCP returned success:true with only informational audit output.
Scratch removed; results saved here. Final benchmarks and freeze checks next.

### Checkpoint 8 — Final bounded handoff

**Status at 2026-09-30 01:40 UTC:** eight modules elaborate; six genuinely
refuted extraction/classification sites remain explicitly admitted. The batch
is ready for independent review, not a claim that all public helpers are sound.

Paths are relative to `lean/BorrowCheck/`:

| File | Final individual wall time | LoC delta |
| --- | ---: | ---: |
| `LLBC/Proofs/Subtyping.lean` | 3.207 s | unchanged |
| `LLBCA/Proofs/CheckedCyclicRefinement.lean` | 3.053 s | unchanged |
| `LLBCA/Proofs/CheckedRefinement.lean` | 3.042 s | unchanged |
| `LLBCA/Proofs/CheckedViewUpdate.lean` | 3.033 s | unchanged |
| `LLBCA/Proofs/Typing/BorrowCurrent.lean` | 3.397 s | +79/−0 |
| `LLBCA/Proofs/Typing/ReservedInitialProjection.lean` | 3.502 s | +83/−0 |
| `LLBCA/Proofs/Typing/InitialLoanPath.lean` | 3.481 s | +75/−0 |
| `LLBCA/Proofs/Typing/ReservedCurrent.lean` | 3.064 s | +42/−0 |

All final per-file checks exit 0; only the six expected admission warnings
remain. Actual-file MCP likewise verifies all eight with those warnings and
no errors/actionable lint. The repository's actual admission checker reports
all six as `documented-sorry` warnings (no undocumented admissions).

**Final exact projection statements, unchanged:**
```lean
CurrentObservation D Δ Γ observer promise current source →
  ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c current

InitialBorrowView D Δ Γ reservation observer future current source →
  ∃ c, source.borrowCurrent = some c ∧ SharedSubtype D Δ Γ c current
```
The exact TF extraction, initial-loan extraction, and reserved-root
classification statements/counterexamples are recorded in Checkpoints 2, 5,
and 6. The other admitted public extraction has these unchanged premises:
```lean
LftLive Γ observer →
SharedSubtype D Δ Γ source (.resBorrow reservation promise (some observer) future) →
(∀ α c, source ≠ .mutLoan α c) →
(∀ α c, source ≠ .shrLoan α c) →
(∀ α p c β f, source ≠ .resLoan α p c β f) →
(∀ α p β f, source ≠ .resBorrow α p β f) →
∃ α p c, source = .mutBorrow (some α) p c ∧
  LftGe Γ (some α) (some observer) ∧ Compat D p future ∧
  SharedSubtype D Δ Γ c promise
```
Its full-premise conditional counterexample is independently checked.

**Impact:** six direct admissions + seven named dependent wrappers +
three compiler `_unary` helpers = **16 of 411 constants** with sorryAx.
No admission resides in a logical backward observer anymore; readiness,
realization, and concrete endpoint-component/deadness theorems are genuinely
proved. Every persistent negative counterexample is standard-axiom-only.
Public extraction statements were never weakened, nor were arbitrary branches
selected to simulate a nonexistent single spine.

**Integrity:** all73 frozen hashes match; complete changed-file diffs and
whitespace checks pass; pending foundation imports absent; scratch removed.
No Checked* contract/spec, language rule, formal invariant, previous report,
other proof family, reference, generator, skill, or git index/history changed.
No full-repository-build claim.

**Saved:** four edited typing-helper sources and this incremental report.
