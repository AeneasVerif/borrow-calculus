# Seven shared-foundation roots from the full-build sweep

**Status at 2026-09-30 10:46 UTC**

**Final outcome:** all seven assigned roots compile. Six modules are entirely
standard-axiom-only; ReservedAccessCoherence retains five explicitly audited
inherited closures from two previously documented admissions. No new admission.

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: CopyableCycle, SharedPathSupport, ReservedBorrowReloc, KillRelEnding,
ReservedViewBases, ReservedAccessCoherence, SharedCore, this report and optional
`lean/SymbolicBuildSharedScratch.lean`. Other13 failed roots are out of scope.
No global build, staging/commits, aggregator/skill edits or reviewers.
All73 frozen hashes and23 protected declarations match at entry.

### 1 — Actual source/diagnostic investigation

Read the relevant diagnostics from the supervisor's single full-build sweep
and the reserved view/coherence/core sources. The sweep's SharedCore sorry
warnings arise during failed elaboration of its obsolete literal projection,
not established direct admissions; final source/axiom audit must distinguish
these from actual documented admitted lemmas.

Inspect all7 complete original contracts before changing missing cases.
No conditional source-place rule is available. Fixed-source reserved view
inversions can exclude conditional source constructors, while a recursive
physical conditional payload may be traversed by Read where required.
The pure `sharedCore` view function needs faithful scalar/conditional
representation completion, not an invariant change.

**Status:** source inspection; no proof edits.

### Checkpoint 1 — Four concrete targets repaired

Actual-file MCP is clean for ReservedViewBases, SharedPathSupport,
KillRelEnding and ReservedBorrowReloc. No definitions/contracts changed and
no new admissions.

ReservedViewBases' full statements have fixed actual reserved/cyclic-borrow
sources; all five new symbolic/conditional source constructors are genuinely
incompatible. SharedPathSupport similarly excludes non-reserved images and
conditional exact roots (both stored bits checked), without peeling a logical
type view into an invented source-place path.

KillRelEnding now preserves symbolic IDs/types and recursively ends both BC
conditional branches under the existing KillRel relation.

ReservedBorrowReloc explicitly restores BOTH global agreement fields by
`stableOrigin` pullback of actual symbolic/conditional reads to the original
environment. Newly introduced reservation annotations do not become physical
symbol occurrences; no loan-free-implies-agreement shortcut:
```lean
obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
obtain ⟨q', hq'⟩ := stableOrigin hr' rfl (by simp [borrow]) (by simp [loan])
exact hwf.symbolicConditionalAgreement hq hq'
```
**Saved:** yes. **Next:** CopyableCycle, physical reserved coherence, strongest
shared-core view completion; then precise inherited taint auditing.

### Checkpoint 2 — Copyable cycles and reserved coherence cases repaired

Both additional files have clean actual-file MCP diagnostics.
CopyableCycle's Copy/Copyable bridges recurse over both conditional type
branches and preserve symbolic identity. Its physical no-indirection proof
selects the ACTUAL child's CopyableD conjunct according to the stored bit and
traverses the zero-count `.ifThenElse` edge; no pointer indirection is invented.

ReservedAccessCoherence's conditional-elimination case descends the actual
physical Read and Env.ZeroReach proof, not a source-place evaluation. Atomic/
conditional target constructors cannot equal the requested reserved-loan view.
The AccessCoherent definition and all original hypotheses are unchanged.
Existing extraction/shared-access dependencies may still taint its exported
claims; final axiom auditing will enumerate them rather than infer soundness
from compilation.

**Saved:** yes. **Next:** complete the pure sharedCore representation and
prove all its strongest-view/validity guarantees for the new cases.

### Checkpoint 3 — SharedCore and all seven actual files restored

SharedCore actual-file MCP is clean. Its pure Value→BC.Value representation
now maps literal wrappers via `.lit l.toBC` (singleton versus base type from
the actual transparency), symbolic values via the same symbol ID and literal
annotation, and conditionals with the original guard and alternate BC
annotation. The actual child's strongest view occupies left iff the saved
bit is true, right otherwise.

All four original strongest-view/validity guarantees are proved:
`Value.sharedCore_toBC`, `SharedSubtypeVT.sharedCore`,
`Value.sharedCore_shared`, `Value.sharedCore_allLive`.
Literal widening uses the actual shared-literal premise, not reflexivity.
Symbolic elimination composes through its underlying literal view; conditional
congruence/elimination recurse only on the actual value and retain the supplied
alternative-side BC relation. No source-place rule or invariant was changed.

This is the only auxiliary definition change in the batch: a pure view
function's constructor/representation completion. All7 actual-file diagnostic
checks are now clean; no source `sorry` was introduced. Inherited closure
taint is still to be measured, not assumed absent.
**Saved:** yes. **Next:** final seven-target build, exhaustive per-module and
direct-origin audit, headline checks, timing and preservation.

### Checkpoint 4 — Seven-target build and exact inherited-axiom inventory

Final combined7-target build passed,824 jobs,5.92s wall. All seven target
elaborations were3.1–4.4s; no new source warnings/admissions.

Exhaustive owning-module audit (private/generated included):

| Module | Constants | Standard-only | Inherited sorryAx |
|---|---:|---:|---:|
| CopyableCycle | 14 | 14 | 0 |
| SharedPathSupport | 9 | 9 | 0 |
| ReservedBorrowReloc | 6 | 6 | 0 |
| KillRelEnding | 19 | 19 | 0 |
| ReservedViewBases | 3 | 3 | 0 |
| ReservedAccessCoherence | 16 | 11 | 5 |
| SharedCore | 87 | 87 | 0 |
| **Total** | **154** | **149** | **5** |

There are **zero new direct admissions**. The five inherited closures, all
within ReservedAccessCoherence, are:

1. Private BC `SharedSubtype.liveReserved_under_mutLoan`.
2. Private LLBCA `no_live_reserved_empty_future`.
3. Its generated `_unary` companion.
4. Public `Env.WellFormedAndLive.no_live_reserved_empty_future`.
5. Public `Env.WellFormedAndLive.accessCoherent`.

Body-and-type dependency traversal was run separately for each tainted root.
Every one reaches exactly the previously documented direct admitted body
`_private.BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath.0.BorrowCheck.BC.LiveInitialLoan.extract._unary`.
Only `accessCoherent` additionally reaches
`_private.BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess.0.BorrowCheck.LLBCA.placeEval_shared_subtype_aux`.
No other direct origin/nonstandard axiom was found. These stronger consumers
are not newly refuted merely from inherited taint, and are not counted as proofs.
ReservedViewBases' stronger fixed-source claims are all independently
standard-only despite broader imported extraction admissions.

**Saved:** yes. **Next:** headline checks, isolated file timings, invariant/
support declaration comparisons and scratch/report handoff.

### Checkpoint 5 — Complete validated seven-root handoff

**Status at 2026-09-30 10:59 UTC**

All seven bounded targets are restored with their original theorem
guarantees. No new false-existing-claim disposition or direct admission was
required. Do not count the five inherited reserved-coherence closures as
proved; the exact per-root origins are in Checkpoint4.

**Individual public checks:** `lean_verify` confirms standard axioms only for
`wf_reservedBorrow_relocate`, `SharedSubtypeVT.sharedCore`,
`Value.sharedCore_shared`, `SharedSubtypeVT.pendingBorrow_initial_current`,
and `sharedView_not_copyable`. All source diagnostics are clean.
The exhaustive result is **149 standard-only / 5 inherited sorryAx closures
out of154 constants** across all7 modules, including generated/private names.
The sweep's earlier SharedCore recovery warnings have disappeared; all87
SharedCore constants are standard-only.

**Final isolated file checks/benchmarks:**

| File | Wall | User | System |
|---|---:|---:|---:|
| CopyableCycle.lean | 3.07s | 0.99s | 1.42s |
| SharedPathSupport.lean | 2.90s | 0.92s | 1.23s |
| ReservedBorrowReloc.lean | 3.17s | 1.06s | 1.22s |
| KillRelEnding.lean | 3.91s | 1.76s | 1.30s |
| ReservedViewBases.lean | 2.92s | 0.85s | 1.23s |
| ReservedAccessCoherence.lean | 3.67s | 1.66s | 1.23s |
| SharedCore.lean | 4.01s | 3.05s | 1.28s |

Every file passed silently below60s. The one final combined7-target build
passed in5.92s. No global build was rerun; the other13 sweep roots remain
outside this assignment.

**Preservation/auxiliary delta:** all73 frozen hashes and23 protected
declarations match. Extracted existing non-theorem declaration blocks from
all7 files and compared against HEAD: `Value.ImageSupportedPath` and
`BC.AccessCoherent` are byte-unchanged; files with no such declarations remain
so; the only changed definition is the permitted pure `Value.sharedCore`
view representation. It now uses the actual Literal's toBC and preserves
symbol IDs and conditional guard/bit/alternate annotation, recursively
replacing only the actual child's view. All four original strongest-view
theorems prove its intended meaning; no frozen predicate was relabeled or
weakened. Layout arguments/annotations retain their original handling.

`git diff HEAD --check` passes. No staging, commits, pushes, skills/reference/
aggregator edits, reviewer or next-batch work. Owner changes preserved.

**Per-file deltas:**

| File | Added | Removed |
|---|---:|---:|
| CopyableCycle.lean | 25 | 1 |
| SharedPathSupport.lean | 6 | 3 |
| ReservedBorrowReloc.lean | 10 | 2 |
| KillRelEnding.lean | 12 | 0 |
| ReservedViewBases.lean | 6 | 3 |
| ReservedAccessCoherence.lean | 8 | 1 |
| SharedCore.lean | 70 | 9 |

This report is new. Only `lean/SymbolicBuildSharedScratch.lean` was created
for the complete audit and is removed before handoff.

**Audit reproduction:** import the seven exact module paths in the ownership
list; iterate every `env.constants` entry selected through
`env.getModuleIdxFor?` / `env.header.moduleNames`. Call `Lean.collectAxioms`,
allow only `propext`, `Classical.choice`, `Quot.sound`, print all other closures,
and reject zero checked counts. For EACH tainted root separately, traverse
`(ci.value? true).map Lean.Expr.getUsedConstants` plus
`ci.type.getUsedConstants`; report every body directly containing `sorryAx`.
The precise traversal is preserved in the earlier Preserve/local report.
The five roots and two direct origins in Checkpoint4 are exhaustive for this
owned scope, not an asserted whole-repository admission inventory.

**Saved state:** all seven sources persist, no open compiler goals/new
admissions/scratch. The next bounded failing-root batch belongs to the supervisor.
