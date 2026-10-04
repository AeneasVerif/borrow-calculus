# Six ending-preservation roots from the full-build sweep

**Status at 2026-09-30 11:25 UTC**

**Final outcome:** all six targets elaborate. One new fully evidenced direct
WF-preservation admission; three preexisting virtual-to-fake consumer closures.
All other84/88 constants standard-only, including the complete counterexample.
Frozen contracts/invariants unchanged.

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: PreserveEnv, Restore, EndShrBorrowsLinks, TransformMutBorrow,
TransformSharedLoan, TransformVirtualToFake, this report and optional
`lean/SymbolicBuildEndingScratch.lean`. No other source/aggregator/global-build
work, staging/commits, skills or reviewers.
All73 frozen hashes and23 protected declarations match at entry.

### 1 — Contracts inspected before repair

Read the exact six source contracts and relevant full-build diagnostics.
The five structural/physical-path targets need constructor updates.
PreserveEnv's `Env.RootEndTransform.wellFormed` is not obviously derivable:
the frozen EndTransform contract tracks typing/shared views and loan/borrow
links but does not promise physical symbolic/conditional origins.
Local target WF alone cannot supply either global agreement field.
Investigate a complete counterexample instead of adding guessed transport
facts or strengthening EndTransform. No proof file edited yet.

### Checkpoint 1 — Five structural targets repaired

Restore, EndShrBorrowsLinks and all3 transform modules have clean actual-file
MCP checks. Their declarations/guarantees are unchanged; no new admissions.
EndShrBorrowsLinks commutes physical child lookup/read with the already
authorized actual-payload transformation, including the conditional edge.
Restore recurses into conditional actual payload for MutLoansLive and excludes
impossible leaf reads. The transform modules preserve their real wrapper
constructors and exclude incompatible symbolic/conditional source cases.

**Saved:** yes. **Next:** construct a full EndTransform/RootEndTransform
counterexample to global agreement if the frozen contract indeed lacks it;
do not invent a missing field in that contract.

### Checkpoint 2 — Full RootEndTransform preservation counterexample proved

**Declaration:** `RootEndTransformCounterexample.wellFormed_counterexample`
in PreserveEnv. **Status:** `lean_verify` standard-only, no warnings.
It instantiates EVERY original hypothesis of `Env.RootEndTransform.wellFormed`:
empty D/Δ/Γ, Alpha=∅, complete source Env.WellFormed at permissive mode,
NoHardShrBorrow, exact root lookup/update and every frozen EndTransform field.

Source and target:
```text
source Ω = [
  x ↦ literal ⟨false,bool false⟩,
  y ↦ symbolic 0 ⟨false,bool true⟩
]
target Ω' = [
  x ↦ symbolic 0 ⟨false,bool false⟩,
  y ↦ symbolic 0 ⟨false,bool true⟩
]
```
The root transform introduces a symbolic identity without changing raw data.
Backward BC typing is Symbolic-Elim. Every source shared view is preserved:
the clean `SharedSubtypeVT.sharedCore` theorem extracts the literal's BC view,
and target Symbolic-Elim plus clean shared transitivity replays it. Every
actual PlaceEval from a literal is Base and is replayed at the target symbolic
literal. All loan/borrow/cyclic/reserved records and uniqueness/edge conditions
are discharged by actual leaf-Read impossibility, not assumed.
Source environment agreement is valid because it has only one symbolic
occurrence. Target paths⟨0,[]⟩ and⟨1,[]⟩ violate symbolicAgreement.

The pure root's local target WF and all old endpoint guarantees thus do NOT
imply whole-environment symbolic agreement. Adding symbol-origin fields to
EndTransform would change a frozen support invariant and is not permitted.
This is a full counterexample to the original WF theorem, not merely evidence
that an arbitrary subtype helper is tainted.

Imported already-proved Typing/SharedCore solely to derive the actual
literal shared-view consequence; the counterexample's exhaustive closure is
standard-only and uses no prior admission. **Saved:** yes.
**Next:** document this one false existing WF guarantee, retain all sound
endpoint/Place/no-hard proofs, then six-target validation and exact taint audit.

### Checkpoint 3 — Six targets compile; one new refuted obligation

The original `Env.RootEndTransform.wellFormed` statement is retained with one
directly preceding TODO-adjacent admission, naming the full counterexample and
the exact absent physical symbol-origin/agreement condition. EndTransform and
RootEndTransform declarations are unchanged. All independent endpoint/Place/
no-hard proofs remain proved; no field was silently dropped from the WF target.

Whole-file MCP succeeds for all6 targets; only the expected PreserveEnv
documented-admission warning remains. Final combined6-target build passed,
823 jobs,5.29s wall, targets3.1–3.6s. No global build rerun.

**Exhaustive owning-module audit (private/generated included):**

| Module | Constants | Standard-only | sorryAx closures |
|---|---:|---:|---:|
| PreserveEnv | 21 | 20 | 1 new direct |
| Restore | 43 | 43 | 0 |
| EndShrBorrowsLinks | 12 | 12 | 0 |
| TransformMutBorrow | 4 | 4 | 0 |
| TransformSharedLoan | 4 | 4 | 0 |
| TransformVirtualToFake | 4 | 1 | 3 inherited |
| **Total** | **88** | **84** | **4** |

The new direct body is exactly `Env.RootEndTransform.wellFormed`.
The independent counterexample and all its helper constants are standard-only.
The three inherited virtual-to-fake closures are the public
`Value.EndTransform.virtualMutLoan_fakeMutLoan_general`, private
`Value.virtualMutLoan_fakeMutLoan_sharedView`, and its `_unary` companion.

Per-root body/type traversal found:

- Public virtual-to-fake theorem depends on private
  `SubtypeSteps.sharedSubtype_true` in RetargetSharedUnique,
  `SubtypeSteps.sharedSubtype_of_le_true` in SubtypeStepsPreservation, and
  `SharedSubtypeVT.subtype_structural` in Typing/SharedViewPreservation.
- Private shared-view helper and its `_unary` depend only on the latter two.
- PreserveEnv's WF theorem has only its own new direct admission.

These are previously documented imported admissions, not new counterexamples
to the stronger virtual-to-fake consumer. No other nonstandard axiom appears.
Individual headline checks confirm Restore's exact restored sequence,
mutable/shared wrapper EndTransforms, and inverse endHardShrBorrows reads
standard-only.

**Saved:** yes. **Next:** final timings, support/invariant preservation,
source-consumer references, scratch cleanup and bounded handoff.

### Checkpoint 4 — Final validated six-root handoff

**Status at 2026-09-30 11:33 UTC**

**Outcomes:** Restore, EndShrBorrowsLinks, TransformMutBorrow and
TransformSharedLoan are entirely standard-only. TransformVirtualToFake
elaborates with precisely three inherited closures, not a newly established
stronger guarantee. PreserveEnv's independent helpers/counterexample are clean;
its original whole-WF preservation theorem is formally refuted and retained
with one precise TODO admission. No existing invariant or theorem contract
was changed to manufacture agreement.

**Final isolated checks/benchmarks:**

| File | Wall | User | System |
|---|---:|---:|---:|
| PreserveEnv.lean | 3.03s | 1.03s | 1.22s |
| Restore.lean | 3.12s | 1.44s | 1.25s |
| EndShrBorrowsLinks.lean | 2.95s | 0.89s | 1.21s |
| TransformMutBorrow.lean | 3.28s | 1.31s | 1.22s |
| TransformSharedLoan.lean | 3.31s | 1.30s | 1.24s |
| TransformVirtualToFake.lean | 3.48s | 1.44s | 1.21s |

Every file below60s. Only the expected direct-admission warning appears in
PreserveEnv; all other diagnostics clean. The single combined6-target build
passed. No global build or unowned source repair.

**Exact source-consumer impact:** Lean references show the new admitted
`Env.RootEndTransform.wellFormed` consumed at
`Transform/TransformWrite.lean:2395`, within public
`EnvWrite.endWrite_rootPreserves` (starts2374). The inherited virtual-to-fake
general theorem is called at `HardStep.lean:755,853`, both inside
`Env.ReorgInvariant.end_virtualMutLoan_dead_checked` (starts625).
Those unowned consumers were not edited or claimed independently verified;
further transitive closure is outside this batch.

**Preservation:** all73 frozen byte hashes and23 protected declarations match.
Compared all existing non-theorem declaration blocks in the six files to HEAD:
the two Restore contracts `RestoredSequenceAt`/`RestoredSequence` are unchanged;
the other five had no existing support definitions. Additionally checked all12
support/invariant declarations in readonly Preserve.lean byte-unchanged,
including EndTransform/RootEndTransform. Only new data declaration is the
concrete counterexample environment in PreserveEnv. No auxiliary existing
definition, predicate or theorem guarantee changed.

The additional SharedCore import is proof-only and used solely to prove the
counterexample's complete shared-view field without any admission.
No assumption of loanfree⇒symbol agreement or synthetic physical origins.
No source-place conditional traversal, runtime/context renaming or altered
layout handling.

**Per-file deltas:**

| File | Added | Removed |
|---|---:|---:|
| PreserveEnv.lean | 219 | 20 |
| Restore.lean | 8 | 1 |
| EndShrBorrowsLinks.lean | 20 | 12 |
| TransformMutBorrow.lean | 5 | 3 |
| TransformSharedLoan.lean | 5 | 3 |
| TransformVirtualToFake.lean | 5 | 3 |

This report is new. `git diff HEAD --check` passes; owner staging preserved.
No staging/commits/pushes, skills/reference/aggregator edits or reviewer.
Only `lean/SymbolicBuildEndingScratch.lean` was created for exhaustive audit and
is removed before handoff.

**Audit reproduction:** import the six owned module paths, filter all
`env.constants` through `getModuleIdxFor?`, then `Lean.collectAxioms` each
private/public/generated constant. Allow only propext/Classical.choice/Quot.sound
and reject zero counts. For each tainted root separately, traverse body/type
used constants and record bodies directly containing `sorryAx`, as in the
Preserve/local report. This produced exactly the88-constant table and per-root
origins in Checkpoint3; no borrowed admissions taint the new counterexample.

**Saved state:** all changes persistent, no open compiler goals/temporary
scratch. The remaining four larger original failed ending roots are unowned
and untouched. No whole-project or full simulation success is claimed.
