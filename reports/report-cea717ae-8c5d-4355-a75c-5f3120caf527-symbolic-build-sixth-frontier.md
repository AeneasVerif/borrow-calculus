# Sixth-checkpoint frontier repair

**Status at 2026-09-30 15:14 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527; exact ownership is
ReturnReservedPairs, EndShrBorrowsEnv, InitialViewConstruction, CyclicPair,
Assign, CyclicSnapshotChecks, this report and optional SymbolicBuildSixthScratch.
All rules/invariants and existing theorem interfaces remain frozen. No global
build, staging, nested agents or interim reviewer.

### Checkpoint 0 — Actual six-file baseline confirmed

Actual complete MCP diagnostics reproduce checkpoint6:2/21/1/23/1/4 errors
respectively, plus the reported unused literal simp argument in SnapshotChecks.
No missing/stale imports. Original sources/index saved as
session files/symbolic-sixth-source-start.json and symbolic-sixth-index-start.txt.
Complete ReturnReservedPairs, InitialViewConstruction, Assign,
CyclicSnapshotChecks and EndShrBorrowsEnv contracts read. CyclicPair is next.

Initial-write compatibility transports through the existing actual-child
InitialViews relation, not CurrentViewSpine. Assign has a fixed assignment
head, so the symbolic-switch case should be eliminated by the statement
equality alone. Snapshot validity directly recurses through actual children
and preserves the alternative. Hard-shared ending's global agreements need
literal/header inversion after the real same-path inverse read.
Initial per-file delta0/0. **Saved:** yes.

### Checkpoint 1 — Five files converge; cyclic prefix repaired

ReturnReservedPairs, InitialViewConstruction, Assign, CyclicSnapshotChecks
and EndShrBorrowsEnv each have complete-file MCP success:true, no diagnostics.
InitialViews.of_write supplies exact child compatibility. Assign's new case
is only `switchSymbolic hs' => absurd (hs.symm.trans hs') (by simp)`;
it proves no symbolic-switch simulation.

Both snapshot validity theorems directly preserve the guard/alternative and
recurse on the physical child. Root conversion needed explicit
`simp only [Value.toBC]` before constructing the BC conjunction; merely using
the constructor-shaped goal did not unfold the opaque conversion. Removed
the unused literal simp argument. Existing checked-snapshot consumers retain
their original representation dependencies pending the loaded audit.

EndShrBorrowsEnv now proves literal/header inversion from the actual ending
function. Its full final WF uses same-path endHardShrBorrows_inv reads followed
by those inversions to recover BOTH original agreement facts. Symbol IDs and
complete Literals stay fixed; a conditional payload may change but its
guard/bit/alternative remain fixed. Local validity/endability use actual-child
recursion; the latter needs explicit `[Value.endHardShrBorrows, Value.Endable]`
unfolding before the conjunction is exposed. No frozen contract changed.

CyclicPair's22 structural diagnostics are closed by real leaf/constructor
exclusions. Only the two global agreement fields remain at1726. Complete
CyclicPair contracts read. Next: exact symbol and header origins from its
existing cyclicPair_read_cases; handle strict ancestors via physical Write,
without claiming the entire conditional value is unchanged.
**New admissions:0. Saved:** yes.

### Checkpoint 2 — All six sources converge

CyclicPair now has complete-file MCP success:true, no diagnostics.
The new symbolic-origin helper specializes the existing genuine leaf-origin
proof; the complete Literal and ID are unchanged. Conditional origins use the
actual cyclicPair_read_cases classification: the newly created CML/CMB roots
are impossible, unchanged reads are retained, and strict ancestors invert the
physical conditional Write to preserve its guard/bit/alternative while allowing
the actual child to change. Both full-WF agreement fields use these origins.
No origin fields were added to CycledPath or any frozen contract.

All six files now elaborate without warnings or new admissions. New helper
lemmas only; original interfaces and support definitions unchanged.
**Saved:** yes. **Next:** one six-target build, timing, full loaded private/
generated axiom audit and exact preservation/consumer evidence.

### Checkpoint 3 — Six-target build, timings and complete loaded audit passed

The single combined six-target build passed:5.42s wall/10.70s user/5.84s system.
Lake's898 jobs include replayed dependencies, not a global build. All owned
files are warning-free; inherited dependency warnings remain in the build log.

| File | Standard-only / total constants | Full-file wall/user/sys seconds | LoC + / - |
| --- | ---: | ---: | ---: |
| ReturnReservedPairs | 11/11 | 5.27/1.03/1.82 | 5/1 |
| EndShrBorrowsEnv | 48/48 | 4.27/2.59/1.56 | 69/0 |
| InitialViewConstruction | 3/3 | 3.96/1.24/1.45 | 5/0 |
| CyclicPair | 60/60 | 4.02/3.28/1.44 | 65/6 |
| Assign | 4/5 | 3.29/0.88/1.35 | 1/0 |
| CyclicSnapshotChecks | 11/14 | 3.96/2.12/1.38 | 16/1 |
| Total | 137/141 | all below6s wall | 161/8 |

CPU and wall measurements are separate; the maximum measured wall time is
5.27s, while its user+system CPU is2.85s. No resource settings were changed.

Audit enumerates exact owning modules/private/generated constants and traces
both loaded bodies and types per tainted root. It first correctly rejected
the unloaded DirectRefine.cyclic_preserves_of_currentForget body. Import-all
loading the refinement/cyclic modules resolved visibility; final run exits0
with no missing, unloaded-tainted or unidentified origin.

Exactly four inherited-tainted owned constants remain:

- assign_sim: Value.sharedCopy; private SharedAccess.placeEval_shared_subtype_aux;
  private SharedNormalize.Place.normalize_sharedBorrow_aux; private
  RetargetSharedUnique.SubtypeSteps.sharedSubtype_true.
- Env.SimInvariant.cyclicSnapshot_checked_of_bounds,
  cyclicSnapshot_step_of_bounds and cyclicSnapshot_step:
  each has precisely CyclicRepr.refl._mutual, BC.SubtypeTF.borrowCurrent and
  Value.cyclicSnapshot_repr_of_wellFormed._unary.

Thus seven distinct inherited direct origins,0 new/direct owned admissions.
The original arbitrary-choice assign_sim_realization remains standard-only.
All hard-shared full reorganization invariants, full cyclic-pair WF, reserved
transport, initial-write construction and direct snapshot validity proofs are
standard-only, including the new physical origin helpers.
MCP public headline checks agree. Its source-scan warning for initialRefine
is the word "opaque" in the existing documentation atline30, not an opaque
declaration or compiler warning.
**Saved:** yes. **Remaining:** preservation and consumer artifacts, final
report, scratch cleanup. No downstream proof iteration.

### Checkpoint 4 — Frozen support, original interfaces and consumers verified

All98 original theorem headers are byte-identical to both task-start and
HEAD. Four new private ordinary proof helpers provide symbolic/conditional
origins in EndShrBorrowsEnv/CyclicPair. No auxiliary executable, support
predicate or fixed-invariant mirror was added or changed.

The two owned support declarations, Env.CycledPath and Value.SnapshotLives,
are unchanged. Also verified34 unchanged external support declarations:
CheckedRefinement4, CheckedCyclicRefinement4, Preserve12,
TransformGiveBackSharedEnv2, EndShrBorrowsInvariant1, RetargetLinks10 and
SnapshotBounds1. All23 separately protected declarations match.

Whole-file preservation remains **72/73**, with all frozen Lean files matching.
The sole acknowledged unowned staged reference mismatch is doc/Proofs/llbca.typ:

- expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c
- observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd

No additional drift or rebaseline. The complete index matches its task-start
snapshot byte-for-byte. All six source edits remain unstaged.

Exact direct consumers, with paths relative to LLBCA/Proofs/Sim:

| Inherited-tainted headline | Direct callers |
| --- | --- |
| assign_sim | Statement:157 statement_sim |
| cyclicSnapshot_checked_of_bounds | Refinement/Cyclic/Snapshot/CyclicSnapshotPass:105 Env.SimInvariant.cyclicSnapshotPrefix_refines; CyclicSnapshotImage:137 Env.SimInvariant.hiddenCyclicSnapshot; local CyclicSnapshotChecks:428 cyclicSnapshot_step_of_bounds |
| cyclicSnapshot_step_of_bounds | Local CyclicSnapshotChecks:445 cyclicSnapshot_step |
| cyclicSnapshot_step | No direct caller found |

MCP references agree with the source inventory. Statement:181 and:194 are
documentation mentions, explicitly classified as such in the JSON, not calls.
This is a source-consumer map, not an additional downstream build or assertion
that any stronger consumer is false. No new counterexample/admission was needed;
the existing22-obligation campaign ledger is unchanged, not a repository count.

### Final bounded handoff

All six checkpoint6 roots converge: **137/141 owning-module constants
standard-only;4 exactly inherited-tainted;0 new admissions**. In particular,
full hard-shared reorganization and cyclic-pair WF now include both global
agreement fields from real origins, with standard-only axiom closures.
The assignment inversion remains an assignment proof, not a switch simulation.
Snapshot validity is independently clean; its three checked-step consumers'
inherited representation/reflexivity dependencies remain explicit.

Session files/ contains persistent evidence with prefix `symbolic-sixth-`:

- `source-start.json`, `index-start.txt`: exact task-start source/index snapshots.
- `build.log`, `timing.log`: the single six-target build and full-file
  wall/user/system measurements, all below6s wall.
- `audit.lean`, `axioms.log`, `audit-summary.json`: loaded complete-module
  private/generated checker, every constant closure and per-root direct origins.
- `preservation.py`, `preservation.log`, `preservation.json`: rerunnable
  interface/support/frozen checks and final source hashes.
- `source-consumers.json`: exact direct callers and documentation references.

The assigned scratch is removed after preserving its checker in session files.
No global build, next-batch proof work, nested agent, reviewer, staging,
commit/push, skill/aggregator/definition-layer or previous-report edits.
Campaign-end independent review remains deferred; the parent owns the next
end-to-end checkpoint. Source delta **+161/-8** (table above); new report:+182/-0.
