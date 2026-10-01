# Ninth-checkpoint frontier repair

**Status at 2026-09-30 16:02 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly
PreserveGiveBack, ClosedPayloads, CyclicSharedObservation,
SharedConstructorAgreement, this report and optional SymbolicBuildNinthScratch.
Rules, invariants and original theorem interfaces remain frozen. No global
build, staging, nested agents or intermediate reviewer.

### Checkpoint 0 — Full source contracts and actual baselines inspected

All four complete sources read; actual-file MCP matches7/1/15/22 baseline
errors plus the unused literal simp argument. No stale imports. Exact original
sources/index saved in session files/symbolic-ninth-source-start.json and
symbolic-ninth-index-start.txt.

ClosedPayloads is a fixed variable-head Read exclusion. CyclicSharedObservation
uses a concrete transparent-child observer that rejects conditionals; its new
cases must use that actual premise rather than extend the source-place spine.
Constructor agreement differs: arbitrary conditional sources can have logical
constructor views, so its agreement cases need actual branchwise reasoning,
not the already-admitted general constructor-head observer as a new oracle.

Give-back must derive both agreements through its actual subtypedValSequence
and two writes. SequenceLinks alone lacks that provenance. Existing namespace
atom/read support in Sim/Reorg/Subtype is private, not exported; no edit to
that unowned file or invariant is authorized.
Initial per-file delta0/0. **Saved:** yes.

### Checkpoint 1 — Closed payload and supported observation files converge

ClosedPayloads and CyclicSharedObservation have whole-file MCP success:true,
no diagnostics. The former excludes a conditional child of a fixed variable
head; the latter uses the exact existing placeTransparentChild premise or
fixed CML/reserved-loan source equality. No observer/spine definition changed.

Constructor agreement needs a sound replacement for its old head-extraction
proof in the new conditional source case. Planned auxiliary: a partial BC
constructor tag, following the left conditional alternative, loan payloads
and reserved-loan future; a folded ADT has tag0 only for a one-constructor
declaration. Prove backwards preservation of an observed tag by actual shared
subtyping and source WF. This avoids using the known false cons_source_head
oracle to dismiss a legitimate conditional view. It is a new proof observer,
not a frozen invariant or source-place rule; its meaning will be explicit.
Give-back agreement provenance remains pending; source fields unchanged.
**Saved:** yes. **New admissions:0.**

### Checkpoint 2 — Constructor agreement independently repaired

SharedConstructorAgreement now has whole-file MCP success:true, no diagnostics.
The new partial constructorTag observer and constructorTag_shared theorem
prove backwards tag preservation by the actual BC.SharedSubtype derivation,
including transitivity and both conditional rules. Folded structs use the
real declaration's one-constructor fact; cons-to-ADT uses the rule's index
bound and declaration uniqueness. The original common_source_cons_index
interface now follows from two tag observations and no longer calls the
admitted cons_source_head oracle.

The concrete conditional constructor-view inversion returns its actual
child's view. cons_index_eq recurses with the genuine physical conditional
EnvRead. Symbolic and conditional-producing target forms are excluded only
by their exact target equalities. Both original transparent-child observers
remain unchanged.

Debugging: the BC recursor fixes D/Delta and varies Gamma, so its motive has
four arguments, not six. Use explicit WF iff lemmas before projections.
Use constructorTag.eq_def at the reserved-loan activation boundary; the
generic rewrite can pick the fallback equation and leave nonconstructor
side conditions. Repeated filtered MCP empty/false results were UNKNOWN.
After waiting/retrying, a permitted definitive single-file check showed only
later missing cases and completed in4.15s wall; it was not a build loop.
Final actual-file MCP then passed after all cases were supplied.

**Remaining:** PreserveGiveBack's two agreement fields. The private existing
namespace support cannot be imported as a public API. Add a minimal local
physical scalar-observation representation, with an exact membership/read
characterization, then transport it through the actual subtype sequence and
two writes. It is proof-layer observation data, not a new frozen invariant.
**Saved:** yes. **New admissions:0.**

### Checkpoint 3 — Full give-back agreements and all four files converge

PreserveGiveBack now has whole-file MCP success:true, no diagnostics.
Local ReturnObservation data records raw literals, symbolic IDs/raw literals,
and conditional guard/bit pairs. Value.returnObservations_iff proves EXACT
equivalence between list membership and an actual physical Read carrying that
root observation; embedded BC annotations are not traversed.
Subtype.returnObservations and SubtypeSteps.returnObservations transport that
observation set backwards through the actual sequence, at its original index.

EnvWrite.returnObservation_origin handles the three actual read/write cases:
unchanged reads, reads inside the new value, and strict ancestors. Nonempty
Write preserves scalar/header observations at an ancestor. The borrower-clearing
write introduces no observations. The returned value's observations come from
the original current value via hsequence.subtypeSteps, and that current is
physically below the original borrower. The second write composes these origins.
Both final agreement fields now use those real source reads and raw-value
equalities. No SequenceLinks/EndTransform/root-WF origin field was added.

This local observer is necessary because the analogous existing helper is
private in an unowned module. The exact read equivalence and actual sequence/
write lemmas avoid turning it into a silently strengthened invariant.
Opaque observer functions needed explicit unfolding at constructor boundaries;
the composed finalOrigin needed its explicit polymorphic forall type to avoid
instantiating its implicit observation too early. All warnings were fixed.

All four files are saved and elaborating. **New admissions:0.** Next: one
four-target build, complete-file timings, loaded all-constant/private/generated
audit, original-interface/support/hash checks, and exact consumer handoff.

### Checkpoint 4 — Bounded build, timings and loaded exhaustive audit passed

The single final four-target build passed:5.80s wall/7.37s user/4.45s system.
Lake's904 jobs include dependency replay, not a global build. All four owned
sources are warning-free.

| File | Standard-only / total constants | Full-file wall/user/sys seconds | LoC + / - |
| --- | ---: | ---: | ---: |
| PreserveGiveBack | 186/188 | 4.48/2.66/1.45 | 326/2 |
| ClosedPayloads | 14/14 | 3.14/1.06/1.25 | 1/1 |
| CyclicSharedObservation | 24/28 | 3.13/1.11/1.22 | 6/0 |
| SharedConstructorAgreement | 53/58 | 3.63/1.90/1.21 | 155/38 |
| Total | 277/288 | all below5s wall | 488/41 |

The larger source delta is the local, exactly characterized physical-observation
transport and the sound BC constructor-tag proof replacing an inherited head
oracle. CPU timings remain small; no resource limits were raised.

Audit checks every exact owning-module constant, private/generated included,
then traverses actual loaded bodies AND types separately for every tainted
root. It initially rejected an unloaded SnapshotTables.refines body. Loading
Series exposed an unnecessary audit import of ConstructorReflection, whose
unrelated descendant ViewUpdate artifact was missing. Removed that unrelated
import; no ViewUpdate source/build repair was performed. A lake query of the
required Series target replayed cached dependencies during investigation.
The final dependency walk exits0 with no missing, unloaded-tainted or
unidentified origin. These were audit-scope corrections, not global proof
iteration.

Exact inherited taint groups:

- preserve_giveBack and preserve_giveBack_dead: private
  RetargetSharedUnique.SubtypeSteps.sharedSubtype_true,
  SubtypeStepsPreservation.SubtypeSteps.sharedSubtype_of_le_true, and
  SharedViewPreservation.SharedSubtypeVT.subtype_structural.
- snapshot_shared_constructor and its private auxiliary: CyclicRepr.refl._mutual,
  BC.SubtypeTF.borrowCurrent, cyclicSnapshot_repr_of_wellFormed._unary,
  sharedAdtHead_back and private ConstructorInitial.shared_constructorFields.
- CyclicSharedObservation's private adt_transparent/cml_adt_future and
  SharedConstructorAgreement's private mutLoan_cons_inv/cons_transparent/
  cml_cons_future plus cons_index_eq and its _unary: only sharedAdtHead_back.

Thus11 inherited-tainted constants,8 distinct direct origins,0 new/direct owned
admissions. In particular, BC.SharedSubtype.common_source_cons_index and its
new tag proof are independently clean; concrete cons_index_eq still retains
the separately documented old loan-head dependency. The new give-back
agreement-origin helpers are clean, although the complete give-back theorem
retains its original shared-view dependencies. No stronger consumer is labeled
false from inherited taint.
**Saved:** yes. **Remaining:** preservation/new-auxiliary ledger, exact
consumer evidence and owned scratch cleanup.

### Checkpoint 5 — Frozen interfaces, observer ledger and external index activity

All28 original theorem headers match task-start and HEAD byte-for-byte.
The three original support definitions are unchanged:
Env.GiveBackLocalPreserves, Value.placeTransparentChild and
Value.consTransparentChild. In particular, neither source-place transparency
observer was extended to conditional traversal.

New proof-only auxiliary representations: ReturnObservation,
Value.returnObservations, ReturnObservation.At and constructorTag.
The former is exactly characterized by Value.returnObservations_iff in terms
of real physical Reads. The latter's explicit equations define a partial
constructor observation, not a physical path; backwards preservation is proved
by constructorTag_shared and used to prove the original BC common-source
index agreement. Thirteen new ordinary proof lemmas support these observers.
No existing rule/invariant/support definition or theorem premise/conclusion
changed. Also checked25 unchanged external support declarations and all23
separately protected declarations.

Whole-file preservation remains **72/73**, every frozen Lean file matching.
The sole acknowledged unowned reference mismatch is doc/Proofs/llbca.typ:

- expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c
- observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd

**External index activity detected and preserved:**27 index entries changed
since this task began, covering prior batches and all four current owned
sources. No staging command was issued by this worker. The current owned
files are staged externally and match their validated working-tree bytes.
Do not interpret this batch as having an unchanged index. Exact before/after
object IDs for all27 paths are preserved in
symbolic-ninth-external-index-delta.json, alongside start/final index snapshots.
No reversion/rebaseline or additional frozen-source mismatch occurred.

### Exact direct consumer impact

Paths below are relative to LLBCA/Proofs/Sim; source references are not a new
downstream validation or evidence that stronger consumers are false.

| Inherited-tainted public headline | Direct external callers |
| --- | --- |
| preserve_giveBack_dead | Reorg/EndLifetimes/HardStep:1498,1600 Env.ReorgInvariant.end_mutBorrow_dead_checked_from_restored; also the owned preserve_giveBack wrapper |
| preserve_giveBack | No external direct caller; PreserveDissolve:13 is a documentation mention |
| snapshot_shared_constructor | Call/Framing/Support/SupportedCyclicAccess:25 prepare_shared_constructor_supported; Refinement/Preparation/MixedPreparation:191 PlaceEval.prepare_shared_constructor |
| cons_index_eq | Refinement/Preparation/SharedAccessPreparation:515 shared_access_preparation_fuel_supported; Refinement/Constructors/ConstructorPullback:991 SharedSubtypeVT.adt_pullback_form |

MCP symbol references agree with the classified source inventory, which also
records private helper calls and recursive owned calls.

### Final bounded handoff

All four checkpoint9 roots converge: **277/288 owning-module constants
standard-only,11 precisely inherited-tainted,0 new admissions**. Closed payload
preservation is wholly clean. BC common-source constructor-index agreement
now has a clean independent proof. Give-back's new agreement-origin machinery
is clean, while the complete public give-back and concrete shared-constructor
consumers retain only the explicitly audited inherited dependencies.

Persistent session files/ evidence uses prefix `symbolic-ninth-`:

- `source-start.json`, `index-start.txt`, `index-final.txt`,
  `external-index-delta.json`: original sources and exact external index changes.
- `build.log`, `timing.log`: single final four-target build and complete
  serial wall/user/system timings, all below5s wall.
- `constructor-definitive.log`: permitted one-file fallback after repeated
  inconclusive filtered MCP checks.
- `audit.lean`, `axioms.log`, `audit-summary.json`: exact loaded private/
  generated audit, all288 constants and every inherited direct origin.
- `audit-missing-import.log`, `series-direct-deps.log`: audit-scope investigation.
- `preservation.py`, `preservation.log`, `preservation.json`: original-interface,
  existing-support and frozen-source checks plus final source hashes.
- `source-consumers.json`: public/private direct calls and documentation.

Assigned scratch removed after preserving the checker. No global build,
next-batch proof work, nested agent, interim reviewer, staging/commit/push,
skill/aggregator/definition-layer or previous-report edit by this worker.
The parent owns the next full checkpoint and campaign-end independent review.
Source delta **+488/-41** (table above); new report:+241/-0.
