# Three refinement roots from the full-build sweep

**Status at 2026-09-30 11:03 UTC**

**Final outcome:** CurrentViews repaired standard-only. CyclicViews and
ConstructorInitial restored with three formally refuted existing obligations
documented honestly; frozen definitions untouched. Complete audit:
281/305 standard-only,24 closures from those three new direct admissions.

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: ConstructorInitial, CurrentViews, CyclicViews, this report and optional
`lean/SymbolicBuildRefinementScratch.lean`. No other edits, global build,
reviewers, staging/commits or skill/aggregator changes.
All73 frozen hashes and23 protected declarations match at entry.

### 1 — Read the exact frozen relations before choosing repairs

`CurrentViewSpine` in CheckedRefinement has no conditional descent case.
CurrentViews' conditional equality catch-all is therefore deliberate and must
remain unchanged; unlike InitialViews, current writes cannot enter `.ifThenElse`.

**Critical CyclicRepr finding:** the actual frozen definition in
`Proofs/CheckedCyclicRefinement.lean` ends after cyclicResBorrow with
`| _, _ => False`; it has NO symbolic or conditional cases. Its literal case
requires equality of the whole Literal wrapper (stronger than raw EqModComp,
which only fixes the raw literal). Consequently the existing unconditional
`CyclicRepr.refl` is suspect for symbolic/conditional values, not an invitation
to extend this frozen invariant. Establish a formal counterexample before
adding any documented admission; preserve the definition byte-for-byte.

ConstructorInitial's partial constructor observation maps a conditional to
`some none`. Conditional elimination to an actual constructor may therefore
falsify `shared_constructorFields`/single-head observers. Inspect and prove
full original premises rather than inventing one physical constructor.

**Status:** source/definition investigation; no proof edits yet.

### Checkpoint 1 — CurrentViews clean; frozen CyclicRepr reflexivity refuted

CurrentViews actual-file MCP is clean. Its two auxiliary relations and frozen
CurrentViewSpine remain unchanged. Symbolic/conditional reflexivity and
inversion use exact equality; a physical conditional Write is excluded by the
unchanged permitted-spine premise. Generic Read transport still handles physical
`.ifThenElse` reads of equal conditionals.

Added two independent, standard-axiom-only counterexamples in CyclicViews:
`CyclicRepr.symbolic_refl_counterexample` and
`CyclicRepr.conditional_refl_counterexample`. Both `lean_verify` calls report
only propext/Classical.choice/Quot.sound.
They exhibit locally well-formed concrete symbolic/conditional values in
empty D/Δ/Γ whose self-CyclicRepr is False by the CURRENT frozen definition.
The original `CyclicRepr.refl` has no hypotheses beyond its value argument, so
these satisfy every original premise and refute it outright.

This is not an EqModComp transparency issue: frozen CyclicRepr's literal case
requires whole-Literal equality, and its catch-all rejects symbolic/conditional
constructors entirely. No definition is being extended or weakened.
**Saved:** yes. **Next:** document only the refuted reflexivity arms; repair
sound inversion/read/raw transport under the unchanged CyclicRepr premise.

### Checkpoint 2 — Cyclic file disposition and complete constructor counterexamples

CyclicViews now elaborates with only the documented warning for the original
unrestricted `CyclicRepr.refl`. Its new symbolic/conditional arms contain one
TODO-adjacent admission, justified by the preceding standard-only counterexamples.
Frozen CyclicRepr/checked rules are untouched. Inversion interfaces explicitly
report False for the two constructor families that the fixed relation excludes;
all old cases, raw transport and physical Read transport remain intact.

ConstructorInitial now contains independent full-hypothesis counterexamples:
private `constructor_fields_conditional_counterexample` and public
`constructor_conditional_head_counterexample`. Both passed `lean_verify`
with only standard axioms. The context declares a single `UnitCtor` type with
one nullary constructor; complete declaration WF (consistency, variance,
move/forget conditions and field WF) is proved, not assumed.

Take:
```text
source = ifThenElse 0 (cons UnitCtor 0 [] []) (cons UnitCtor 0 [] [])
target = cons UnitCtor 0 [] []
```
Both source WF and actual SharedSubtype(source,target) are proved using
IfThenElse-Elim and reflexivity. The selected index0 is declared and in bounds.
The unchanged `constructorFields` observes source as `some none`, but target
as `some (some [])`; `FieldsBelow none (some [])` is False because it requires
an actual `some` source field list even for an empty target list.
This refutes `shared_constructorFields` under every original premise.

Likewise unchanged `sharedAdtHead` is false on source and true on target,
refuting `sharedAdtHead_back`. Source is neither mutable/shared loan nor any of
the three heads in `BC.SharedSubtype.cons_source_head`; the public counterexample
also records those exclusions and refutes that downstream head conclusion.
This does NOT establish that stronger concrete-ADT common-refinement consumers
are false; their inherited taint must be audited separately.

**Saved:** yes. **Next:** preserve observer definitions and wrong-constructor/
non-ADT distinction; document only refuted universal elimination obligations
and repair all independently sound constructor-specific cases.

### Checkpoint 3 — All three files elaborate with precise false-claim dispositions

CurrentViews is clean and unchanged definitionally. CyclicViews has only the
expected reflexivity admission warning. ConstructorInitial now has only the
two expected warnings on `shared_constructorFields` and `sharedAdtHead_back`.
All three actual-file MCP checks report `success:true`.

The two constructor helpers retain their exact original statements and
observer definitions. Only their refuted IfThenElse-Elim obligations have
TODO-adjacent admissions, each naming the complete independent counterexample.
Literal/symbolic and conditional-congruence targets are handled soundly as
non-ADT observations. Fixed actual-ADT helper cases reject new symbolic/
conditional source constructors explicitly; no physical constructor is invented.
Other existing consumers retain their proof bodies/guarantees and may inherit
these admissions; the exhaustive audit will distinguish them.

**Definition/interface ledger:** CurrentViews/CurrentViewsList unchanged;
constructorFields, FieldsBelow, sharedAdtHead and constructorChoice unchanged;
frozen CyclicRepr/list/option/checked rules unchanged. Cyclic inversion match
interfaces add explicit False conclusions for the two constructor families
excluded by the fixed relation, preserving every previously legal case.
New data definitions only instantiate the finite nullary-constructor
counterexample context.

**Saved:** yes. **Next:** bounded3-target build, exhaustive owning-module and
per-root admission-origin audit, positive headline checks and byte/timing checks.

### Checkpoint 4 — Exhaustive constant audit and exact direct-origin mapping

Final3-target build passed,791 jobs,9.41s wall. ConstructorInitial2.0s,
CurrentViews4.0s, CyclicViews7.5s target elaboration.
Only the three documented new-admission warnings occur in owned source.
`lean_verify` confirms CurrentViews.of_write and CyclicRepr.toRaw are clean;
all independent counterexamples were verified before using any admission.

| Module | All constants | Standard-only | sorryAx closures |
|---|---:|---:|---:|
| ConstructorInitial | 109 | 89 | 20 |
| CurrentViews | 71 | 71 | 0 |
| CyclicViews | 125 | 121 | 4 |
| **Total** | **305** | **281** | **24** |

These are all private/public/generated constants by module ownership, not
merely public headlines. Three refuted existing theorem obligations have new
direct admissions:
`shared_constructorFields` (private), `sharedAdtHead_back` (public), and
the symbolic/conditional arms of `CyclicRepr.refl`.
The latter's actual direct `sorryAx` body is generated `CyclicRepr.refl._mutual`.
No other direct or preexisting imported admission origin was found in this scope.

Per-tainted-root body/type dependency traversal gave the following exact map.
Let **F** be private
`_private.BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial.0.BorrowCheck.LLBCA.shared_constructorFields`,
**H** be `BorrowCheck.LLBCA.sharedAdtHead_back`, and **R** be
`BorrowCheck.LLBCA.CyclicRepr.refl._mutual`.

| Root (BC names are under `BorrowCheck.BC.SharedSubtype`) | Direct origins |
|---|---|
| private shared_constructorFields | F |
| private constructorFields_cons_compare | F |
| BC.unfold_constructor_of_subtype | F |
| BC.reserved_future_adt_not_constructor | F |
| BC.constructor_common_refinement_of_subtype | F |
| BC.constructor_target | F |
| BC.cons_components | F |
| BC.folded_cons_components | F |
| LLBCA.sharedAdtHead_back | H |
| BC.mutLoan_adt_dead | H |
| BC.mutLoan_cons_dead | H |
| BC.not_bot_adt | H |
| BC.cons_source_head | H |
| private constructorChoice_of_shared | F,H |
| its generated _unary | F,H |
| LLBCA.SharedSubtypeVT.constructor_initial | F,H |
| its generated _unary | F,H |
| BC.select_constructor | F,H |
| BC.resLoan_cons_future | F,H |
| BC.cons_source_fields | F,H |
| LLBCA.CyclicRepr.refl | R |
| LLBCA.CyclicReprList.refl | R |
| LLBCA.CyclicReprOpt.refl | R |
| generated CyclicRepr.refl._mutual | R |

All other281 constants are standard-only. A tainted stronger constructor
consumer is NOT independently declared false merely because its current proof
uses F/H. The public single-head conclusion was separately refuted by the
full-hypothesis witness, but receives no additional duplicate admission.
**Saved:** yes. **Next:** final timing/preservation and source-consumer inventory.

### Checkpoint 5 — Final validated false-claim disposition and handoff

**Status at 2026-09-30 11:22 UTC**

**Bounded outcome:** all three roots elaborate with original semantic guarantees
and precisely documented false-existing-claim admissions. CurrentViews is
entirely standard-only. CyclicRepr read/raw transport is standard-only under
the unchanged relation premise; unrestricted reflexivity is not proved and is
independently refuted for symbolic/conditional values. The two constructor
observer transport claims are independently refuted under full original
hypotheses, with all affected owned consumers explicitly listed in Checkpoint4.
No stronger consumer is silently declared false from taint alone.

**Definitive per-file benchmarks:**

| File | Wall | User | System |
|---|---:|---:|---:|
| ConstructorInitial.lean | 3.96s | 2.97s | 1.65s |
| CurrentViews.lean | 4.53s | 2.94s | 1.24s |
| CyclicViews.lean | 7.86s | 8.15s | 1.29s |

All below60s, with only the three expected documented-admission warnings.
Whole actual-file MCP checks pass; the one bounded3-target build passed.
No global build was rerun.

**Definition preservation and exact auxiliary delta:**

- All73 frozen hashes and23 protected declarations match.
- The ENTIRE frozen CheckedCyclicRefinement file equals HEAD, SHA256
  `0b5080bf69171997fb6a832f9c01d10229cfc786c63fce1160cebf173a8f951e`.
- The ENTIRE frozen CheckedRefinement file equals HEAD, SHA256
  `85768024a667ee7fb628f20935b8ed8ab50a545aa13fdded89009b58b74d060b`.
- All4 old ConstructorInitial support/observer definitions and both
  CurrentViews relations retain their original bodies.
- Cyclic inversion's previously incomplete constructor match now explicitly
  returns False on symbolic/conditional families, exactly as the fixed
  CyclicRepr premise requires. Every old case and header/subtyping direction
  remains intact. Literal wrapper equality comes from CyclicRepr itself;
  no equal-wrapper conclusion was inferred from raw EqModComp.
- Only new auxiliary definitions are the concrete nullary constructor/context
  used to prove the counterexample. No existing invariant/observer was
  reinterpreted or extended, and no source-place conditional projection added.

**Downstream source impact (read-only, not a wider build/audit claim):**

Lean references show CyclicRepr.refl consumed outside the owned file in
`CyclicBaseConstruction`, `CyclicViewsEnv`, `CyclicSnapshotPass`,
`VisibleCurrentConstruction`, `CyclicBasePairs`, and `CyclicSnapshot`.
The direct sharedAdtHead_back export is used in ConstructorObservation,
ObservationImage, SharedAccessPreparation and ConstructorPullback.
ConstructorInitial's tainted public wrappers are also called by
PendingCurrentPreparation, SharedPreparation, ViewUpdate, CyclicObservation,
SourceConstructorPullback, OrdinaryConstructorRefinement,
SourceConstructorReflection, ConstructorReflection, CoherentConstructorView
and SharedConstructorAgreement. These unowned modules were not modified or
presented as verified. Their downstream proof closures need later campaign
accounting; Checkpoint4 is exhaustive for the three OWNED modules.

**Deltas:** ConstructorInitial **+120/−9**; CurrentViews **+9/−9**;
CyclicViews **+53/−21**. This report is new.
`git diff HEAD --check` passes. Owner staged work preserved; no staging,
commits, pushes, skill/reference/aggregator edits or reviewers.
Only `lean/SymbolicBuildRefinementScratch.lean` was created for the exhaustive
audit and is removed before handoff.

**Reproduce per-root origin audit:** import these3 modules and run the
owning-module `Lean.collectAxioms` loop preserved in earlier reports.
For each of the24 tainted names independently, traverse value/type constants
using a fresh `NameHashSet`, collecting names whose bodies directly mention
`sorryAx`. It returns only F/H/R as mapped in Checkpoint4, not imported baseline
admissions. Every counterexample remains in the standard-only set.

**Saved state:** no open elaboration errors or temporary scratch; three
explicitly refuted existing obligations remain admitted with TODOs.
Changing frozen CyclicRepr to include new constructors would be an owner
decision outside this task; the worker did not do so.
The other10 original failed ending roots remain for the supervisor's next batch.
