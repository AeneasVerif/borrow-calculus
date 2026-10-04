# Fifth-checkpoint view, frame and snapshot transport

**Status at 2026-09-30 14:53 UTC**

Sole worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; ownership is exactly
InitialViewsTransport, CurrentViewConstruction, ValidityIntersection,
MutableFrame, CyclicSnapshotLocal, this report and optional
SymbolicBuildFifthTransportScratch. All other sources read-only. Frozen
rules/spines/frame/support invariants and theorem contracts remain unchanged.
No global build, staging, commits, reviewers or nested agents.

### Checkpoint 0 — Complete sources and all actual-file baselines inspected

Read all five complete sources and exact checkpoint5 diagnostics. Actual-file
MCP reproduces all five root failures with no missing/stale dependencies.
InitialViews may change a conditional actual child, but the queried CURRENT
spine excludes conditional descent. Thus nonempty conditional spine premises
are impossible; no new spine rule is needed. The literalValue case of
move_operand_outer_bindings is incompatible with the fixed .move operand.

SnapshotLocal's symbolic/conditional Frozen and Forgettable cases can recurse
directly and preserve the alternative. For conditional local WF, aim to
transport child compatibility by an independent shape fact rather than the
admitted cyclic-representation construction. Existing stronger consumers'
inherited taint is tracked independently of missing constructor cases.
Known reference-byte exception remains72/73; no rebaseline.

### Checkpoint 1 — Four view/frame targets elaborate

InitialViewsTransport, CurrentViewConstruction, ValidityIntersection and
MutableFrame all have whole-file MCP `success:true`, no diagnostics.
Current-spine omissions are discharged by the actual frozen spine's impossible
nonempty conditional cases, not by copying InitialViews' recursion.
Frame validity intersects both BC alternatives; concrete validity combines
actual payload recursion with the original annotation validity.
The fixed move operand excludes literalValue by its operand equality; no
singleton result is forced opaque. All frame positions/results remain fixed.
**Saved:** yes. **Next:** independent snapshot constructor cases.

### Checkpoint 2 — Snapshot physical cases and independent shape proof complete

CyclicSnapshotLocal now has complete-file MCP `success:true`, no diagnostics.
Symbolic Frozen/WF/Forget cases preserve the literal and ID directly.
Conditional Frozen/Forget recurse only into the actual payload while retaining
the alternative; source bounds descend by the actual Read.ifThenElse rule.

To avoid borrowing the false general snapshot representation theorem for the
new conditional WF case, added private snapshot_shape_of_wellFormed. It proves
shape preservation from the actual snapshot function, both genuine local WF
facts and the original source SnapshotBounds, without CyclicRepr:
fixed annotations handle opaque wrappers; genuine child recursion handles
visible wrappers/tuples; CML base bounds compose at the correct ambient index.
Changed reserved-borrow views have shapes pinned by their unchanged promised/
future annotation and both local compatibility facts. Conditional local WF
then rebuilds compatibility using that independently proved child shape.

Debugging details: unfold the snapshot equation at target WF before projections;
explicitly unfold Value.toBC on shape goals. The CML bound starts at empty index
and must be lifted with hbase.of_empty_alpha before composing with the
ambient-index sequence. Tuple lookup rewriting must pass its exact bound:
`rw [Values.cyclicSnapshot_get bases hidden vs i hiv] at hwv`.
The initial implicit rewrite left a separate index obligation; no admission
was used to hide it. All warnings were resolved.

The fixed empty-ADT regression's physical edge exclusions now include
ifThenElse. Existing generic snapshot representation/WF/forgettable consumers
remain subject to the exact inherited audit, not newly classified as false.
**New admissions:0. Definition/invariant changes:0. Saved:** yes.
**Next:** final five-target build, loaded all-constant audit, timing,
unchanged support/header checks and consumer map.

### Checkpoint 3 — Bounded build, full-file timings and loaded audit passed

The one combined build of the five exact module targets passed. Lake reported
877 jobs including dependency replay, not a global build. Build wall/user/sys:
22.87/12.14/5.52 seconds. Replayed dependency admissions remain visible in its
log; the five owned modules have no diagnostics.

| Owned file | Standard-only / all constants | Full-file wall/user/sys seconds | LoC + / - |
| --- | ---: | ---: | ---: |
| InitialViewsTransport | 9/9 | 21.69/1.09/1.87 | 10/10 |
| CurrentViewConstruction | 4/5 | 9.48/1.50/1.72 | 3/2 |
| ValidityIntersection | 11/11 | 10.36/2.80/1.68 | 7/0 |
| MutableFrame | 4/4 | 7.41/0.98/1.65 | 1/0 |
| CyclicSnapshotLocal | 11/17 | 12.49/6.57/1.74 | 154/3 |
| Total | 39/46 | every file below60s | 175/15 |

Wall times substantially exceed process CPU times, especially for the
21.69s initial-view check (2.96s user+system). These measurements include
waiting/IO/scheduling overhead; wall time alone is not evidence of a proof
CPU regression. No resource options were increased.

The exhaustive audit checks exact owning modules, private/generated constants
included, and traverses loaded body AND type dependencies separately for
every tainted root. Initially it correctly rejected unloaded Refine.preserves
and then Env.CyclicRepr.update; import-all loading of the identified modules
resolved these audit-only omissions. Final run exits0, with no missing,
unloaded-tainted or unidentified origin.

New private snapshot_shape_of_wellFormed and its generated _unary are both
standard-only. All initial transports, both frame modules, and
CurrentViewSpine.write_wellFormed/EnvWrite.currentRefine are standard-only.
MCP headline axiom checks agree with the exhaustive results.

Seven owning-module constants retain inherited admissions:

- EnvWrite.current_constructor_refines: CyclicRepr.refl._mutual and private
  RetargetSharedUnique.SubtypeSteps.sharedSubtype_true, through its existing
  generic Refine.preserves call. This is not a refutation of the stronger
  selected current-constructor theorem.
- Value.cyclicSnapshot_frozen_forgettable and its _unary;
  Value.cyclicSnapshot_wellFormed and its _unary;
  Value.cyclicSnapshot_repr; private snapshot_exposure_regression:
  each has exactly the two origins BC.SubtypeTF.borrowCurrent and
  Value.cyclicSnapshot_repr_of_wellFormed._unary.

No owned direct admission, new axiom or new false-claim classification.
The frozen/forget conditional cases use actual children; the recursive
generic forget/WF theorem closures still inherit old-branch dependencies.
The empty-ADT exposure regression also retains those existing dependencies;
it is not mislabeled as a clean counterexample or independent witness.
**Saved:** yes. **Remaining:** persist source-preservation checks and exact
consumer inventory; copy final checker, remove only owned scratch, finalize.

### Checkpoint 4 — Preservation and consumer inventory complete

All34 original theorem headers across the five files are byte-identical to
HEAD. The only new theorem is private snapshot_shape_of_wellFormed, an ordinary
proof about the existing executable and existing predicates. No support mirror,
auxiliary executable completion, language/interface/invariant change or new
conjunct was introduced in this batch.

The existing liveIntersection definition is unchanged. Also checked unchanged
CheckBinding, CurrentViewSpine, DirectRefine, Refine, all four declarations in
CheckedCyclicRefinement, CurrentViews/CurrentViewsList, SnapshotBounds and all
other existing snapshot support blocks. The unowned cyclicSnapshot executable
differs from HEAD only by the two already-approved symbolic/conditional cases
from the prior batch, not by a new edit here.

All23 separately protected declarations match. Whole-file preservation remains
**72/73**, with all frozen Lean sources matching. The sole acknowledged
unowned reference mismatch is still doc/Proofs/llbca.typ:

- expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c
- observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd

No additional mismatch or rebaseline. Owner staging was not modified.
All five owned sources have only unstaged changes; no aggregator, definition
layer, skills or previous report was edited.

**Direct source consumers of inherited-tainted headlines** were located with
MCP references and persisted source inspection. Paths below are relative to
LLBCA/Proofs/Sim; these are source dependencies, not a new downstream build or
an exhaustive downstream axiom audit:

| Headline | External direct consumers |
| --- | --- |
| EnvWrite.current_constructor_refines | Preparation/MixedPreparation:333 MatchPreparation.finish_constructor; Preparation/SharedPreparation:320 InitialPreparation.finish_constructor; ViewUpdate/ViewUpdate:567 shared_root_constructor_refines (all under Refinement/) |
| Value.cyclicSnapshot_frozen_forgettable | No external direct callers; recursively used inside its own proof and by cyclicSnapshot_wellFormed at CyclicSnapshotLocal:626 |
| Value.cyclicSnapshot_wellFormed | Refinement/Constructors/ConstructorReflection:177,213,559,669 Value.cyclicSnapshot_constructor_reflection; Refinement/Cyclic/Observation/CyclicObservation:65 Value.cyclicSnapshot_constructor and :181 PlaceEval.snapshot_constructor_aux; Refinement/Cyclic/Snapshot/CyclicSnapshotChecks:379 Env.SimInvariant.cyclicSnapshot_checked_of_bounds |
| Value.cyclicSnapshot_repr | The constructor/observation/check callers above at :178,560/:66,183/:378; Refinement/Cyclic/Snapshot/CyclicSnapshotSource:107,124,143 Value.cyclicSnapshot_pairs; CyclicSnapshotPass:133 Env.SimInvariant.cyclicSnapshotPrefix_views; Refinement/Preparation/MixedPreparation:93 MatchPreparation.snapshot; Call/Framing/Support/CyclicSupport:61 snapshot_binding_provenance and :113 cyclic_snapshot_root_support |

The local exposure regression is private and has no external direct caller.
No stronger consumer is labeled false solely because it inherits one of the
four recovered direct origins. The batch adds0 direct admissions; the earlier
22 campaign obligations are not reinterpreted as a whole-repository count.

### Final bounded handoff

All five targets repaired and validated, **39/46 owning-module constants
standard-only, 7 exactly inherited-tainted, 0 new admissions**. All complete
files are below60s. Both the independent shape helper and its generated closure
are standard-only; original guarantees and frozen spines remain intact.
No global build or next-batch proof work was attempted. Independent review
remains deferred to the single campaign-end review requested by the owner.

Persistent evidence is in session files/, using prefix
`symbolic-fifth-transport-`:

- `build.log`: successful one combined five-target build, including replayed
  dependency admission warnings.
- `timing.log`: serial full-file wall/user/system measurements.
- `audit.lean`, `axioms.log`, `audit-summary.json`: exact owning-module checker,
  all46 constant closures and complete loaded origins for all7 tainted roots.
- `preservation.py`, `preservation.log`, `preservation.json`: rerunnable
  original-header/support/frozen-source checks, including final source hashes.
- `source-consumers.json`: exact source locations and enclosing declarations
  for the four inherited-tainted public headlines.
- `frozen-check.json`: initial confirmation of the same sole reference mismatch.

Scratch checker was copied to the session evidence path and the assigned
repository scratch is removed at handoff. No source artifact depends on it.
Final source delta is **+175/-15** across the five files (per-file table above).
This new report (+194/-0) is the only other retained repository artifact.
