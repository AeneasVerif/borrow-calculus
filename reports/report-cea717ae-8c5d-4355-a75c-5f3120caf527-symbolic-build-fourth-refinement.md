# Fourth-checkpoint refinement and shell roots

**Status at 2026-09-30 13:11 UTC**

Sole worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; ownership is exactly
ReservedEndShell, CyclicViewsSharedImage, ViewUpdatePreserve, CyclicSnapshot,
SourceConstructorRefines, this report and optional SymbolicBuildFourthRefinementScratch.
All other sources read-only; rules, support contracts, invariants and existing
theorem interfaces frozen. No global build, staging, commits or reviewers.

### Checkpoint 0 — All five actual-file baselines reproduced

Read every owned source and its exact fourth-checkpoint diagnostics. MCP
reproduces the five failures without missing/stale dependencies.
Shell and fixed mutable-borrow source cases are genuine incompatibilities.
Cyclic shared-image transport has an actual CyclicRepr premise, which excludes
symbolic/conditional sources. View-update physical writes must recurse through
the actual payload without changing header/alternative or the ambient index.

cyclicSnapshot's executable match is incomplete. The faithful completion is
symbolic identity and actual-child conditional recursion with the same hidden
mode and unchanged guard/bit/alternative. Its unconditional representation
construction theorem is suspect: SnapshotBounds only constrains cyclic-loan
bases and activated-borrow readiness, while CyclicRepr rejects symbolic and
conditional sources. Complete original-premise counterexamples will be checked
before any admission; neither support predicate will be changed.
Known staged reference exception remains72/73; all frozen Lean must still match.

### Checkpoint 1 — Three fixed-shape/actual-relation targets elaborate

ReservedEndShell, CyclicViewsSharedImage and SourceConstructorRefines each have
complete-file MCP `success:true`, no diagnostics.
ReservedShell.child_inv excludes the new physical edge for its four fixed
wrapper constructors. CyclicRepr.toBC_shared uses
`| symbolic | ifThenElse => simp only [CyclicRepr] at h`, relying on the actual
relation rather than its admitted unrestricted reflexivity.
SourceConstructorRefines.mutBorrow_inv excludes symbolic/conditional targets
from the legacy relation's unchanged exact-header case. No branchwise
constructor observation is substituted for a physical source.
**Saved:** yes. **Next:** actual-child ViewUpdate transport and faithful
snapshot executable completion.

### Checkpoint 2 — View-update proofs and snapshot physical pass restored

ViewUpdatePreserve has complete-file MCP `success:true`, no diagnostics.
Strict local WF recurses at the same physical alphaAt index through a
conditional; subtype_back selects the actual BC branch by the saved bit and
keeps the other branch reflexive. Header/leaf inversions and WriteRead's
fixed-source cases exclude incompatible conditional writes explicitly.
The final environment retarget still uses genuine BindingRetargets namespace
origins, not loan-freedom as a global-agreement argument.

**Explicit auxiliary delta:** Value.cyclicSnapshot adds exactly two executable
equations: symbolic identity (same ID/full Literal), and conditional actual-child
recursion using unchanged hidden mode/guard/bit/alternative. All previous
clauses and SnapshotBounds remain untouched. Read.cyclicSnapshot now lifts the
actual child derivation with the same physical path; its ordinary-base result
also elaborates.

MCP now reports only the two source cases of
Value.cyclicSnapshot_repr_of_wellFormed; the executable/physical prefix has no
remaining diagnostics. No admission yet. **Saved:** yes.
**Next:** fresh complete original-premise symbolic and conditional counterexamples.

### Checkpoint 3 — Both snapshot representation counterexamples are standard-only

Actual-file lean_verify reports only standard axioms for
Value.cyclicSnapshot_symbolic_counterexample and
Value.cyclicSnapshot_conditional_counterexample, each for both hidden modes.
Each explicitly proves D.empty.WellFormed, source local WF, constructed target
local WF, both original SnapshotBounds fields, and the negated exact CyclicRepr
conclusion. The examples are a symbolic Boolean leaf and a conditional with an
opaque literal actual child and matching Boolean alternative; no arbitrary
cyclic-reflexivity admission is used.

Physical-read inversion supplies the bounds: the symbolic leaf has no child;
the conditional can expose only its root or actual literal, neither a cyclic
loan nor a live activated borrow. The executable preserves both examples.
The frozen CyclicRepr rejects their source constructors regardless of target.
Thus source/target WF and the exact source bounds do not imply representation.

Proof debugging: the conditional counterexample's local `let v` had to be
unfolded with `dsimp only [v] at hr ⊢` before dependent Read inversion.
Normal simp closes `¬False`; `simp only [CyclicRepr]` alone left that final
proposition. The unavailable list-reflexivity helper was replaced by explicit
nil/cons proof. This also removes both avoidable uses of admitted CyclicRepr.refl
from the unchanged reserved-borrow identity cases of the main theorem.

The original representation theorem will retain its exact statement with a
precise admission only in the two refuted new source cases. All existing
sound cases and independent read/base proofs remain active.
**Saved:** yes. **Next:** insert that evidenced disposition and complete
the five-target audit/build/benchmark/preservation checks.

### Checkpoint 4 — Five sources converge with one evidenced obligation

CyclicSnapshot now has complete-file MCP `success:true`; its sole warning is
the documented Value.cyclicSnapshot_repr_of_wellFormed admission. The two
refuted constructor cases share that precise TODO. All other owned files
remain diagnostic-free. No SnapshotBounds/CyclicRepr change or additional
source restriction was introduced. The reserved-borrow identity cases now
have explicit standard BC list/reflexivity proofs instead of unrestricted
CyclicRepr.refl.

**Saved:** yes. **Next:** sole five-target build and exhaustive loaded-origin
audit, with wall/user/system timing and acknowledged reference preservation.

### Checkpoint 5 — Exhaustive loaded audit:340/343 standard-only

The sole five-target build passed:865 jobs,6.56s wall. Owned constants,
including every private/generated companion, audit as follows:

| Module | All constants | Standard-only | sorryAx closures |
|---|---:|---:|---:|
| ReservedEndShell | 8 | 8 | 0 |
| CyclicViewsSharedImage | 7 | 7 | 0 |
| ViewUpdatePreserve | 144 | 143 | 1 inherited |
| CyclicSnapshot | 132 | 130 | 2 mixed |
| SourceConstructorRefines | 52 | 52 | 0 |
| **Total** | **343** | **340** | **3** |

Exact loaded origins:

- EnvWrite.retarget_preserves: private
  RetargetSharedUnique/SubtypeSteps.sharedSubtype_true only.
- Value.cyclicSnapshot_repr_of_wellFormed and its generated `_unary`:
  the generated Value.cyclicSnapshot_repr_of_wellFormed._unary body contains
  the **one new refuted original obligation**, and both closures additionally
  inherit BC.SubtypeTF.borrowCurrent from Typing/BorrowCurrent.

The audit initially rejected the omitted imported body of BC.Subtype.borrowCurrent.
Adding `import all ...Typing.BorrowCurrent` to the scratch checker exposed its
actual trans-free direct admission origin; no empty origin was treated as clean.
The final checker passes MCP and records all343 constants plus all three roots'
body/type origin sets in persistent session logs.

Both new complete counterexamples, the snapshot executable/physical-read/base
results, checked cyclic shared-image transport, and all independent
strict-write/header/subtype proofs are standard-only. No CyclicRepr.refl
admission remains in either snapshot representation closure. The other inherited
BorrowCurrent dependency is retained honestly, not recast as a proof of some
stronger consumer's falsity.

All frozen Lean files and23 protected declarations match;72/73 total hashes
retain only the acknowledged reference drift. All51 existing theorem headers
are unchanged. All six existing owned definition/support blocks agree with HEAD
after removing exactly the two authorized executable snapshot equations; its
CoeFun interface instance is additionally byte-unchanged. The readonly checked
refinement/end-transform support blocks also match.
**Saved:** yes. **Next:** final timings/headlines, source-consumer impact and cleanup.

### Checkpoint 6 — Complete five-root handoff

**Status at 2026-09-30 13:32 UTC**

All five owned targets compile;340/343 constants are standard-only.
ReservedEndShell, CyclicViewsSharedImage and SourceConstructorRefines are
entirely clean. ViewUpdatePreserve has one inherited full-invariant consumer
closure. CyclicSnapshot has its one newly refuted original representation
obligation, compiled into `_unary`, plus the original BorrowCurrent dependency;
its public wrapper and `_unary` are the two affected closures.
No whole-project success or falsehood of stronger consumers is inferred.

**Whole-file isolated timings and source deltas against HEAD:**

| File | Wall | User | System | Added | Removed |
|---|---:|---:|---:|---:|---:|
| ReservedEndShell.lean | 3.62s | 1.02s | 1.42s | 1 | 1 |
| CyclicViewsSharedImage.lean | 4.33s | 2.01s | 1.36s | 1 | 0 |
| ViewUpdatePreserve.lean | 4.58s | 2.94s | 1.33s | 24 | 8 |
| CyclicSnapshot.lean | 4.90s | 3.15s | 1.30s | 96 | 2 |
| SourceConstructorRefines.lean | 3.14s | 1.03s | 1.36s | 2 | 1 |

All files satisfy60s with no resource changes. This batch shows no recurrence
of the previous large wall-versus-CPU gap: wall is3.14–4.90s and user+system
is2.39–4.45s. The earlier non-CPU delay is not evidence of a proof regression;
these measurements do not identify its exact contention/I/O cause.
The sole combined five-target build passed in6.56s. Only CyclicSnapshot's
documented admission warning appears in direct-file checks.

**Clean headline evidence:** individual lean_verify confirms standard-only
Value.EndTransform.reservedShell, CyclicRepr.toBC_shared,
Write.wellFormed_strict, Write.subtype_back, Read.cyclicSnapshot,
Value.cyclicSnapshot_ordinaryBases and SourceConstructorRefines.mutBorrow_inv.
Both complete new counterexamples were checked independently and are included
in the all-constant audit. The representation theorem and EnvWrite.retarget_preserves
remain explicitly outside the clean headlines.

**Exact source consumer impact from Lean references:**

- Value.cyclicSnapshot_repr_of_wellFormed is used recursively in its own body
  and externally in CyclicSnapshotLocal.lean:182,250,284 within
  Value.cyclicSnapshot_frozen_forgettable (starts167);
  at387,421,428,446,470,492,497,504,526,539,551,615,628 within
  Value.cyclicSnapshot_wellFormed (starts376);
  and at646 within Value.cyclicSnapshot_repr (starts639).
- EnvWrite.retarget_preserves is consumed at ViewUpdate/ViewUpdate.lean:1495
  in PhysicalViewUpdatePlaceResult.refines (starts1463), and at
  Call/Framing/Refinement/RefineFraming.lean:42 in physical_view_frameTransport
  (starts11).

All affected owned transitive closures and actual loaded direct origins are
listed in Checkpoint5. These external consumers were not edited or recompiled;
their stronger statements are not declared false merely from inherited taint.

**Semantic/preservation ledger:** exactly two auxiliary executable equations
were added to Value.cyclicSnapshot. Symbolic IDs and full Literals are identity;
conditional mode/header/alternative are fixed and only the actual payload
recurses. Read.cyclicSnapshot proves actual physical-path transport for the
completed pass. Every previous equation is byte-unchanged; list/option snapshot
functions, SnapshotBounds and its CoeFun instance are unchanged.
No frozen predicate, formal rule, source-place spine, existing theorem
hypothesis/conclusion or global WF field changed. All51 original theorem
headers, six owned definition/support blocks (with precisely the executable
completion accounted for), and24 readonly checked/end-transform/ordinary-base
support blocks were compared to HEAD. All23 manifest-protected declarations
match.

**Frozen file exception:** every frozen Lean source matches. Total72/73 still
reflects only staged, unowned doc/Proofs/llbca.typ:
expected `a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`;
observed `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
No additional mismatch, rebaseline or revert.

**Persistent evidence:** session files
`symbolic-fourth-refinement-build.log`, `symbolic-fourth-refinement-timings.log`,
`symbolic-fourth-refinement-axioms.log`, `symbolic-fourth-refinement-audit.lean`,
`symbolic-fourth-refinement-frozen-check.json`, and `symbolic-fourth-refinement.patch`.
The audit contains343 owned-constant records, five nonzero module summaries,
and three per-root origin records with actual bodies/types loaded.

**Final state:** all maintained changes saved, assigned scratch removed,
no open compiler goals or temporary admissions. Diff whitespace check passes.
No staging/commits/pushes, skills/reference/aggregator edits, reviewers,
nested agents, global build or next-batch work. Rvalue, Substitution and
TransformGiveBackSharedWrite remain unowned and untouched.
