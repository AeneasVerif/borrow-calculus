# Third-checkpoint invariant and transport roots

**Status at 2026-09-30 12:36 UTC**

Sole worker: `cea717ae-8c5d-4355-a75c-5f3120caf527`.
Ownership: CurrentViewsInvariant, CyclicViewsInvariant, Call/Entry/Arguments,
TransformDissolveShared, SharedReservedShell, CyclicViewsOrdinary, this report,
and optional SymbolicBuildThirdInvariantScratch. All other sources read-only.
All rules, invariant/support contracts and existing theorem interfaces frozen.
No global build, staging, commits, nested agents or intermediate reviewers.

### Checkpoint 0 — Exact six-file baselines reproduced

Read the six source contracts and the corresponding third-checkpoint log
diagnostics. Actual-file MCP reproduces each failure with no failed imports.
Current-view agreement must use same-path reads and exact symbolic/conditional
equality. Cyclic agreement must use actual-relation read inversion to establish
the forbidden target shapes, not admitted unconditional reflexivity.
The remaining repairs are an opaque initial literal, actual-child write/image
recursion, and explicit source-constructor exclusions.

The previously confirmed staged-only llbca.typ hash drift is preserved:
expect72/73 whole-file matches, never rebaseline or claim73/73. The final check
will still verify every frozen Lean file and all23 protected declarations.
**Saved:** yes. **Next:** complete the two full-WF agreement records.

### Checkpoint 1 — Both complete refinement WF records elaborate

CurrentViewsInvariant and CyclicViewsInvariant each have actual-file MCP
`success:true`, no diagnostics. Current refinement obtains the two actual
same-path source reads using read_back and rewrites with
`hrel.symm.invert`; it then uses the unchanged source agreement field.
This preserves full symbol Literals and conditional headers, not just shapes.

Cyclic refinement pulls a target symbolic read back to an actual CyclicRepr
relation, and `hrel.invert_back.elim` closes both agreement fields: the frozen
relation cannot target a symbolic value. No admitted unrestricted reflexivity
is invoked and no local-WF-only agreement shortcut is used.
All old linkage, uniqueness and cyclic pair fields remain unchanged.
**Saved:** yes. **Next:** the remaining four literal/path/typing cases.

### Checkpoint 2 — All six complete files elaborate

Actual-file MCP now reports `success:true`, no diagnostics for all six.
Arguments initializes its unused zero-prefix function with the opaque
`.lit ⟨false, .bool false⟩`; every actual argument evaluation, reverse-held
prefix invariant, stage image and result typing clause is unchanged.

Dissolution's conditional Write branch transports both premises recursively:
```lean
have he := ih (fun hr => himage (.ifThenElse rfl rfl hr))
  (fun hr hpre => (List.cons_eq_cons.mp
    (hthrough (.ifThenElse rfl rfl hr)
      (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))).2)
simp only [Value.dissolveAt, he]
```
The actual child is traversed physically; guard, bit and alternative remain
fixed. The no-strict-passage-through-dissolved-borrow premise is preserved at
the extended path, not dropped.

SharedReservedShell excludes conditional physical Write heads and the five
incompatible shared-view source constructors for each of its four existing
shells. CyclicViewsOrdinary discharges forbidden symbolic/conditional source
cases directly by unfolding the actual frozen relation.

**New admissions:0. Definition/auxiliary representation changes:0.**
Compiling imported consumers is not yet a clean-axiom claim.
**Saved:** yes. **Next:** the sole six-target build, loaded all-constant audit,
preservation/interface checks and timings.

### Checkpoint 3 — Exhaustive audit:111/115 standard-only

The sole combined six-target build passed:856 jobs,5.92s wall.
No source target emitted errors or actionable warnings.

| Module | All constants | Standard-only | Inherited sorryAx closures |
|---|---:|---:|---:|
| CurrentViewsInvariant | 2 | 2 | 0 |
| CyclicViewsInvariant | 6 | 6 | 0 |
| Arguments | 16 | 15 | 1 |
| TransformDissolveShared | 30 | 27 | 3 |
| SharedReservedShell | 53 | 53 | 0 |
| CyclicViewsOrdinary | 8 | 8 | 0 |
| **Total** | **115** | **111** | **4** |

All private/generated/public owning-module constants were audited with
Lean.collectAxioms. The checker imports all necessary owning/dependency modules,
traverses checked bodies and types for each tainted root, and rejects missing
or unloaded tainted bodies, empty ownership sets and unidentified origins.
Actual-file MCP and persisted checker execution both pass.

Exact inherited origin sets:

- Call.arguments_sim: Value.sharedCopy plus private
  SharedAccess/placeEval_shared_subtype_aux. It does not inherit the distinct
  arbitrary-P operand_sim_held_realization admission.
- private PlaceEval.dissolveCorr_lift: private
  RetargetSharedUnique/SubtypeSteps.sharedSubtype_true.
- private PlaceEval.dissolveReplay and public Env.dissolve_sbToSl:
  that same SubtypeSteps.sharedSubtype_true origin plus private
  SharedViewPreservation/SharedSubtypeVT.subtype_structural.

No new/direct admission was added. These stronger consumers are not newly
refuted merely because their existing proof dependencies are admitted.
Both complete refinement WF guarantees and the ordinary cyclic conversion
theorem are standard-only: admitted unrestricted CyclicRepr reflexivity is not
in their closures.

All23 protected declarations and all frozen Lean hashes match. Exactly the
acknowledged llbca.typ reference mismatch remains:72/73 total hashes, unchanged
expected/observed pair. All33 existing theorem headers and all5 owned support
declarations compare byte-identical to HEAD; no auxiliary definition change.
Additional25 readonly checked/refinement/shared-transform/realization support
blocks also match.

**Saved:** yes. **Next:** public headlines and exact source consumers, isolated
whole-file timings, final ledger and assigned scratch removal.

### Checkpoint 4 — Complete six-root handoff

**Status at 2026-09-30 12:44 UTC**

All six requested targets compile with no direct-file diagnostics.
CurrentViewsInvariant, CyclicViewsInvariant, SharedReservedShell and
CyclicViewsOrdinary are entirely standard-only. Arguments and
TransformDissolveShared retain exactly the four inherited closures listed
above. **New/direct admissions:0. Auxiliary definition changes:0.
Existing theorem-interface changes:0.**

**Isolated complete-file timings and source deltas against HEAD:**

| File | Wall | User | System | Added | Removed |
|---|---:|---:|---:|---:|---:|
| CurrentViewsInvariant.lean | 4.00s | 0.86s | 1.41s | 12 | 0 |
| CyclicViewsInvariant.lean | 3.68s | 0.94s | 1.54s | 6 | 0 |
| Arguments.lean | 3.15s | 0.84s | 1.31s | 1 | 1 |
| TransformDissolveShared.lean | 3.32s | 1.39s | 1.38s | 6 | 0 |
| SharedReservedShell.lean | 4.41s | 2.02s | 1.54s | 5 | 3 |
| CyclicViewsOrdinary.lean | 4.75s | 2.20s | 1.46s | 1 | 0 |

All files are below60s. The single combined six-target build passed in5.92s;
no targeted import refresh or global build was needed.

**Headline checks:** individual lean_verify confirms standard-only full
Env.CurrentViews.wellFormed, Env.CyclicRepr.wellFormed,
CyclicRepr.toBC_subtype and Value.SharedTransform.reservedShell.
It confirms the expected inherited sorryAx on Call.arguments_sim and
Env.dissolve_sbToSl, consistently with the loaded-origin audit. The
restored symbol-agreement proofs are therefore not being hidden by a
borrowed reflexivity admission.

**Source impact:** the exact transitive admission origins of every owned
tainted constant are enumerated in Checkpoint3. Within TransformDissolveShared,
private PlaceEval.dissolveCorr_lift feeds private PlaceEval.dissolveReplay,
which feeds Env.dissolve_sbToSl. Lean references locate the latter's direct
external use at `Preservation/PreserveDissolve.lean:404`, inside public
Env.ReorgInvariant.preserve_dissolve (starts287). That unowned consumer was
not edited or recompiled and is not independently declared false.
For Call.arguments_sim, both Lean references and exact source search under
lean/BorrowCheck find only its declaration, with no current source caller.
This is a scoped source/dependency audit, not a new whole-project validation.

**Preservation ledger:** the existing CurrentViews/CyclicRepr relations,
OrdinaryBases, Value.DissolveCorr, Env.DissolveCorrEnv, ReservedShell and
ReservedShell.wrap all remain byte-unchanged. All old linkage/uniqueness/pair/
local-WF fields and every original theorem premise/conclusion remain present.
The sole literal change is an opaque wrapper on an unused zero-prefix default,
not an altered evaluation rule or argument result type.
All33 theorem headers and all5 owned support blocks were checked unchanged;
additional25 readonly support blocks and all23 manifest-protected declarations
also match.

**Acknowledged reference exception:**72/73 frozen whole-file hashes match,
including every frozen Lean file. The staged-only unowned
`doc/Proofs/llbca.typ` retains exactly the previous mismatch:
expected `a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`,
observed `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
No additional drift, reference edit, rebaseline or revert.

**Persistent evidence:** session files
`symbolic-third-invariant-build.log`, `symbolic-third-invariant-timings.log`,
`symbolic-third-invariant-axioms.log`, `symbolic-third-invariant-audit.lean`,
and `symbolic-third-invariant-frozen-check.json`.
The audit log has exactly115 owned-constant records, six nonzero module
summaries and four identified loaded-origin records; no empty-origin shortcut.

**Saved final state:** maintained changes persistent and assigned scratch
removed. Diff whitespace check passes. No new admissions, open compiler
goals, invariant/rule changes, staging/commits/pushes, skills/aggregator edits,
reviewer, nested agent, global build or next-batch work.
Fresh, AccessPullback and SharedReloc remain unowned and untouched.
No whole-project success is claimed.
