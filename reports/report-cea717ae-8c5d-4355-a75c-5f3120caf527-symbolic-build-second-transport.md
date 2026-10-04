# Second-checkpoint transport roots

**Status at 2026-09-30 11:50 UTC**

Sole worker: `cea717ae-8c5d-4355-a75c-5f3120caf527`.
Ownership is exactly FrozenForgetTransport, CurrentViewsTyping,
ClosedCyclesSimple, Core/Endpoint, ConstructorRefinement, CyclicViewsTyping,
VisibleViewSpine, this report and optional SymbolicBuildSecondTransportScratch.
No other source, invariant, formal rule, theorem signature or aggregator edits.
No global build, reviewer, staging or commits.

### Checkpoint 0 — Source and actual-file baseline

Read all seven sources and the exact relevant errors in
`symbolic-full-build-checkpoint-two.log`. Actual-file MCP reproduces all seven
root failures, with no failed dependencies. All seven match HEAD at entry.

CurrentViews and ConstructorRefines use equality on symbolic/conditional
forms; CyclicRepr rejects both entirely. VisibleViewSpine excludes conditional
descent. None will be extended to match an unrelated physical-path relation.
FrozenForget's AllFrozen and KillRel must transport both BC alternatives.
Endpoint's write transport needs real conditional branch recursion and must
retain the nonphysical alternative's original ending derivation.

**Status:** no source edits yet. **Next:** repair equality/impossible-source
and fixed-spine cases, then endpoint actual-child transport and closed cycles.
Every inherited admission is audited independently from compilation.

### Checkpoint 1 — Four representation/spine targets elaborate

Actual-file MCP reports `success:true`, no diagnostics, for CurrentViewsTyping,
CyclicViewsTyping, ConstructorRefinement and VisibleViewSpine.

CurrentViews.sharedSubtype reconstructs each symbolic/conditional shared rule
after `rw [hv] at hrel; rw [hrel.invert]`: exact equality preserves the entire
conditional, so no recursive spine extension is needed. Both literal arms
retain the supplied BC shared-literal premise: `.lit rfl hσ hs`.
CyclicRepr.sharedSubtype eliminates the five new source cases using
`rw [hv] at hrel; simp only [CyclicRepr] at hrel`, without admitted reflexivity.
ConstructorRefines.refl uses its existing opaque equality clause. VisibleViewSpine
explicitly excludes the new path edge and value forms on nonempty spines;
its definition and WriteRead relation are untouched.

FrozenForget's remaining goal is the two-branch KillRel under AllFrozen.
The actual goal shows both recursive induction hypotheses. Direct `h.1/h.2`
failed because the recursive AllFrozen predicate was not unfolded; adding
`rw [BC.Value.AllFrozen] at h` matches the existing proof's other cases.
No admission or contract change. **Saved:** yes.
**Next:** confirm this unfolding, then closed-cycle/header and endpoint transport.

### Checkpoint 2 — Frozen lifetime transport restored

FrozenForgetTransport actual-file MCP now has `success:true`, no diagnostics.
The new symbolic case retains ID/full literal; conditional transport uses
`rw [BC.Value.AllFrozen] at h; exact ⟨rfl, ih₀ h.1, ih₁ h.2⟩`.
Both alternatives are related under the original lifetime morphism. No polarity,
context map, local-WF hypothesis or frozen-only guarantee was changed.
**Saved:** yes. The final two files' physical cases are now written and await
actual-file checks; no additional invariant or observer completion was needed.

### Checkpoint 3 — Closed cycles and actual endpoint transport restored

All seven complete files now have actual-file MCP `success:true`, with no
diagnostics. ClosedCyclesSimple excludes incompatible conditional Write
headers and proves exact child equality at `.ifThenElse` for every existing
simple-ending rule. The original same-path cycle partner witnesses and
prefix conditions are unchanged.

Endpoint's `Write.read_source` constructs the genuine actual-child physical
Read. Its BC ending transport splits the stored bit and only recursively
changes the corresponding branch:
```lean
| false =>
    simp only [Value.toBC] at hend ⊢
    cases hend with
    | ifThenElse hs ht h₀ h₁ =>
        cases hs
        exact .ifThenElse rfl ht h₀ (ih h₁ (hread.after_child rfl) hsame)
    -- Explicit named incompatible constructor cases follow.
| true =>
    simp only [Value.toBC] at hend ⊢
    cases hend with
    | ifThenElse hs ht h₀ h₁ =>
        cases hs
        exact .ifThenElse rfl ht (ih h₀ (hread.after_child rfl) hsame) h₁
```
The alternative ending derivation is retained, not discarded or synthesized
from a type-only projection. No conditional PlaceEval/spine rule is invented.
All original endpoint/reorganization guarantees remain at their full statements.

**Auxiliary ledger so far:** no definition changes at all; only proof cases.
No new admission. **Saved:** yes. **Next:** sole combined seven-target build,
owning-module axiom/origin audit, whole-file timings and preservation checks.

### Checkpoint 4 — All159 owned constants are standard-only

The sole combined seven-target build passed:840 jobs,6.65s wall.
The exhaustive owning-module audit (including every private/generated companion)
has no nonstandard axiom and no sorryAx closure:

| Module | All constants | Standard-only | New/inherited admissions |
|---|---:|---:|---:|
| FrozenForgetTransport | 8 | 8 | 0/0 |
| CurrentViewsTyping | 5 | 5 | 0/0 |
| ClosedCyclesSimple | 8 | 8 | 0/0 |
| Endpoint | 13 | 13 | 0/0 |
| ConstructorRefinement | 50 | 50 | 0/0 |
| CyclicViewsTyping | 61 | 61 | 0/0 |
| VisibleViewSpine | 14 | 14 | 0/0 |
| **Total** | **159** | **159** | **0/0** |

The checker uses `import all` for every owned module and
`Lean.collectAxioms` for every constant selected by exact module ownership;
the only allowed axioms are propext/Classical.choice/Quot.sound.
It rejects zero ownership counts, missing dependency entries, unloaded tainted
bodies and tainted roots without identified direct origins. There are no
tainted roots to trace in this batch, rather than an inconclusive empty origin
search. The loaded checker passed actual-file MCP and its complete159-record
output/code are persisted as `symbolic-second-transport-axioms.log` and
`symbolic-second-transport-audit.lean` in the session `files/` directory.

Replayed build warnings from ConstructorInitial/CyclicViews and other imported
modules do not taint these results. In particular the full actual-relation
`CyclicRepr.sharedSubtype` proof does not consume admitted unrestricted
reflexivity, and ConstructorRefinement does not consume the admitted
constructor observers merely because it imports their module.

All73 frozen hashes and23 protected declarations match. The sole owned
definition, VisibleViewSpine, is byte-unchanged; all other owned modules are
proof-only. Additional readonly support blocks match HEAD: CheckedRefinement4,
CheckedCyclicRefinement4, CurrentViews2, ConstructorRefinesDefs1, and
Env.NoHardShrBorrow1. No auxiliary completion or characterization was needed.

**Saved:** yes. **Next:** individual headline checks, per-file benchmarks,
final diff/report ledger and assigned scratch removal.

### Checkpoint 5 — Complete seven-root handoff

**Status at 2026-09-30 11:58 UTC**

All seven targets compile with their full original contracts and all159 owned
constants are standard-axiom-only. **New admissions:0. Inherited admission
closures:0. Auxiliary definition deltas:0.** No new false-claim disposition
was necessary. These bounded results do not claim whole-project success.

**Complete-file isolated timings and source deltas against HEAD:**

| File | Wall | User | System | Added | Removed |
|---|---:|---:|---:|---:|---:|
| FrozenForgetTransport.lean | 3.49s | 0.84s | 1.38s | 4 | 0 |
| CurrentViewsTyping.lean | 3.13s | 0.88s | 1.28s | 22 | 2 |
| ClosedCyclesSimple.lean | 3.20s | 1.05s | 1.31s | 14 | 14 |
| Endpoint.lean | 3.24s | 1.21s | 1.30s | 31 | 3 |
| ConstructorRefinement.lean | 4.17s | 2.88s | 1.34s | 2 | 1 |
| CyclicViewsTyping.lean | 4.61s | 2.68s | 1.27s | 6 | 2 |
| VisibleViewSpine.lean | 3.22s | 0.92s | 1.31s | 12 | 11 |

Every file is below60s and produced no errors or actionable warnings.
The one combined seven-target build passed in6.65s; no import refresh or
global build was needed. This report is new.

**Individual headline checks:** `lean_verify` confirms standard-only closures
for FrozenForget.forget_frozenOnly_mono, CurrentViews.sharedSubtype,
SimpleReorgEnd.closedCycles, BC.Value.EndLifetimes.write_left_llbca
(in the BorrowCheck.LLBCA namespace), ConstructorRefines.trans,
CyclicRepr.sharedSubtype, and VisibleViewSpine.cycleFree.
The last source scan flags the preexisting word “opaque” in its documentation
comment at line11, not an opaque declaration or compiler warning.
The exhaustive audit additionally verifies all remaining public/private/generated
results, including environment endpoint transport and SimpleReorgEnd.endTarget.

**Preservation:** all73 frozen hashes/23 protected declarations and the12
additional readonly support blocks listed in Checkpoint4 match. The entire
source diff has only proof cases: all theorem statements, imports, local
resource settings and VisibleViewSpine's definition are unchanged. CurrentViews
still fixes conditional values exactly; CyclicRepr still rejects them.
Physical conditionals do not become source-place or permitted-view-spine edges.
No added assumption, global agreement shortcut, erased alternative annotation,
or altered lifetime/index/polarity was used.

**Persistent evidence:** session `files/symbolic-second-transport-build.log`,
`symbolic-second-transport-timings.log`, `symbolic-second-transport-axioms.log`,
and `symbolic-second-transport-audit.lean`. The audit log contains exactly159
owned-constant records and seven nonzero module summaries, with no sorryAx or
nonstandard axiom. There is therefore no new or inherited consumer taint
originating from these seven targets.

**Final state:** maintained changes are saved; no open compiler goals,
temporary admissions or scratch remain. `git diff HEAD --check` passes.
Only assigned SymbolicBuildSecondTransportScratch is removed. Owner staging is
preserved; no staging, commits, pushes, skills/reference/aggregator edits,
reviewer or global build. The other four second-checkpoint roots remain
unowned and untouched; no next-batch work was started.
