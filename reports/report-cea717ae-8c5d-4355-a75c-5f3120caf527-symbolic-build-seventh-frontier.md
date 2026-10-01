# Seventh-checkpoint frontier repair

**Status at 2026-09-30 15:21 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly
DissolvePath, CyclicSnapshotImage, TransformReservedResolve,
EndShrBorrowsEndpoint, this report and optional SymbolicBuildSeventhScratch.
All formal rules, invariants and existing theorem interfaces are frozen.
No global build, staging, nested agent or interim review.

### Checkpoint 0 — Actual baselines and contracts inspected

Actual-file MCP reproduces all52 errors:2/2/44/4 respectively, with no stale
imports. Original source/index snapshots saved under session files/
symbolic-seventh-source-start.json and symbolic-seventh-index-start.txt.
Full dissolution, image, endpoint and reserved-resolution contracts inspected.

Dissolution's two missing physical cases are impossible fixed-head edges.
Snapshot exact image can recurse through the actual conditional child, using
the CyclesHidden subread premise; the alternative remains exactly fixed.
Hard-shared endpoint transport must invert the two-sided BC conditional ending
and recurse only on the actual side, keeping the original target unchanged.
Reserved-resolution failures primarily concern fixed leaf/single-child
equations, plus ownership observers on physical Write; do not add any
agreement fields to their frozen support contracts.
Initial per-file delta0/0. **Saved:** yes.

### Checkpoint 1 — All four actual files converge

Complete-file MCP success:true with no diagnostics for all four sources.
DissolvePath retains the exact leaf/disjointness alternatives. Snapshot image
proof directly preserves symbolic values and uses CyclesHidden.subread through
the actual conditional edge; its recursive image equality fixes both BC
branches exactly. Explicit `[Value.cyclicSnapshot]` unfolding is needed even
for the symbolic identity; bare rfl did not unfold the executable.

TransformReservedResolve closes all44 diagnostics:36 exact fixed-root
leaf/single-child equations include the conditional edge, four owned-borrow
trace exclusions reject that edge at the actual borrower heads, the two
nonempty-Write ownership lemmas handle the physical conditional constructor,
and the reserved-descriptor observer excludes both new non-reserved heads.
No loanKind/LoanShape/support definition changed.

Endpoint transport adds a private ordinary conditional-ending inversion.
It obtains the exact target branches, recursively transforms only the actual
payload branch (right for false, left for true), and reuses the other original
ending derivation. Both original target and indices are preserved. Important
elaboration details: call the private helper explicitly as
`BC.Value.EndLifetimes.conditional_inv hend`, not via field notation; unfold
`[Value.toBC] at hend` first, and `[Value.endHardShrBorrows, Value.toBC]` in the
result before reconstructing `.ifThenElse rfl ht ...`.
No temporary admission was used during these failed attempts.

**Saved:** yes. **New admissions:0. Next:** one four-target build, timings,
loaded all-constant audit and frozen-interface/support/consumer evidence.

### Checkpoint 2 — Four-target build, full-file timings and complete audit passed

The single combined four-target build passed:4.78s wall/6.13s user/3.94s system.
Lake's892 jobs include dependency replay, not a whole-project build. All owned
files are warning-free; inherited dependency warnings remain in the saved log.

| File | Standard-only / total constants | Full-file wall/user/sys seconds | LoC + / - |
| --- | ---: | ---: | ---: |
| DissolvePath | 4/4 | 4.42/0.92/1.52 | 2/2 |
| CyclicSnapshotImage | 6/7 | 3.93/1.21/1.38 | 4/0 |
| TransformReservedResolve | 76/76 | 3.68/2.59/1.51 | 43/40 |
| EndShrBorrowsEndpoint | 18/18 | 3.87/1.73/1.25 | 32/1 |
| Total | 104/105 | all below5s wall | 81/43 |

Separate CPU measurements avoid interpreting IO/scheduling delay as proof
cost. No heartbeat/error/resource overrides.

The exact owning-module audit includes all private/generated constants and
traverses loaded body AND type dependencies for its sole tainted root.
Final run exits0; no missing, unloaded-tainted or unidentified origin.
Env.SimInvariant.hiddenCyclicSnapshot has exactly these inherited origins:
CyclicRepr.refl._mutual, BC.SubtypeTF.borrowCurrent,
Value.cyclicSnapshot_repr_of_wellFormed._unary.

The exact Value.cyclicSnapshot_toBC theorem is independently standard-only.
All76 reserved-resolution constants and all18 hard-shared endpoint constants
are clean, including the new conditional inversion. Dissolution's actual
disjoint-partner theorem is clean. MCP public headline checks agree.
No new/direct owned admission, axiom or false-claim classification.
**Saved:** yes. **Remaining:** original-interface/support/frozen checks,
precise consumer evidence, final report and owned scratch cleanup.

### Checkpoint 3 — Preservation and exact consumer handoff complete

All71 original theorem interfaces are byte-identical to both task-start and
HEAD. The only new source declaration is the private ordinary conditional-ending
inversion lemma. The three owned support/observer definitions, CyclesHidden,
loanKind and LoanShape, are unchanged.

Also verified24 unchanged external support declarations: CheckedRefinement4,
CheckedCyclicRefinement4, Preserve12, SequenceLinks1, CycledPath1,
SnapshotLives1 and SnapshotBounds1. All23 separately protected declarations
match. No new auxiliary representation, rule, invariant or mirror was needed.

Whole-file preservation remains **72/73**, all frozen Lean sources matching.
The only acknowledged staged external mismatch is doc/Proofs/llbca.typ:

- expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c
- observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd

No additional drift, no rebaseline. The complete git index is byte-identical
to its saved task-start snapshot; the four source edits remain unstaged.

The sole inherited-tainted public headline, hiddenCyclicSnapshot, has one
direct source caller: Refinement/Preparation/MixedPreparation.lean:87,
MatchPreparation.snapshot (under LLBCA/Proofs/Sim). Correct-position MCP
references and the persisted source inventory agree. This is not a new
downstream build, and inherited taint is not classified as a refutation of
that stronger caller.

### Final bounded handoff

All four checkpoint7 roots converge: **104/105 owning-module constants
standard-only,1 precisely inherited-tainted,0 new admissions**. Exact snapshot
conversion, dissolution geometry, all reserved-resolution transport and
hard-shared endpoint results are independently clean. The full checked hidden
snapshot consumer retains exactly the three inherited origins listed above.
The earlier campaign admission ledger is unchanged, not a whole-repo count.

Persistent session files/ evidence uses prefix `symbolic-seventh-`:

- `source-start.json`, `index-start.txt`: exact original sources/index.
- `build.log`, `timing.log`: single four-target build and complete serial
  wall/user/system timings, all below5s wall.
- `audit.lean`, `axioms.log`, `audit-summary.json`: exhaustive loaded
  owning-module/private/generated audit, exact origins and clean headline checks.
- `preservation.py`, `preservation.log`, `preservation.json`: rerunnable
  frozen/header/support checks and final source hashes.
- `source-consumers.json`: exact inherited-headline caller.

Assigned scratch removed after preserving the checker in session files.
No global build, downstream proof iteration, extra source/definition/skill/
aggregator/previous-report edit, nested agent, interim reviewer, staging,
commit or push. The parent owns the next end-to-end checkpoint; independent
review remains deferred to campaign end. Source:+81/-43 (table); new report:+141/-0.
