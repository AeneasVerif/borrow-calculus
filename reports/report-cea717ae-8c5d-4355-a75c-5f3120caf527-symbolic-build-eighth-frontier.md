# Eighth-checkpoint frontier repair

**Status at 2026-09-30 15:30 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly
TransformReservedResolveShared, PreserveSimple, CyclicSnapshotRead, this report
and optional SymbolicBuildEighthScratch. All rules/invariants and original
theorem contracts remain frozen. No global build, staging, nested agent or
interim reviewer.

### Checkpoint 0 — Actual baseline and full contracts inspected

Actual-file MCP confirms15/18/27 baseline diagnostics, with no stale imports.
All three complete source files read. Exact task-start source/index snapshots
saved as session files/symbolic-eighth-source-start.json and -index-start.txt.

PreserveSimple's failures are fixed-head Forgettable inversions; its original
global preservation still inherits the known generic root-preservation
admission and is not reclassified as false from that dependency.
Snapshot read proofs need the real physical conditional child with unchanged
snapshot mode; their three mode definitions need no changes.

**Auxiliary semantic ledger, before editing:** the private executable
Value.resolveReservedAt currently falls through at a conditional, unlike its
actual writes. Faithful completion under the existing owner authorization is
one actual-child recursive case, preserving symbol/bit/alternative. This is
not an invariant or formal rule. NoConsumedReserved and all other support
contracts stay fixed. Add an exact equation theorem characterizing this case.
Symbolic leaves keep their full Literal/ID unchanged through the existing
fallback. Shared-view conditional elimination must then recurse through an
actual EnvRead child, not a source-place projection.
Initial per-file delta0/0. **Saved:** yes.

### Checkpoint 1 — Simple-ending and physical snapshot-read files converge

Both PreserveSimple and CyclicSnapshotRead have complete-file MCP
success:true, no diagnostics. Nine fixed-head forgettability inversions now
exclude symbolic/conditional source equalities. This retains every original
simple-ending result field and its known inherited global-WF dependency.

Snapshot mode definitions are unchanged. The actual conditional child retains
the incoming hidden mode, and Read.cyclicSnapshot_exact prefixes the genuine
physical edge while passing the original hidden-or-cycle premise to the child.
No source-place rule or frozen CyclicRepr case was added.
**Saved:** yes. **Next:** faithful resolution observer completion and shared
view transport;0 new admissions.

### Checkpoint 2 — Resolution replay converges with faithful auxiliary completion

TransformReservedResolveShared now has complete-file MCP success:true, no
diagnostics. The sole executable delta is:

```lean
| .ifThenElse s b v τ =>
    .ifThenElse s b (Value.resolveReservedAt consumed returned v) τ
```

Private resolve_ifThenElse proves that exact equation; resolve_symbolic proves
the existing full-Literal/ID identity. Existing resolveReservedAt_id proves
identity under unchanged NoConsumedReserved, and resolveReservedAt_write_image
now transports through the real physical conditional Write. Those operational
observer uses, not a new invariant, justify the faithful completion.
All other function branches and NoConsumedReserved remain unchanged.

Conditional shared-view rules, including elimination, invoke their child
induction hypothesis only with `hr.append (.ifThenElse rfl rfl (.base rfl rfl))`,
an actual EnvRead. The symbolic-elimination rule's literal-view premise is
logical, not a physical literal read. Its source symbol is unchanged, so the
proof reuses that premise directly (`.symbolicElim rfl ht hi`) instead of
fabricating a literal read or calling its induction hypothesis.
Literal replay retains the full BC.SharedSubtype premise (`.lit rfl ht hs`);
no base/singleton type equality was assumed.

**All three sources saved and elaborating. New admissions:0.** Next: one
three-target build, timings, loaded full owning-module audit and exact
auxiliary-delta/frozen-interface/consumer evidence.

### Checkpoint 3 — Three-target build, timings and loaded audit passed

Single combined build passed:4.23s wall/5.48s user/3.28s system. Lake's894 jobs
include dependency replay, not a global build. The three owned files have no
diagnostics; existing dependency warnings are retained in the build log.

| File | Standard-only / total constants | Full-file wall/user/sys seconds | LoC + / - |
| --- | ---: | ---: | ---: |
| TransformReservedResolveShared | 82/87 | 4.36/2.30/1.52 | 47/11 |
| PreserveSimple | 15/18 | 3.47/1.57/1.28 | 9/0 |
| CyclicSnapshotRead | 72/72 | 3.50/1.63/1.24 | 20/9 |
| Total | 169/177 | all below5s wall | 76/20 |

CPU and wall measurements are separate; no resource options changed.
The full exact-module audit includes private/generated constants, tracing
loaded body AND type dependencies separately for every tainted root.
Its first run rejected unloaded Subtype.toEndTransform; importing all of
Preserve resolved audit visibility. Final run exits0 with no missing,
unloaded-tainted or unidentified origins.

Exactly eight inherited-tainted constants:

- resolve_returned_view, resolve_shared_view, resolve_lift, resolve_replay
  (private) and Env.resolveReserved_sbToSl: each has only private
  RetargetSharedUnique.SubtypeSteps.sharedSubtype_true.
- private Env.ReorgInvariant.preserve_simple_write, public
  Env.ReorgInvariant.preserve_simple and SimpleReorgEnd.preserve: each has
  Env.RootEndTransform.wellFormed, the same sharedSubtype_true, and private
  SharedViewPreservation.SharedSubtypeVT.subtype_structural.

Thus three distinct inherited direct origins;0 new/direct owned admissions.
All72 physical snapshot-read constants are clean. Both observer equations,
observer identity/write-image transport, exact read conversion and source/
target absence helpers are clean. Public shared replay/simple preservation
are not mislabeled clean or false merely from their inherited taint.
**Saved:** yes. **Remaining:** exact permitted auxiliary delta, frozen/
interface checks, source-consumer evidence and scratch cleanup.

### Checkpoint 4 — Exact auxiliary delta and frozen preservation verified

All56 original theorem interfaces are byte-identical to task-start and HEAD.
The only new source theorems are private resolve_symbolic/resolve_ifThenElse.
The preservation checker permits exactly the single previously documented
actual-child case in Value.resolveReservedAt and rejects every other change
to its body. This is the sole executable delta; no invariant mirror changed.

Five other owned definition/support blocks are identical: NoConsumedReserved,
Values.resolveReservedAt and all three snapshot mode definitions.
Also checked21 unchanged external support declarations: CheckedRefinement4,
Preserve12, SequenceLinks1, Value.SharedTransform1, the two reserved-resolution
ownership observers and SnapshotBounds1. All23 separately protected
declarations match.

Whole-file preservation remains **72/73**, all frozen Lean sources matching.
The sole acknowledged unowned staged doc/Proofs/llbca.typ mismatch is:

- expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c
- observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd

No extra drift, rebaseline or index change. The full git index matches the
task-start snapshot byte-for-byte; all three source edits remain unstaged.

Exact public consumer inventory (paths relative to LLBCA/Proofs/Sim):

| Inherited-tainted headline | Direct callers |
| --- | --- |
| Env.resolveReserved_sbToSl | Reorg/EndLifetimes/Cyclic/DissolveStep:148 Env.ReorgInvariant.resolve_cyclicResBorrow_checked_of_sequence |
| Env.ReorgInvariant.preserve_simple | Reorg/EndLifetimes/Schedule:2646 Env.HardReady.perform_checked; Call/Return/CleanupProvenance:162 simpleReorgEnd_var_frozen; local PreserveSimple:937 SimpleReorgEnd.preserve |
| SimpleReorgEnd.preserve | Reorg/EndLifetimes/HardStep:793,890 Env.ReorgInvariant.end_virtualMutLoan_dead_checked; Preservation/CheckedTrace:47 SimpleReorgEnd.checked; Run:81,94 reorganization_endLifetimes_sim |

MCP symbol references disambiguate the generic `.preserve` call sites.
Persisted source JSON includes private helper consumers as well. This is not
a downstream build or a claim that stronger consumers are false.
The existing campaign admission ledger is unchanged, not a repository count.

### Final bounded handoff

All three checkpoint8 roots converge: **169/177 owning-module constants
standard-only,8 precisely inherited-tainted,0 new admissions**. Snapshot
physical reads and mode preservation are wholly clean. The faithfully completed
observer, its exact equations, identity/write-image and read-image facts are
clean; original public shared replay/simple-ending preservation retain the
explicit inherited origin sets above.

Persistent session files/ evidence has prefix `symbolic-eighth-`:

- `source-start.json`, `index-start.txt`: exact starting sources/index.
- `original-observer-goals.json`: original MCP symbolic/conditional goals.
- `build.log`, `timing.log`: single three-target build and complete serial
  wall/user/system timings, all below5s wall.
- `audit.lean`, `axioms.log`, `audit-summary.json`: loaded exhaustive
  private/generated ownership audit, exact per-root origins and clean headlines.
- `preservation.py`, `preservation.log`, `preservation.json`: exact allowed
  executable case, frozen/header/support checks and final source hashes.
- `source-consumers.json`: public and private direct source consumers.

Scratch removed after preserving its checker. No global build, next-batch
proof work, nested agent, reviewer, staging, commit/push, skills, aggregator,
definition-layer or previous-report edit. The parent owns the next full
checkpoint; independent review remains deferred to campaign end.
Source delta **+76/-20** (table above); new report:+178/-0.
