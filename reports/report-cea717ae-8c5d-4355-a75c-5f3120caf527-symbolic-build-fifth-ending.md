# Fifth-checkpoint ending and assignment roots

**Status at 2026-09-30 15:05 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly
TransformGiveBackSharedEnv, EndShrBorrowsInvariant, TransformWrite, AssignReloc,
this report and optional SymbolicBuildFifthEndingScratch. No other sources,
invariants, definitions, theorem interfaces, aggregators or staging may change.
No nested agents, review or global build; one final four-target build.

### Checkpoint 0 — Actual baselines and first three complete contracts inspected

All four actual-file MCP baselines match the original checkpoint5 log:
3/4/50/4 diagnostics respectively, no missing/stale imports. Saved exact
original four sources and index snapshot in session files/
symbolic-fifth-ending-source-start.json and -index-start.txt.

Read complete SharedEnv, EndShrBorrowsInvariant and AssignReloc sources.
SharedEnv's three failures are incompatible physical Write constructors for
fixed shared-loan/cyclic-borrow/cyclic-reserved-loan heads.
EndShrBorrowsInvariant's frozen result contract is LOCAL WF, empty-index
subtype-back and SharedTransform, not global environment WF. New conditional
case can use actual-child recursion and the existing SharedTransform
conditional congruence without changing that contract.
Assignment head swaps/pushAnon preserve exact complete read values. Restoring
a move requires genuine forward relocation of symbols and conditional headers,
not arbitrary local-WF insertion or a generic EndTransform agreement claim.

TransformWrite's prefix is inspected; full remaining wrapper/write contracts
are the next read before its edits. No edits or admissions yet.
Initial per-file delta:0/0 for all four. **Saved:** yes.

### Checkpoint 1 — Shared environment and hard-shared local results converge

Both TransformGiveBackSharedEnv and EndShrBorrowsInvariant have whole-file MCP
success:true, empty diagnostics. SharedEnv excludes the conditional Write rule
only where its fixed source constructor equality is contradictory.

Frozen hard-shared ending preserves symbolic leaves verbatim. For a conditional,
the frozen identity proof recurses on its actual child. The full existing
EndHardShrResult is constructed with child WF, child SharedTransform compatType,
two-sided BC conditional subtype congruence (orientation selected by the stored
bit), and the clean exported SharedTransform.ifThenElse lemma.
All guard/bit/alternative identities remain fixed. No new invariant fields or
definitions were introduced. This file has no global environment WF conclusion
to reconstruct; no generic root-transform agreement theorem was invoked.

Read the complete remaining TransformWrite and AssignReloc sources.
Next: exact assignment read relocation and conditional EndTransform wrapper.
**New admissions:0. Saved:** yes.

### Checkpoint 2 — Assignment agreements complete; TransformWrite prefix clean

AssignReloc has whole-file MCP success:true, no diagnostics. Both agreement
fields of head swapping use envRead_swap_heads to recover the exact source
read. pushAnon uses pushAnon_to_consAnon. wf_move_restore uses
`reloc_out_simple hlook hread_v hwr' (by simp) hr` for both symbolic
and conditional observations. This preserves complete literal/header data:
MutRead cannot descend through a conditional, so no changed-child equality is
assumed. The same real relocation witnesses used by the move carry agreement
back from the held-value result. Write.replace now handles the actual
conditional-child Write case, retaining all annotations.

TransformWrite's49 prefix diagnostics are resolved by explicit constructor
exclusions: six fixed-source shared-view helpers reject all five new source
forms; seven actual-child inversions and twelve cyclic-wrap observations
exclude incompatible physical conditional edges. MCP reports only one
remaining failure: the conditional case of Value.endTransform_write at2003.
The goal retains the exact original alphaAt-dependent local-transform
premise. Next is a full ordinary proof helper lifting EndTransform through
the actual conditional child, reusing SharedTransform.ifThenElse and
CyclicLinksR.wrap; no change to EndTransform/RootEndTransform fields.
**Saved:** yes. **New admissions:0.**

### Checkpoint 3 — Full conditional EndTransform and fourth target converge

TransformWrite now has whole-file MCP success:true, no diagnostics.
Added private Read.ifThenElse_inner and Value.EndTransform.ifThenElse as
ordinary proof helpers, not new support predicates. They preserve the complete
existing EndTransform, including both loan directions, borrow origins/targets,
shared-loan uniqueness, cyclic links, reserved records and borrow-edge origins.
Actual child paths are prefixed with PathElem.ifThenElse; existing branches and
borrowTrace ignore that edge. Both Boolean orientations use the proper
two-sided BC subtype congruence, fixing the alternative.

Shared views reuse `(h.toSharedTransform hD).ifThenElse hD s b other hs ht`.
Source PlaceEval has only its real base case at a conditional root; all other
source-head cases are impossible, so no conditional source-place rule or
projection is invented. The physical Write induction invokes the new wrapper
with the unchanged alphaAt index and actual child Read:
`(ih hsourceWf.1 htargetWf.1 hinnerLoans (hread.after_child rfl) hlocal).ifThenElse
  hD s b other hsourceWf htargetWf`.

All four owned sources elaborate; no resource overrides or warnings.
The existing generic endWrite_rootPreserves consumer still invokes the
previously admitted RootEndTransform.wellFormed. Its dependency is inherited,
not a new admission or justification for claiming its stronger premises false.
**Saved:** yes. **New admissions:0. Next:** one four-target build, timings,
loaded exact all-constant audit, interfaces/support/hash and consumer checks.

### Checkpoint 4 — Bounded build, full-file timings and loaded audit passed

One combined build of the four exact targets passed:6.01s wall,13.49s user,
4.45s system. Lake's856 jobs include replayed dependencies, not a global build.
The owned files have no diagnostics; existing dependency-admission warnings
remain visible in the saved log.

| File | Standard-only / total constants | Full-file wall/user/sys seconds | LoC + / - |
| --- | ---: | ---: | ---: |
| TransformGiveBackSharedEnv | 23/24 | 3.89/1.43/1.43 | 4/1 |
| EndShrBorrowsInvariant | 58/58 | 3.54/1.77/1.29 | 18/0 |
| TransformWrite | 30/31 | 3.99/6.71/1.36 | 188/12 |
| AssignReloc | 37/37 | 3.85/2.92/1.33 | 35/0 |
| Total | 148/150 | all below4s wall | 245/13 |

Timings include wall/user/system separately: the largest CPU load is
TransformWrite at8.07s user+system but3.99s wall (Lean runs parallel work).
The larger wall/CPU gap from the previous batch is absent here. No resource
options or error caps were changed.

The exhaustive checker enumerates every exact owning-module constant,
including private/generated bodies. It separately traverses loaded body AND
type dependencies for each tainted root. First attempts correctly rejected
unloaded SubtypeSteps.toSharedTransform and SubtypeSteps.sharedSubtype_of_le;
adding import-all for their identified modules fixed audit visibility only.
Final checker exits0; no unloaded-tainted, missing or unidentified dependency
origin remains.

Exactly two owned constants inherit admissions:

1. Env.SharedTransform.giveBack:
   private RetargetSharedUnique.SubtypeSteps.sharedSubtype_true and private
   SubtypeStepsPreservation.SubtypeSteps.sharedSubtype_of_le_true.
2. EnvWrite.endWrite_rootPreserves:
   Env.RootEndTransform.wellFormed, the existing formally refuted generic
   preservation claim.

No owned direct admission and no newly introduced admission. These three
inherited direct origins do not refute stronger concrete consumers by
themselves. The earlier22 campaign obligations remain a campaign ledger,
not a whole-repository axiom count.

All58 hard-shared local constants and all37 assignment constants are clean.
The new conditional EndTransform, actual write lifting and root-transform
witness construction are clean; only the final existing generic global
preservation invocation is tainted. Actual shared-loan/cyclic-borrow target
transport and shared lookup replay are clean too. MCP public headline checks
agree with the exhaustive audit.
**Saved:** yes. **Remaining:** evidence summary, consumer/preservation
handoff and removal of only the owned scratch.

### Checkpoint 5 — Preservation and precise consumer handoff complete

All68 original theorem headers, including the inline simp-attributed theorem,
are byte-identical to both task-start and HEAD. The only new theorems are the
two private conditional proof helpers in TransformWrite. All four owned
support/definition blocks are unchanged: Env.SharedTransform,
Env.AllShrBorrowFixedLive, Value.EndHardShrResult and HeadSwapCorr.
No new auxiliary representation or invariant mirror was introduced.

Also checked24 unchanged external support blocks:12 in Preserve (including
EndTransform, RootEndTransform, both end-write contracts, RetainedTransform
and edge/target support), Value.SharedTransform, Relocated and ten RetargetLinks
declarations. All23 separately protected declarations match.

Whole-file preservation is still **72/73**, with every frozen Lean source
matching. Only the acknowledged unowned staged doc/Proofs/llbca.typ differs:

- expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c
- observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd

No extra mismatch, no rebaseline, and the complete git index is byte-identical
to the saved task-start index. All four source changes remain unstaged.

The exact direct source-consumer inventory is:

| Inherited-tainted headline | Direct callers, under Reorg/EndLifetimes/ |
| --- | --- |
| Env.SharedTransform.giveBack | Preservation/PreserveGiveBack:462, Env.ReorgInvariant.preserve_giveBack_dead |
| EnvWrite.endWrite_rootPreserves | Preservation/PreserveHard:86, Env.ReorgInvariant.preserve_end_write; Preservation/PreserveSimple:227, Env.ReorgInvariant.preserve_simple_write |

MCP references agree with the source inventory. The mention at
Transform/TransformDissolveShared:533 is documentation, not a call; it is
explicitly classified as such in the JSON. These are direct source consumers,
not a fresh downstream build or a claim that their stronger targets are false.

### Final bounded result and evidence

All four remaining checkpoint5 roots converge: **148/150 owning-module
constants standard-only;2 exactly inherited-tainted;0 new admissions**.
Each full file elaborates below4s wall. The new conditional full EndTransform,
actual write lifting and root-transform witness are standard-only, as are all
hard-shared local results and all assignment results with both agreements.

Persistent session files/ artifacts use prefix `symbolic-fifth-ending-`:

- `source-start.json`, `index-start.txt`: exact original source/index snapshots.
- `build.log`, `timing.log`: the single four-target build and complete serial
  per-file wall/user/system checks.
- `audit.lean`, `axioms.log`, `audit-summary.json`: exhaustive loaded
  owning-module/private/generated audit and exact origin map.
- `preservation.py`, `preservation.log`, `preservation.json`: rerunnable
  header/support/frozen checks and final source hashes.
- `source-consumers.json`: direct calls plus the explicitly marked
  documentation reference.

The assigned repository scratch checker is removed after copying it to
session evidence. No owned source depends on it. No global build, extra source,
definition, skill, aggregator, prior report, staging operation, commit, push,
nested agent, reviewer or next-batch proof work. The single independent review
remains deferred to campaign end; the parent owns the next full validation.
Final source delta: **+245/-13**, per-file figures in Checkpoint4; new report:+212/-0.
