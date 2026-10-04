# Dependency-ready ending artifact frontier

**Status at 2026-09-30 10:21 UTC**

**Final outcome:** all four targets repaired/validated following the explicit
auxiliary-mirror clarification. The frozen read-based invariant is byte-unchanged;
both value and environment characterizations are proved. No new admission.
Complete audit:654/655 constants standard-only, one preexisting cleanup consumer.

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: Cleanup/DropHidden, Core/Pending, Initialize,
SharedBorrows/EndShrBorrows, this report and optional
`lean/SymbolicEndingArtifactScratch.lean`. No global build, other source edits,
staging/commits, reviewers or skill changes.
All73 frozen hashes and23 protected declarations match at entry.

### 1 — Actual-file baselines and declaration boundary

MCP checked all four actual files. Initialize lacks only the two WF agreement
fields and symbolic/conditional AllFrozen cases. DropHidden's transformation
and recursive proofs lack new constructor cases. Pending's numerical observer
and physical-read/write proofs lack those cases. EndShrBorrows lacks cases in
both the executable transformation and the local `Value.NoHardShrBorrow`
predicate as well as their proof bodies.

**Potential owner-decision boundary:** `Value.NoHardShrBorrow` is a local
absence predicate. Its missing symbolic and conditional equations cannot be
repaired by theorem tactics alone. Because the task explicitly freezes local
support invariants, do not silently change this predicate. The expected
structural equations would be:
```lean
| .symbolic _ _ => True
| .ifThenElse _ _ v _ => v.NoHardShrBorrow Γ
```
They match actual-payload-only physical reads, but still change a predicate
declaration. Leave it unchanged pending explicit supervisor/owner clarification
that this specific incomplete structural mirror is covered by the authorized
auxiliary-representation repair. The frozen `Env.NoHardShrBorrow` in the
imported predecessor is not to be changed.

No files edited yet besides this report. Proceed with independent proof repairs
and pure auxiliary transformation/count completion while preserving all
well-typed support/invariant declarations.

### Checkpoint 1 — Three independent targets repaired

**Status:** Initialize, Pending and DropHidden each have actual-file MCP
`success:true`, no diagnostics.

Initialize copies both context-independent physical symbol agreement fields
unchanged into the full WF record; AllFrozen transport handles symbolic literals
and both BC conditional alternatives.

Pending's numerical observer is completed with symbolic count0 and conditional
ACTUAL-child count. Its two Option-Nat physical-path evaluators now traverse
`.ifThenElse`. Count-zero equivalence, ready-read extraction, no-hard-pending
consequence and both exact write-balance/decrease families are proved for these
cases. `PendingHead`, `PendingHead.InnerFree` and all imported invariants remain
unchanged.

DropHidden's executable cleanup preserves symbolic IDs/Literals exactly and
recurses only into a conditional's actual payload, leaving guard/bit/alternative
fixed. Exact BC equality, validity, forgettability, local WF, real Subtype and
physical-read reflection now cover these values. The five intentionally fixed
retained payload families and all existing guarantees remain unchanged.
Inherited global retarget/WF taint still needs exact final auditing.

**Explicit auxiliary-only definition completions so far:** Value.pendingCount,
Value.pendingCountAt, Value.hardCountAt and Value.dropDeadHidden. These are
numeric observers / executable transformations, not invariant predicates.
No proposition-valued invariant declaration has been edited.

EndShrBorrows and its local `Value.NoHardShrBorrow` declaration remain untouched
pending the specific boundary clarification recorded above. **Saved:** yes.

### Checkpoint 2 — Validated three-target partial handoff

**Status at 2026-09-30 10:29 UTC**

The three repaired explicit targets built successfully together,802 jobs,
**6.16s** command wall time. Target elaboration: Initialize2.2s, Pending3.6s,
DropHidden4.1s. No global build was run; the fourth target was not falsely
reported as building.

**Exhaustive axiom audit for the three compiled modules:**

| Module | All constants | Standard-only | Inherited sorryAx |
|---|---:|---:|---:|
| DropHidden | 148 | 147 | 1 |
| Pending | 296 | 296 | 0 |
| Initialize | 42 | 42 | 0 |
| **Three-module total** | **486** | **485** | **1** |

All private/generated companions are included via owning-module filtering.
The sole tainted result is `BorrowCheck.LLBCA.Env.dropDeadHidden_sim`;
body/type dependency traversal found exactly the preexisting direct origin
`_private.BorrowCheck.LLBCA.Proofs.RetargetSharedUnique.0.BorrowCheck.LLBCA.SubtypeSteps.sharedSubtype_true`.
No new direct admission was introduced. The stronger cleanup simulation
consumer is not thereby independently refuted; it remains honestly tainted.
Lean LSP references find that consumer used in `EndLifetimes/Run.lean:115`,
which was not edited or globally rebuilt.
Individual `lean_verify` confirms Initialize's full phase-entry invariant and
Pending's ready-read theorem standard-only, and explicitly reports the
cleanup simulation's inherited `sorryAx`.

**Per-file definitive checks/benchmarks:**

| File | Wall | User | System |
|---|---:|---:|---:|
| DropHidden.lean | 4.70s | 3.22s | 1.38s |
| Pending.lean | 4.05s | 3.77s | 1.37s |
| Initialize.lean | 2.96s | 0.85s | 1.23s |

All silent and below60s. Actual-file MCP for these three is clean.
EndShrBorrows' baseline MCP has concrete non-exhaustive definition errors at
its transformation and local predicate; because it is unchanged and uncompiled,
its constants are **not included in the three-module audit**.

All **73 frozen hashes** and **23 protected declarations** still match.
An additional full declaration-block comparison verified:
DropHidden's3 declarations differ only at executable `Value.dropDeadHidden`;
Pending's9 declarations differ only at the three numerical observers;
Initialize has no non-theorem declarations;
all5 EndShrBorrows declarations are unchanged. In particular no support
invariant predicate was silently modified.

**Deltas:** DropHidden **+42/−0**; Pending **+34/−4**; Initialize **+6/−0**;
EndShrBorrows **unchanged**. No staging/commits/pushes or unrelated edits.
The owned audit scratch is removed before handoff.

### Exact remaining authorization and work

The outstanding file is
`SharedBorrows/EndShrBorrows.lean`, specifically incomplete local
`Value.NoHardShrBorrow` at line122. Source and diagnostics prove it lacks the
new value cases; tactics alone cannot close a non-exhaustive predicate body.
The required decision is whether this particular local structural mirror is
covered by the owner's auxiliary-representation authorization despite the
explicit freeze on local support invariants. If explicitly authorized, complete:
```lean
| .symbolic _ _ => True
| .ifThenElse _ _ v _ => v.NoHardShrBorrow Γ
```
and the corresponding pure transformation cases:
```lean
| .symbolic s lv => .symbolic s lv
| .ifThenElse s b v τ => .ifThenElse s b (v.endHardShrBorrows Γ) τ
```
Then repair the existing endHardShrBorrows_noHardShr induction and physical Read
transport with the actual-payload conditional cases; keep the frozen
`Env.NoHardShrBorrow` statement and every actual environment invariant unchanged.

Afterward run the missing fourth target and the requested complete four-module
axiom/timing validation. No counterexample or new `sorry` is warranted here:
the blocker is authorization for the declaration completion, not proven falsity.

**Saved state:** three clean compiled sources; the disputed fourth file is
exactly unchanged. All findings and proposed equations are persistent.
No claim of default/global build success, full four-file completion or new
namespace simulation is made.

### Scope clarification — Specific auxiliary mirror completion authorized

**Status at 2026-09-30 10:33 UTC**

The supervisor explicitly confirmed the boundary: the frozen invariant is
`Env.NoHardShrBorrow` in the imported NoHardShrBorrow module; it must remain
byte-unchanged. The local `Value.NoHardShrBorrow`/`Values.NoHardShrBorrow` are
structural proof mirrors whose constructor completion is authorized, subject
to an admission-free equivalence with the fixed physical-Read property.
This resolves the earlier authorization blocker without changing an invariant.

Only EndShrBorrows, this report and the owned audit scratch remain writable.
The three completed source modules are now read-only. Complete symbolic=True,
conditional=actual-child for the local predicate, identity/actual-child-only
transformation cases, and prove exact physical-read characterization before
the final four-module validation. No new rule or source-place traversal.

### Checkpoint 3 — Fourth target and exact characterization proved

**Declaration:** `BorrowCheck.LLBCA.Value.noHardShrBorrow_iff_reads`.
**Status:** whole EndShrBorrows actual-file MCP `success:true`, no diagnostics.
It proves the requested biconditional against actual physical Read occurrences,
including under retained/cyclic/ADT payloads and the physical conditional edge.
Alternative annotations and layouts contribute no physical occurrences.

The authorized constructor completion preserves exact symbolic IDs/full
Literals, and conditional guard/bit/alternative, transforming only actual payload.
All existing transformation/no-hard/read theorem statements are unchanged and
proved. Neither the fixed `Env.NoHardShrBorrow` declaration nor any other
invariant was edited.

The reverse characterization is structural: a shared-borrow root uses Read-Base;
each actual child lifts a hypothetical Read by its real physical constructor.
Tuple/ADT children use list-index bounds; no annotation read is fabricated.
Recursive calls explicitly specify `(v := inner)` because goal-directed
elaboration would otherwise infer the enclosing value from the reducible mirror.
Termination closes with:
```lean
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega
```
The chaining is confined to this permitted termination block. No admission.
**Saved:** yes. **Next:** exact environment bridge, final fourth-target build,
complete four-module audit and byte-preservation checks.

### Checkpoint 4 — Complete four-target handoff

**Status at 2026-09-30 10:42 UTC**

The authorization blocker is resolved and all four targets now compile.
The three earlier repaired sources were read-only and were not edited during
this continuation. No new direct admission or theorem weakening.

**Exact representation agreement, both proved:**

- `Value.noHardShrBorrow_iff_reads`: local structural mirror iff every physical
  `Read` to a shared borrow has a live initial lifetime.
- `Env.noHardShrBorrow_iff_bindings`: the unchanged frozen environment invariant
  iff every binding value satisfies the local mirror.

Both characterization theorems and the original
`Env.endHardShrBorrows_noHardShr` passed `lean_verify` with exactly
`propext`, `Classical.choice`, `Quot.sound`, no warnings.
The complete actual-file MCP check is clean.

**Fourth-target build:** passed,764 jobs,2.2s target elaboration,3.85s command.
Final isolated file benchmark: **4.29s wall**,2.19s user,1.51s system; no output.
The earlier three benchmarks remain4.70/4.05/2.96s. All four files are below60s.
No global/default build was started; that sweep remains the supervisor's task.

**Complete owning-module constant audit (private/generated included):**

| Module | All constants | Standard-only | Inherited sorryAx |
|---|---:|---:|---:|
| DropHidden | 148 | 147 | 1 |
| Pending | 296 | 296 | 0 |
| Initialize | 42 | 42 | 0 |
| EndShrBorrows | 169 | 169 | 0 |
| **Total** | **655** | **654** | **1** |

The sole tainted consumer remains `Env.dropDeadHidden_sim`, with the exact
preexisting direct origin
`_private.BorrowCheck.LLBCA.Proofs.RetargetSharedUnique.0.BorrowCheck.LLBCA.SubtypeSteps.sharedSubtype_true`.
Its external Run.lean callsite is recorded above. No new/other inherited
closure was introduced by the fourth module.

All73 frozen hashes and23 protected declarations match. Additionally the exact
`Env.NoHardShrBorrow` declaration block matches HEAD byte-for-byte, SHA256:
`1124d1d8bf02bac141e50782acb7eda112a3b8d5e06a88133b8752598a625464`.
EndShrBorrows declaration comparison shows exactly two authorized completions:
`Value.endHardShrBorrows` and `Value.NoHardShrBorrow`. The list/environment
transformation definitions and list mirror are unchanged. Invariant/rule
definitions were not edited. `git diff HEAD --check` passes.

**Final proof deltas across the original four-file assignment:**
DropHidden +42/−0; Pending +34/−4; Initialize +6/−0;
EndShrBorrows **+116/−2**. No staging/commits/pushes, skills/aggregator changes
or reviewers. The only scratch is removed before handoff.

**Reproduce final audit:** import all four modules, use the owning-module
`Lean.collectAxioms` scan preserved in prior reports, and traverse all tainted
constant bodies/types to locate direct `sorryAx` origins (exact loop in the
Preserve/local report). Do not suppress or count the one known inherited
consumer as a proof.

**Saved:** all source changes and characterizations are persistent; no open
compiler goals or scratch. This supersedes the earlier three-target partial
status and authorization-pending notes without erasing their history.
