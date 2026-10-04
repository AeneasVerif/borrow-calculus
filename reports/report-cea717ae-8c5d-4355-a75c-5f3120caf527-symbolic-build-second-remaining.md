# Remaining second-checkpoint roots

**Status at 2026-09-30 12:01 UTC**

Sole worker: `cea717ae-8c5d-4355-a75c-5f3120caf527`.
Ownership is exactly EndShrBorrowsReorg, TransformDissolve,
TransformGiveBackShared, Operand, this report and optional
SymbolicBuildSecondRemainingScratch. All rules/invariants/contracts frozen.
No global build, reviewer, staging, commits or next-batch work.

### Checkpoint 0 — Ending baselines reproduced

Read the exact second-checkpoint diagnostics and relevant full ending
contracts. Actual-file MCP reproduces the two EndShrBorrowsReorg cases,
one TransformDissolve physical-edge exclusion and15 shared-rule cases.
No failed dependencies. Planned repairs: real Read/Write lifting through a
conditional actual payload for hard-shared-borrow ending; source-constructor
incompatibility in the fixed cyclic-borrow path inversion and three fixed
give-back source families. SharedTransform and all operational relations stay
unchanged. Inherited shared-view taint is audited separately.

Operand remains untouched pending its full proof/contract inspection.

### Checkpoint 1 — Three ending sources elaborate

All three complete ending files have actual-file MCP `success:true`, no
diagnostics. Hard shared-borrow ending uses the original operational wrapper:
```lean
have hi := ih (sizeOf inner) (by simp at hsize; omega) inner rfl
exact hi.wrap (fun w => .ifThenElse s b w τ)
  (fun hr => .ifThenElse rfl rfl hr)
  (fun hw => .ifThenElse rfl rfl rfl hw)
```
This composes real physical reads/writes and retains the conditional header
and alternative. Symbolic values take the identity reorganization. The
dissolution inversion and three shared-view helpers exclude incompatible
source constructors explicitly; no logical branch is mistaken for a physical
source-place projection. No definition or theorem statement changed.
**Saved:** yes. **Next:** Operand's literal/copy/full-held-invariant proofs;
the ending modules' exact inherited closures remain to be audited.

### Checkpoint 2 — Operand contracts inspected; two semantic risks isolated

Read all2587 Operand lines and the approved BC/LLBCα Copy/EvalOp rules.
Copy-Literal and Copy-Symbolic retain the entire Literal wrapper, not merely
the raw literal; EvalOp has separate opaque and transparent literal rules.
Therefore unrestricted exact `Value.sharedCopy` is suspect for singleton-to-base
shared weakening and symbolic/conditional elimination. A complete original-
premise counterexample is required before any admission.

The frozen auxiliary OperandRealization has only an opaque `lit` choice for
an arbitrary property P; the new BC literalValue induction arm demands P after
a transparent result. This also needs actual evidence, not an added certificate
field or silently strengthened P. Both remain unproved risks at this checkpoint.

The two literal simulation declarations use the former unqualified Literal
alias where a raw BC operand literal is required; the diagnostic proves those
statements no longer elaborate. Faithful representation repair is to qualify
the original raw domain `BC.Literal.Val` and construct `.lit ⟨false, lv⟩`,
retaining the base-type conclusion. No logical premise/conclusion is weakened.

Next: clean scalar insertion with full physical symbol origins (never
wf_consAnon_loanFree), shared-borrow agreement, copy shape/actual-copy proofs,
then full counterexample checks for the two risks. No Operand edit yet.

### Checkpoint 3 — Clean scalar and shared-borrow full-WF insertion

Added private wf_consAnon_scalar: either an actual literal leaf or a symbolic
leaf with a genuine same-ID/full-Literal EnvRead origin. It explicitly rebuilds
all endpoint/reserved-pair/uniqueness/shared-link/local-WF/liveness fields and
both agreement fields. No use of the false generic loan-free insertion theorem.
Read origins for existing endpoints are shifted tail reads; symbolic duplicate
reads go back to the existing source read, not an assumed uniqueness property.

opLit_sim_held now uses the raw BC literal domain and opaque constructor,
with its original full held-stack invariant and base-type result.
wf_consAnon_shrBorrow_existing now derives both agreement fields from tail
origins: a shared-borrow leaf contains neither a physical symbol nor conditional.
The existing endpoint matching witness remains unchanged.

Both filtered MCP retries returned unknown despite no prefix diagnostics.
The prescribed definitive file check found its first failure at554, in the
next Copy.noCyclicMutLoan theorem; the complete preceding scalar/literal/shared-
borrow proofs have no errors/warnings. Saved log:
`files/symbolic-second-remaining-operand-prefix.log`.
Literal conversion required explicit unfolding, not rfl on the opaque toBC
definition. Actionable simp warnings were resolved.

**Saved:** yes. **Next:** complete copy classifiers for the approved new output
constructors and restore actual-copy construction, retaining all existing
full-invariant contracts.

### Checkpoint 4 — Copy structural support completed; wrapper provenance added

Copy's cyclic-loan/CRB absence proofs now follow a conditional's copied actual
child and reject symbolic leaves. BC.Copyable.copyResult copies both BC
alternatives; deep-frozen/AllFrozen transport does likewise.

**Explicit auxiliary delta:** BCCopyShape is an output-constructor classifier,
not a WF/simulation/support invariant: symbolic -> True, conditional -> both
branch classifiers. Private BCCopyableShape similarly recognizes the two new
outer constructors. Existing clauses remain byte-unchanged; the unchanged
Copy.copyShape/Copyable.shapeOk guarantees justify their intended observational
meaning. No frozen invariant is relabeled or extended.

The index-erasure helper now handles literal weakening, symbolic
elimination/subtyping/left, and conditional congruence/elimination under its
original copy-shape/frozen/copyable hypotheses. It retains target frozen
premises and both recursive branches.

Added private wf_consAnon_ifThenElse. A local path embedding inserts only the
physical zero-deref edge at the held head. Existing endpoint reads and their
PlaceEval witnesses are transported by this embedding; a new root conditional's
agreement comes from a genuine preexisting same-guard/same-bit read supplied
by the caller. Both agreement fields and every original WF/live field are
rebuilt explicitly. This helper does not assume arbitrary local WF suffices.
The only encountered elaboration issue was an underconstrained local append
binder; explicit Path/PathElem types resolved it.

**Saved:** yes. Prefix iteration has no remaining reported support errors;
exactCopy's new constructors and the two semantic risks remain open.

### Checkpoint 5 — Exact copy clean; unrestricted shared copy formally refuted

`lean_verify` on the actual edited module reports only the three standard
axioms for Value.exactCopy. It now constructs exact same-ID symbolic copies
with physical origin-based whole WF, and conditional copies with the correct
actual branch, copied BC alternative and full held environment agreement.
New private BC.Copy WF/shape/live/frozen helpers prove the alternative metadata
transport directly from actual Copy derivations. Existing hidden-cycle
exclusions still use the reviewed counted-cycle support.

`Value.sharedCopy_literal_counterexample` is independently standard-only
(actual-file lean_verify). It supplies a full frozen SimInvariant for the
one-binding environment `[anon ↦ lit ⟨true, bool true⟩]`, the physical root
read, all value/type liveness premises, a shared view at base `bool` via
singleton weakening, and BC Copy at that base type. LLBCα Copy-Literal can
only return the identical transparent literal, whose conversion is singleton
`true`, never base `bool`. The exact original ExactCopyResult conclusion is
formally negated. Thus this is not merely inherited taint or a failed tactic.

The existing unrestricted Value.sharedCopy theorem will retain its exact
statement with a precise documented admission. Its obsolete proof is kept
inactive for reference; the independent sound exact-copy and structural/WF
proofs remain active and clean. No claim is made here that the stronger
opCopy simulation is false merely because it consumes this helper.
**Saved:** yes. **Next:** prove the distinct arbitrary-P singleton realization
counterexample; preserve the sound original realization induction cases.

### Checkpoint 6 — Arbitrary-P realization is independently refuted

`operandRealization_singleton_counterexample` is standard-only by actual-file
lean_verify. Its concrete P requires an empty named BC view and forbids a
transparent literal at physical head0. The complete existing OperandRealization
certificate is proved: move/copy access is impossible in the empty named view;
opaque literal evaluation preserves P with full SimInvariant; tuple/constructor
packing preserves it. Empty source SimInvariant and P hold, and BC's singleton
literal evaluation holds. Any exact LLBCα result is transparent at head0 and
violates P; opaque evaluation has the wrong exact BC result.

This satisfies the full original theorem premises, not merely an incomplete
certificate. OperandRealization itself remains byte-unchanged.
The original arbitrary-P theorem will receive one precise admission. Its
sound induction is retained in a private engine taking an explicit singleton
choice as an ordinary proof parameter, not an invariant field. The unrestricted
P=True operand simulation can supply that choice from actual singleton
evaluation and must not inherit this avoidable new generic-P admission.
All original public statements are retained.

**Saved:** yes. **Next:** wire this clean concrete specialization, then final
four-target checks, timings and exact loaded admission-origin audit.

### Checkpoint 7 — Four targets converge; exactly two evidenced admissions

Whole-file Operand MCP now has `success:true`, no errors or actionable
warnings. The only two warnings are the precisely documented false existing
Value.sharedCopy and operand_sim_held_realization obligations.
Both complete independent counterexamples have standard-only closures.

The original realization induction remains active in private
operand_sim_held_realization_withSingleton, with an explicit additional
singleton-choice proof argument. Its literalValue branch invokes that argument;
the old move/copy/opaque-literal/tuple/constructor cases are unchanged.
The original public arbitrary-P theorem is retained and admitted, not silently
strengthened. Public operand_sim_held supplies a genuine P=True singleton
choice using clean opLiteralValue_sim_held and the full frozen invariant.
It no longer consumes the refuted arbitrary-P theorem.

The scalar literal signatures have only the earlier documented raw-BC-literal
qualification repair; no logical assumptions or exact result shape were
weakened. No other existing theorem interface or invariant changed.
**Saved:** yes. **Next:** final bounded build, all-constant audit with loaded
origins, public/source consumers, timing and preservation ledger.

### Checkpoint 8 — Exact audit complete; external frozen-reference drift detected

Final combined four-target build passed:834 jobs,7.84s wall. The exhaustive
loaded-body/type audit passed actual-file MCP and is persisted in session
`files/symbolic-second-remaining-{audit.lean,axioms.log}`.

| Module | All constants | Standard-only | sorryAx closures |
|---|---:|---:|---:|
| EndShrBorrowsReorg | 75 | 75 | 0 |
| TransformDissolve | 49 | 49 | 0 |
| TransformGiveBackShared | 25 | 21 | 4 inherited |
| Operand | 202 | 196 | 2 new direct + 4 mixed consumers |
| **Total** | **351** | **341** | **10** |

Exact origin map (all names are in BorrowCheck.LLBCA unless noted):

- SubtypeSteps.toSharedTransform: private
  RetargetSharedUnique/SubtypeSteps.sharedSubtype_true and
  SubtypeStepsPreservation/SubtypeSteps.sharedSubtype_of_le_true.
- private Value.returnMutLoan_sharedView, its `_unary` companion, and public
  Value.SharedTransform.returnMutLoan: private
  SharedViewPreservation/SharedSubtypeVT.subtype_structural.
- Value.sharedCopy: its own evidenced new direct admission.
- operand_sim_held_realization: its own distinct evidenced new direct admission.
- opCopy_sim_held, opCopy_sim, operand_sim_held, operand_sim: the new
  Value.sharedCopy admission plus inherited private
  SharedAccess/placeEval_shared_subtype_aux.

The concrete operand consumers do **not** depend on the new arbitrary-P
admission. ExactCopy, both independent counterexamples, all scalar/full-WF
helpers and the explicit-singleton induction engine are standard-only.
No active owned consumer uses wf_consAnon_loanFree.

**Unexpected unowned preservation failure:**72/73 whole-file hashes match.
Only `doc/Proofs/llbca.typ` differs from the frozen baseline; git marks it
staged (`M `), with no unstaged diff. This worker has not edited or staged it.
Expected SHA256:
`a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`.
Observed SHA256:
`dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
No manifest is rebased and no owner work is reverted. All frozen Lean
whole-file hashes still match; the reference-byte guarantee cannot be claimed.
The initial preservation script stopped at this mismatch; remaining independent
declaration/interface checks are being completed separately.

**Saved:** yes. **Next:** complete those checks, exact source consumer references,
timings/headlines and scratch cleanup; explicitly hand off the external hash drift.

### Checkpoint 9 — Final bounded disposition and preservation exception

**Status at 2026-09-30 12:32 UTC**

All four requested source targets compile;341/351 owned constants are
standard-only. EndShrBorrowsReorg and TransformDissolve are entirely clean.
TransformGiveBackShared has exactly four inherited closures; Operand has two
new formally refuted original obligations and four consumers with precisely
the mixed origins enumerated in Checkpoint8. No stronger consumer is declared
false merely from that dependency. No whole-project success is claimed.

**Whole-file isolated timings and source deltas against HEAD:**

| File | Wall | User | System | Added | Removed |
|---|---:|---:|---:|---:|---:|
| EndShrBorrowsReorg.lean | 3.37s | 1.50s | 1.57s | 6 | 1 |
| TransformDissolve.lean | 3.25s | 1.82s | 1.36s | 1 | 1 |
| TransformGiveBackShared.lean | 3.67s | 2.71s | 1.34s | 6 | 0 |
| Operand.lean | 5.27s | 6.42s | 1.53s | 778 | 22 |

Every complete file is below60s. The only direct-file diagnostics are Operand's
two expected documented-admission warnings. The one combined four-target
build passed in7.84s; no global build was run.

**Public headline verification:** individual lean_verify checks confirm
standard-only Env.endHardShrBorrows_reorg, Env.dissolve_cmlToCmb,
Value.SharedTransform.returnMutBorrow, opLit_sim_held, Value.exactCopy and both
new complete counterexamples. The exhaustive audit confirms the remaining
independent dissolution/linkage/uniqueness, scalar/full-WF and singleton-choice
proofs. New direct admissions are exactly Value.sharedCopy and
operand_sim_held_realization, not a repository-wide admission count.

**Exact direct source consumers from Lean references:**

| Tainted result | Direct source consumer |
|---|---|
| Value.sharedCopy | Operand.lean:2761 in opCopy_sim_held; Call/Framing/Operations/CopyFraming.lean:116 in shared_copy_framed (starts87) |
| operand_sim_held_realization | Call/Framing/Operations/OperandFraming.lean:124 in operand_sim_held_framed (starts107) |
| Value.SharedTransform.returnMutLoan | EndLifetimes/Preservation/PreserveGiveBack.lean:419 in Env.ReorgInvariant.preserve_giveBack_dead (starts343) |
| SubtypeSteps.toSharedTransform | TransformReservedReturnShared.lean:346 in private return_sharedLoan_target; TransformGiveBackSharedEnv.lean:540 in Env.SharedTransform.giveBack; TransformReservedActivateShared.lean:268 in private activation_sharedLoan_target |

The four owned concrete copy/operand wrappers have the exact transitive origin
sets in Checkpoint8; none uses the new generic-P admission. External consumers
are source references only: they were not edited or recompiled in this batch,
and no claim is made about their stronger truth or complete transitive callers.

**Final auxiliary/interface ledger:**

- BCCopyShape adds only symbolic identity and recursive conditional output
  classification; BCCopyableShape adds only the two approved outer constructors.
  Existing equations are byte-unchanged. Their original classifier theorems
  are active and standard-only.
- New private scalar/conditional whole-WF helpers require genuine physical
  symbol/header origins where necessary. They prove, rather than modify, every
  frozen invariant field.
- New private explicit-singleton induction engine takes an ordinary proof
  parameter. OperandRealization's fields and original public theorem statement
  are unchanged. The original theorem remains explicitly admitted.
- New private opaqueOperandChoice is used only to exhibit the arbitrary-P
  counterexample; it is not a replacement invariant.
- opLit_sim_held/opLit_sim qualify the original raw literal input as
  BC.Literal.Val after the old alias stopped denoting raw values. They retain
  the opaque evaluation/base-type result; no logical condition was weakened.

**Preservation checks:** all23 protected declarations match. Existing owned
definition blocks match HEAD after removing precisely the three classifier
completion lines:5 in EndShrBorrowsReorg,2 in TransformDissolve,1 SharedTransform
structure and4 Operand declarations. The new counterexample-only predicate is
separately accounted for. All120 original theorem headers were compared:
37/37/11/35 by module, with only the two documented raw-literal qualifications
exempted. The original arbitrary-P and exact shared-copy statements are unchanged.
Readonly OperandRealization/OpSimHeldWith2, simulation Contracts9,
Preserve12 and Env.NoHardShrBorrow1 definition blocks are byte-unchanged.

**Unresolved external byte-preservation exception:**72/73 frozen files match,
including every frozen Lean source. The only mismatch is the unowned, staged
`doc/Proofs/llbca.typ`, with both hashes recorded in Checkpoint8 and persisted
in `files/symbolic-second-remaining-frozen-check.json`. No worker source edit,
rebaseline or revert was made there. This reference-byte check is **not passed**;
the supervisor must account for the staged drift independently.

**Persistent evidence:** session files
`symbolic-second-remaining-build.log`, `symbolic-second-remaining-timings.log`,
`symbolic-second-remaining-axioms.log`, `symbolic-second-remaining-audit.lean`,
`symbolic-second-remaining-frozen-check.json`, and
`symbolic-second-remaining-operand.patch`. The audit has exactly351 owned
constant records and10 loaded per-root origin records. Its checks reject missing
or unloaded tainted dependencies and empty origin searches.

**Final saved state:** all maintained changes persistent; assigned scratch
removed. No open compiler goals or temporary admissions. Diff whitespace check
passes; added code contains no broad tactic broadcasting, native_decide, axioms
or global resource settings. Owner staging preserved. No staging/commits/pushes,
skills/reference/aggregator edits, reviewer, global build, nested agent or
next-batch work.
