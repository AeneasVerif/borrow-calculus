# Eighteenth transport frontier

**Final status at 2026-09-30 22:53 UTC: all six targets pass.**
The authorized raw-domain spelling clarification in checkpoints 7–10 resolves
the earlier Operand blocker. Final loaded audit: **148/167 standard-only**,
19 inherited-tainted constants, no new admissions. Historical checkpoints
below retain their original observations; checkpoint 10 is authoritative.

**Status at 2026-09-30 22:35 UTC**

Sole worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; six assigned production
modules only. No global build, staging, nested agents, or rule/invariant edits.
Dedicated counterexample files are authorized only if needed. Review remains
parent-owned and deferred until the campaign's final review.

### Checkpoint 1 — Baselines and protected literal interface

**Context:** `LLBC/Proofs/Sim/Operand.lean` / `EvalOp.lit_toLLBC`.

**Status:** blocked at the original signature; no source edits.

Actual-file MCP reports that `lv : LLBCA.Literal` is passed where
`BC.Literal.Val` is required in both the source and target operands (lines 17
and 18), and where raw `LLBC.Literal` is required in the witness (line 27).
The three case analyses also omit the new `literalValue` constructor.
The signature is ill-typed, not a false well-typed mathematical claim.
Changing the binder to `BC.Literal.Val` would restore its apparent legacy raw
operand meaning, but the owner explicitly protects top-level theorem
statements. No binder change, coercion, shadowing, or admission has been made.
Independent roots will proceed without concealing this blocker.

All six sources were read and snapshotted before editing:
`symbolic-eighteenth-transport-source-start.json`;
index snapshot: `symbolic-eighteenth-transport-index-start.txt`;
supervisor baseline: `symbolic-full-build-checkpoint-eighteen.log`
(all in the session `files/` directory).

**Current per-file batch deltas:** Operand +0/-0; WeakPreservation +0/-0;
BodyReorgTransport +0/-0; OrdinaryObservation +0/-0; RuntimeFraming +0/-0;
SourceConstructorPullback +0/-0.

**Next step:** actual-file diagnostics and proof-only repairs, top-down.
**File saved to disk:** yes.

### Checkpoint 2 — Honest observation normalization and borrow-current identity

**Context:** `OrdinaryObservation.lean` and `SourceConstructorPullback.lean`.

**Status:** both complete actual-file MCP checks return `success: true`,
empty diagnostics. All original statements and support contracts unchanged.

`ObservationHead` excludes symbolic/conditional roots by its existing
definition. In `SubtypeTF.normalize_observation`, the six new cases have
identity `accessHead`; retaining `original := h.toSubtype` proves the exact
middle relation without claiming that this head is a physical constructor:

```lean
  | literalValue hs ht | symbolicElim hs ht | symbolicSubtype hs ht hi
  | ifThenElse hs ht h₀ h₁ | ifThenElseElim hs h₀ h₁ | symbolicLeft hs hi =>
      subst hs
      exact ⟨.refl rfl, original, .refl rfl⟩
```

`accessHead_borrowCurrent` simply adds symbolic and conditional to the
identity cases. The stronger pullback support contract is untouched.
These checks do not imply that older imported observer dependencies are
standard-only; the final loaded-origin audit will classify them.

**Deltas:** OrdinaryObservation +8/-2; SourceConstructorPullback +2/-1.
**File saved to disk:** yes.

### Checkpoint 3 — Full runtime-support fixedness

**Context:** `RuntimeFraming.lean` / `runtimeValue_substLifetimes_fixed`.

**Status:** actual-file MCP `success: true`, empty diagnostics.

The symbolic case unfolds the recursive substitution equation; bare `rfl`
does not reduce that equation. MCP multi-attempt verified the explicit
`simp only [Value.substLifetimes]`. The conditional case splits support into
the actual payload and alternative annotation, recursively fixes the former
and applies `substLifetimes_fixed` to the latter:

```lean
  | ifThenElse s b v τ =>
      simp only [Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [Value.substLifetimes, runtimeValue_substLifetimes_fixed v h.1,
        substLifetimes_fixed τ h.2]
```

Guard, branch bit, raw literal/transparency and full alternative metadata are
unchanged. No context, code, namespace or theorem-contract change.
**Delta:** RuntimeFraming +5/-0. **File saved to disk:** yes.

### Checkpoint 4 — Weak writes and genuine copy provenance

**Context:** `WeakPreservation.lean`.

**Status:** complete actual-file MCP `success: true`, empty diagnostics.

The new conditional write recurses on the actual child's weak WF, retains the
alternative's WF, and transports actual/alternative compatibility using
`OperandPreservation.write_toBC_compat` with `LayoutTree.of_weak`.
The shared-borrow copy origin proof excludes symbolic leaves, descends only
through the conditional's physical payload edge, and lifts the actual source
read with `Read.ifThenElse`. The separate BC alternative copy premise is not
mistaken for the runtime induction hypothesis. Var/tuple edge inversions now
explicitly reject the conditional edge.

New private `Env.WeakWellFormed.cons_ownerFree` extracts the existing
`cons_copied` argument using exactly its two physical-read owner-free facts;
the public `cons_copied` statement is retained verbatim as a wrapper.
`Env.WeakWellFormed.copy` now uses the independently proved
`OperandPreservation.copy_runtime_guards` and `Copy.weak_preserves_value`,
not the false `OperandSafety.copied_of_copy` classifier boundary.
This changes no classifier or invariant and adds no premise to a public
theorem. Private-body access requires the added `import all` alongside the
existing public import. The final audit must confirm the resulting closure.

**Dead end:** an unannotated projection into a polymorphic implicit-argument
function let Lean insert unsolved path/value metavariables. Giving `howners`
its complete quantified type fixes inference without casts or new assumptions.

**File saved to disk:** yes. Next: exact source reorganization WF transport.

### Checkpoint 5 — New source reorganization rules preserve the original contracts

**Status at 2026-09-30 22:40 UTC**

**Context:** `BodyReorgTransport.lean`.

**Status:** complete actual-file MCP `success: true`, empty diagnostics.

All three new direct rules preserve the frozen context by their actual context
equality. WF preservation uses the actual source access, corresponding read,
same physical write, and replacement compatibility. FreshSymbolic uses
`Compat.symbolic`; the conditional rules use `Compat.ifThenElse` with the
actual payload and supplied compatibility, in the correct branch order.
No conditional projection or hidden WF assumption is introduced.

The existing `BodyPathWellFormed` helpers cannot be imported: that module
imports `BodyPath`, which imports this module. Four private lower-dependency
lemmas establish only the needed access/read, list-set compatibility,
same-path write compatibility and environment update facts here.
`BC.Compat.cons_of_wellFormed` is reused via `import all SubstDecl`, rather
than duplicating constructor-layout representation. The original public
theorems and `SourceConstructorRefines.Pullback` remain unchanged.

The two callee closure transport consumers still use the known false
FreshSymbolic substitution helper `Call.callee_directReorg`; this batch
does not repair that separate missing symbol-freshness premise.

**Deltas:** BodyReorgTransport +135/-0; WeakPreservation +33/-9;
RuntimeFraming +5/-0; OrdinaryObservation +8/-2;
SourceConstructorPullback +2/-1; Operand +0/-0.
**File saved to disk:** yes.

**Remaining blocker:** the protected `EvalOp.lit_toLLBC` binder still prevents
Operand from elaborating. No new admission or counterexample module is
needed: this is an elaboration/interface migration requiring authorization.
Next: the one explicit six-target build, timing and exhaustive loaded audit
of every module that actually builds; report the blocked module separately.

### Checkpoint 6 — Bounded validation: five converged, one protected interface blocked

**Status at 2026-09-30 22:46 UTC**

**Outcome:** not a complete six-root pass. The one explicit six-target build
compiled all five edited modules and failed only unchanged `Operand.lean`,
with the same three literal-type mismatches and three omitted constructor
cases recorded at checkpoint 1. No global build was run. No additional
admission was introduced to hide this elaboration failure.

| Module | Status | Batch delta | Wall s | User s | System s | Standard-only / owned |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Operand | protected signature blocked | +0/-0 | 3.002 | 0.740 | 1.225 | not audited |
| WeakPreservation | compiled | +33/-9 | 3.004 | 1.154 | 1.209 | 17/17 |
| BodyReorgTransport | compiled | +135/-0 | 2.919 | 0.901 | 1.200 | 8/10 |
| OrdinaryObservation | compiled | +8/-2 | 3.156 | 1.073 | 1.195 | 3/6 |
| RuntimeFraming | compiled | +5/-0 | 3.942 | 2.049 | 1.220 | 87/88 |
| SourceConstructorPullback | compiled | +2/-1 | 3.502 | 2.142 | 1.313 | 19/32 |

The exhaustive audit covers **134/153 standard-only constants in the five
compiled owning modules**, including private and generated constants.
All 19 nonstandard closures inherit existing admissions. No audit result is
claimed for Operand: stale or failed elaboration output is not accepted as a
loaded production proof. The audit itself took 22.479s wall, 20.149s user,
1.349s system, below both limits.

Every tainted dependency was traversed through both loaded body and type in a
nonexporting checked environment. The initial audit rejected unloaded bodies
in `CoherentConstructorView` and `ReservedAccessCoherence`; explicit
`import all` directives loaded both, after which the checker found no missing
entry, unloaded tainted body or unidentified origin. Zero-constant module
results and nonstandard axioms other than the traced `sorryAx` are rejected.

MCP `lean_verify` independently confirmed standard-only closures for
`Env.WeakWellFormed.copy`, `Call.directReorg_wellFormed`,
`Call.runtimeValue_substLifetimes_fixed`, and `BC.accessHead_borrowCurrent`.
The RuntimeFraming source scanner's `opaque` match is the pre-existing
docstring phrase "opaque payloads", not an opaque proof declaration.
`Subtype.normalize_observation` was honestly reported inherited-tainted.
The whole WeakPreservation module is now standard-only; no false classifier
or layout-copy claim is needed for its weak-environment copy theorem.

#### Exact inherited origin key

The machine-readable ledger retains full internal/private names. The labels
below abbreviate those exact entries, not unresolved hypotheses:

| Key | Direct origin |
| --- | --- |
| O1 | `BC.SharedSubtype.live_reserved_source` |
| O2 | `BC.SharedSubtype.preserves_accessFields` |
| O3 | `BC.SharedSubtype.resBorrow_nonloan_source` |
| O4 | `LLBCA.Call.callee_directReorg` |
| O5 | `LLBCA.sharedAdtHead_back` |
| O6 | private `LLBCA.SubtypeSteps.sharedSubtype_true` in RetargetSharedUnique |
| O7 | private `LLBCA.shared_constructorFields` in ConstructorInitial |
| O8 | private `BC.SharedSubtype.accessReady_back` in ConstructorObservation |
| O9 | private `LLBCA.placeEval_shared_subtype_aux` in SharedAccess |
| O10 | private `BC.CurrentObservation.project._unary` in BorrowCurrent |
| O11 | private `BC.LiveInitialLoan.extract._unary` in InitialLoanPath |
| O12 | private `BC.InitialBorrowView.project._unary` in ReservedInitialProjection |

| Current source consumer (generated wrappers noted) | Exact origin set |
| --- | --- |
| `Call.callee_reorg`, `callee_reorg_preserving_source` | O4 |
| `SubtypeTF.normalize_observation`, its `._unary`, `Subtype.normalize_observation` | O2,O5 |
| `Call.exists_subtype_framed` | O6 |
| `SourceConstructorRefines.pullback` | O1,O2,O3,O5,O7,O8,O10,O11,O12 |
| `SourceConstructorRefines.pullback_reserved` and `._unary` | O1 |
| `SourceConstructorRefines.pullback_mutBorrow`, `pullback_resBorrowCurrent` | O2,O5,O8,O10,O12 |
| `SourceConstructorRefines.pullback_tuple`, `pullback_box`, `pullback_shrBorrow` | O2,O5,O8 |
| `SourceConstructorRefines.pullback_legacy` | O2,O3,O5,O7,O8,O10,O11,O12 |
| private `pullback_initial_loans` and `._unary` | O2,O5 |
| `SourceConstructorRefines.pullback_cons` | O2,O5,O7 |
| `LLBCA.SharedSubtypeVT.source_constructor_pullback` | O1,O2,O3,O5,O7,O8,O9,O10,O11,O12 |

The source-consumer inventory records matching paths, lines and source text;
it is not a claim that downstream files were rebuilt. Inherited taint is not
a proof that stronger frozen consumer statements are false.

#### Preservation and persistent evidence

All **51 original theorem interfaces**, including private original lemmas,
are byte-identical. All existing definitions/support blocks in the six
sources are unchanged. The four new lower-level transport lemmas and one
owner-free copy helper are private ordinary theorems, not new contracts or
invariants. No language definitions, namespace maps, code, runtime context,
or original classifier was changed.

Frozen hashes remain **72/73**, with all frozen Lean matching; the sole
acknowledged external mismatch remains staged `doc/Proofs/llbca.typ`.
All 23 protected declarations and the previous external support-block
inventory match their unchanged baselines. The index is byte-identical to
the task-start snapshot. No worker staging, commit, push, review dispatch,
skills, aggregator or reserved-next-batch edit occurred.

No new counterexample was necessary; neither eighteenth Tests file exists,
and no production-to-test import or cycle was introduced. No older embedded
counterexample was migrated. No new direct admission was added; the known
campaign tally remains 32, not a global repository count.

Persistent session `files/` evidence:

- `symbolic-eighteenth-transport-target-build.log`: the sole six-target build.
- `symbolic-eighteenth-transport-{Operand,WeakPreservation,BodyReorgTransport,OrdinaryObservation,RuntimeFraming,SourceConstructorPullback}.log`: individual definitive checks.
- `symbolic-eighteenth-transport-audit.lean` and `symbolic-eighteenth-transport-axioms.log`: the complete loaded-body/type checker and outputs.
- `check_eighteenth_transport.py`, `symbolic-eighteenth-transport-checker.log`, and `symbolic-eighteenth-transport-validation.json`: exact interfaces, source hashes, deltas, timings, module ownership and origin matrix.
- `symbolic-eighteenth-transport-source-consumers.json`: source-reference evidence.
- `symbolic-eighteenth-transport-index-{start,final}.txt` and `symbolic-eighteenth-transport-index-delta.json`: unchanged-index evidence.

**Owner decision still needed:** authorize the literal-interface migration
`{lv : Literal}` to `{lv : BC.Literal.Val}` in `EvalOp.lit_toLLBC`.
The failed original annotation cannot be repaired solely by changing its
proof body. No claim of semantic falsity or rule-change necessity is made.
After authorization, the remaining three `literalValue` inversions and exact
raw-literal witness must be checked in the actual file, then that module
must be added to the exhaustive loaded audit.

The assigned temporary Lean scratch was archived to the session evidence
directory and removed from the repository. The persisted checker can use the
archived audit after this cleanup. Final review remains deferred to the parent.

### Checkpoint 7 — Authorized raw-domain alias disambiguation

**Status at 2026-09-30 22:48 UTC**

The owner's explicit scope clarification supersedes the pending-authorization
classification in checkpoints 1, 5 and 6. Independently re-read
`HEAD:lean/BorrowCheck/LLBCA/Env.lean:19` at commit
`0809dc17b73809e762a23749c89e39d9423709c0`:

```lean
abbrev Literal := BC.Literal.Val
```

Thus the original `EvalOp.lit_toLLBC` binder `{lv : Literal}` quantified over
raw `BC.Literal.Val` definitionally. The approved representation change reused
the unqualified name for the runtime transparency wrapper. Explicitly writing
`{lv : BC.Literal.Val}` restores the exact original mathematical domain;
no premise, conclusion or evaluation rule is strengthened or weakened.
No coercion or local alias is introduced. The preserved-header ledger must
record this exact authorized spelling change rather than claim all 51
headers remain byte-identical.

Only Operand and this report remain production-writable. The other five
source hashes remain pinned to checkpoint 6. Both real literal rules are
handled: opaque `lit` and transparent `literalValue` erase to the same
raw LLBC literal and preserve the supplied environment relation. The fixed
copy/move inversions exclude `literalValue` by the actual operand equality.
No additional WF assumptions, admissions or test fixtures are warranted.

HEAD source evidence was saved as
`symbolic-eighteenth-transport-HEAD-{Env,Operand}.lean` in session `files/`.
The completion index baseline is
`symbolic-eighteenth-transport-completion-index-start.txt`.
**Operand delta:** +4/-2. **File saved to disk:** yes; actual-file checks next.

### Checkpoint 8 — Both literal erasures and fixed-operand inversions close

**Context:** `Operand.lean` / `EvalOp.lit_toLLBC`, `copy_toLLBC`, `move_toLLBC`.

**Status:** actual-file MCP `success: true`, empty diagnostics. The goal
inspection and candidate tactic check confirm the raw literal witness:

```lean
  | lit hop hv hΩ | literalValue hop hv hΩ =>
      cases hop
      subst hv
      subst hΩ
      exact ⟨.lit lv, .lit (by simp [BC.Operand.subst]) rfl rfl, .lit rfl rfl, hEnv⟩
```

Both transparency bits are handled by the actual `ToLLBC.lit` rule;
neither canonical singleton typing nor a symbolic namespace assumption is
substituted for raw-data erasure. Copy and move each have the explicit
`| literalValue hop => cases hop` impossible case.

Next: combined six-target confirmation, three Operand headline axiom checks,
complete six-module loaded audit and final preservation/timing ledger.
**File saved to disk:** yes.

### Checkpoint 9 — Six-target pass and generated-constant accounting

The post-clarification explicit six-target build passed. All three Operand
headlines have standard-only MCP `lean_verify` closures and no warnings.
The expanded audit's actual-file MCP check has no errors.

The persisted completion checker intentionally rejected an initial
three-constant Operand expectation: its actual owning module also contains
eleven generated `BC.Operand.subst` equations/matcher helpers. All fourteen
constants are standard-only. The exhaustive inventory now names those
eleven generated declarations explicitly rather than dropping them by name.
The resulting six-module aggregate is **148/167 standard-only**, not
137/156. The exact existing 19-root inherited origin matrix is unchanged.
Final preservation and timing checks continue with that corrected inventory.

### Checkpoint 10 — Completed six-root handoff

**Status at 2026-09-30 22:53 UTC**

**Outcome:** the complete six-target build now passes. Operand actual-file
MCP diagnostics are empty; all three `EvalOp.{lit,copy,move}_toLLBC`
headlines are standard-only. Both real literal evaluation rules erase to the
same raw value and preserve the exact supplied environment relation, without
WF assumptions. The fixed-copy/move literalValue cases are excluded using
their operand-constructor equalities.

| Module | Batch delta | Standard-only / owned | Wall s | User s | System s |
| --- | ---: | ---: | ---: | ---: | ---: |
| Operand | +4/-2 | 14/14 | 2.935 | 0.753 | 1.250 |
| WeakPreservation | +33/-9 | 17/17 | 3.004 | 1.154 | 1.209 |
| BodyReorgTransport | +135/-0 | 8/10 | 2.919 | 0.901 | 1.200 |
| OrdinaryObservation | +8/-2 | 3/6 | 3.156 | 1.073 | 1.195 |
| RuntimeFraming | +5/-0 | 87/88 | 3.942 | 2.049 | 1.220 |
| SourceConstructorPullback | +2/-1 | 19/32 | 3.502 | 2.142 | 1.313 |

The five completed sources were read-only throughout completion; their
hashes exactly match checkpoint 6, so their existing timings remain
applicable. Combined production delta: **+187/-14**.
The final exhaustive six-module loaded-body/type audit took **25.787s wall,
23.412s user, 1.359s system**. It includes all private/generated constants,
rejects missing/unloaded tainted bodies and unidentified origins, and finds
the exact same 19 inherited-tainted roots and origin sets as checkpoint 6.
Operand contributes three public theorems and eleven generated equations/
matcher helpers, all standard-only. No new admission or counterexample
module was introduced.

**Preservation ledger:** 50 original theorem headers are byte-identical;
one has the explicitly authorized spelling migration
`{lv : Literal}` → `{lv : BC.Literal.Val}`. The remaining header text is
byte-identical, and HEAD's `abbrev Literal := BC.Literal.Val` independently
verifies preservation of its original mathematical domain. Thus all 51
original interfaces retain their mathematical meaning; the final checker
does not incorrectly assert 51 byte-identical headers.

All existing support definitions, protected 23 declarations and external
support blocks remain unchanged. Frozen source hashes still match **72/73**,
with only the acknowledged external staged reference mismatch and all frozen
Lean matching. Completion index is unchanged. No rule, invariant, evaluation
constructor, additional premise, namespace map, runtime context, code,
classifier, skill, aggregator or reserved-next-batch source was changed.
No staging, commit, push, nested agent, reviewer or global build was run.

The post-clarification combined target log is
`symbolic-eighteenth-transport-completion-target-build.log`; it supersedes the
earlier failed six-target result rather than erasing that history.
The completion evidence prefix is `symbolic-eighteenth-transport-completion`:

- `-Operand.log`: definitive Operand timing/check.
- `-audit.lean`, `-axioms.log`: complete six-owning-module audit and outputs.
- `-validation.json`, `-checker.log`, plus
  `check_eighteenth_transport_completion.py`: exact spelling migration,
  original alias evidence, generated-constant inventory, preserved five-source
  hashes, complete origins, timings and index evidence.
- `-source-consumers.json`: literal/copy/move source-use inventory, supplementing
  the earlier full origin/consumer ledger; not a downstream validation claim.
- `-index-{start,final}.txt`: unchanged completion index snapshots.

The assigned scratch is archived in the completion evidence and removed
from the repository. Neither optional counterexample module was needed.
The batch stops here for the parent's full-build/staging/final-review sequence;
no reserved next root or easy-sorry campaign work has begun.
