# Fifteenth-checkpoint frontier repair

**Status at 2026-09-30 18:45 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly the nine
assigned source files, this report and optional SymbolicBuildFifteenthScratch.
All original interfaces, rules and invariants/support contracts remain frozen.
No staging, global build, nested writer/reviewer or broad sorry campaign.

### Checkpoint 0 — Saved baseline and first five complete contracts inspected

All nine task-start sources and the full index are persisted in
symbolic-fifteenth-source-start.json and symbolic-fifteenth-index-start.txt.
Supervisor log: symbolic-full-build-checkpoint-fifteen.log.
The first five smaller files have been read completely and actual MCP
reproduces1/2/4/21/4 errors in NonOpaqueWrite/Copy/CleanupProvenance/
ActivationEndpoint/BodyEnding respectively. Initial source deltas0/0.

NonOpaqueWrite and cleanup inversions have fixed opaque/leaf heads.
activationEndpoint is a frozen head observer; symbolic and conditional
headers yield none, not the payload's owner. Its new cases must preserve
that exact definition. BodyEnding's BC predicates and actual BC ending
relation recurse through both alternatives.

The actual Copy.ifThenElse signature was inspected: it contains a real
payload Copy and a separate BC Copy on the alternative. LLBC conversion
erases the conditional header/annotation; only the actual payload Copy is
needed for the concrete copy witness. Symbolic copy preserves the same raw
literal after erasure. No source-place traversal is added. **Saved:** yes.

### Checkpoint 1 — First five roots converge

NonOpaqueWrite, Copy, CleanupProvenance, ActivationEndpoint and BodyEnding
now each have complete actual-file MCP success:true with empty diagnostics.
No new admission or support-definition/interface change.

The real conditional Copy case retains the LLBC copy witness from the actual
payload and rebuilds only the conversion relation:

```lean
| ifThenElse hv hv' hi ho ih =>
    intro hD w hw he
    subst hv; subst hv'
    obtain ⟨w', hc, ht⟩ := ih hD hw.1 (ToLLBC.cases_iff.mp he)
    exact ⟨w', hc, .ifThenElse rfl ht⟩
```

The separate alternative BC.Copy is erased, not turned into a runtime copy.
BC ending substitution uses `.ifThenElse rfl rfl (ihl ha.1) (ihr ha.2)`;
both original branch arity proofs and the exact total substitution remain.
ActivationEndpoint's new headers have none as their original head endpoint,
so direct constructor equations close the ID and inversion cases. Cleanup
retains real read/write paths and full original framing hypotheses.

All five sources are saved. Remaining four roots: WeakValues, InitialSupport,
ConstructorObservation and Moveable; their full contracts and actual
diagnostics are next. No final build/timing/audit has run yet.

### Checkpoint 2 — WeakValues and InitialSupport converge

Both complete files now have MCP success:true with empty diagnostics.
InitialSupport transports the frozen/valid predicates through both BC
conditional alternatives without changing their definitions.

WeakValues' literal rule now consumes its actual BC.SharedSubtype premise
and applies `toCompat`; singleton widening is not replaced by equality.
Symbolic elimination/subtyping reuse the literal induction hypothesis after
explicitly unfolding Value.toBC. Conditional preservation uses source weak
WF, both actual/alternative compatibility derivations and BC.Compat.ofShape;
conditional elimination builds the two-branch Compat witness directly in
the bit-selected order.

Copy.weak_preserves_value must also preserve the copied alternative's WF and
shape. The existing private bcCopy_wf_shape in Operand.lean already proves
exactly this, including symbolic/conditional cases. It is reused through
`import all` / `open private`, not duplicated or strengthened. The older
BodyCapabilities.copy_wellFormed source is still missing these cases and was
not imported as a shortcut. No source outside ownership was edited.

Seven roots are saved and elaborate; no new admission or theorem/support
definition change. Remaining: complete inspection and repair of
ConstructorObservation and Moveable, then final nine-target validation.

### Checkpoint 3 — ConstructorObservation's unique-head obstruction evidenced

ConstructorObservation has been read completely. Fixed-source child/entry/
reserved-view cases and all new value cases are repaired without changing
ConstructorHead, reservedViewBase, reservedEntryChild, activatedChild,
accessReady, accessHead or AccessHeadForm.

The private SharedSubtype.accessReady_back is genuinely false under its
original premises. Before retaining any admission, the new private
accessReady_conditional_counterexample proves, for arbitrary D/Δ/Γ:

```lean
∃ source target kind, SharedSubtype D Δ Γ source target ∧
  accessReady kind Γ target ∧ ¬ accessReady kind Γ source
```

Its actual source is a conditional of two empty tuples; target is the empty
tuple and kind=1. SharedSubtype.ifThenElseElim uses two real reflexive branch
proofs. Target readiness is reflexivity; source readiness reduces to False.
MCP confirms only propext/Classical.choice/Quot.sound, before the precise TODO
admission on the ifThenElseElim case. The private declaration's source alias
must be passed to lean_verify; its printed internal numeric-name form is not
valid unquoted Lean syntax. The scanner's `opaque` hit is existing prose.

No stronger source-view consumer is being called false solely from inherited
taint. Their exact new-origin impact will be audited. No observer or
support-contract change is made to hide the mismatch. **Saved:** yes.
Remaining work is the large Moveable source, then all final evidence.

### Checkpoint 4 — Moveable fully inspected; guard contracts kept distinct

The entire2249-line Moveable file is now read; actual MCP reproduces41
diagnostics including the incomplete moveShape match. Its public aliases and
CutFacts/MutableEnv contracts have been inspected, not treated as disposable
helpers.

Only moveShape's previously unmatched new syntax is to be completed under the
authorized faithful auxiliary-completion scope: symbolic data has literal
move shape; a conditional has exactly its actual payload's move shape.
All old equations remain unchanged. This representation feeds frozen
CutFacts, so its new cases must be justified by actual LLBC move witnesses
and erased physical paths, not merely by restating those equations.
No field or conjunct of CutFacts/Facts/Mutable/MutableEnv is changed.
The already-total wrapperSafe and Copied definitions retain their existing
default cases.

Important actual-rule inspection: Moveable.deadMutBorrow already requires
moveability of each present payload. Thus a proposed counterexample using a
dead wrapper around an ordinary mutable loan does NOT satisfy the original
premises and is rejected. Use the genuine payload induction hypotheses to
prove a stronger transfer core that needs no wrapperSafe premise, then retain
the original guarded theorem interface as a wrapper. Do not strengthen
wrapperSafe at conditionals to fit the old proof.

Copied, in contrast, currently rejects symbols/conditionals by its frozen
default. Copy.symbolic genuinely produces a symbolic result. Prove the
complete copied_of_copy counterexample before retaining any admission;
keep that classification unchanged rather than silently broadening it.
**Saved:** yes. No Moveable source edits or new Moveable admissions yet.

### Checkpoint 5 — Real move transfer restored without strengthening guards

Moveable's prefix through the entire transfer construction is error-free.
Both new moveShape cases now have actual LLBC move witnesses in
shape_moveable_bounded: symbolic erases to a literal; conditional traversal
extends the real source physical Read by `[ifThenElse]` while the LLBC
extension is `[]`, then recurses on the smaller actual payload. This is
operational evidence for the auxiliary completion, not a new source-place
projection. All old moveShape equations are retained.

The new private moveable_transfer_core proves the original concrete transfer
conclusion without any wrapperSafe premise. It uses actual Moveable payload
induction hypotheses for conditional/dead-borrow/bottom cases, and the
original actual cut/write/endpoint witnesses for cyclic loans.
The original moveable_transfer statement is restored byte-for-byte as a
guarded wrapper around that stronger core. No existing theorem assumption
was dropped and wrapperSafe, CutFacts, Mutable and MutableEnv are unchanged.
MCP separately verifies moveable_transfer_core and shape_moveable_bounded
use only propext/Classical.choice/Quot.sound.

Remaining suffix repairs concern the unchanged Copied classification and
read/copy origins. Two complete symbolic/conditional copied_of_copy
counterexamples are now saved before any Moveable-file admission; next check
their actual-file axiom closures, then retain only the precise false cases.

### Checkpoint 6 — Copied counterexamples verified before precise admission

Both copied_of_copy_symbolic_counterexample and
copied_of_copy_conditional_counterexample are verified by actual-file MCP
axiom checks with only propext/Classical.choice/Quot.sound and no warnings.
For arbitrary D/Δ/Γ each gives `∃ v, Copy D Δ Γ v v ∧ ¬ Copied v`.
The symbolic witness uses Copy.symbolic; the conditional witness uses a real
payload Copy.lit plus a real BC.Copy.lit for its alternative. No WF hypothesis
exists in the original copied_of_copy statement, and no premise is omitted.

Copied is well-founded/opaque enough that `change ¬ False` does not unfold
its equation; `simp [Copied]` establishes the exact negative result.
Only after these checks, one precise TODO-backed admission was added to the
two new named cases of copied_of_copy. Copied itself remains byte-identical.
Actual copied shared-borrow origins were proved separately by the real
conditional child read and source Copy induction, not via that classifier.

Together with accessReady_back, this batch has two evidenced new direct
obligations (26→28 for the repaired campaign, not a global repository count).
All source edits are saved. Next verify the complete last file, then run the
single final nine-target build, timings and exhaustive loaded audit.

### Checkpoint 7 — All nine compile dispositions converge

Moveable's complete actual-file diagnostics now return success:true with only
the intentional copied_of_copy admission warning. ConstructorObservation
likewise has only its intentional accessReady_back warning; the other seven
files have empty diagnostics. No temporary sorry or actionable linter warning.

The source/runtime rules, all original interfaces and already-total support
guards are retained. The only auxiliary-definition delta is moveShape's two
previously missing new-constructor equations, justified by the checked
operational shape_moveable_bounded proof. The original moveable_transfer
interface remains unchanged around the stronger standard-only core.
All nine sources are saved. Final build/timing/audit phase starts now.

### Checkpoint 8 — Final nine-target build and timings pass

The single final nine-target build succeeded:10.82s wall/21.40s user/9.57s
system. Complete-file timings and source deltas:

| File | Wall | User | System | LoC +/− |
| --- | ---: | ---: | ---: | ---: |
| NonOpaqueWrite | 3.72s | 0.77s | 1.47s | +1/-0 |
| LLBC Copy | 3.04s | 0.78s | 1.32s | +11/-0 |
| CleanupProvenance | 3.05s | 0.90s | 1.28s | +3/-0 |
| ActivationEndpoint | 3.08s | 1.35s | 1.33s | +11/-0 |
| BodyEnding | 3.03s | 0.83s | 1.26s | +15/-0 |
| LLBC WeakValues | 3.41s | 1.16s | 1.36s | +65/-1 |
| ConstructorObservation | 3.77s | 4.73s | 1.55s | +58/-8 |
| InitialSupport | 3.09s | 0.81s | 1.34s | +8/-0 |
| LLBC Moveable | 8.03s | 10.83s | 1.64s | +147/-45 |

All whole files are below60s. Only the two documented admissions warn.
Initial exact-owning-module enumeration is603/622 standard-only, but direct
origin recovery is not yet complete: the checker rejects an unloaded
Env.ReorgInvariant.preserve_simple body. Load actual preservation bodies
before accepting the final audit. Build/timing/initial-audit logs are
persisted under symbolic-fifteenth-*. **Saved:** yes.

### Checkpoint 9 — Exhaustive loaded audit passes

All622 exact-owning-module constants, including private/generated companions,
are audited: **603 standard-only**,19 tainted. There are **two new direct**
roots, **five new indirect** owned consumers and **12 inherited-only** roots.
No missing/unloaded body or unidentified origin was accepted.

The new accessReady_back origin affects the four BC source-view theorems
(box_source_view, tuple_source_view, mutBorrow_source_view,
shrBorrow_source_view) and constructor_resBorrow_dead. The independent
counterexample remains standard-only. Other ConstructorObservation taint
comes from the existing preserves_accessFields/sharedAdtHead_back roots.

In Moveable, **366/367 constants are standard-only**: copied_of_copy is the
only tainted constant. Both of its counterexamples, the stronger real transfer
core, original guarded transfer, bounded shape transfer, actual copied-borrow
origins and all frozen guard/classification consequences are independently
standard-only. The false Copied-output classification is not used to certify
the real LLBC move transfer.

CleanupProvenance's simpleReorgEnd_var_frozen and simpleEndRun_framed retain
the existing RootEndTransform.wellFormed, sharedSubtype_true and
SharedSubtypeVT.subtype_structural origins. No stronger cleanup result is
called false merely from this inherited taint.

NonOpaqueWrite3/3, LLBC Copy3/3, ActivationEndpoint39/39, BodyEnding5/5,
LLBC WeakValues8/8 and InitialSupport8/8 are wholly standard-only.
Loaded per-root body/type traces are retained in the successful audit log;
the initial and load1/load2 rejected-loading logs remain as evidence.
**Saved:** yes. Remaining: source/interface/index checks, exact consumers,
final report and scratch cleanup.

### Checkpoint 10 — Preserved interfaces, explicit auxiliary ledger and handoff

All162 original theorem headers match task-start and HEAD exactly:
NonOpaqueWrite3, Copy3, CleanupProvenance12, ActivationEndpoint13,
BodyEnding5, WeakValues6, ConstructorObservation33, InitialSupport8,
Moveable79. The original moveable_transfer header is unchanged; its old proof
was factored into a genuinely stronger new core, not substituted for the old
contract. Four new theorems are the three complete counterexamples and that
stronger private core.

**Definition/support ledger.** Of19 original owned support definitions,
18 are byte-identical. The one explicit auxiliary completion is:

```lean
moveShape D Δ Γ (.symbolic s lv) = True
moveShape D Δ Γ (.ifThenElse s b child other) = moveShape D Δ Γ child
```

These were formerly unmatched syntax, not replacements of existing true/false
cases. Removing exactly these two added equations reproduces the original
moveShape block byte-for-byte. Their operational certificate is the
standard-only shape_moveable_bounded proof, with genuine LLBC.Moveable
witnesses and erased actual-child physical paths. In particular wrapperSafe,
CutFacts/Facts, Mutable, MutableEnv, Copied and all seven ConstructorObservation
observer definitions are unchanged; no hidden safety conjunct was inserted.
The checker explicitly records this exception instead of claiming every
support block is byte-identical.

All25 original blocks in the seven additional support files, all23 protected
declarations and all frozen Lean files match. The frozen-file manifest remains
**72/73**, solely the acknowledged external staged doc/Proofs/llbca.typ mismatch:

- Expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c.
- Observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd.

No rebaseline/revert. Seventeen entries were externally staged during this
batch (the nine current sources plus eight preceding-frontier sources).
Both full index snapshots and exact before/after blobs are retained.
No worker staging, commit, push or index restoration was issued.

**New-origin source impact.** MCP symbol references show:

- Private accessReady_back directly feeds box_source_view:949,
  tuple_source_view:962, mutBorrow_source_view:977, shrBorrow_source_view:1003
  and constructor_resBorrow_dead:1085 in ConstructorObservation.lean.
- Those five reach SourceConstructorPullback, SharedAccessPreparation,
  ConstructorPullback, OrdinaryConstructorRefinement and the two existing
  reserved-blocker test modules. All exact lines and enclosing declarations
  are recorded in symbolic-fifteenth-semantic-consumers.json.
- copied_of_copy reaches Context.copy in
  LLBC/Proofs/Sim/OperandPreservation.lean:1308 and Env.WeakWellFormed.copy in
  LLBC/Proofs/Sim/WeakPreservation.lean:429.

No stronger consumer is declared false merely from these dependencies.
Consumers outside the nine owned targets were not revalidated.

**Clean operational headlines.** Copy.toLLBC reaches weak_evalOp_code_transfer
at LLBC/Proofs/Sim/CodeOperands.lean:85, weak_evalOp_transfer at
LLBC/Proofs/Sim/Operands.lean:718 and the owned SimInv.copy_toLLBC at Copy.lean:127.
OperandSafety.moveable reaches move_transfer at LLBC/Proofs/Sim/Operands.lean:447.
Both headlines and SharedSubtypeVT.toBC_compat_weak have separate standard-only
MCP axiom checks, as do the three counterexamples and both move-transfer cores.
The real move/copy guarantees are not being derived from the refuted Copied
classification.

**Disposition of what was fixable now.** Genuine operation/provenance proofs,
the stronger move-transfer core, literal widening and faithful missing
auxiliary equations were repaired without changing frozen contracts.
The two remaining direct blockers have complete formal counterexamples to
their current contracts; changing the protected observer/classifier meanings
or theorem statements remains an owner decision. No broad post-staging
sorry campaign has been started.

**Persistent evidence:** symbolic-fifteenth-source-start.json;
symbolic-fifteenth-index-start.txt/-final.txt/-delta.json;
symbolic-fifteenth-build.log, -timing.log, -audit.lean, -axioms.log,
-audit-summary.json and all rejected initial/load1/load2 audit logs;
symbolic-fifteenth-preservation.py/.log/.json;
symbolic-fifteenth-mcp-references.json/-mcp-verification.json,
-semantic-consumers.json/-source-consumers.json;
symbolic-fifteenth-moveable.diff/-other-roots.diff.
The checker was copied before removal of the assigned scratch.

**Final bounded outcome:** nine targets compile,603/622 standard-only,
two counterexample-backed new direct admissions, five owned new-origin
indirect consumers and12 inherited-only constants. All whole files below60s
wall with CPU recorded. Source/report saved; scratch removed. No global
build, next frontier, skills/aggregator edits, nested writer, reviewer,
staging or broad sorry campaign. Parent owns whole-build validation,
the staging checkpoint, subsequent easiest-first work and final review.
