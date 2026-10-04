# Nineteenth proof frontier

**Primitive follow-up at 2026-10-01 00:54 UTC:** the original nonlegacy
coherent refinement guarantee is **independently refuted**, already by one
live reserved-current step. Every original premise and negation of the entire
conclusion are proved in dedicated tests. Production now compiles with one
precise evidenced admission; tests are **68/68 standard-only**, production
**60/65 standard-only**. Checkpoints 12–14 supersede the earlier unproved
classification. Step is untouched and remains separately parent-owned.

**Narrow follow-up at 2026-10-01 00:23 UTC:** restricted conditional shared
decomposition is proved standard-only, and the legacy conditional-refinement
case is discharged. Only the **nonlegacy, whole-source-coherent** case remains
open. Six new auxiliary theorems are independently checked; the production
module is still uncompiled and no new admission/refutation is claimed.

**Handoff at 2026-09-30 23:42 UTC: six roots compile; two remain unproved.**
Compiled-module audit: **601/605 standard-only**, four inherited-tainted
reflection consumers, no new admissions. Step's exact identity cases and
ordinary refinement's conditional elimination remain open, not refuted.
This is not a complete eight-root pass.

**Status at 2026-09-30 23:19 UTC**

Sole worker `cea717ae-8c5d-4355-a75c-5f3120caf527`, eight assigned production
roots only. No global build, staging, nested agents, reviewer, next frontier
or broad admission cleanup. Existing formal rules, maintained invariants and
top-level theorem statements remain frozen. Faithful missing-domain private
auxiliary completions are authorized with exact old-equation preservation
and substantive producer/consumer validation. Counterexamples, if necessary,
must be in the dedicated nineteenth Tests files.

### Checkpoint 1 — Eight-source baseline and scope

Saved all eight original sources/hashes to session
`files/symbolic-nineteenth-source-start.json` and index to
`symbolic-nineteenth-index-start.txt`. Baseline full-build errors are in
`symbolic-full-build-checkpoint-nineteen.log`; its WeakReorganization
100-error cap is not treated as exhaustive.

Complete Step, MetadataFraming and BodyCapabilities contracts have been read.
Step's original conclusion requires an actual reorganization, full final
invariant and exact identity-map `toBC` conversion. An evolving-namespace
witness is not substituted for that protected conclusion. A missing case or
failed candidate is not evidence that the whole existential is false.

Initial deltas: all eight production files +0/-0. No source edits or new
admissions. Next: actual-file diagnostics and top-down bounded proof groups.

### Checkpoint 2 — Metadata, weak operands and capabilities converge

MetadataFraming, WeakOperands and BodyCapabilities each have complete
actual-file MCP `success: true`, empty diagnostics. Their complete sources
and contracts were read before editing.

Metadata identity ending retains symbolic values and recursively ends both
runtime payload and BC alternative, with the existing actual-ending witness
still establishing runtime ADT shape. Weak operand preservation handles
both real literal evaluation choices, retaining all held/environment
guarantees and the raw wrapper distinction.

BC capability substitution handles both conditional branches. The original
public `copy_wellFormed` hypothesis/conclusion remains byte-identical.
A new private `copy_wellFormed_compat` proves the existing WF result together
with actual source/result compatibility, under exactly the original local
WF premise and no new declaration-WF assumption. Both branch compatibilities
reconstruct the conditional target's required cross-branch compatibility.
The public theorem is a projection of that stronger auxiliary proof, not a
weakened contract or changed structural predicate.

Step's initial AllFrozen monotonicity now covers both new heads; its three
new operational reorganization cases remain pending, without admissions.
Files saved to disk: yes. Next: refinement preservation and reflection.

### Checkpoint 3 — Derived cyclic-base classifier and source reflection

RefinementPreservation and SourceConstructorReflection now have full
actual-file MCP `success: true`, empty diagnostics.

`Value.CyclicBaseShape` is the existing derived all-physical-reads shape
property, explicitly not a SimInv conjunct. Its missing equations are
faithfully completed by symbolic-True and conditional actual-payload
recursion, preserving every old equation. New `iff_reads` characterizes
the completed predicate exactly using the unchanged `read`/`of_reads`
producers; WF, weak WF, write and subtype consumers retain their statements.

Source reflection does not broaden frozen `CurrentRefinementOpaque`.
A private shape-recursion lemma proves that the existing
`SourceConstructorRefines` relation fixes symbolic/conditional source heads.
The new cases therefore use the existing snapshot source bound at the
unchanged endpoint, without inventing an observed physical constructor.
The literal case unfolds the transparency wrapper's canonical type rather
than splitting the old raw enum. Existing snapshot-bound taint is not
claimed clean; the final audit will retain its actual origin closure.

An inline match in the new lemma's hypothesis picked up proof-dependent
match parameters during the shape recursor. Replacing that hypothesis by
the explicit disjunction of the two constructor shapes avoids the compiler
artifact without any definition or invariant change. File saved: yes.

### Checkpoint 4 — Fresh shared-loan bookkeeping completes below the error cap

WeakReorganization's complete 1316-line source and contracts have been read.
The full actual-file MCP check now returns `success: true`, empty
diagnostics; no error/resource cap was changed.

The existing auxiliary `FreshShared.erase` now leaves symbolic raw payloads
unchanged and recursively erases only the conditional's actual payload,
preserving guard, bit and BC alternative. All old equations are unchanged.
The existing substantive `erase_fresh`, `erase_written`, `read_erase`,
`childAt_erase`, `read_lift`, `erase_shape`, place lifting/erasure, identifier
uniqueness and `weak_insert` proofs validate that completion with unchanged
public hypotheses. Explicit conditional physical edges are transported or
excluded as appropriate; no source-place conditional rule is introduced.
The fresh shared-loan edge alone may disappear under `erasePath`.

Files saved: yes. Six roots have full positive MCP checks. Ordinary constructor
refinement and the old identity reorganization step remain to be investigated.

### Checkpoint 5 — Ordinary refinement reduced to the genuine conditional-elimination obligation

All OrdinaryConstructorRefinement contracts have been read. Fixed-source
constructor inversions now exclude all new impossible constructors.
`reverse_subtype`'s symbolic/conditional source cases are ruled out by the
clean `SourceConstructorRefines.sourceDepth_of_ne` conclusion, not by a
shared-subtyping physical-head oracle.

A new private `sourceDepth_none_of_literal_shape` proves directly by value
induction that a locally WF scalar-layout type has no refinable source depth.
Reserved-loan future/current layout agreement is derived from its actual
WF compatibility fields. This closes the symbolic-left case without using
the tainted general shared-source-depth reflection theorem.

**Unproved, not refuted:** `SourceConstructorRefines.refine_subtype`'s
conditional elimination case. Actual-file MCP has one error item containing
the two exact residual obligations:

```text
h₀ : SubtypeTF D Δ Γ Α τ₀ base
h₁ : SubtypeTF D Δ Γ Α τ₁ base
hw : (Value.ifThenElse s τ₀ τ₁).WellFormed D Δ
hl : (Value.ifThenElse s τ₀ τ₁).AllValidLifetimes Γ
hlb : base.AllValidLifetimes Γ
hcf : SourceConstructorRefines D Γ base target
hs : SharedSubtype D Δ Γ (Value.ifThenElse s τ₀ τ₁) target
hg : ConstructorRefines D base target ∨
     AccessCoherent D Δ Γ (Value.ifThenElse s τ₀ τ₁)
he : target ≠ base
⊢ Subtype D Δ Γ Α τ₀ target
⊢ Subtype D Δ Γ Α τ₁ target
```

Naive recursion needs branchwise target shared views and suitable branch
guards, not merely the whole conditional view. The frozen `AccessCoherent`
definition forbids a specific live reserved-loan/empty-future observation;
it is not a physical-head predicate and cannot simply be inverted as if
it supplied branchwise coherence. No generic false observer lemma was used
to fabricate a head/path or contradict this source. A full-premise
counterexample to the existing conclusion has not been established.
The explicit branch decomposition remains unclosed, with a precise TODO,
not a `sorry` or weakened statement. File saved: yes.

### Checkpoint 6 — Old identity-map reorganization cases remain unproved

**Status at 2026-09-30 23:34 UTC**

Step's structural AllFrozen repair closes. The three new cases of
`reorganization_step_sim` retain their original full existential goal:

```text
hinv : Env.SimInvariant D Δ Γ [] Ω
hD : D.WellFormed
⊢ ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r'
```

FreshSymbolic supplies exactly visible freshness
`s ∉ Ω.toBC.symbols`, an actual BC mutable literal access and its symbolic
write. The actual reviewed `freshSymbolic_simWithSymbols` conclusion was
re-read: it ends under an existential injective result map. Source identity
does not make that result map identity, so it does not discharge the goal.
No stronger all-internal-symbol freshness assumption has been introduced.

The conditional cases retain their true/false singleton flag access, mutable
target access, compatibility, alternative validity/WF and corresponding BC
write. The existing `conditional_flag_reflection_counterexample` negates
only one exact source flag-place reflection; its statement does not negate
the entire reorganization existential. It therefore cannot justify a new
admission here. Neither a general exact-endpoint realization nor a complete
standard-only refutation of the whole result has been established.

These are **three unproved cases**, not declared false theorems. Explicit
TODOs preserve the missing operational/invariant/conversion obligations;
no admission, renamed namespace contract, altered context/code, hypothesis
or conclusion was substituted. All eight files have been examined and have
concrete outcomes: six full positive MCP checks, two incomplete files.

Current deltas: MetadataFraming +6/-0; WeakOperands +3/-3;
RefinementPreservation +37/-0; Step +17/-1;
SourceConstructorReflection +34/-3; WeakReorganization +61/-15;
OrdinaryConstructorRefinement +60/-0; BodyCapabilities +45/-10.
Next: the single explicit eight-target confirmation and exact loaded audit
of the six compiling modules; failed elaboration will not be counted clean.

### Checkpoint 7 — Eight outcomes, timing, preservation and loaded audit

**Status at 2026-09-30 23:42 UTC**

The one explicit eight-production-target build compiled all six MCP-positive
roots and failed only Step and OrdinaryConstructorRefinement. Definitive
per-file checks reproduce Step's three error items and ordinary refinement's
one error item containing two branch goals. Neither module has a new
admission; neither is represented as compiled or axiom-clean.

| Module | Outcome | Batch delta | Wall s | User s | System s | Standard-only / owned |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| MetadataFraming | compiled | +6/-0 | 2.988 | 0.849 | 1.245 | 11/11 |
| WeakOperands | compiled | +3/-3 | 3.895 | 1.989 | 1.562 | 40/40 |
| RefinementPreservation | compiled | +37/-0 | 5.423 | 3.055 | 1.602 | 85/85 |
| Step | three unproved cases | +17/-1 | 3.353 | 0.912 | 1.415 | excluded |
| SourceConstructorReflection | compiled | +34/-3 | 6.002 | 3.626 | 1.531 | 30/34 |
| WeakReorganization | compiled | +61/-15 | 6.479 | 10.531 | 1.825 | 425/425 |
| OrdinaryConstructorRefinement | two unproved branch goals | +60/-0 | 7.266 | 5.718 | 1.554 | excluded |
| BodyCapabilities | compiled | +45/-10 | 3.331 | 0.903 | 1.441 | 10/10 |

Every whole-file wall and user+system CPU total is below 60s. The audit
itself took 28.337s wall, 25.326s user and 1.891s system.

The exact six-owning-module inventory includes all private/generated
constants. All 601 clean closures use only `propext`, `Classical.choice`,
`Quot.sound`. The four nonstandard closures are in SourceConstructorReflection.
The checker's body-plus-type traversal initially rejected unloaded
`SharedSubtype.preserves_accessFields`; explicit `import all` of AccessPullback
and SharedAccess loaded the required bodies. The completed checker rejects
missing entries, unloaded tainted bodies, zero ownership, unidentified origins
and any deviation from the exact matrix below.

#### Clean headlines

`metadata_ending_pushCallFrame`, `EvalOp.weak_preserves`,
`Value.CyclicBaseShape.iff_reads`, `Subtype.cyclicBaseShape`,
`FreshShared.weak_insert`, `FreshShared.erase_written`, `moveable_subst`,
`callee_copy_subst` and `copy_wellFormed` are standard-only.
The new private `source_refines_symbolic_or_conditional_eq` is independently
standard-only. MCP `lean_verify` confirmed weak insertion, cyclic-base
characterization and public copy WF; it correctly reported inherited
`sorryAx` for `Value.source_constructor_reflection`.

#### Exact inherited origin matrix

| Key | Direct origin |
| --- | --- |
| O1 | `BC.SharedSubtype.live_reserved_source` |
| O2 | `BC.SharedSubtype.preserves_accessFields` |
| O3 | `BC.SharedSubtype.resBorrow_nonloan_source` |
| O4 | `BC.SubtypeTF.borrowCurrent` |
| O5 | `LLBCA.Value.cyclicSnapshot_repr_of_wellFormed._unary` |
| O6 | `LLBCA.sharedAdtHead_back` |
| O7 | private `LLBCA.shared_constructorFields` in ConstructorInitial |
| O8 | private `BC.SharedSubtype.accessReady_back` in ConstructorObservation |
| O9 | private `LLBCA.placeEval_shared_subtype_aux` in SharedAccess |
| O10 | private `BC.CurrentObservation.project._unary` in BorrowCurrent |
| O11 | private `BC.LiveInitialLoan.extract._unary` in InitialLoanPath |
| O12 | private `BC.InitialBorrowView.project._unary` in ReservedInitialProjection |

Private `snapshot_source_bound` uses O2,O3,O4,O5,O6,O7,O10,O11,O12.
Private `source_constructor_reflection_exact`, generated
`Value.source_constructor_reflection._mutual`, and public
`Value.source_constructor_reflection` each use all O1–O12.
The JSON/checker stores and checks the full internal names, not only these
abbreviations. These are existing imported roots; no new direct origin was
added. No claim of consumer falsity follows from this taint.

#### Exact semantic and preservation ledger

All **104 original theorem headers are byte-identical**. All old definition
equations remain unchanged. The only auxiliary definition completions are:

```lean
-- Value.CyclicBaseShape
  | .symbolic _ _ => True
  | .ifThenElse _ _ v _ => v.CyclicBaseShape

-- FreshShared.erase
  | .symbolic _ _ => v
  | .ifThenElse s b v τ => .ifThenElse s b (erase ℓ v) τ
```

Removing those exact additions reproduces both original definition blocks
byte-for-byte. The former is characterized by all physical CML reads and
derived from existing WF hypotheses, not added to any invariant; the latter
is actual fresh-shared-loan bookkeeping with unchanged real insertion,
read/write, path and weak-environment consumers. All other definitions,
including maintained invariants, are unchanged.

Four new ordinary lemma declarations are accounted for: the cyclic-base
iff characterization, private copy-WF/compatibility helper, private
symbolic/conditional refinement-head fixedness lemma, and private
scalar-layout source-depth lemma. The last resides in an uncompiled module
and is not included in the six-module loaded audit. No original theorem was
renamed or its premise/conclusion weakened.

All 23 protected declarations and the prior external invariant/support
blocks match. Frozen hashes remain **72/73**, all frozen Lean matches, and
the only mismatch is the previously acknowledged external staged reference.
The index is unchanged. No error/resource-cap adjustment, global build,
stage/commit/push, nested agent/reviewer, skill/aggregator change, next batch
or easy-sorry campaign occurred.

The source-consumer inventory records, among others,
`FreshShared.weak_insert` at LLBC `Sim/Blockers.lean:32`.
Source uses and currently unproved consumers are evidence only, not a
downstream-build claim.

Persistent session `files/` evidence prefix: `symbolic-nineteenth`.

- `-source-start.json`, `-index-{start,final}.txt`: source/index baselines.
- `-target-build.log`: the sole explicit eight-target build.
- `-{MetadataFraming,WeakOperands,RefinementPreservation,Step,SourceConstructorReflection,WeakReorganization,OrdinaryConstructorRefinement,BodyCapabilities}.log`: complete definitive diagnostics and measured checks.
- `-audit.lean`, `-axioms.log`: exact compiled ownership and loaded origins.
- `-validation.json`, `-checker.log`, `check_nineteenth.py`: exact interfaces,
  equation deltas, ownership/axiom matrix, timings and preservation assertions.
- `-source-consumers.json`: source references for clean, inherited-tainted
  and currently unproved interfaces.

The assigned scratch is archived and removed. Neither dedicated Tests file
was created because no new full-premise counterexample was established.
The known direct campaign admission tally is unchanged; it is not a global
repository count. Stopped after the eight outcomes and audit/cleanup.

### Checkpoint 8 — Narrow conditional-refinement follow-up

**Status at 2026-09-30 23:46 UTC**

Ownership is reduced to OrdinaryConstructorRefinement, this report, assigned
scratch and the optional dedicated LLBCA test file. Step and the six compiled
roots are read-only. Saved the current ordinary source and index as
`symbolic-nineteenth-ordinary-followup-{start.json,index-start.txt}`.

Re-read the actual shared-subtyping constructors, SourceConstructorRefines'
live reserved-current/future rules, AccessCoherent's forbidden observation,
and BC's TransFree/SharedTransitivity support. Ordinary Subtype has a
trans-free representation; SharedSubtype still has primitive transitivity,
and SharedTransitivity only supplies composition packages, not a shared
trans-free inversion theorem.

New strategy: use a **logical branch observation**, not a single physical
head. It distributes over conditional sources, strips dead mutable loans
and shared loans, and treats a live reserved loan as an atomic shared view.
This last distinction matters: erasing every reserved loan to its future
would lose a live reserved-current observation. First prove soundness of
this auxiliary observation, then backward transport through the actual
shared derivation, and test which refinable targets admit its reflexive
observation. This is a different decomposition attempt from assuming
unrestricted branchwise SharedSubtype or branchwise coherence.

### Checkpoint 9 — Clean refinable-target branch decomposition proved

The assigned scratch now has full positive MCP diagnostics and a
standard-only `lean_verify` closure for
`conditional_shared_of_refinement`. Its exact substantive signature is:

```lean
{s : SymbolId} {a b base target : Value}
(hD : D.WellFormed)
(hw : (Value.ifThenElse s a b).WellFormed D Δ)
(hb : base.WellFormed D Δ)
(hl : base.AllValidLifetimes Γ)
(hc : SourceConstructorRefines D Γ base target)
(hne : target ≠ base)
(hs : SharedSubtype D Δ Γ (.ifThenElse s a b) target) :
SharedSubtype D Δ Γ a target ∧ SharedSubtype D Δ Γ b target
```

This does not require branchwise coherence or assume the target is free
of nested conditionals. The logical `BranchView` distributes over a source
conditional, strips only dead mutable loans/shared loans, and retains a
live-initial reserved loan as an atomic actual shared relation. Its
soundness and backward transport through **every actual shared-subtyping
constructor**, including primitive transitivity, are proved. Dead-loan
context changes use the actual `kill_eq_of_dead` equality.

Reflexive branch observation is established at any WF/live value with
defined `sourceDepth`. New clean auxiliary depth-equality lemmas show that
both legacy and source constructor refinement preserve that depth.
Nontrivial refinement therefore supplies the required target observation.
The actual branch shared relations follow from soundness, not a physical
head inversion. This resolves the prior shared-view obstruction.

**Technical failed attempt:** unfolding `ConstructorRefines` by its name
exposed the generated `_unary` fuel implementation, not its source equation;
`change` then failed on recursive loan clauses. MCP enumeration found the
actual exported `ConstructorRefines.eq_def`. One `rw [..eq_def]` followed by
the exact `change` works. `simp [..eq_def]` loops on unconstrained recursive
subterms and was rejected; no recursion limit was raised.

The helpers are fully proved in the scratch and will be integrated into
the owned production module. Next: split the legacy and AccessCoherent
guards using the now-proved restricted branch decomposition.

### Checkpoint 10 — Legacy guard discharged; precise coherent-only obstruction

**Status at 2026-10-01 00:18 UTC**

The six clean auxiliary theorems and their private logical observation
definition were transferred byte-for-byte into the owned production module.
`integrate_nineteenth_branch_view.py` and its transfer JSON preserve the
exact block/hash evidence. All previous successful cases and public
interfaces remain untouched.

The actual conditional-elimination case now proves both branch shared
views, then splits on `ConstructorRefines D base target`. The legacy case
discharges both ordinary branch conclusions with the original recursive
theorem and the unchanged legacy guard. Actual-file diagnostics now report
only the **nonlegacy coherent** case:

```text
hs₀ : SharedSubtype D Δ Γ τ₀ target
hs₁ : SharedSubtype D Δ Γ τ₁ target
hlegacy : ¬ ConstructorRefines D base target
hco : AccessCoherent D Δ Γ (Value.ifThenElse s τ₀ τ₁)
```

Together with the full original WF/liveness, both ordinary branch-to-base
derivations and `SourceConstructorRefines base target`, the residual goals
remain ordinary `Subtype τ₀ target` and `Subtype τ₁ target`. Shared branch
inversion and the entire legacy disjunct are no longer missing.

A **different concrete attempt** unfolded the exact AccessCoherent
definition while retaining **all original premises**, including nonlegacy
refinement, both branch-to-base SubtypeTF proofs and the shared whole-target
view. For a forbidden observation of the left branch, the actual goal is:

```text
hlσ : σ.AllValidLifetimes Γ
ha : SharedSubtype D Δ Γ τ₀ σ
haccess : Access Γ σ P .immut (.resLoan (some α) p c none f) Pi
hα : LftLive Γ α
⊢ SharedSubtype D Δ Γ τ₁ σ
```

Building the whole conditional observation would let `hco` contradict it.
MCP multi-attempt tested two actual continuation routes:

```lean
apply SharedSubtype.transRule
  (h₁.toSubtype.toShared hD (Value.WellFormed.ifThenElse_iff.mp hw).2.2)
```

leaves **`SharedSubtype D Δ Γ base σ`**, whereas composing the newly proved
right-branch view to `target` leaves
**`SharedSubtype D Δ Γ target σ`**. Both attempts genuinely elaborate and
leave these goals; neither closes. The first initial tool insertion at a
top-level blank line was a parser failure and is not counted as evidence;
the subsequent goal-positioned attempts produced the stated proof states.

This isolates a forbidden-observation continuation/transfer problem, not
the old unrestricted branch-view inversion problem. Such transfer would
be sufficient to derive independent branch coherence, but it may be
stronger than necessary. No assertion that it follows from whole coherence
alone, or that the original theorem is false, is made. The remaining
alternative is a joint refinement proof specifically handling the
nonlegacy live reserved-current path without asserting global branch
coherence.

The full failed candidate (without any admission) is archived as
`symbolic-nineteenth-ordinary-coherence-attempt.lean`; it is removed from
the temporary checked prototype. No counterexample, new axiom, rule,
AccessCoherent definition, SourceConstructorRefines definition, public
hypothesis or conclusion has changed.

### Checkpoint 11 — Narrow follow-up handoff, preservation and cleanup

**Status at 2026-10-01 00:23 UTC**

**Outcome:** substantive decomposition progress, not full theorem closure.
The owned source now contains:

- private `BranchView`, a logical proof representation, not a maintained invariant;
- `BranchView.sound`;
- `SharedSubtype.branchView_back`;
- `ConstructorRefines.depth_eq`;
- `SourceConstructorRefines.depth_eq`;
- `BranchView.of_depth`;
- `conditional_shared_of_refinement`.

All six theorem bodies have standard-only axiom closures in the exact
standalone prototype, whose helper block is byte-identical to production.
MCP checked the complete prototype and independently verified the final
restricted decomposition. The prototype's six `#print axioms` outputs
contain only `propext`, `Classical.choice`, `Quot.sound`.
This is not represented as a loaded axiom audit of the still-uncompiled
production module.

The actual production diagnostics show only the two nonlegacy/coherent
branch goals, now with **both branch shared relations already established**
and `¬ ConstructorRefines D base target`. The legacy case is discharged in
the actual proof. No arbitrary-False derivation, admitted observer shortcut
or strengthened branch-coherence assumption was used. The original theorem
and all previous successful cases are byte-identical outside the repaired
conditional case; all five interfaces present at narrow-task start are
preserved. One private auxiliary predicate and six private theorems were
added; no existing definition was changed.

**Materially narrower remaining task:** prove the joint nonlegacy
reserved-current refinement result under the full original data:

```text
D.WellFormed
(ifThenElse s a b).WellFormed D Δ
(ifThenElse s a b).AllValidLifetimes Γ
base.AllValidLifetimes Γ
SubtypeTF D Δ Γ Α a base
SubtypeTF D Δ Γ Α b base
SourceConstructorRefines D Γ base target
¬ ConstructorRefines D base target
AccessCoherent D Δ Γ (ifThenElse s a b)
SharedSubtype D Δ Γ a target
SharedSubtype D Δ Γ b target
⊢ Subtype D Δ Γ Α a target ∧ Subtype D Δ Γ Α b target
```

The forbidden-observation continuation experiment in checkpoint 10 gives
an exact sufficient route and its remaining goals, but not a proof that
independent branch coherence is necessary or valid. A next joint induction
should target `resLoanCurrentRule` and its structural/transitive wrappers,
or independently refute this narrowed result with all premises. No full
original-premise refutation was obtained in this follow-up.

**Timings and deltas:** checked prototype 3.180s wall / 1.265s user / 1.326s
system. One targeted final diagnostic run of the production file confirms
the expected single error item/two residual goals in 6.247s wall / 5.427s
user / 1.305s system, with no warnings. No `lake build` or global build was
run in this narrow follow-up. Source delta relative to the narrow-task
baseline: **+335/-4**; total nineteenth-batch OrdinaryConstructorRefinement
delta: **+391/-0**. The other seven previous sources, including Step, retain
their exact saved hashes and were not edited.

All 23 protected declarations, old invariant/support blocks, and frozen
Lean files match. Frozen total remains the acknowledged **72/73** with
only the external reference exception. The index is unchanged.
No new admission, counterexample module, stage/commit/push, reviewer,
nested agent, skill or aggregator modification occurred.

Persistent session evidence:

- `symbolic-nineteenth-ordinary-followup-start.json` and
  `-index-{start,final}.txt`: narrow source/index baselines.
- `symbolic-nineteenth-ordinary-branchview-prototype.lean` and
  `-branchview-transfer.json`, plus `integrate_nineteenth_branch_view.py`:
  exact verified helper-block transfer.
- `symbolic-nineteenth-ordinary-coherence-attempt.lean`: the archived
  unproved full-premise guard-descent experiment, not a counterexample.
- `symbolic-nineteenth-ordinary-followup-prototype.lean` and
  `-prototype.log`: final complete prototype, six axiom checks and timing.
- `symbolic-nineteenth-ordinary-followup-production.log`: exact remaining
  production proof states and timing.
- `check_nineteenth_ordinary_followup.py`, `-checker.log`, `-validation.json`:
  exact helper identity, original-interface/successful-case preservation,
  standard-only checks, residual classification, frozen/read-only/index checks.

The assigned repository scratch is archived and removed. The follow-up
stops at the explicitly permitted materially narrower missing lemma, with
the original theorem still labeled **unproved**, not false.

### Checkpoint 12 — Primitive live reserved-current specialization

**Status at 2026-10-01 00:28 UTC**

The new task is restricted to the primitive
`resLoanCurrentRule`, before any wrapper/transitive closure. Saved the
current production/index baseline as `symbolic-nineteenth-live-current-*`.
The BranchView results are retained unchanged.

Re-read the exact source: both ordinary/shared reserved-loan rules carry
`LftGe Γ α α'` and `LftLe Γ β β'`; current ordinary subtyping resets the
index to `∅`, future subtyping retains `Α`. The trans-free left rule
requires forgettability of `mutBorrow none p current`, not death of the
original initial lifetime. Proof work uses these explicit premises rather
than an informal variance label.

A concrete primitive candidate is being tested before building general
wrappers: a two-constructor ADT whose first constructor stores an
unforgettable type variable and whose second is nullary. The bad branch
has a live-initial, empty-future reservation with constructor 0 as current
and a nested constructor-1 reservation as future. Both branches should
ordinary-subtype to the common live-observer base, while shared activation
can discard the constructor-0 current without the ordinary forget premise.
The common current refinement selects constructor 1.

This is only a candidate, **not yet a counterexample**. All fixture-only
declarations are confined to the newly owned dedicated Tests module.
The critical checks are the complete declaration/value/lifetime premises,
the whole conditional AccessCoherent guard, and negation of the entire
ordinary subtype conclusion via the real trans-free constructors.

### Checkpoint 13 — Primitive guarantee independently refuted with all premises

**Status at 2026-10-01 00:48 UTC**

Dedicated `LLBCA/Proofs/Tests/SymbolicNineteenthCounterexamples.lean` now
has full positive actual-file MCP diagnostics and a **standard-only**
`lean_verify` closure for
`BorrowCheck.BC.source_constructor_refine_subtype_live_current_counterexample`.
It supplies every original theorem premise, the two ordinary branch-to-base
trans-free derivations, both branch shared-target derivations, actual
live lifetimes, and the primitive live reserved-current refinement, and
negates the **entire** ordinary conditional-source-to-target conclusion.

The declaration is `Choice<A>` with constructors `C₀(A)` and `C₁()`, no
lifetimes, covariant A, and declared forget requirement for A. Its declaration
WF is proved. Actual type-variable context contains X but **no** forget
constraint; the original theorem requires local value WF, not actual
endability. The actual lifetime context has distinct live a and b.

Writing the repeated folded ADT `T = Choice<X>` once, the witness is:

```text
source =
  if s
    resLoan a T C₀(X) none
      (resLoan a T C₁() b T)
    resLoan a T C₁() b
      (mutLoan b T)

base   = resLoan a T T    b (mutLoan b T)
target = resLoan a T C₁() b (mutLoan b T)
```

The refinement is exactly one `resLoanCurrentRule`: fold T to C₁() in
the current slot, with both a and b live. The right source branch equals
target. The left ordinary branch-to-base uses its actual structural
reserved-loan rule: C₀(X) folds to T; the nested future reservation can
activate because its retained current is the nullary, genuinely forgettable
C₁(). Shared subtyping of the left branch to target first shortens a to
none, then activates without the ordinary forget premise, exposing the
nested C₁() reservation and adding its future mutable-loan wrapper.

**Whole guard is independently proved, not assumed.** Private test-only
`PrimitiveGuard` is preserved through every actual shared-subtyping
constructor and through actual Access on live values. At a conditional it
needs one guarded alternative; at a live-initial reserved loan it demands
a nondead observer and a guarded current; a dead-initial loan retains the
appropriate guarded-or-nondead future alternative. The right branch
satisfies this predicate. No view/access of the whole conditional can
therefore reach a live-initial empty-observer reservation, proving the
original `AccessCoherent` guard. The left branch itself is visibly such an
unguarded reservation. No admitted extraction/head lemma is used.

**Negation examines the complete trans-free ordinary relation.** A left
branch-to-target structural reservation would require C₀(X) ≤ C₁(),
impossible for this two-constructor declaration. Left activation would
require forgettability of C₀(X), hence of X, but the actual constraint set
is empty. A right-created reservation requires a dead a, contradicting its
actual liveness. All remaining trans-free constructors are excluded by
their source/target equalities. For the whole conditional source, the only
remaining ordinary route is conditional elimination, which would require
the disproved left branch relation. This proves the negation of the exact
original conclusion, not just failure of a direct derivation.

All fixtures/helpers remain private in the dedicated Tests module.
The previous clean BranchView and legacy-case work remains intact; the
failure is specifically the nonlegacy coherent disjunct.
Next: precise production TODO/reference and the permitted evidenced
admission, then explicit production/test validation and loaded axiom audit.

### Checkpoint 14 — Independent tests, exact admission origin and completed handoff

**Status at 2026-10-01 00:54 UTC**

The final dedicated module also proves
`BC.source_constructor_refine_subtype_contract_false`, whose quantified
proposition reproduces the complete original public theorem contract.
It is standard-only, independently of the refuted production module.
The earlier primitive witness additionally includes the two live lifetimes,
recursive current refinement, both trans-free branch-to-base derivations
and both shared branch-target derivations requested for this milestone.
Therefore no wrapper or transitive generalization of the false primitive
guarantee was attempted.

Both explicit production/test targets build. Actual production MCP reports
only the expected declaration-uses-sorry warning at the retained original
theorem, while the dedicated Tests module has no warnings/errors.
The admission is confined to the nonlegacy/coherent conditional-elimination
branch; its TODO names the exact dedicated file and public counterexample.
All other production bytes are unchanged from this primitive task's start,
including the complete clean BranchView/depth block and the legacy proof.

The exhaustive exact-owning-module audit finds:

| Scope | Standard-only / owned | Meaning |
| --- | ---: | --- |
| OrdinaryConstructorRefinement | 60/65 | one new direct root, its public wrapper, three inherited-only roots |
| SymbolicNineteenthCounterexamples | 68/68 | all fixtures, helper proofs, generated constants and both public counterexamples |
| Combined | 128/133 | no unidentified/unloaded nonstandard origin |

The sole new body admission resides in generated
`BorrowCheck.BC.SourceConstructorRefines.refine_subtype._unary`.
The public `refine_subtype` is its indirect consumer, not a second direct
admission. Private `merge_borrow_current`, `reverse_subtype` and its generated
`._unary` retain only earlier origins.

Exact loaded origin key:

| Key | Direct origin |
| --- | --- |
| O1 | `BC.SharedSubtype.live_reserved_source` |
| O2 | `BC.SharedSubtype.preserves_accessFields` |
| O3 | `BC.SourceConstructorRefines.refine_subtype._unary` (new) |
| O4 | `LLBCA.sharedAdtHead_back` |
| O5 | private `LLBCA.shared_constructorFields` in ConstructorInitial |
| O6 | private `BC.SharedSubtype.accessReady_back` in ConstructorObservation |
| O7 | private `BC.CurrentObservation.project._unary` in BorrowCurrent |
| O8 | private `BC.LiveInitialLoan.extract._unary` in InitialLoanPath |
| O9 | private `BC.InitialBorrowView.project._unary` in ReservedInitialProjection |

`reverse_subtype` and its `._unary` use O2,O5,O7,O8,O9.
Private `merge_borrow_current` uses O2,O6,O9.
`refine_subtype` and its `._unary` each use O1–O9.
The persisted checker locks these full names and sets and traverses loaded
body **and type**, rejecting missing/unloaded or unidentified origins.
The six new branch-decomposition helpers from the preceding follow-up,
plus the scalar-layout source-depth lemma, remain standard-only.

All 14 fixture-only definitions and 39 helper theorems remain private inside
the dedicated Tests module. Only the two final counterexample theorems are
public. The checker initially rejected their implicit private status in a
`module` file; adding the standard public section and public dependencies
exposed only the explicitly public theorems, retaining each fixture's
explicit `private`. The required test-only export refresh was run and passed.
There is no production-to-test dependency, no import cycle, and the test
module's transitive imports do **not** include OrdinaryConstructorRefinement.

**Semantic boundary established:** whole-conditional AccessCoherent can
be satisfied by the safe alternative while an independently unguarded
alternative carries a live-initial empty-observer reservation. Ordinary
activation must discharge actual forgettability; shared activation does
not. Nontrivial common live-current constructor refinement can expose that
distinction. This is an auxiliary theorem-contract failure proved under
the frozen rules, not a request or assertion that a language rule must
change. Selecting a corrected theorem/guard remains an owner decision.

The new origin has a source consumer in
`Sim/Refinement/Preparation/CyclicReservedPreparation.lean:145`
(`hζ.refine_subtype ...`). The consumer inventory is persisted, but no
downstream validation or claim of that stronger consumer's falsity is made.
Step and the other six previously owned production files remain read-only
and retain their exact saved hashes.

All eleven interfaces present at this task's start are byte-identical;
all existing definitions are unchanged. All 23 protected declarations,
old external invariant blocks and frozen Lean files match. Frozen total
remains **72/73** with only the acknowledged external staged reference
exception. Index unchanged. No global build, staging, commit, push,
reviewer, nested proof worker, skill or aggregator edit occurred.

Production follow-up delta is **+7/-5** (only the TODO and evidenced branch
admission); total nineteenth OrdinaryConstructorRefinement delta is
**+393/-0**. Dedicated test module: **+514/-0**.
The previous tracked direct campaign tally increases by one (32→33),
explicitly not a repository-wide admission count.

Persistent session evidence prefix: `symbolic-nineteenth-live-current`.

- `-start.json`, `-index-{start,final}.txt`: primitive-task baselines.
- `-build.log`, `-test-export-refresh.log`: explicit target results.
- `-production.log`, `-tests.log`: definitive actual-file checks/timings.
- `-audit.lean`, `-axioms.log`: complete production/test owning-module audit.
- `-validation.json`, `-checker.log`, `check_nineteenth_live_current.py`:
  exact byte preservation, private/public fixture accounting, both independent
  counterexamples, complete origin matrix, source hashes and index checks.
- `-source-consumers.json`: original theorem and counterexample references.

The assigned scratch is archived and removed. Final timing values are
recorded in the validation JSON/checker log after the locked-origin rerun;
all whole-file wall and CPU totals are below 60s. The task stops at the
requested complete independent refutation, not an unproved wrapper campaign.

Locked-origin final timings:

| Check | Wall s | User s | System s |
| --- | ---: | ---: | ---: |
| Production module | 6.415 | 5.560 | 1.368 |
| Dedicated tests | 3.164 | 1.400 | 1.509 |
| Complete loaded audit | 9.602 | 7.364 | 1.247 |
