# Fourteenth-checkpoint frontier repair

**Status at 2026-09-30 18:03 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly the eight
assigned proof sources, this report and optional SymbolicBuildFourteenthScratch.
Rules, all invariants/support contracts and original theorem interfaces remain
frozen. No index action, global build, nested worker/reviewer or sorry campaign.

### Checkpoint 0 — Full contracts and actual diagnostics inspected

All eight sources read completely. Actual-file MCP reproduces50 errors and
two actionable Layout simp warnings. The source/index baselines are saved as
symbolic-fourteenth-source-start.json and symbolic-fourteenth-index-start.txt.
Supervisor log: symbolic-full-build-checkpoint-fourteen.log. Initial deltas0/0.

Most framing/observation/shared-replay cases have exact fixed heads or a
restricted VisibleViewSpine. WriteProvenance additionally lacks the
EvalOp.literalValue constructor distinction, not just physical path cases.
Activation's final full WF also lacks both agreement fields and needs genuine
origins through its actual subtype sequence and two writes.

The generic CyclicRepr.of_write has **no spine restriction**. Its new physical
conditional case appears genuinely false: an identity write through an actual
conditional payload has a literal CyclicRepr leaf, while frozen CyclicRepr
rejects the enclosing conditional. Next prove a complete original-premise
counterexample using no admitted reflexivity before retaining any admission.
Do not transfer this diagnosis to the stronger visible-spine consumers.

LLBC literal representation erases transparency, but canonical toBC retains
the singleton/base distinction. Layout therefore needs compatibility, not
literal-image equality. Symbolic representation erases its header and
conditional representation keeps only the actual child. All weak/local WF
and constructor-layout hypotheses will remain intact. **Saved:** yes.

### Checkpoint 1 — Three roots converge; generic write counterexample verified

WriteProvenance, EndingFraming and ObservationImage each have complete MCP
success:true with empty diagnostics. BodyEndable needs only explicit
substitution unfolding before constructing its conditional endability pair.
Activation's fixed-head replay/physical cases are repaired; both global
agreements remain to be supplied from actual origins.

CyclicRepr.of_write_conditional_counterexample is now fully proved before
any new admission. For arbitrary D/Δ/Γ, its witnesses use
`ifThenElse 0 true (lit(false,bool false)) (lit bool)` as both source and
target, the identical literal as old/new, and the physical `[ifThenElse]`
path. Actual Read and Write use their conditional constructors; the leaf
CyclicRepr is definitionally reflexive, while the enclosing relation reduces
to False. It proves every original premise and the negated exact conclusion.
MCP verifies only propext/Classical.choice/Quot.sound; no admitted
CyclicRepr.refl is used. The first prefix diagnostic was false/empty
(UNKNOWN), followed by complete diagnostics locating only the generic
theorem's missing case and the definitive counterexample axiom check.

Retain the original generic statement with a precise TODO in that impossible
conditional branch; do not alter CyclicRepr or infer that each stronger
visible-spine consumer is false. Their exact inherited/new-origin impact
will be audited.

For activation origins, the earlier reviewed physical ReturnObservation
representation and its exact-read characterization are private in
PreserveGiveBack. A no-admission MCP prototype confirms Lean's
`import all` / `open private ... from ...` access works. Reuse those existing
proofs in the owned file rather than duplicate their representation, edit
an unowned support file or add a field to a frozen invariant. **Saved:** yes.

### Checkpoint 2 — Activation full WF and both layout modes converge

BodyEndable, Layout and TransformReservedActivateShared now have complete
MCP success:true with no diagnostics. VisibleCurrentConstruction elaborates
with exactly the one documented new CyclicRepr.of_write admission; its
complete-premise counterexample was checked first. No statement or relation
was changed.

Activation reuses the existing private observation API by `import all` and
`open private`. The first actual write inserts only symbol-free activation
loan wrappers. The second inserts the returned payload under actual wrappers;
`SubtypeSteps.returnObservations hseq.subtypeSteps` sends each physical
observation back to current, and the original resLoan read embeds it in Ω.
`EnvWrite.returnObservation_origin` handles disjoint, inserted-descendant and
strict-ancestor reads for both writes. Extracted raw literals and exact
guard/bit headers then discharge both agreements from hwf. No new observer,
invariant field, hidden-image assumption or local-WF origin shortcut.

Layout's new private literal_layout_compat relates the raw-data base layout
to the canonical singleton/base image; it does not equate them. Transparent
literals use the symmetric BC.Compat.literalValue rule, opaque literals
reflexivity. Symbolic layout wraps that compatibility with Compat.symbolic.
Both weak and full conditional proofs recurse only on the actual payload
and use the original payload/alternative compatibility to form the
two-branch BC.Compat.ifThenElse witness in the bit-selected order.
The exact substitution/toBC equations must be unfolded (`simp only`), since
their well-founded definitions are not reducible enough for `change`/`rfl`.
Both obsolete toType calls and unused literal simp arguments are removed.

Remaining Representation dead end: recursively calling the whole conversion
proof on the synthetic `.lit lv` embedded in EqModComp.symbolic needs an
unnecessary size side proof and an explicit Δ (erasure loses it). Replace it
with direct literal-data inversion. The new private literal_data_eq states
only `lv'.lit = lv.lit` under EqModComp between literals, allowing different
transparency. This is faithful existing rule inversion, not a theorem
weakening or a layout/substitution commutation claim. **Saved:** yes.

### Checkpoint 3 — All eight compile dispositions converge

Representation now has complete MCP success:true with no diagnostics.
Direct literal-data inversion removed the synthetic recursive call entirely,
leaving the original size measure and proof interfaces unchanged. Literal
and symbolic target erasure now preserves exactly the raw LLBC data despite
transparency differences; the conditional case transports its actual child.

All eight files elaborate. Seven have empty diagnostics; the sole remaining
warning is the intentional, counterexample-backed admission on generic
CyclicRepr.of_write. No temporary admission or actionable linter warning.
Sources are saved. Next: the single final eight-target build, whole-file
wall/user/system timings, loaded private/generated axiom audit and exact
new-origin versus inherited-only consumer impact.

### Checkpoint 4 — Final eight-target build and whole-file timings pass

The single final eight-target build succeeded:9.45s wall/16.33s user/8.39s
system. Complete-file timings and source deltas:

| File | Wall | User | System | LoC +/− |
| --- | ---: | ---: | ---: | ---: |
| WriteProvenance | 3.61s | 0.84s | 1.44s | +3/-0 |
| BodyEndable | 3.10s | 0.82s | 1.28s | +5/-0 |
| EndingFraming | 3.05s | 0.82s | 1.27s | +7/-1 |
| TransformReservedActivateShared | 3.39s | 1.60s | 1.28s | +66/-6 |
| ObservationImage | 3.77s | 1.80s | 1.26s | +4/-3 |
| VisibleCurrentConstruction | 3.84s | 1.89s | 1.30s | +20/-0 |
| LLBC Representation | 6.00s | 3.78s | 1.27s | +21/-1 |
| LLBC Layout | 7.10s | 5.09s | 1.29s | +55/-6 |

All files are below60s. The intentional of_write admission is the only owned
warning. Initial owning-module enumeration is241/255 standard-only, but
the per-root direct-origin traversal is not finished: it correctly rejects
an unloaded SharedSubtype.cons_components body in ConstructorInitial.
Load actual observer/constructor dependencies before accepting the audit.
Build, timing and rejected initial audit logs are persisted under
symbolic-fourteenth-*. **Saved:** yes.

### Checkpoint 5 — Exhaustive audit and new-admission impact resolved

The completed loaded body/type audit passes for all255 exact-owning-module
constants, including private/generated companions: **241 standard-only**.
The14 tainted constants divide into **one new direct**, **four new indirect**
and **nine inherited-only**. Counterexample
CyclicRepr.of_write_conditional_counterexample is independently standard-only.

The new direct root is CyclicRepr.of_write. Its four owned indirect consumers
are VisibleViewSpine.write_wellFormed, EnvWrite.visible_currentRefine,
EnvWrite.visible_current_constructor_refines and
MatchPreparation.finish_visible_constructor. Each also retains prior
CyclicRepr.refl taint; the latter two additionally retain retargeting taint.
This does not constitute a counterexample to their stronger hypotheses.
The private CyclicReprList.set is inherited-only through CyclicRepr.refl.

The activation module's three inherited-tainted constants are its private
activation_sharedLoan_target, Env.activateReserved_sbToSl and
Env.activateReserved_wellFormed, through the existing sharedSubtype_true and
sharedSubtype_of_le_true origins. Its new physical agreement construction
adds no direct origin.

All five ObservationImage headline proofs retain the existing
preserves_accessFields/sharedAdtHead_back origins; structural_components
also uses shared_constructorFields. No new observer admission was introduced.
WriteProvenance7/7, BodyEndable5/5, EndingFraming13/13, LLBC Representation10/10
and LLBC Layout87/87 are entirely standard-only.

No missing/unloaded body or unidentified origin was accepted. Exact full
names and per-root closures are saved in symbolic-fourteenth-axioms.log;
the successful checker and rejected initial-loading log are retained.
Known repaired-campaign direct obligations increase25→26, not a
whole-repository admission count. **Saved:** yes.

### Checkpoint 6 — Contract preservation and final bounded handoff

All62 original theorem headers match task-start and HEAD exactly:
WriteProvenance6, BodyEndable5, EndingFraming5,
TransformReservedActivateShared12, ObservationImage5,
VisibleCurrentConstruction9, Representation4, Layout16. The three added
theorems are the standard-only counterexample and the two private faithful
literal helpers recorded above. The sole owned support definition,
BC.Value.ObservationHead, is unchanged; all25 original blocks in the seven
checked support files and all23 protected declarations match. No definition,
rule, invariant, original hypothesis or conclusion was changed.

All frozen Lean files match. The whole-file manifest remains **72/73**, solely
the acknowledged unowned staged doc/Proofs/llbca.typ mismatch:

- Expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c.
- Observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd.

No rebaseline/revert. The full git index is **unchanged from this batch's
start**; previously external staging is preserved. No worker staging,
commit, push or index restoration.

**Exact new-origin consumer map.** All following internal line numbers are
in VisibleCurrentConstruction.lean:

- CyclicRepr.of_write → VisibleViewSpine.write_wellFormed:112/127/150 and
  EnvWrite.visible_currentRefine:278.
- write_wellFormed → visible_currentRefine:279 →
  visible_current_constructor_refines:323 →
  MatchPreparation.finish_visible_constructor:358.
- visible_current_constructor_refines additionally reaches
  finish_constructor_frameTransport in
  Sim/Call/Framing/Refinement/RefineFraming.lean:109 and
  finish_constructor_caller_image in
  Sim/Call/Framing/Statements/MatchFraming.lean:75.
- finish_visible_constructor reaches refinePlace_sim in
  Sim/Refinement/RefinePlace.lean:89.

These stronger consumers retain their exact statements; the new generic
counterexample is not claimed to refute them. Paths in the list are relative
to lean/BorrowCheck/LLBCA/Proofs. External consumers were not revalidated.

Inherited activation's full-WF headline reaches Env.HardReady.perform_checked
at EndLifetimes/Schedule.lean:2449 and
Env.ReorgInvariant.resBorrow_activate_from_sequence_checked at
EndLifetimes/PairedNormalization.lean:72. Observation structural_components
reaches cyclicSnapshot_constructor_reflection at
ConstructorReflection.lean:258/320/371/386/431/491 and the BC/concrete
constructor_pullback proofs at ConstructorPullback.lean:594/613/1361/1385.
All complete repository-relative paths, enclosing declarations and source
lines are retained in the semantic consumer artifact.

**Clean LLBC headlines:** EnvEqModComp.toLLBC reaches refine_transfer in
lean/BorrowCheck/LLBC/Proofs/Sim/Refinement.lean:242; SimInv.layout_toLLBC
reaches EvalOp.move_toLLBC in LLBC/Proofs/Sim/Operand.lean:66.
Separate MCP axiom checks confirm environment representation, both full and
weak layout theorems, and the counterexample are standard-only, with empty
source-scan warnings. No singleton/base equality or layout substitution
commutation was assumed.

**Evidence:** session files symbolic-fourteenth-source-start.json,
symbolic-fourteenth-index-start.txt/-final.txt,
symbolic-fourteenth-build.log and -timing.log,
symbolic-fourteenth-audit.lean, -axioms.log and -audit-summary.json,
symbolic-fourteenth-axioms-initial.log/-load1.log,
symbolic-fourteenth-preservation.py/.log/.json,
symbolic-fourteenth-mcp-references.json/-mcp-verification.json,
symbolic-fourteenth-semantic-consumers.json/-source-consumers.json.
Checker copied before removal of the assigned scratch.

**Disposition:** eight build targets converge,241/255 standard-only,
one counterexample-backed new direct admission, four new-origin indirect
consumers and nine inherited-only constants. This is a build-repair handoff,
not a claim that the refuted theorem has been proved. Every whole file is
below60s wall with CPU recorded. Sources/report saved; scratch removed.
No global build, next frontier, staging, skills/aggregator changes, nested
agent, reviewer or broad sorry campaign. Parent owns full-build validation,
the staging checkpoint, subsequent easiest-first proof work and final review.
