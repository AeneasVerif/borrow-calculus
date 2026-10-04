# Fourth-checkpoint rvalue and shared-write roots

**Status at 2026-09-30 13:48 UTC**

Sole worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; ownership is exactly
Rvalue.lean, TransformGiveBackSharedWrite.lean, this report and optional
SymbolicBuildFourthRvalueScratch. Substitution and all other sources read-only.
No formal rule/invariant or existing theorem-interface changes, no global build,
staging, commits, nested agents or reviewers.

### Checkpoint 0 — Complete sources and actual baselines inspected

Read both complete files, the exact checkpoint4 diagnostics, and the reviewed
BC/LLBCα literal/Boolean/arithmetic evaluation rules. Actual-file MCP reproduces
the failures with no failed dependencies. Both files match HEAD at entry.

Boolean/arithmetic rules consume and produce opaque literals at base types.
Exact conversion excludes symbolic/conditional roots; transparent singleton
values cannot equal a base Boolean/u32 image. The public scalar inversion
statements will retain their existing text: restore the retired literal
`toType` notation with a proof-side abbreviation for its exact canonical
Value.toBC image, and prove that agreement explicitly. It is not raw-literal
base typing or an altered language rule.

Clean scalar result invariants can reuse public opLit_sim_held (already
standard-only) and invert its real literal evaluation witness. This avoids
both private Operand helpers and false wf_consAnon_loanFree.
The final rvalue execution witness itself stays the original Boolean/arithmetic
rule, not an extra literal operation.

All14 existing shared-view combinators have fixed concrete source heads,
so their new symbolic/conditional-source cases are incompatible. The general
physical write needs a genuine conditional wrapper congruence, including
logical conditional elimination and base-only PlaceEval behavior.
**Saved:** yes. **Next:** exact scalar image/opaque arithmetic repairs.

### Checkpoint 1 — Rvalue complete-file elaboration restored without admissions

Rvalue now has MCP `success:true`, no diagnostics. Literal.toType is an
auxiliary abbreviation for `.lit lv.toBC`, with the admission-free equality
Literal.toType_eq_toBC pinning it to the frozen conversion of Value.lit.
Both public inversion statements retain their original text and exact-image
meaning. Symbolic/conditional conversion cases are explicitly incompatible
with a literal-headed BC image.

The scalar classifiers split transparency before the raw literal constructor:
singleton images cannot equal base bool/u32. Boolean negation and addition use
the unchanged real EvalRv rules and opaque outputs. Their full result invariant
comes from a minimal local helper that inverts the clean public opLit_sim_held
witness at the same environment; it neither calls private Operand helpers nor
uses wf_consAnon_loanFree. An initial missing operand equality in that inversion
was fixed by `cases ho`, and an unused simp argument was removed.

All original rvalue premises/results and held-stack contracts are unchanged.
Inherited operand/shared-access/normalization dependencies are still to be
audited, not called clean. **Saved:** yes. **Next:** shared-write congruence.

### Checkpoint 2 — Full shared-write theorem restored with real conditional congruence

All70 new source-subtype cases in the14 fixed-head helpers are discharged by
explicit constructor incompatibility. A new Value.SharedTransform.ifThenElse
combinator proves the frozen record without changing it: exact fixed header/
alternative, bit-correct shape, shared-view transport for both congruence rules
and conditional elimination, and base-only PlaceEval replay.
Killed-context/right-wrapper premises retain the original Ctx.Le threading.

The actual Write.ifThenElse branch now obtains the inner Read through
`hread.after_child rfl`, applies the real recursive write transformation at the
same index, and rebuilds the conditional with the same guard, bit and alternative.
There is no invented source-place edge. Logical elimination is handled by
transporting its real child shared-view premise and retaining the BC alternative
premise, not by projecting a concrete value from a logical type.

The only failed approach was a too-small simp set for conditional shape:
Value.toBC leaves an explicit Bool test; adding Bool.false_eq_true/if_false or
if_true before BC.Value.shape resolved both cases and the unused-simp warning.
Both complete files now have MCP `success:true`, no diagnostics.
**New admissions:0. Invariant/rule changes:0. Saved:** yes.
**Next:** sole two-target build, exhaustive loaded-origin audit, scalar-taint
removal checks, timings and preservation/consumer ledger.

### Checkpoint 3 — Full shared-write module clean; exact inherited rvalue origins

The sole final two-target build passed:842 jobs,6.35s wall.
The loaded owning-module audit passes MCP and persisted execution:

| Module | All constants | Standard-only | Inherited sorryAx closures |
|---|---:|---:|---:|
| Rvalue | 21 | 14 | 7 |
| TransformGiveBackSharedWrite | 59 | 59 | 0 |
| **Total** | **80** | **73** | **7** |

The entire shared-write family, including the new full conditional congruence
and arbitrary physical-write theorem, is standard-only.
Rvalue's exact-image/opaque classifiers, canonical-view characterization,
scalar insertion/full-invariant helper, literal tail transport and mutable/
reserved-borrow simulations are standard-only.

Exact inherited sets (all direct bodies loaded and checked):

- rvBoolNeg_sim, rvU32Add_sim, rvNew_sim: Value.sharedCopy and private
  SharedAccess/placeEval_shared_subtype_aux.
- rvShrBorrowLoan_sim: placeEval_shared_subtype_aux only.
- rvShrBorrowBorrow_sim: placeEval_shared_subtype_aux plus private
  SharedNormalize/Place.normalize_sharedBorrow_aux.
- rvShrBorrowFresh_sim: private
  RetargetSharedUnique/SubtypeSteps.sharedSubtype_true only.
- rvalue_sim: the union of those four direct origins.

There is no wf_consAnon_loanFree origin in any owned closure: the avoidable
scalar insertion taint was removed. The distinct arbitrary-P operand realization
admission is also absent. These inherited dependencies are not proofs that
the stronger rvalue simulation statements are false, nor are those seven
consumers described as clean.

All47 original theorem headers compare byte-identical to HEAD.
No existing definitions or invariant/support fields changed; the sole added
auxiliary definition is the exactly characterized Literal.toType abbreviation.
All24 checked readonly simulation/shared-transform support blocks and23
manifest-protected declarations match. All frozen Lean files match;
72/73 total retains the same acknowledged reference mismatch.
**Saved:** yes. **Next:** independent headline checks, source consumer map,
whole-file timings and assigned scratch cleanup.

### Checkpoint 4 — Complete two-root handoff

**Status at 2026-09-30 14:21 UTC**

Both requested targets compile without direct-file errors or warnings.
TransformGiveBackSharedWrite is entirely standard-only (59/59), including the
full conditional SharedTransform and arbitrary physical-write theorem.
Rvalue has14/21 clean constants and exactly the seven inherited closures
enumerated in Checkpoint3. **New admissions:0. Existing theorem-header
changes:0. Invariant/rule changes:0.** No whole-project success is claimed.

**Complete-file isolated timings and source deltas against HEAD:**

| File | Wall | User | System | Added | Removed |
|---|---:|---:|---:|---:|---:|
| Rvalue.lean | 20.53s | 1.73s | 2.27s | 62 | 43 |
| TransformGiveBackSharedWrite.lean | 26.24s | 15.00s | 2.23s | 123 | 0 |

Both satisfy60s. These wall times exceed measured CPU time, especially for
Rvalue; they include non-CPU delay, not solely proof elaboration work.
The measurements do not establish its precise contention/I/O cause.
The sole combined two-target build passed in6.35s, with no resource overrides,
dependency refresh or global build.

**Individual clean headline checks:** Literal.toType_eq_toBC,
Env.SimInvariant.head_lit_inv, rvMutBorrow_sim, rvResBorrow_sim,
Value.SharedTransform.ifThenElse and Value.sharedTransform_write.
The all-constant audit separately establishes the scalar insertion/classifier
helpers clean. Boolean/arithmetic simulations themselves still inherit the
operand shared-copy/shared-access obligations; they are not mislabeled clean.

**Source consumer impact:** all affected owned transitive closures and loaded
direct origins are in Checkpoint3. Exact source search finds the six inherited
individual rvalue simulations consumed by rvalue_sim in this file.
The three shared-borrow simulations additionally appear at
Call/Framing/Operations/RvalueFraming.lean:73,82,90 inside rvalue_sim_framed
(starts33). Lean references locate rvalue_sim's direct external use at
Assign/Assign.lean:290 inside assign_sim (starts280).
Those unowned consumers were not edited/recompiled or declared false.
No new admission taint originates in the shared-write module.

**Auxiliary semantic ledger:** the sole added definition is the proof-layer
Literal.toType abbreviation, exactly `.lit lv.toBC`, pinned by the standard-only
Literal.toType_eq_toBC theorem. This preserves transparent singleton versus
opaque base distinctions and leaves raw BC.Literal.Val.toType unchanged.
It is not a new language operation or invariant. All47 preexisting theorem
headers retain their text and hypotheses/conclusions; the two previously
ill-elaborating literal-inversion uses now have an explicitly canonical meaning.

The local scalar invariant helper invokes and inverts the genuine clean public
opLit_sim_held theorem. It preserves the same environment, all frozen agreement
fields, counted cycles, outer frames and anonymous-droppability obligations.
The actual rvalue witnesses remain EvalRv.boolNeg/u32Add. No alternate namespace
target, extra runtime reorganization, private cross-module proof access or
loan-free-WF oracle is used.

The new conditional shared-write combinator retains guard, bit and alternative,
uses actual-child Read/Write recursion, preserves the original shared-subtype
polarity/context conditions, and replays only the existing base PlaceEval rule
at conditional roots. All source/current/future/header metadata remains as
promised; no source-place conditional rule was introduced.

**Preservation:** all frozen Lean files and23 protected declarations match.
All24 additional readonly simulation/end-transform/shared-shell definition
blocks match HEAD. The only whole-file exception remains staged unowned
doc/Proofs/llbca.typ (72/73):
expected `a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`;
observed `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
No rebaseline, reference edit, additional mismatch or owner-work revert.

**Persistent evidence:** session files
`symbolic-fourth-rvalue-build.log`, `symbolic-fourth-rvalue-timings.log`,
`symbolic-fourth-rvalue-axioms.log`, `symbolic-fourth-rvalue-audit.lean`,
`symbolic-fourth-rvalue-frozen-check.json`, and `symbolic-fourth-rvalue.patch`.
The audit records80 owned constants, two nonzero module summaries and seven
per-root loaded origin sets; it rejects missing/unloaded tainted bodies and
empty unidentified origins. No owned closure reaches wf_consAnon_loanFree.

**Final saved state:** maintained edits persistent, assigned scratch removed,
no outstanding compiler goals or temporary admissions. Whitespace check passes.
No new sorry/unsafe/native_decide/broad broadcasting/global resource setting.
No staging/commits/pushes, skills/aggregator edits, reviewers or nested agents.
Substitution is untouched and remains for the dedicated next batch; no global
build or next-batch work was started.
