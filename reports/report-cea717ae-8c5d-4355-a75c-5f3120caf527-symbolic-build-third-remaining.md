# Remaining third-checkpoint roots

**Status at 2026-09-30 12:48 UTC**

Sole worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; ownership is exactly
Fresh, AccessPullback, SharedReloc, this report and optional
SymbolicBuildThirdRemainingScratch. No other source edits, global builds,
reviewers, staging or commits. Frozen rules/contracts remain unchanged.

### Checkpoint 0 — Three actual-file baselines reproduced

Read AccessPullback's complete contracts/proofs and the affected Fresh/
SharedReloc contracts and recursive proof contexts. Actual-file MCP reproduces
all three baseline failure sets, with no missing/stale dependencies.
Fresh changes only the lifetime context, not the physical environment, so
its two agreement fields must reuse unchanged actual reads.

SharedReloc's two new physical Write cases have a WriteRead premise, whose
permitted source-place spine has no conditional edge. Those cases must be
excluded explicitly, not assigned an invented projection.

The accessFields observer returns none at conditionals. Branchwise shared
elimination can expose a tuple on its target, so the unconditional
preserves_accessFields theorem is suspect. A fresh exact-premise counterexample
will be checked before any admission; no observer or public contract is changed.
Known staged-only reference drift remains acknowledged (72/73, all Lean frozen).

### Checkpoint 1 — SharedReloc elaborates; observer claim independently refuted

SharedReloc's complete file has MCP `success:true`, no diagnostics. Explicit
WriteRead constructor inversion excludes each `.ifThenElse :: P` write into a
conditional root; no source-place traversal was added. Whole-WF/retargeting
dependencies remain subject to the final axiom audit.

SharedSubtype.accessFields_conditional_counterexample is standard-only by
actual-file lean_verify. For arbitrary D/Δ/Γ it proves the exact original
SharedSubtype premise from `if s then tuple[] else tuple[]` to `tuple[]`,
and refutes the exact AccessFieldsBelow conclusion at kind1:
the source observer is none while the target is some(none,[]).
No WF/coherence/liveness premise exists in preserves_accessFields to exclude
this witness. This is new direct evidence, not an imported counterexample.

The observer and AccessFieldsBelow stay unchanged. A precise admission is
required only in conditional elimination with a nonempty target observation;
all other new cases will be proved. The four existing concrete-source
extraction helpers inherit that dependency and are not advertised as clean or
independently refuted. **Saved:** yes. **Next:** disposition that exact branch,
then complete Fresh lifetime-context transport top-down.

### Checkpoint 2 — All three targets elaborate; Fresh transport restored

AccessPullback has MCP `success:true`, with only its one evidenced
conditional-elimination admission warning. Fresh has complete-file MCP
`success:true`, no diagnostics; SharedReloc remains diagnostic-free.

Fresh now handles symbolic lifetime-free leaves and both BC conditional
branches in support/frozen facts. Concrete conditional forgettability and
local WF recurse into the actual child and transport the stored alternative
under the original index/context hypotheses. Shared-view transport retains
the full literal premise, symbolic IDs and conditional guard/bit/alternative.
The mutual recursor's irrelevant Subtype motive remains True in its new
explicitly named cases; actual Forgettable cases prove their real premises.

The symbolic-to-literal recursive call exposed the goal `0 < sizeOf s`.
Plain omega had no structural fact; destructing SymbolId yields `0 < 1+n`.
The local checkpoint
`have hsSize : 0 < sizeOf s := by cases s with | mk n => simp; omega`
then discharges the real lexicographic decrease with
`by apply Prod.Lex.left; simpa using hsSize`.
The unused simp argument warning was fixed.

Env.WellFormedAndLive.addLive receives the same physical environment and
reads, so both unchanged agreement fields are transported pointwise directly
from the source. No symbol/literal/value/frame transformation is claimed.

SharedReloc's full-WF consumer was traced to RetargetedBindings.wellFormedAndLive
in readonly Sim/Reorg/Subtype.lean: it already uses genuine
BindingRetargets.symbolicOrigin/conditionalOrigin for both agreement fields.
It does not use the false generic loan-only wellFormed_relocate as its WF
oracle. Its separate inherited shared-view taint remains to be enumerated.

**New direct admissions:1, precisely preserves_accessFields.
Definition/auxiliary changes:0. Saved:** yes.
**Next:** sole final three-target build, all-owned loaded-origin audit,
timings, unchanged-interface/support checks and source consumers.

### Checkpoint 3 — Final three-target build passed; preservation details

The sole combined three-target build passed (844 jobs,49.39s wall).
All three targets finished below60s in that concurrent build; isolated full-file
timings will be recorded separately. Only the expected AccessPullback admission
warning remains.

All frozen Lean hashes and23 protected declarations match. The sole whole-file
mismatch is still the acknowledged staged llbca.typ reference (72/73 total).
All139 original theorem headers are unchanged: Fresh76, AccessPullback36,
SharedReloc27. Owned definition/support blocks remain identical:4/3/0.
In particular accessFields, AccessFieldsBelow, InitialAccess, FreshSupport and
the lifetime erasure/normalization support definitions are unchanged.

An additional readonly HEAD comparison stopped on Sim/Reorg/Subtype.lean's
owner-staged namespace observers: NamespaceAtom, NamespaceAtom.At and
Value.namespaceAtoms are additions relative to HEAD. Its three original
definition blocks are unchanged, with none removed or modified and no unstaged
diff. These read-only observers supply the already-used physical provenance;
they are not edits by this batch and are not a new frozen-file hash mismatch.
No owner staging or manifest was changed.

**Saved:** yes. **Next:** finish exhaustive loaded-origin audit and remaining
readonly support check, then benchmarks/headlines/source-consumer map.

### Checkpoint 4 — Full loaded audit:313/324 standard-only

The exhaustive owning-module checker passes actual-file MCP and persisted
execution, including all private/generated constants:

| Module | All constants | Standard-only | sorryAx closures |
|---|---:|---:|---:|
| Fresh | 204 | 204 | 0 |
| AccessPullback | 87 | 77 | 10 |
| SharedReloc | 33 | 32 | 1 |
| **Total** | **324** | **313** | **11** |

Fresh's complete lifetime-context machinery and final full SimInvariant
headline are entirely standard-only. SharedReloc has exactly one inherited
closure, sharedLoan_write_preserves, originating in private
RetargetSharedUnique/SubtypeSteps.sharedSubtype_true. Its physical write,
strict-WF and namespace-origin support does not inherit the false generic
loan-only relocation admission.

AccessPullback's ten affected closures comprise the new direct
SharedSubtype.preserves_accessFields obligation, its mutLoan_dead_of_fields
consumer, four private source-extraction helpers, private InitialAccess.struct,
private initial_access_fuel and its `_unary` companion, and public
SharedSubtype.initial_access. Exact loaded per-root origin sets are persisted;
the new counterexample and all independent write/support proofs are clean.
No downstream consumer is labeled false solely from these dependencies.

The audit checks actual body/type origins with import all, rejects unloaded
tainted declarations/missing entries and empty origins, and records every
owned constant. No compiler error/warning occurred in the checker itself.
Readonly Preserve's remaining12 original support/invariant blocks also match.
**Saved:** yes. **Next:** report precise mixed origins, source consumers and
isolated timings, then scratch cleanup and bounded handoff.

### Checkpoint 5 — Complete three-root handoff

**Status at 2026-09-30 13:06 UTC**

All three requested targets compile. Fresh is wholly standard-only;
AccessPullback has one newly refuted direct obligation and nine affected
consumer closures; SharedReloc has one inherited shared-view closure.
The final all-owned result is313/324 standard-only, not whole-project success.
No existing theorem interface or definition was changed.

**Exact direct-origin sets for every affected owned constant:**

| Owned constant(s) | Loaded direct origins |
|---|---|
| SharedSubtype.preserves_accessFields | itself: new, complete counterexample |
| SharedSubtype.mutLoan_dead_of_fields; private box_source_without_loans, tuple_source_without_loans, mutBorrow_source_without_loans, shrBorrow_source_without_loans | preserves_accessFields only |
| private InitialAccess.struct | private ConstructorInitial/shared_constructorFields only |
| private initial_access_fuel and its `_unary`; public SharedSubtype.initial_access | preserves_accessFields; private ConstructorInitial/shared_constructorFields; LLBCA.sharedAdtHead_back; BC.SharedSubtype.live_reserved_source |
| LLBCA.sharedLoan_write_preserves | private RetargetSharedUnique/SubtypeSteps.sharedSubtype_true only |

The nine AccessPullback consumer closures are dependencies, not newly
refuted statements. The counterexample itself and all independent explicit
write/support proofs are standard-only. No unrelated imported sorry is used
to fabricate the counterexample.

**Complete-file isolated benchmarks and source deltas against HEAD:**

| File | Wall | User | System | Added | Removed |
|---|---:|---:|---:|---:|---:|
| Fresh.lean | 33.88s | 6.78s | 2.36s | 78 | 3 |
| AccessPullback.lean | 36.06s | 5.65s | 2.27s | 37 | 4 |
| SharedReloc.lean | 23.72s | 4.99s | 2.07s | 14 | 0 |

All complete files satisfy the60s bound. The only direct-file warning is the
documented AccessPullback admission. The sole final three-target build passed
in49.39s; no global build or resource-setting workaround was used.

**Headline checks:** individual lean_verify confirms standard-only
Env.SimInvariant.addLive, TyVarCtx.WellFormed.addLive,
SharedSubtype.accessFields_conditional_counterexample, InitialAccess.finish_write
and access_toBC_noShrDeref. It confirms the expected inherited sorryAx on
sharedLoan_write_preserves. The exhaustive audit also verifies its local
physical write/strict-WF helpers and both unchanged real-read agreement fields.

**Direct source consumer map from Lean references:**

- preserves_accessFields: AccessPullback:232,564,585,610,645;
  Constructors/ConstructorObservation:172,895;
  Refinement/ObservationImage:46,113,120,134,141;
  Constructors/ConstructorPullback:163,187,222,247.
- mutLoan_dead_of_fields: Preparation/SharedAccessPreparation:61,108,138,163.
- SharedSubtype.initial_access: Call/Framing/Support/SharedInitialSupport:77
  and Preparation/SharedAccessPreparation:214.
- sharedLoan_write_preserves: Rvalue/Rvalue:390.

Paths above are under LLBCA/Proofs/Sim, with the constructor/preparation paths
under its Refinement directory. All affected owned transitive closures have
the exact loaded origin sets in the table. External source consumers were not
edited, recompiled or independently declared false; this is not an assertion
of a complete rebuilt whole-project closure.

**Auxiliary/invariant ledger:** zero definition changes. accessFields still
observes the existing single constructor/spine and returns none at a
conditional; AccessFieldsBelow and InitialAccess are unchanged.
FreshSupport, Capa.NoLifetime and the lifetime erasure/finite-context functions
are unchanged. No source-place conditional rule, runtime rename, frame update,
extra hypothesis or global-agreement shortcut was introduced.
All139 original theorem headers and seven owned definition/support blocks
match HEAD. The readonly ReservedAccessCoherence/WritePullback definitions,
three original Subtype definitions, and all12 Preserve support blocks also
match. The three owner-staged namespace observer additions relative to HEAD
are separately recorded in Checkpoint3 and untouched.

**Frozen baseline:** all23 protected declarations and every frozen Lean file
match. Total72/73 remains due only to staged, unowned doc/Proofs/llbca.typ:
expected `a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`;
observed `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
No manifest rebaseline or owner-file revert.

**Persistent evidence:** session files
`symbolic-third-remaining-build.log`, `symbolic-third-remaining-timings.log`,
`symbolic-third-remaining-axioms.log`, `symbolic-third-remaining-audit.lean`,
`symbolic-third-remaining-frozen-check.json`, and `symbolic-third-remaining.patch`.
The checker records exactly324 owning-module constants and11 per-root origin
records, with import-all body availability and hard rejection of missing/
unloaded tainted dependencies or unidentified origins.

**Final state:** all maintained changes saved, assigned scratch removed,
diff whitespace check passes. No temporary admissions or open compiler goals.
Added proofs contain no broad tactic broadcasting, native_decide, new axioms
or global resource settings. Owner staging preserved; no staging/commits/
pushes, skills/reference/aggregator edits, reviewers, nested agents,
global build or next-batch work.
