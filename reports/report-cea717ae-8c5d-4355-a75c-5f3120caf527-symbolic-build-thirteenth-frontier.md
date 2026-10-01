# Thirteenth-checkpoint frontier repair

**Status at 2026-09-30 17:35 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly
TotalSubstitution, TransformReservedReturnShared, VisibleSpinePreparation,
RuntimePreparation, ContextRestoration, this report and optional
SymbolicBuildThirteenthScratch. No staging, global proof build, nested
writer/reviewer or broad sorry campaign; all frozen contracts remain intact.

### Checkpoint 0 — Complete contracts and actual baseline read

All five sources have been read completely. Actual-file MCP reproduces
2/14/54/10/3 diagnostics respectively:83 in total. Source/index snapshots
are persisted as symbolic-thirteenth-source-start.json and
symbolic-thirteenth-index-start.txt. Supervisor baseline:
symbolic-full-build-checkpoint-thirteen.log. Initial source deltas0/0.

The BC substitution definition fixes symbolic IDs/literal types and recurses
through both conditional alternatives; conditional WF includes Compat as well
as both branch WF proofs. Existing constructor-layout/field-instantiation
adapter proofs are not to be changed. The shared-view repairs have explicit
fixed CRB/CRL or tuple/ADT source equations, which can exclude the new
symbolic/conditional heads rather than invent physical observations.
VisibleViewSpine remains restricted and excludes a nonempty conditional edge.
Context restoration leaves the full runtime environment and held values
unchanged, so both global agreement fields use their exact original read
evidence. Only the actual conditional payload needs recursive local-context
transport; its BC annotation and compatibility are context-independent here.
**Saved:** yes. No source edit or new admission yet.

### Checkpoint 1 — All five actual files converge without admissions

All five actual-file MCP checks return success:true and empty diagnostics.
The substitution repair leaves constructor layouts and exact adapters intact:

```lean
| symbolic s l => simp [BC.Value.subst]
| ifThenElse s left right ihl ihr =>
    obtain ⟨hc, hl, hr⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hw
    rw [BC.Value.subst]
    exact BC.Value.WellFormed.ifThenElse_iff.mpr
      ⟨compat_subst hD hl.arityOk hc, ihl hl, ihr hr⟩
```

Context restoration's actual conditional goal, with unchanged s/b/child/other,
ambient index and mode, closes by:

```lean
exact ⟨value_wf_restore hΓ hdead
  (fun hr => hvars (.ifThenElse rfl rfl hr)) h.1, h.2⟩
```

MCP shows the full original context and `goals_after: []`. The lifted opaque
payload provenance uses the real conditional physical child read. Global
agreement is copied exactly as `symbolicAgreement := h.symbolicAgreement`
and `symbolicConditionalAgreement := h.symbolicConditionalAgreement`
because no runtime data, path or environment changes in this theorem.
The existing termination block still removes invImage assumptions first.

Shared return replay excludes new symbolic/conditional heads by the original
fixed-source equality (`intro he hΓ; cases hv; cases he`). Runtime tuple/cons
field extraction excludes them using exact constructor inequalities in its
fixed source/target premises. Visible-spine transport excludes nonempty
symbolic/conditional spines; the physical conditional Read/Write cases close
with `subst_vars; cases hs`. No logical branch elimination is converted into
a physical constructor or a new allowed spine rule.

No new auxiliary definition, theorem statement, assumption, invariant field,
resource override or admission. **Saved:** yes. Next: single final five-target
build, whole-file timings, loaded axiom origins and preservation evidence.

### Checkpoint 2 — Five-target build/timings pass; origin loading in progress

The single final five-target build passed:5.48s wall/9.20s user/4.88s system.
Whole-file timings and source deltas:

| File | Wall | User | System | LoC +/− |
| --- | ---: | ---: | ---: | ---: |
| TotalSubstitution | 3.43s | 1.08s | 1.33s | +6/-0 |
| TransformReservedReturnShared | 3.11s | 1.26s | 1.33s | +14/-4 |
| VisibleSpinePreparation | 3.27s | 1.73s | 1.26s | +30/-22 |
| RuntimePreparation | 3.98s | 2.94s | 1.35s | +4/-0 |
| ContextRestoration | 4.30s | 2.23s | 1.26s | +5/-0 |

All owned files are warning-free and below60s wall. Initial exact-module
enumeration gives16/16,18/21,12/12,73/76 and8/8 standard-only respectively.
The origin audit is not yet complete: it correctly rejects an unloaded
SubtypeSteps.toSharedTransform body in TransformGiveBackShared. Load actual
defining bodies and continue the full per-root body/type traversal; do not
interpret unloaded dependency summaries as recovered origins.
Evidence: symbolic-thirteenth-build.log, symbolic-thirteenth-timing.log and
symbolic-thirteenth-axioms-initial.log. **Saved:** yes. No new admissions.

### Checkpoint 3 — Exhaustive loaded audit completed

The final exact-owning-module audit passes with **127/133 standard-only**
constants and six inherited-tainted constants, including every private and
generated companion. TotalSubstitution16/16, VisibleSpinePreparation12/12 and
ContextRestoration8/8 are entirely standard-only. TransformReservedReturnShared
is18/21; RuntimePreparation is73/76. No new admissions.

Every tainted root's actual body and type dependencies were traversed after
loading the defining modules. Rejected intermediate logs retain each
unloaded-body failure. No missing, unloaded or unidentified taint was accepted.
The exact inherited direct-origin matrix is:

| Owned tainted root | Loaded direct origin(s) |
| --- | --- |
| private return_sharedLoan_target | private RetargetSharedUnique.SubtypeSteps.sharedSubtype_true; private SubtypeStepsPreservation.SubtypeSteps.sharedSubtype_of_le_true |
| Env.returnReserved_sbToSl | same two origins |
| private sequence_return_views | private RetargetSharedUnique.SubtypeSteps.sharedSubtype_true |
| MatchPreparation.rebuild_cons | CyclicRepr.refl._mutual; private RetargetSharedUnique.SubtypeSteps.sharedSubtype_true |
| MatchPreparation.rebuild_tuple | same two origins |
| MatchPreparation.shared_image_bound | same two origins |

File qualifiers above locate the private declarations; the full Lean names
and each root's complete closure are retained in symbolic-thirteenth-axioms.log.
The local fixed-source shared replay and field extraction proofs are clean.
The generic sequence/retarget/reflexivity dependencies remain inherited; they
are not removed by changing a support contract, and their taint is not claimed
to refute these stronger consumers. **Saved:** yes. Remaining work: exact
consumer references, final source/interface/index checks and scratch cleanup.

### Checkpoint 4 — Preserved contracts, exact consumers and final handoff

All75 original theorem headers match task-start and HEAD exactly:
TotalSubstitution13, TransformReservedReturnShared20, VisibleSpinePreparation10,
RuntimePreparation25, ContextRestoration7. No theorem declaration was added.
All four owned support definitions are unchanged: finiteDecl, returnValueEnv,
Value.preparationChild and Value.sharedPreparationChild. All25 original support
blocks in the seven additionally checked support files are unchanged,
including the exact VisibleViewSpine and CurrentViewSpine definitions.
All23 protected declarations and all frozen Lean files match.

The whole-file manifest remains **72/73**, with only the acknowledged
external staged doc/Proofs/llbca.typ mismatch:

- Expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c.
- Observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd.

No rebaseline, revert, new rule/invariant, theorem-interface change, admission
or source-place/current-view traversal rule. Known25 repaired-campaign direct
obligations are unchanged; this is not a whole-repository admission count.

**Independent clean headlines.** Separate MCP axiom queries confirm
value_subst_wellFormed, return_restore_held, SharedSubtypeVT.cons_fields,
MatchPreparation.write_visible_image and SharedTransform.return_cyclicResLoan
use only propext/Classical.choice/Quot.sound. ContextRestoration's source
scanner flags the word `opaque` only in existing comments at20/148/223/253;
there is no opaque declaration or compiler/linter warning. The loaded
owning-module audit additionally certifies the entire substitution,
visible-spine and full held-context-restoration modules.

**Exact consumer map.** MCP symbol references are persisted with current
source text and enclosing declarations; all public owned names also have a
textual inventory. Paths below are relative to lean/BorrowCheck/LLBCA/Proofs
unless explicitly prefixed LLBC:

| Audited root | Current source consumer |
| --- | --- |
| private return_sharedLoan_target / sequence_return_views (inherited) | owned Env.returnReserved_sbToSl, TransformReservedReturnShared.lean:471/463 |
| Env.returnReserved_sbToSl (inherited) | Env.HardReady.perform_checked, Sim/Reorg/EndLifetimes/Schedule.lean:2617 |
| MatchPreparation.shared_image_bound (inherited) | SupportedMatchPreparation.finish_cyclic_observation, Sim/Call/Framing/Support/SupportedCyclicAccess.lean:48; MatchPreparation.finish_cyclic_observation, Sim/Refinement/Preparation/CyclicAccessPreparation.lean:111 |
| MatchPreparation.rebuild_tuple / rebuild_cons (inherited) | shared_access_preparation_fuel_supported, Sim/Refinement/Preparation/SharedAccessPreparation.lean:1297/1509 |
| Call.value_subst_wellFormed (clean) | TyVarCtx.WellFormed.layout_type, LLBC/Proofs/Sim/CodeOperands.lean:14 |
| Call.return_restore_held (clean) | restore_call_return_framed, Sim/Call/Return/ReturnFraming.lean:69; framed_pop_restore_held, Sim/Call/Framing/Reorganization/FramedSubtypeBlock.lean:175 |
| MatchPreparation.write_visible_image (clean) | finish_constructor_frameTransport, Sim/Call/Framing/Refinement/RefineFraming.lean:106; finish_constructor_caller_image, Sim/Call/Framing/Statements/MatchFraming.lean:71; MatchPreparation.finish_visible_constructor, Sim/Refinement/Current/VisibleCurrentConstruction.lean:335 |

Only owned consumers were revalidated in this batch. This source-reference
map neither certifies entire downstream consumers nor infers that a stronger
consumer is false from inherited taint. No downstream source was edited.

**External index activity:** the five owned source entries changed in the
index during this batch. Exact before/after blobs and both complete index
snapshots are persisted. No assistant staging, commit, push, reset or index
restoration was issued; the observed external index is preserved.

**Persistent evidence:** symbolic-thirteenth-source-start.json;
symbolic-thirteenth-index-start.txt/-final.txt/-delta.json;
symbolic-thirteenth-build.log and -timing.log;
symbolic-thirteenth-audit.lean, -axioms.log, -audit-summary.json and all
rejected initial/load1–load5 audit logs;
symbolic-thirteenth-preservation.py/.log/.json;
symbolic-thirteenth-mcp-references.json, -mcp-verification.json,
-semantic-consumers.json and -source-consumers.json in the session files.
The executable audit checker was copied before scratch deletion.

**Disposition:** all five targets converge,127/133 standard-only, six exactly
traced inherited-tainted constants, zero new admissions. All five complete
files are below60s wall with CPU recorded. Source/report saved; assigned
scratch removed. No global build, next frontier, staging, skill/aggregator
edit, nested writer, reviewer or broad sorry campaign. Parent owns whole-build
validation, the staging checkpoint, the later easiest-first campaign and the
single final independent review.
