# Twelfth-checkpoint frontier repair

**Status at 2026-09-30 17:19 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly
EndableArguments, TransformReservedReturn, TransformReservedActivate,
CyclicPreparation, this report and optional SymbolicBuildTwelfthScratch.
No staging, global build, nested agents, reviewer or broad sorry campaign.
All original interfaces, rules and support invariants remain protected.

### Checkpoint 0 — Full contracts and actual baseline inspected

All four source files have been read completely. Actual-file MCP reproduces
2/17/29/27 diagnostics respectively, all new constructor/physical-edge cases.
Source and index snapshots are persisted as symbolic-twelfth-source-start.json
and symbolic-twelfth-index-start.txt. Supervisor log:
symbolic-full-build-checkpoint-twelve.log. Initial source deltas are0/0.

EndableArguments requires BC structural endability of both conditional
alternatives. The reservation transforms require exact leaf/single-child
physical-edge exclusions; their existing reads/writes, source/promise/current/
future metadata, reservation records, owner uniqueness and counted trace
witnesses remain unchanged. CyclicPreparation explicitly uses the frozen
CurrentViewSpine, which excludes nonempty conditional/symbolic spines; its
conditional physical Read/Write cases must be ruled out by that actual
hypothesis, not by invented projection or unrestricted CyclicRepr reflexivity.
No source file edited yet. **Saved:** yes.

### Checkpoint 1 — Reservation transforms and checked cyclic preparation converge

Both transform modules and CyclicPreparation now have complete actual-file MCP
success:true and empty diagnostics. Transform repairs add only the missing
named `ifThenElse` physical-edge alternative to existing leaf/single-child
equations and the cyclic-reserved-loan child inversion.

CyclicPreparation preserves its original stronger checked-spine hypotheses:

```lean
| ifThenElse hv hP hr ih =>
    subst_vars
    cases hs
```

The analogous Write case includes the target equality before `subst_vars`.
The nonempty CurrentViewSpine value split excludes symbolic/conditional
sources by `cases hs` after an explicit path-edge split. No new physical
traversal rule or changed CyclicRepr/CurrentViewSpine/CyclicPreparation.

EndableArguments' structural branch is sound but the initial exact proof
exposed the existing opaque BC.Value.WellFormed equation: direct `hw.1`/`hw.2`
reports invalid projections until the predicate is unfolded. This is an
elaboration issue, not a failed mathematical contract. Next unfold the exact
constructor equation, retain both branch WF/liveness/endability hypotheses
and recheck the whole file. **Saved:** yes. **New admissions:0.**

### Checkpoint 2 — All four roots converge; exact BC branch contract retained

EndableArguments now has complete-file MCP success:true with no diagnostics.
The actual conditional WF equation is
`Compat D left right ∧ left.WellFormed D Δ ∧ right.WellFormed D Δ`,
not just the latter pair. MCP attempts rejected the simpler projections and
confirmed the following exact proof with empty goals/diagnostics:

```lean
| symbolic s τ => intro hw hl he; trivial
| ifThenElse s left right ihl ihr =>
    intro hw hl he
    simp only [BC.Value.WellFormed] at hw
    exact ⟨ihl hw.2.1 hl.1 he.1, ihr hw.2.2 hl.2 he.2⟩
```

The source compatibility premise is retained unchanged, while the endability
conclusion is the frozen structural pair. Both alternatives retain exactly
the caller constraints, callee killed context, frozen lifetimes and chosen
endable group from the original theorem. The initial unindented MCP insertion
was a parser error; after matching the case indentation, the tool exposed the
real conjunction shape. No tactic/resource changes or admissions were needed.
All four sources are saved and warning-free in actual-file MCP.
Next: the single four-target final build, complete-file timings, exhaustive
loaded audit and contract/index/consumer evidence. **Saved:** yes.

### Checkpoint 3 — Target build passes; audit loading and timing anomaly tracked

The single four-target build passed in4.53s wall/6.20s user/4.13s system.
Every owned target is warning-free; replayed admission warnings belong to
unowned dependencies. Source deltas vs HEAD: EndableArguments+5/-0,
TransformReservedReturn+17/-17, TransformReservedActivate+29/-29,
CyclicPreparation+16/-10.

The first exhaustive owning-module enumeration reports9/9,52/52,40/40 and
24/25 standard-only respectively. This is **not yet a completed origin audit**:
the checker correctly rejects an unloaded body at EnvWrite.cyclicRepr,
owned by Sim.Refinement.Refinement. Next add its actual `import all` and
continue until the complete body/type origin traversal succeeds.

Initial full-file wall/user/system timings are3.53/0.86/1.37,
3.28/1.67/1.35,3.30/1.81/1.36 and88.72/1.57/1.33 seconds.
The CyclicPreparation wall measurement exceeds60s despite only2.90s combined
CPU and a2.6s target build. The cause is not established by these timings.
Retain this measurement and rerun that file in isolation; do not silently
report it as meeting the threshold or change proof/resource settings.
Evidence: symbolic-twelfth-build.log, symbolic-twelfth-axioms-initial.log,
symbolic-twelfth-timing.log. **Saved:** yes. **New admissions:0.**

### Checkpoint 4 — Loaded origin audit passes; timing repeat below threshold

The completed audit enumerates every exact owning-module constant, including
private/generated companions: **125/126 standard-only**, one inherited-tainted.
EndableArguments9/9, TransformReservedReturn52/52 and
TransformReservedActivate40/40 are entirely standard-only.
CyclicPreparation24/25: only CyclicPreparation.of_root depends on
the existing CyclicRepr.refl._mutual admission. Its loaded path runs through
EnvWrite.cyclicRepr and Env.CyclicRepr.update. Adding `import all` for the
three actual defining modules made the exhaustive body/type traversal pass.
No missing or unloaded tainted body or unidentified origin was accepted.

The restricted current-spine read/image/write proofs and shared_spine are
independently standard-only; no unrestricted cyclic representation fact is
being presented as clean. There is no new direct admission and no claimed
counterexample to the stronger of_root contract.

Unchanged CyclicPreparation's repeat complete-file timing is
**3.77s wall/1.61s user/1.48s system**, meeting the60s threshold.
The88.72s wall outlier remains in the initial log and above; no cause is
asserted and no source/resource change was used to obtain the repeat.
Final audit: symbolic-twelfth-axioms.log. Repeat timing:
symbolic-twelfth-cyclic-timing-repeat.log. **Saved:** yes.

### Checkpoint 5 — Final preservation and consumer handoff

All106 original theorem headers are byte-identical to task-start and HEAD:
EndableArguments9, TransformReservedReturn47, TransformReservedActivate36,
CyclicPreparation14. No theorem or helper declaration was added. The owned
support definitions returnPath and CyclicPreparation are unchanged, as are
the24 original blocks in the six additionally checked support modules.
All23 protected invariant/support declarations and all frozen Lean files
match. The whole-file manifest is **72/73**, with only the acknowledged
unowned staged doc/Proofs/llbca.typ mismatch:

- Expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c.
- Observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd.

No rebaseline or revert, new rule/invariant/conjunct, source-place/current-view
conditional traversal, resource override, banned broadcast or admission.
The known25 repaired-campaign direct obligations are unchanged, not a
whole-repository admission count.

| Owned module | Constants clean/total | LoC +/− | Wall/user/system |
| --- | ---: | ---: | --- |
| EndableArguments | 9/9 | +5/-0 | 3.53/0.86/1.37s |
| TransformReservedReturn | 52/52 | +17/-17 | 3.28/1.67/1.35s |
| TransformReservedActivate | 40/40 | +29/-29 | 3.30/1.81/1.36s |
| CyclicPreparation | 24/25 | +16/-10 | 3.77/1.61/1.48s repeat |

The initial CyclicPreparation88.72/1.57/1.33s outlier remains recorded;
every file has a complete-file measurement below60s without source changes.
Separate actual-file MCP axiom checks confirm type_argument_endable,
returnReserved_reservedPairs, activateReserved_reservedPairs and
CyclicPreparation.shared_spine use only the three standard axioms.

**Exact consumer map.** MCP semantic references, supplemented by the
all-public-owned-name textual inventory, identify these headline uses
(paths relative to lean/BorrowCheck/LLBCA/Proofs):

| Audited root | Current source consumer |
| --- | --- |
| Call.type_argument_endable (clean) | type_argument_endable_lift, Sim/Call/Body/Context/BodyContext.lean:137; owned type_argument_endable_freeze at EndableArguments.lean:207 |
| Env.returnReserved_reservedPairs (clean) | Env.HardReady.perform_checked, Sim/Reorg/EndLifetimes/Schedule.lean:2590 |
| Env.activateReserved_reservedPairs (clean) | Env.activateReserved_wellFormed, Sim/Reorg/EndLifetimes/Transform/TransformReservedActivateShared.lean:432 |
| CyclicPreparation.shared_spine (clean) | MatchPreparation.shared_spine, Sim/Refinement/Preparation/MixedPreparation.lean:249 |
| CyclicPreparation.of_root (inherited) | MCP reports no references beyond its declaration |
| Call.type_argument_endable_freeze (clean) | MCP reports no references beyond its declaration |

Only of_root is tainted, through the loaded direct origin
CyclicRepr.refl._mutual. Source consumers outside the four owned targets
have **not** been revalidated; a clean callee is not a whole-consumer
certification. No downstream source was edited.

**External index activity:** the four current owned source entries were
externally staged during this batch. Exact before/after blobs and both full
index snapshots are persisted. No assistant staging/commit/push/reset or
index restoration occurred; the observed external index is preserved.

**Evidence:** session files symbolic-twelfth-source-start.json,
symbolic-twelfth-index-start.txt/-final.txt/-delta.json,
symbolic-twelfth-build.log, symbolic-twelfth-timing.log,
symbolic-twelfth-cyclic-timing-repeat.log, symbolic-twelfth-audit.lean,
symbolic-twelfth-axioms.log (plus both rejected-loading attempt logs),
symbolic-twelfth-audit-summary.json, symbolic-twelfth-preservation.py/.log/.json,
symbolic-twelfth-mcp-references.json, symbolic-twelfth-semantic-consumers.json
and symbolic-twelfth-source-consumers.json.

**Final disposition:** all four owned targets converge with the original
guarantees;125/126 standard-only, one precisely inherited origin, zero new
admissions. Sources/report are saved, checker retained and assigned scratch
removed. No global build, new frontier, aggregator/skill edit, nested writer,
reviewer, staging or broad sorry campaign. Parent owns the whole-build pass,
staging checkpoint and subsequent campaign; independent review remains
deferred to the single final review.
