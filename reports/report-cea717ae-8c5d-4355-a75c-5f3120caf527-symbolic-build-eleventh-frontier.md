# Eleventh-checkpoint frontier repair

**Status at 2026-09-30 16:49 UTC**

Sole worker cea717ae-8c5d-4355-a75c-5f3120caf527. Ownership is exactly
ReservedReturn, ReservedActivation, SharedPreparation, Finish, this report
and optional SymbolicBuildEleventhScratch. Rules/invariants/original interfaces
are frozen; no index writes, nested agents, intermediate review or global build.

### Checkpoint 0 — Actual baseline and small-root contracts inspected

Complete three smaller sources read. Actual MCP reproduces8/8/25 diagnostics.
Finish's original build log hit the100-error cap; that is not an exhaustive
inventory. Its actual MCP diagnostics and all four task-start sources/index
are persisted in session files/symbolic-eleventh-finish-baseline.json,
symbolic-eleventh-source-start.json and symbolic-eleventh-index-start.txt.

The smaller failures concern fixed reserved/leaf constructors and the frozen
CurrentViewSpine, which does NOT permit conditional descent. Finish begins
with actual-child transport under Value.EndLifetimes; the new conditional
relation has real physical payload and separate BC annotation premises.
Repair smaller roots first, then inspect/repair Finish prefixes and re-query
the newly exposed suffix. No error/resource options will be increased.
Initial per-file delta0/0. **Saved:** yes.

### Checkpoint 1 — Three smaller roots converge

ReservedReturn, ReservedActivation and SharedPreparation each have complete
MCP success:true with no diagnostics. The fixes are exact reserved/leaf
constructor exclusions and the unchanged CurrentViewSpine's nonempty-path
exclusions. All original witnesses, no-hard conclusions, chosen BC writes
and checked preparation contracts remain intact.
No new admissions or definition changes. **Saved:** yes.
Finish's first two child/read transport families and lifetime-validity
contracts have now been fully inspected; next repair those physical prefixes.

### Checkpoint 2 — Finish physical reads and local metadata preservation complete

Finish's entire prefix through Value.WellFormed.endLifetimes (currently before
line2804) is error-free in full-file MCP. Added actual conditional child
transport in both directions, preserving the same physical edge. Symbols
remain identical. BC validity/frozenness descends into both alternatives;
runtime noLifetimeFor continues to constrain only the actual payload, exactly
as frozen. The annotation's validity/WF/forgettability is transported by its
separate genuine BC.EndLifetimes premise.

Structural forgettability rebuilds `.ifThenElse rfl` from recursive payload
forgettability and `BC.Forgettable.endLifetimesCtx_alpha ... hfo hwf.2.1 ho`,
without conflating its index with runtime local WF. Local WF uses the real
payload ending plus CompatType.endLifetimes, not a synthetic projection.
Explicit unfolding is needed for opaque BCValueAllFrozenDeep/noLifetimeFor.

Full diagnostics now expose the remaining suffix: fixed-head ending
inversions, loan/borrow IDs, noLifetimeFor_read, place transport, full
environment agreement, ClosedCycles and graph endpoints. No temporary sorry,
cap/resource changes, or definitions modified. **Saved:** yes.

### Checkpoint 3 — Finish suffix read; only final environment/graph cases remain

The entire Finish source has now been inspected. Full MCP reports only13
remaining diagnostics: full environment's two agreement fields, four
reserved-partner source inversions, ClosedCycles' reserved-loan inversion and
the final toBorrowCurrent observer. Prefix through PlaceEval.endLifetimes is
error-free. Same physical paths, lifetime indices, runtime values and stored
metadata relations were retained. All owner/source IDs transport by exact
constructor cases; no conditional source-place traversal was added.

Next derive symbolic and conditional right inversions directly from the
actual Value.EndLifetimes relation. The former fixes the complete Literal/ID;
the latter fixes guard/bit but permits the actual payload and BC annotation
to undergo their own ending premises. Compose with actual same-path inverse
EnvRead to recover both original global agreements.
**Saved:** yes. **New admissions:0.**

### Checkpoint 4 — Finish and full frontier converge without admissions

Finish has complete-file MCP success:true, empty diagnostics. It now rebuilds
both global agreement fields by composing Env.EndLifetimes.read_right with
the new symbolic_right_inv/conditional_right_inv proofs. Full Literal/ID and
guard/bit identities come from the actual ending rule, not from loan-freedom
or a local-WF insertion shortcut. The annotation's ending is retained in the
conditional inversion instead of incorrectly claiming annotation equality.

The original phase-exit noLifetimeFor, actual Env.EndLifetimes, ClosedCycles,
exact chosen BC image, permissive/strict modes, outer frames and counted
borrow graph contracts are intact. All remaining reserved and observer cases
use exact source/head exclusions. No definition/interface/resource change,
new invariant conjunct, temporary sorry or new direct admission.
**Saved:** yes. **Next:** one final four-target build, timing, exhaustive
loaded owning-module audit, unchanged support/hash checks and consumer report.

### Checkpoint 5 — Final target build and loaded audit pass

The single final four-target build succeeded (6.71s wall, 12.92s user,
4.36s system). No whole-project build was run. Individual complete-file
wall/user/system timings:

| File | Wall | User | System | Delta vs HEAD |
| --- | ---: | ---: | ---: | ---: |
| ReservedReturn | 4.05s | 1.14s | 1.45s | +5/-1 |
| ReservedActivation | 3.19s | 1.49s | 1.29s | +8/-8 |
| SharedPreparation | 3.24s | 1.06s | 1.34s | +11/-10 |
| Finish | 5.18s | 9.44s | 1.63s | +200/-43 |

The exhaustive exact-owning-module audit covers private/generated constants
and recovers every tainted root's direct origins from loaded bodies **and
types**, rejecting missing/unloaded entries or unidentified taint:

| Module | All owned constants | Standard-only | Inherited-tainted |
| --- | ---: | ---: | ---: |
| ReservedReturn | 13 | 12 | 1 |
| ReservedActivation | 22 | 22 | 0 |
| SharedPreparation | 23 | 19 | 4 |
| Finish | 123 | 123 | 0 |
| Total | 181 | 176 | 5 |

No new admissions. Finish's entire module is independently standard-only,
including both new exact head inversions, full Env.WellFormed transport,
finish, finish_chosen, metadata graph preservation, and the full
Env.SimInvariant.of_metadataEnding. ReservedActivation is also entirely
standard-only. Separate MCP axiom checks confirm finish,
of_metadataEnding and resBorrow_activation_step.

ReservedReturn's cyclicResBorrow_return_step inherits exactly
Read.outerSharedLoans_alphaAt. SharedPreparation's Refine.toRaw,
InitialPreparation.trans and InitialPreparation.finish_constructor inherit
CyclicRepr.refl._mutual and SubtypeSteps.sharedSubtype_true;
EnvRead.prepare_constructor_initial additionally inherits
PlaceEval.normalize_adt_aux, sharedAdtHead_back and shared_constructorFields.
These are inherited obligations, not new counterexamples to these stronger
consumers. Logs: symbolic-eleventh-build.log, symbolic-eleventh-timing.log,
symbolic-eleventh-axioms.log. **Saved:** yes. Preservation and consumer
inventory are the remaining handoff work.

### Checkpoint 6 — Preservation, exact consumers and final handoff

All108 original theorem headers are byte-identical to task-start and HEAD:
ReservedReturn11, ReservedActivation19, SharedPreparation14, Finish64.
The only two new theorems are the private ending inversions recorded above.
Both owned support definitions (InitialPreparation and Capa.NoLifetimeFor)
are unchanged. All24 original support blocks in the six additionally checked
support modules are unchanged. The23 protected invariant/support declarations
match their approved snapshot (including the previously approved zero-deref
physical edge). All frozen Lean files match. The frozen-source manifest is
**72/73**, with only the previously acknowledged external staged
doc/Proofs/llbca.typ mismatch:

- Expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c.
- Observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd.

No rebaseline or revert was performed. There is no new rule, invariant,
support definition, hypothesis, admission, resource override or banned
proof broadcast in this batch. The known25 repaired-campaign direct
obligations remain unchanged; this is not a whole-repository admission count.

**External index activity:** six tracked entries changed since this batch's
saved index: HardStep, ViewUpdate, ReservedReturn, ReservedActivation,
SharedPreparation and Finish. Exact before/after blobs are retained in
symbolic-eleventh-index-delta.json and both full index snapshots. This is
external staging, not an assistant index operation. No staging, commit,
push, reset or index restoration was performed.

MCP references resolve the following current source consumers (paths below
are relative to lean/BorrowCheck/LLBCA/Proofs):

| Audited root | Current source consumer |
| --- | --- |
| cyclicResBorrow_return_step (inherited) | Env.HardReady.perform_checked, Sim/Reorg/EndLifetimes/Schedule.lean:2520 |
| Refine.toRaw (inherited) | source_statement_step, Sim/Call/Source/SourceExecution.lean:193; statement_sim, Sim/Statement.lean:320 |
| InitialPreparation.trans / finish_constructor; prepare_constructor_initial (inherited) | MCP reports no references beyond their declarations |
| resBorrow_activation_step (clean) | Env.HardReady.perform_checked, Sim/Reorg/EndLifetimes/Schedule.lean:2401 |
| finish (clean) | reorganization_endLifetimes_sim, Sim/Reorg/EndLifetimes/Run.lean:113; reorganization_endLifetimes_var_framed, Sim/Call/Return/CleanupRunFraming.lean:113; reorganization_endLifetimes_caller_framed, Sim/Call/Framing/Refinement/MetadataChoice.lean:120 |
| finish_chosen (clean) | reorganization_endLifetimes_caller_framed, Sim/Call/Framing/Refinement/MetadataChoice.lean:125 |
| of_metadataEnding (clean) | normalize_entry, Sim/Call/Entry/Normalize.lean:86 |
| BorrowDepAcyclic.metadataEnding (clean) | MCP reports no references beyond its declaration |

This is an exact source-reference map, **not** downstream validation. A clean
callee does not certify a whole downstream theorem, and an inherited origin
does not refute a stronger consumer. No downstream source was edited or built
as a new target.

The actual full-WF agreement transport is:

```lean
symbolicAgreement := fun hr hr' => by
  obtain ⟨v₀, hs, hv⟩ := hend.read_right hr
  obtain ⟨v₁, hs', hv'⟩ := hend.read_right hr'
  rw [hv.symbolic_right_inv] at hs
  rw [hv'.symbolic_right_inv] at hs'
  exact hwf.symbolicAgreement hs hs'
symbolicConditionalAgreement := fun hr hr' => by
  obtain ⟨v₀, hs, hv⟩ := hend.read_right hr
  obtain ⟨v₁, hs', hv'⟩ := hend.read_right hr'
  rw [hv.symbolic_right_inv] at hs
  obtain ⟨child₀, other₀, he, hi, ho⟩ := hv'.conditional_right_inv
  rw [he] at hs'
  exact hwf.symbolicConditionalAgreement hs hs'
```

**Persistent evidence:** session files symbolic-eleventh-audit.lean,
symbolic-eleventh-axioms.log, symbolic-eleventh-audit-summary.json,
symbolic-eleventh-preservation.py/.log/.json,
symbolic-eleventh-mcp-references.json,
symbolic-eleventh-semantic-consumers.json,
symbolic-eleventh-source-consumers.json, build/timing logs and index snapshots.
The audit checker is copied out before removing the assigned scratch.

**Disposition:** all four owned roots converge,176/181 standard-only,
five inherited-tainted, zero new admissions; every whole file is below60s.
Sources and report are saved; assigned scratch removed. No global build,
next frontier, aggregator edit, nested proof worker or reviewer was launched.
The single independent review remains deferred to the supervisor's final
campaign review as instructed.
