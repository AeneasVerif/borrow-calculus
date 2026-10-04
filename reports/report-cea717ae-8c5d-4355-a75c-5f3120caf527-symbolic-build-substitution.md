# Lifetime substitution simulation repair

**Status at 2026-09-30 14:27 UTC**

Sole worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; ownership is exactly
Sim/Reorg/Substitution.lean, this report and optional SymbolicBuildSubstitutionScratch.
All language substitutions, rules, invariants and original theorem interfaces
are frozen. No global build, staging/commits, nested agents or reviewers.

### Checkpoint 0 — Prefix baseline and frozen substitution semantics

Read declaration inventory, first1100 lines of affected proofs and the frozen
concrete substitution definition. Actual-file MCP reproduces first-prefix
symbolic/conditional omissions and obsolete literal simp argument; no failed
dependency. Source file matches HEAD at entry. The old100-error-cap log is
not treated as exhaustive.

Lifetime substitution preserves whole Literal and symbol IDs, substitutes
both BC alternatives, and on concrete conditionals substitutes actual payload
plus alternative annotation while preserving guard and bit. Layout/type
annotations follow the frozen lifetime operation; no namespace commutation is
assumed. Work proceeds top-down in bounded lemma groups with actual diagnostics.

### Checkpoint 1 — Conversion and complete BC transport prefix restored

The first1284 lines now elaborate without diagnostics. Two filtered MCP retries
were inconclusive; the permitted definitive file check reports its first error
at1291 (the next concrete Forgettable theorem). Log:
`files/symbolic-substitution-prefix-1.log`.

Proved conversion commutation through concrete conditional actual child and
alternative (split saved bit), symbolic identity, BC compatibility/WF,
shared subtyping, and mutual ordinary subtyping/forgettability including both
conditional branches. All index images and compatible killed contexts are
retained. Explicit recursor placeholder lists now include the approved literal/
symbolic/conditional constructors in their actual declaration order.
Retired raw-literal simp argument removed. Opaque recursive BC substitution
needed explicit `simp only [BC.Value.substLifetimes] at ih ⊢` before constructor
applications; no semantic definition was changed.
**Saved:** yes. **Next:** concrete Forgettable/Frozen and frozen-type equivalence.

### Checkpoint 2 — Prefix through physical read inversion restored

All proofs before3391 now elaborate without errors/warnings. Filtered MCP
again returned unknown twice; the permitted definitive file check starts its
errors at3391, the subsequent fixed-shape inversion group. Evidence:
`files/symbolic-substitution-prefix-2.log`. No global build/error-cap changes.

Completed concrete Forgettable, BC/concrete Frozen transport, frozen-context
facts, all four ordinary/shared frozen-type equivalences, concrete local WF,
SharedSubtypeVT and physical Read transport, including actual conditional
payload and substituted annotation. IDs, bits and full Literals are unchanged.
The strict hidden-loan condition still uses the reverse deadness implication.

**Auxiliary completion:** private executable stepValue adds symbolic->none and
conditional->actual child only at .ifThenElse. Exact theorem
stepValue_eq_childAt proves equality with the frozen physical observer for
every value/path constructor, including optional retained values. Existing
equations are retained; Read.step_of_cons/cons_of_step and substitution
commutation now account for the new edge. No support invariant is changed.
Physical read inversion needs no injectivity of the lifetime map: source
values are reconstructed from original same-path reads.

**Saved:** yes. **Next:** endpoint inversions, live/loan support, full global
agreement and newly exposed post-error-cap proofs.

### Checkpoint 3 — Entire substitution module now elaborates

Whole-file MCP reports `success:true`, no errors or warnings, including the
formerly hidden post4377 suffix. No error-limit/resource settings were raised.
No new admission or false-claim disposition was needed.

Fixed-shape loan/borrow inversions explicitly reject symbolic/conditional
heads. Live support follows both BC alternatives and concrete payload plus
annotation; loan lists/IDs remain unchanged. New private
Value.substLifetimes_eq_symbolic proves exact full-Literal/symbol identity;
Value.substLifetimes_eq_ifThenElse recovers the same guard/bit with genuine
preimage payload/annotation equations.

Full environment agreement now pulls both physical reads back through
EnvRead.substLifetimes_inv and applies those exact inversions before the
original source agreement field. No injectivity, surjectivity, namespace
renaming or synthetic raw-literal agreement is assumed. Context-only WF
monotonicity reuses the same reads pointwise for both agreement fields.

The previously cap-hidden suffix (frozen-context growth, closed cycles,
var-frozen inverse-read provenance, weak value/list/environment WF and reserved
pair compatibility) now has explicit new cases. Original full SimInvariant
substitution, outer-frame map, counted acyclicity and public rename results
remain at their original statements.

**Auxiliary delta remains exactly:** two stepValue executable equations,
with exact stepValue_eq_childAt characterization. All semantic substitution
definitions and support/invariant declarations are unchanged.
**Saved:** yes. **Next:** final single-module build, exhaustive loaded axioms,
public/source-consumer checks, timing and preservation/interface audit.

### Checkpoint 4 — All367 owning-module constants are standard-only

The sole final single-module build passed:809 jobs,6.93s wall; the target
itself built in4.8s. Full isolated-file elaboration produced no diagnostics:
wall6.67s, user12.90s, system2.19s. User CPU above wall is consistent with
parallel elaboration; the full-file bound is comfortably below60s without
resource/error-cap overrides.

Exhaustive Lean.collectAxioms audit over exact module ownership reports
**367/367 standard-only**, including every private/generated constant.
There are no new/direct or inherited admission closures in this module.
Replayed imported sorry warnings do not enter any owned proof's axiom closure.
The checker uses import all and contains hard guards against missing/unloaded
tainted bodies or unidentified origins; there are no tainted roots to trace.
Actual-file MCP and persisted checker execution both pass.

All76 original theorem headers are unchanged. Three new proof helpers are
stepValue_eq_childAt and the exact symbolic/conditional substitution inversions.
The two existing executable/support declarations remain unchanged apart from
the precisely documented two stepValue clauses. Capa.substLifetimes is
byte-unchanged. All24 additionally checked SubstCompat/Contracts/Preserve
support declarations and all23 protected manifest declarations match.
Every frozen Lean file matches; total72/73 retains exactly the known staged
reference drift, with no additional mismatch.

**Saved:** yes. **Next:** individual full-invariant/rename headline checks,
source consumer references, remaining weak-WF support check and scratch cleanup.

### Checkpoint 5 — Complete dedicated substitution handoff

**Status at 2026-09-30 14:38 UTC**

The complete Substitution.lean target is repaired and validated:
**367/367 owning-module constants are standard-axiom-only**, including private
and generated companions. **New/direct admissions:0. Inherited admission
closures:0. Existing theorem-interface changes:0.**
The original capped error list is fully superseded by whole-file MCP success,
the final single-module build and diagnostic-free full-file benchmark.

| File | Wall | User | System | Added | Removed |
|---|---:|---:|---:|---:|---:|
| Sim/Reorg/Substitution.lean | 6.67s | 12.90s | 2.19s | 341 | 43 |

The full-file bound is below60s. Aggregate user CPU can exceed wall under
parallel elaboration; no long wall-only delay was observed in this sample.
The sole final single-module build passed in6.93s. Two earlier per-file
fallback checks were used only after the prescribed repeated inconclusive
filtered MCP responses; no global build or proof iteration by Lake occurred.

**Individual public headlines:** lean_verify confirms standard-only
Env.SimInvariant.substLifetimes, Env.WellFormedAndLive.freeze,
Env.WeakWellFormed.renameLifetimes, Env.toBC_substLifetimes,
Value.renameLifetimes_var_frozen and Env.ClosedCycles.renameLifetimes.
The exhaustive module audit additionally verifies all local ordinary/shared
subtyping, forgettability, frozen/liveness and physical-origin helpers.
A direct lean_verify spelling of the private generated numeric namespace was
rejected by its command parser; its actual constant is present and clean in
the exhaustive checked-environment inventory, not treated as verified from
that failed command.

**Physical provenance and semantic ledger:** lifetime substitution preserves
symbol IDs and full Literal payloads exactly; the new inversion helpers recover
both from actual same-path source reads. Conditional inversions retain guard
and bit and expose the original actual payload/alternative with exact
substitution equations. Both global agreement fields are transported from
those original reads. No injective lifetime map, surjectivity, hidden
freshness premise, symbol uniqueness or loan-freedom shortcut was introduced.
Full tight-context WF, source/result linkage, frozen outer frames, anonymous
droppability, closed cycles and counted acyclicity remain in the original
simulation conclusion.

The sole executable delta is the faithful two-case completion of private
stepValue. Exact stepValue_eq_childAt proves agreement with the fixed physical
observer for every value and edge. All previous clauses remain byte-identical;
Capa.substLifetimes and all semantic substitution definitions are unchanged.
BC conditionals substitute both alternatives; concrete conditionals substitute
only their actual physical payload and their stored BC annotation. No
namespace/layout/type-variable commutation or source-place conditional rule
is asserted.

**Source consumers:** Lean references locate the full
Env.SimInvariant.substLifetimes result at Reorg/Step.lean:67 inside
reorganization_substLifetimes_sim (starts55), and at95 inside
reorganization_collapseLifetimes_sim (starts78). It is also used at
Call/Framing/Reorganization/ReorgFraming.lean:95 in
reorganization_rename_frameTransport (starts85), and at114 in
reorganization_collapse_frameTransport (starts101).
Those unowned consumers were not edited or recompiled. This module contributes
no new or inherited admission origin to any consumer; no whole-project
success is claimed.

**Preservation checks:** all76 original theorem headers unchanged. The two
original proof-side executable/support definitions retain their original
semantics, with precisely the documented stepValue completion. All25
additionally checked SubstCompat/Contracts/Preserve/WeakWellFormed support
declarations and all23 manifest-protected declarations match.
Every frozen Lean source matches. The acknowledged staged-only external
doc/Proofs/llbca.typ mismatch is unchanged, so total72/73:
expected `a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`;
observed `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
No additional drift, rebaseline, reference edit or owner-work revert.

**Persistent evidence:** session files
`symbolic-substitution-prefix-1.log`, `symbolic-substitution-prefix-2.log`,
`symbolic-substitution-build.log`, `symbolic-substitution-timings.log`,
`symbolic-substitution-axioms.log`, `symbolic-substitution-audit.lean`,
`symbolic-substitution-frozen-check.json`, and `symbolic-substitution.patch`.
The audit records exactly367 owned constants and a nonzero module summary,
with no sorryAx/nonstandard axiom; its body/type traversal guards against
missing/unloaded/unidentified tainted roots.

**Final saved state:** maintained changes persistent, assigned scratch
removed, whitespace/style checks pass. No outstanding compiler goals,
temporary admissions, new unsafe/native_decide/broad broadcasting or resource
settings. No staging/commits/pushes, skill/aggregator edits, reviewer, nested
agent, global build or next-batch work. Parent owns the next end-to-end checkpoint.
