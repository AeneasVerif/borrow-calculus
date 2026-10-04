# Symbolic call/frozen follow-up

**Status at 2026-09-30 08:38 UTC**

Worker: `cea717ae-8c5d-4355-a75c-5f3120caf527`.
Owned proof files: `Sim/Call/Outcomes/OutOfFuel.lean`,
`Sim/Environment/FrozenForget.lean`, `Sim/Call/Return/Pop.lean`.
Optional scratch: `lean/SymbolicCallFrozenScratch.lean`; remove before handoff.
No other edits, no staging/commits/pushes. Rules/invariants and original
simulation guarantees frozen. Per-batch independent review explicitly waived;
one review remains at campaign end.

### 1 — Initial investigation and bounded objectives

Read the three owned files plus the repaired predecessor `Outcomes/Abort.lean`.
`outOfFuel_literal_arguments` must use opaque concrete literals
`⟨false, lv⟩`, matching the approved literal-evaluation rule and Abort's
faithful auxiliary interface.

`FrozenForget.allFrozen_iff` needs symbolic and conditional structural cases.
`forget_of_subtypeTransport` needs the new mutual subtype constructor cases
(trivial motive) and symbolic/conditional forget cases (semantic motive).
Its `SubtypeTransport` predicate is unchanged and must not be strengthened.

`popFrame_invariant_held` currently has full physical value-list equality
`hv` and bidirectional same-path `read_of_values_eq hv`. It nonetheless calls
the false loan-only generic `wellFormed_relocate`. Replace only that WF step
with direct field-by-field transport, including both symbolic agreement
fields and every previous linkage field. Preserve the exported theorem
statements and clean existing graph/cycle transport.

**Status:** source inspection; no proof edits yet.

### Checkpoint 1 — Literal call and frozen transport repaired

**Declarations:** `Call.outOfFuel_literal_arguments`;
`FrozenForget.allFrozen_iff`; `FrozenForget.forget_of_subtypeTransport`.
**Status:** proved; both owned files have actual-file MCP `success:true`,
no diagnostics. No admissions introduced.

The out-of-fuel auxiliary typing premise and constructed argument values now
use `.lit ⟨false, lv⟩`; the raw operand and the same call/fuel/outcome conclusion
remain unchanged. This follows the already repaired Abort helper exactly.

`allFrozen_iff` maps symbolic values to the two `True` predicates, and
conditionals through `and_congr` on both branches. The mutual forget transport
handles the five new subtype cases under the existing trivial motives;
symbolic forget is immediate, and conditional forget uses:
```lean
case ifThenElse =>
  intro K Α inside v τ₀ τ₁ s hv h₀ h₁ ih₀ ih₁ K' hm hΑ hall
  subst v
  simp only [BC.Value.AllFrozen] at hall
  exact .ifThenElse rfl (ih₀ K' hm hΑ hall.1) (ih₁ K' hm hΑ hall.2)
```
`SubtypeTransport` and all other support predicates remain byte-for-byte
unchanged. Both sides of the conditional use the same context/polarity.

**Saved:** yes. **Next:** remove Pop's false generic relocation dependency
using its full, bidirectional, same-path read correspondence.

### Checkpoint 2 — Pop's avoidable admission dependency eliminated

**Declarations:** new private `Call.wellFormed_of_values_eq`;
unchanged statements of `Call.popFrame_invariant_held` and
`Call.popFrame_invariant`.
**Status:** proved; Pop actual-file MCP `success:true`, no diagnostics.
`lean_verify BorrowCheck.LLBCA.Call.popFrame_invariant_held` now reports
exactly `[propext, Classical.choice, Quot.sound]`, with no warnings.

The new helper uses equality of complete physical value lists to obtain
bidirectional same-path reads. Every mutable/reserved/cyclic linkage field,
loan/borrow uniqueness, binding WF and lifetime validity is transported
directly. Shared-borrow place evaluation uses `PlaceEval.mapEnv id`, retaining
the exact original shared view. Both symbol fields are explicit:
```lean
symbolicAgreement := fun h₀ h₁ => hw.symbolicAgreement (back h₀) (back h₁)
symbolicConditionalAgreement := fun h₀ h₁ =>
  hw.symbolicConditionalAgreement (back h₀) (back h₁)
```
The entire old WF call and its obsolete local binding-WF/validity setup were
replaced by:
```lean
have hw' := wellFormed_of_values_eq hv h.core.wellFormedAndLive
```
Existing graph/cycle and anonymous-droppability guarantees are retained.
The false `wellFormed_relocate` is no longer called. No invariant or public
simulation statement was weakened.

**Saved:** yes. **Next:** complete three-module axiom audits, targeted build
and per-file timing, declaration/hash protection, scratch cleanup and handoff.

### Checkpoint 3 — Exhaustive validation and completed handoff

**Status at 2026-09-30 08:41 UTC**

**Batch status:** complete. All three owned modules are repaired without
blockers or new admissions. No reviewer dispatched or review wait imposed.
The next sole proof writer may proceed.

**Theorem outcomes:**

- `Call.outOfFuel_arguments`: retained, fully proved.
- `Call.outOfFuel_literal_arguments`: repaired with the approved nontransparent
  concrete literal representation; same code, call fuel1 and out-of-fuel result.
- `FrozenForget.allFrozen_iff`: both symbolic and conditional cases proved.
- `FrozenForget.forget_of_subtypeTransport`: new mutual cases proved without
  changing the original conditional guarantee or `SubtypeTransport`.
- `Call.popFrame_invariant_held` and `Call.popFrame_invariant`: original
  statements preserved, now **standard-axiom-only**. The generic false
  `Call.wellFormed_relocate` is untouched but no longer a dependency.

**Exhaustive axiom audit**, grouped by actual owning module using
`Environment.getModuleIdxFor?` and `Lean.collectAxioms`:

| Module | Constants checked | Nonstandard closures |
|---|---:|---:|
| Call/Outcomes/OutOfFuel | 10 | 0 |
| Environment/FrozenForget | 57 | 0 |
| Call/Return/Pop | 31 | 0 |
| **Total** | **98** | **0** |

This includes every private/generated/compiler companion, not only headlines.
Allowed axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.
Separate `lean_verify` calls on literal out-of-fuel, frozen transport and both
Pop invariant theorems report those standard axioms and no warnings.
All three actual-file MCP diagnostic checks are clean.

**Final targeted build:** one command for the three module targets passed,
810 jobs, **3.81s wall**. Lake target elaboration times:
OutOfFuel **1.9s**, Pop **1.9s**, FrozenForget **2.2s**.
Inherited warnings were replayed from BC/Subtyping, Core/Helpers and
Entry/EntryReloc; none taints any of the 98 owned constants.

**Final definitive per-file benchmarks:**

| File | Wall | User | System |
|---|---:|---:|---:|
| OutOfFuel.lean | 3.98s | 0.82s | 1.52s |
| FrozenForget.lean | 3.60s | 1.29s | 1.27s |
| Pop.lean | 3.37s | 0.96s | 1.31s |

All produced no diagnostics and every entire file is below60s.
No global/default build was run.

**Preservation/hygiene:** before and after, all **73 frozen source byte hashes**
match and all **23 protected declarations** match. No manifests/rules/invariants
were edited. Final direct diff inspection confirms changes confined to the
assigned proofs and the faithful literal auxiliary API. `git diff --check`
passes. No staging/commits/pushes, skill edits or aggregator changes.
Only the explicitly owned scratch was removed.

**Per-file proof deltas:** OutOfFuel **+4/−4**; FrozenForget **+15/−1**;
Pop **+79/−21**. This report is new.

**Reproducible audit** (executed through actual-file MCP in the owned scratch,
removed after the successful result):
```lean
import BorrowCheck.LLBCA.Proofs.Sim.Call.Outcomes.OutOfFuel
import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForget
import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop
import Lean
open Lean in
run_meta do
  let env ← getEnv
  let targets := #[
    `BorrowCheck.LLBCA.Proofs.Sim.Call.Outcomes.OutOfFuel,
    `BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForget,
    `BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for target in targets do
    let mut checked : Nat := 0
    let mut failures : Nat := 0
    for (name, _) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? name then
        if env.header.moduleNames[idx.toNat]! == target then
          checked := checked + 1
          let axioms ← collectAxioms name
          let bad := axioms.filter (fun a => !allowed.contains a)
          if !bad.isEmpty then
            failures := failures + 1
            logError m!"NONSTANDARD {name}: {bad}"
    logInfo m!"{target}: {checked} constants; {failures} nonstandard closures"
    if checked == 0 then
      throwError "No owned constants found"
```

**Saved:** all changes are on disk. No pending proof goals or scratch remain.
