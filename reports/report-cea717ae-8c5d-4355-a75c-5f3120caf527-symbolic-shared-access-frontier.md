# Shared-access and nested-read frontier

**Status at 2026-09-30 09:28 UTC**

**Final outcome:** three modules repaired standard-axiom-only; SharedAccess
restored with one documented, fully refuted existing kernel arm and three
tainted wrappers. This does not establish general shared-access simulation or
refute preparatory multi-step reorganization.

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: `Sim/Rvalue/SharedAccessHelpers.lean`, `Typing/SharedReservedAccess.lean`,
`Sim/Rvalue/SharedAccess.lean`, `Sim/Rvalue/NestedReadRelocation.lean`,
this report and optional `lean/SymbolicSharedAccessScratch.lean`.
All rules and invariants frozen; no other edits, staging, commits, nested agents
or intermediate reviews. Previous conditional work is partial and is not resumed.

### 1 — Baseline and dependency plan

Source sizes: SharedAccessHelpers634 lines, SharedReservedAccess173,
SharedAccess997, NestedReadRelocation569. Protected23 declarations match.
Read the primary helper/root-observer/nested-path sources.

Repair helper observers and mirrors first, refresh only their explicit targets,
then repair SharedReservedAccess and SharedAccess. The latter's weaker output
allows a conditional shared-subtyping the requested type for empty projections;
the previous exact-singleton reflection counterexample does not refute it.
For nonempty projections, construct and verify every hypothesis of any claimed
counterexample before admitting an existing universal theorem. Nested relocation
is an independent physical-path repair; preserve hidden actual payloads.

**Status:** initial source investigation; no proof changes yet.

### Checkpoint 1 — Foundational helpers and nested reads repaired

**Status:** both actual-file MCP checks `success:true`, no diagnostics.
`SharedAccessHelpers.sharedAccessBlockedAux_transport` now explicitly handles
Literal-Value, Symbolic-Elim/Subtype and both conditional subtype constructors:
their source observer is `False`, so no weakened observer is needed.
The two Copy cases and final value-shape inversion were extended similarly.
`Capa.Sim`, both blocked observers, AccessFuel and all contracts are unchanged.
Physical PlaceEval composition/output helpers already compile unchanged.

`NestedReadRelocation` needed exactly five missing Write-IfThenElse cases:
head preservation is `rfl`; four mutable/reserved endpoint exclusions use
constructor incompatibility. `MutRead.ancestor_head` already matched the
current ADT witness; the parent’s suspected arity issue was not reproduced,
so no gratuitous change was made. NestedPath and mutableSpineHead unchanged.
The complete physical-path module now compiles without a new admission.

**Saved:** yes. **Next:** refresh only repaired helper imports, then compile
SharedReservedAccess and inspect the main shared-access obligations.

### Checkpoint 2 — Reserved shared-root consequences repaired

**File:** `Typing/SharedReservedAccess.lean`.
**Status:** actual-file MCP clean. `SharedReservedRoot.transport` handles the
five new subtype cases through its existing False source cases; Copy handles
symbolic/conditional source cases the same way. The observer definition did
not need adaptation. All exported transport/access/copy/ADT consequences retain
their exact guarantees.

The repaired `SharedAccessHelpers` target was refreshed once (1.9s) to supply
its previously missing olean. This was an explicit dependency refresh, not a
proof-iteration/global build. **Saved:** yes.
**Next:** refresh SharedReservedAccess and inspect SharedAccess itself.

### Checkpoint 3 — Existing shared-access guarantee genuinely refuted

**Declarations:** `SharedAccessCounterexample.full_invariant_counterexample`
and `SharedAccessCounterexample.kernel_counterexample`, before the old kernel
in `SharedAccess.lean`.
**Status:** both proved and independently axiom-checked by `lean_verify`:
exactly `[propext, Classical.choice, Quot.sound]`, no warnings.
Actual-file range diagnostics returned UNKNOWN twice; prescribed per-file
fallback showed no errors in either counterexample, only the old later kernel's
literal arity and five missing constructor cases.

**Concrete full-invariant witness:**
```text
Γ.live = {a}; Γ.frozen = ∅; Γ.constraints = ∅; D = Δ = empty
r ↦ shrBorrow 0 [] a (tuple[bool]) (some a) (tuple[bool])
l ↦ shrLoan true 0 (some a)
      (ifThenElse 0 true
        (tuple[literal ⟨false,bool true⟩])
        (tuple[bool]))
```
Every full invariant field is proved, including loan uniqueness, shared
linkage, all lifetime validity, cycle closure, counted acyclicity, and both
symbol fields (there are no physical symbolic literals). Shared linkage uses
`SharedSubtypeVT.ifThenElseElim`: both conditional branches have the tuple view.

BC genuinely accesses `(*r).field0` immutably as `bool`. There is **no**
LLBCα `Place` result at that place, of *any* value or physical path: dereferencing
`r` reaches the unique shared-loan's conditional payload, and the remaining
field projection cannot be consumed by any frozen PlaceEval constructor.
Thus this refutes the existing weaker `access_shared`, not only exact
singleton reflection.

The kernel witness separately gives full source invariant, physical payload
origin `ρ=⟨1,[loan]⟩`, `SharedSubtypeVT payload (tuple[bool])`, both lifetime
validity premises, `Env.ZeroReach Ω ∅ payload` and
`AccessFuel Γ 1 (tuple[bool]) [field0] immut bool [field0]`, but no PlaceEval
result. Instantiate the original private kernel with `n=1`, `V=∅`,
`m=Ω.loanSet.card`, `pre=ρ`, `P₀=[field0]`, `σ₀=tuple[bool]`; the remaining
subset/cardinality/equality/capability premises are reflexive or empty-set facts.

**Consequence:** the existing kernel's `SharedSubtypeVT.ifThenElseElim` arm
cannot be proved under the frozen statements. This is an independently proved
counterexample, not tactic failure. Its later wrappers will inherit an honest
TODO admission. No conditional PlaceEval rule or strengthened hypothesis will
be introduced. This still says nothing against preparatory multi-step Reorg.

**Saved:** yes. **Next:** repair all sound literal/symbolic/conditional-congruence
arms; retain a precisely documented admission only in the refuted elimination
arm, then enumerate exact transitive axiom impact.

### Checkpoint 4 — Main shared-access file restored with one honest blocker

**Status:** whole actual-file MCP `success:true`; the sole diagnostic is the
expected `declaration uses sorry` warning on the existing private
`placeEval_shared_subtype_aux`.

The literal arm now retains the original shared-literal derivation through
`hwhole`, rather than omitting its new subtype premise. Symbolic-Elim,
SymbolicSubtype and both conditional congruence arms are proved: their BC
target is atomic/unresolved conditional, so only BC Access-Base applies, and
the concrete original value plus its entire shared relation is returned.
All previous non-symbolic proof arms remain intact.

Only the independently refuted `SharedSubtypeVT.ifThenElseElim` arm contains
a `sorry`, immediately preceded by `TODO(placeEval_shared_subtype_aux)` naming
both complete counterexamples and the missing source-place conditional
projection. This is one newly documented false existing theorem; its
public `placeEval_shared_subtype` / `access_shared` wrappers retain their
statements and must be reported as tainted, not as standard-only successes.
No other new admission was introduced.

**Saved:** yes. **Next:** exhaustive four-module constant audit, direct
admission/consumer inventory, targeted build/timings and frozen-source checks.

### Checkpoint 5 — Exhaustive owned-constant axiom inventory

Actual-file MCP audit scanned constants by owning module with
`Environment.getModuleIdxFor?` and `Lean.collectAxioms`, including all private
and generated declarations:

| Module | Constants | Standard-only | sorryAx closures |
|---|---:|---:|---:|
| SharedAccessHelpers | 75 | 75 | 0 |
| SharedReservedAccess | 32 | 32 | 0 |
| SharedAccess | 93 | 89 | 4 |
| NestedReadRelocation | 38 | 38 | 0 |
| **Total** | **238** | **234** | **4** |

Exactly one direct admission: private
`_private.BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess.0.BorrowCheck.LLBCA.placeEval_shared_subtype_aux`.
Exactly three indirect owned consumers:
`BorrowCheck.LLBCA.placeEval_shared_subtype`,
private `...SharedAccess.0.BorrowCheck.LLBCA.placeEval_shared`,
`BorrowCheck.LLBCA.access_shared`.
No counterexample theorem or companion is tainted; no other nonstandard axioms
occur. Existing imported admissions are unused by all remaining owned constants.

Final four-target build passed, 801 jobs, **7.70s** wall.
New SharedAccess elaboration **5.7s**; NestedReadRelocation **2.0s**.
Expected direct-admission warning only in SharedAccess; no actionable linters.

**Saved:** yes. **Next:** per-file benchmarks, outside-owned source callsite
inventory (without global rebuilding), frozen checks and scratch cleanup.

### Checkpoint 6 — Final handoff, timing and downstream impact

**Status at 2026-09-30 09:39 UTC**

**Bounded task outcome:** complete repairs for SharedAccessHelpers,
SharedReservedAccess and NestedReadRelocation. The existing SharedAccess
guarantee is genuinely false for nonempty projections through a conditional
shared-loan payload; the complete independent counterexamples remain proved.
The existing private kernel has one directly preceding TODO admission only
in that refuted elimination arm. Its two public and one private wrapper
remain honestly tainted. No statement, language rule or invariant was changed
to hide the failure. No further namespace-conditional work was attempted.

**Per-file definitive benchmarks:**

| File | Wall | User | System | Diagnostics |
|---|---:|---:|---:|---|
| SharedAccessHelpers.lean | 3.76s | 1.31s | 1.66s | none |
| SharedReservedAccess.lean | 3.20s | 1.00s | 1.39s | none |
| SharedAccess.lean | 7.18s | 5.54s | 1.51s | expected documented-sorry warning |
| NestedReadRelocation.lean | 3.29s | 1.33s | 1.37s | none |

All files and proofs are below60s. The final combined explicit-target build
passed; no global/default build or unrelated proof repair was run.
Individual `lean_verify access_shared` explicitly reports `sorryAx` as expected.
Both counterexample theorems report only standard axioms. Exhaustive owned
closure result remains **234 standard-only / 4 sorryAx closures out of238**.

**Outside-owned source consumers**, found with Lean LSP references and mapped
to enclosing declarations (no outside module edits/build claims):

| Export consumed | Source declaration / path under `Sim/` |
|---|---|
| access_shared | `matchPlace_cons`, `matchPlace_adt`, `matchPlace_constructor_view` — `Refinement/ViewUpdate/ViewUpdate.lean` |
| access_shared | `rvShrBorrowBorrow_sim` — `Rvalue/Rvalue.lean` |
| access_shared | `opCopy_sim_held` — `Operand/Operand.lean` |
| access_shared | `opCopy_sim_held_framed` — `Call/Framing/Operations/CopyFraming.lean` |
| placeEval_shared_subtype | `rvShrBorrowBorrow_sim`, `rvShrBorrowLoan_sim` — `Rvalue/Rvalue.lean` |
| placeEval_shared_subtype | `refinePlace_frameTransport` — `Call/Framing/Refinement/RefineFraming.lean` |
| placeEval_shared_subtype | `refinePlace_sim` — `Refinement/RefinePlace.lean` |
| placeEval_shared_subtype | `Env.WellFormedAndLive.accessCoherent` — `Paths/ReservedAccessCoherence.lean` |
| placeEval_shared_subtype | `refinePlace_caller_image` — `Call/Framing/Statements/MatchFraming.lean` |

These are twelve callsites in eleven distinct source declarations. They consume
the newly documented tainted exports; their wider transitive closure is outside
this four-module batch and was not silently presented as standard-only.

**Preservation:** all **73 frozen source hashes** and **23 protected declarations**
match. `Capa.Sim`, `AccessFuel`, both blocked observers, `SharedReservedRoot`,
`mutableSpineHead` and `NestedPath` definitions were not changed.
`git diff --check` passes. No aggregator/skills/reference/generator edits.
The owner staged the four files during execution; the worker performed no
staging, commits, pushes or index restoration.

**Proof deltas:**

| File | Added | Removed |
|---|---:|---:|
| SharedAccessHelpers.lean | 7 | 2 |
| SharedReservedAccess.lean | 4 | 2 |
| SharedAccess.lean | 336 | 4 |
| NestedReadRelocation.lean | 7 | 2 |

The only temporary file was `lean/SymbolicSharedAccessScratch.lean`; removed
after the complete audit. All proofs and counterexamples are saved on disk.
The new report is retained. No intermediate reviewer was dispatched.

**Audit reproduction:** import SharedAccess and NestedReadRelocation into a
scratch, then use the previous reports' exact `Lean.collectAxioms` loop with
the four module names from Checkpoint5. Iterate every `env.constants` entry
whose `getModuleIdxFor?` names that module, including private companions;
filter only `propext`, `Classical.choice`, `Quot.sound`. Log every remaining
axiom rather than treating the four expected `sorryAx` closures as passed.

**Next frontier decision:** do not assume `access_shared` available as a sound
oracle for nonempty source projections. An eventual repair needs a genuine
preparatory reorganization argument or an owner-approved rule/contract change;
this batch makes neither and does not mistake the existing weaker empty-access
conditional result for an exact symbolic flag.
