# Retarget linkage and borrow-graph proof wave

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 04:28 UTC

### 1 — Ownership, freeze and inherited support

Own only RetargetComplete, RetargetLinks, RetargetSharedUnique and
Sim/BorrowGraph/{RetargetAcyclic,ZeroBorrowGraph,ReorgBorrowGraph}. All previous
sources/reports and every rule/invariant/spec/retarget contract are read-only.
No nested agents, questions, git mutation or pending physical-place imports.

All73 frozen hashes and23 protected declarations match at baseline.
Every root closure excludes the six pending physical-place/environment modules.
RetargetComplete/Links exclude known admitted helper modules.
RetargetSharedUnique and all three graph roots already import
Typing.SharedViewPreservation. Its false subtype/subtype_of_le support must
be audited explicitly; an imported admission is not proof of its use.

Proceed topologically, preserving formal predicates and recording any real
counterexample or inherited taint rather than weakening claims. Report saved.

### Checkpoint 1 — Completion base and physical read helpers

RetargetComplete passes full-file MCP unchanged; exact retarget materialization
already uses proved backward/strictification/linkage support, not false
shared-view preservation.

Added two small reusable read lemmas in owned RetargetLinks:
`Read.no_owned_read_of_loanFree` derives a contradiction from an owned read of a
loan-free source using loans_subset; `Read.ifThenElse_payload` strips exactly
one physical conditional step when the read target is not the root itself.
The latter uses the existing single-child theorem and exact childAt equations.
No language rule or record contract is changed; both helpers are proof-only.
Saved source; the large containing file remains under repair.

Attention for the later graph files: recursive auxiliary observers must retain
their intended zero-distance edge meaning. Actual Env.BorrowDepAcyclic and
all frozen linkage/uniqueness/retarget structures must remain exact.

### Checkpoint 2 — Mutable-loan forward occurrence transport

`Subtype.mutLoanTargets` now closes in the actual file (MCP final case at
line995 reports no goals; no preceding error items). New scalar rules are
vacuous by `Read.no_owned_read_of_loanFree`. Conditional congruence strips the
source read, applies the actual-child IH at `hw.1`, then prefixes the target
read with `.ifThenElse`; conditional elimination omits that target prefix.
The branch sequence and lifetime/future-type conclusions remain exact.

Added only named impossible-if cases to old fixed-root childAt splits.
The first32 singleton-var path alternatives and all grouped path alternatives
are migrated; later occurrence families still need their semantic cases and
remaining singleton alternatives. No record/invariant statement changed.
Source saved; containing-file verification remains pending.

### Checkpoint 3 — RetargetLinks fully repaired

RetargetLinks now passes **whole-file MCP without diagnostics/admissions**.
The mutable-loan forward/backward, mutable-borrow forward/backward, shared-loan
origin-or-fresh and cyclic-link families all handle the new scalar and
conditional subtype constructors.

Conditional congruence strips the queried physical conditional prefix,
uses the actual-payload IH, and rebuilds the counterpart prefix. Elimination
adds/removes only that prefix in the appropriate origin/target direction.
Both branch lists and borrow traces erase `.ifThenElse`, so all original
record conclusions—including stored future comparisons, lifetime order,
fixed-current equality and fresh-loan alternatives—remain exact.
Cyclic links use their existing generic wrap/wrapLeft lemmas with the
conditional step. Scalar cases have no owned reads.

All old path-element splits gained explicit impossible-if alternatives;
no predicate/structure was modified. One direct `exact ih.read hi` in mutable
borrow elimination let expected-type inference choose the unstripped input
path. Destructing its existential and rebuilding the unchanged fields
resolved the ordinary elaboration mismatch. Sources saved.

### Blocker 1 — Shared-view preservation along SubtypeSteps is false

RetargetSharedUnique's private `SubtypeSteps.sharedSubtype_true` and public
`SubtypeSteps.sharedSubtype` previously delegated to the known false
SharedSubtypeVT.subtype. Their own hypotheses do not avoid its counterexample:
take D.empty, any Δ/Γ, source `symbolic ⟨0⟩ ⟨false, bool true⟩`, target
`lit ⟨false, bool true⟩`, and shared view `symbolic ⟨0⟩ bool`.
Source WF holds at ∅ in both modes, a single SubtypeSteps.step performs
Symbolic-Elim, and the source has the view by symbolic/literal reflexivity.
The target literal cannot have a symbolic shared view by constructor inversion.

The reserved scratch imports RetargetLinks, not SharedViewPreservation or
RetargetSharedUnique. `subtypeStepsSharedCounterexample` proves all hypotheses
and the negated conclusion; actual-file MCP reports only
`[propext, Classical.choice, Quot.sound]`.
No narrower true theorem follows for these unrestricted inputs. Replace the
private false proof's inherited admission use by an explicit local TODO+sorry;
retain both statements. The public wrapper remains tainted and is not claimed
proved. No other current declaration in this file calls either lift.

The rest of RetargetSharedUnique currently elaborates: shared-borrow origins,
shared-loan targets, place-evaluation transport and shared-loan uniqueness
have explicit scalar/conditional cases. Source Place remains opaque at a
conditional, so its new source cases use Base only and retain the actual
SubtypeSteps witness rather than inventing a projection.

### Checkpoint 4 — Shared retarget preservation separates from shared-view loss

RetargetSharedUnique passes complete-file MCP with exactly its one explicit
local admission warning. The two step/shared-view lifts are the documented
false obligations; the remaining families are repaired without using them.

New private `SharedLoanUnique.physicalChild` cancels a common physical prefix;
`SharedLoanUnique.ifThenElse` strips both conditional reads and restores the
common prefix. They establish conditional uniqueness preservation without
changing the SharedLoanUnique predicate. Scalar targets have no shared-loan
reads. Existing path/read inversion cases now reject impossible if roots.
All enclosing-index monotonicity and stored shared initial types remain exact.

Next graph migration is limited to faithful proof-local datatype observers:
zeroLoans and ownerZeroKeys must follow the zero-pointer conditional payload;
the recursive BorrowBound edge observer must inspect that same actual subtree.
Their old equations, relation parameters and bound hypotheses are retained.
Actual DirectBorrowDep/BorrowDep/Env.BorrowDepAcyclic invariants are not changed.
No BC/source-place conditional projection is introduced. Sources saved.

### Checkpoint 5 — Exact zero-distance observations and edge bound

RetargetAcyclic and ZeroBorrowGraph both pass whole-file MCP with no diagnostics.
Proof-local `zeroLoans`, `ownerZeroKeys`, and recursive `BorrowBound` each gain
the single faithful `.ifThenElse _ _ v _` actual-payload clause. Symbolic
remains an empty/no-edge leaf under the existing default. Every old clause is
unchanged; no loan/current key, path requirement, target-WF requirement, or
relation parameter was weakened.

Proved updated read↔zero-loan and read↔owner-key characterizations, subtype
preservation, arbitrary physical-write transport, and self-bound construction.
Physical conditional prefixes have derefCount0, branch list unchanged and
borrow trace unchanged. The exact read characterizations ensure the observers
include all real conditional-contained zero-distance edges, rather than
ignoring them.

`RetargetedBindings.borrow_zeroLoans_origin` and borrow-dependency acyclicity
now cover new impossible root-owner cases and continue to require the original
source/target environment WF hypotheses. Actual graph/invariant definitions
remain untouched. Sources saved; ReorgBorrowGraph is the final target.

### Checkpoint 6 — Reorganization graph transport closes

ReorgBorrowGraph passes complete-file MCP without diagnostics/admissions.
Ending/lifetime substitution recurse through the actual conditional child;
symbolic literals have no graph edges. Fresh-Symbolic replaces a scalar leaf
with another edge-free leaf. Add-IfThenElse wraps the selected physical value,
leaving its zeroLoans and BorrowBound unchanged. All actual reorganization
rules, graph invariants and theorem hypotheses stay exact.

Needed exact source-path reads for the three new reorganization constructors.
The existing imported `PlaceEval.outputEnvRead` exposes only an existential
path, and pending physical-place modules may not be imported. Added two
private helpers here:
`PlaceEval.borrowGraph_read` transports an EnvRead at the exact input prefix
to the exact output path by explicit constructor induction, including actual
shared/cyclic environment jumps; `Place.borrowGraph_read` starts at named
lookup. No new projection rule or source restriction.

Resolved normal elaboration issues: BorrowBound's well-founded definition
needed explicit `simpa only [Value.BorrowBound]` for wrapper introduction;
`apply hb.write` preserved implicit binding-index quantification where a direct
`exact` instantiated those indices too early. Sources saved.

All6 roots now elaborate via MCP. RetargetComplete unchanged; only the
independently refuted SubtypeSteps shared-view lift has a local admission.
Final targeted build/timing/complete taint audit next.

### Checkpoint 7 — Six-root confirmation and complete axiom impact

Final targeted build passed **788 jobs in3.822s**. Replayed warnings are the
known BC box-peeling and SharedViewPreservation admissions; the owned
RetargetSharedUnique warning identifies the explicit local shared-view chain
blocker. Isolated file elaboration:

| Root | Seconds | Audited constants |
|---|---:|---:|
| RetargetComplete | 3.047 | 2 |
| RetargetLinks | 7.331 | 208 |
| RetargetSharedUnique | 5.920 | 140 |
| Sim/BorrowGraph/RetargetAcyclic | 3.909 | 181 |
| Sim/BorrowGraph/ZeroBorrowGraph | 3.335 | 60 |
| Sim/BorrowGraph/ReorgBorrowGraph | 3.518 | 131 |

Actual-file MCP scratch traversed all constants defined by these six modules,
including private/compiler companions, then called `Lean.collectAxioms`.
Exact summary:
```text
Audited 722 constants; sorryAx dependents:
  _private.BorrowCheck.LLBCA.Proofs.RetargetSharedUnique.0.BorrowCheck.LLBCA.SubtypeSteps.sharedSubtype_true
  BorrowCheck.LLBCA.SubtypeSteps.sharedSubtype
Other nonstandard axioms: []
Excluded imported modules: []
```
Thus **720 standard-only constants**, **one direct admission**, and exactly
**one dependent public false claim**; no other source/compiler constant is
tainted. No independently true owned result consumes false support.
The previous inherited `SharedSubtypeVT.subtype` use was removed from the
false local lift; its upstream module remains imported as before.

Retarget completeness, shared-loan uniqueness, same-environment place
transport, cyclic links, binding retarget acyclicity, ReorgEnd acyclicity, and
Reorg.borrowBound all print exactly
`[propext, Classical.choice, Quot.sound]`. Separate lean_verify calls for
Reorg.borrowBound and shared-loan uniqueness report no warnings.
Maximum file7.331s; no heartbeat increases needed in this wave.

Compiled import exclusions include all6 pending physical-place roots, all4
false extraction modules, and Core.Helpers. Nothing consumes false insertion/
box-peeling support. Every owned-module admission dependency is enumerated above.

### Checkpoint 8 — Independent refutation and positive graph regressions

Before importing RetargetSharedUnique, the scratch imported only repaired
RetargetLinks and verified this complete counterexample:
```lean
private theorem literal_no_symbolic_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {lv : Literal} {s : SymbolId} {l : BC.Literal.Ty} :
    ¬ SharedSubtypeVT D Δ Γ (.lit lv) (.symbolic s l) := by
  intro h
  cases h with
  | lit hv ht => cases ht
  | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv | resBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | activatedResLoanSkip hv | activatedResBorrowSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv => cases hv
  | bot ht | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht
  | shrBorrowDeadRight ht | resLoanDeadRight ht | resBorrowDeadRight ht => cases ht

theorem subtypeStepsSharedCounterexample (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    BC.DeclCtx.empty.WellFormed ∧
    (∃ Α, (Value.symbolic ⟨0⟩ ⟨false, .bool true⟩).WellFormed BC.DeclCtx.empty Δ Γ Α true) ∧
    (∃ Α, (Value.symbolic ⟨0⟩ ⟨false, .bool true⟩).WellFormed BC.DeclCtx.empty Δ Γ Α false) ∧
    SubtypeSteps BC.DeclCtx.empty Δ Γ
      (.symbolic ⟨0⟩ ⟨false, .bool true⟩) (.lit ⟨false, .bool true⟩) ∧
    SharedSubtypeVT BC.DeclCtx.empty Δ Γ
      (.symbolic ⟨0⟩ ⟨false, .bool true⟩) (.symbolic ⟨0⟩ .bool) ∧
    ¬ SharedSubtypeVT BC.DeclCtx.empty Δ Γ
      (.lit ⟨false, .bool true⟩) (.symbolic ⟨0⟩ .bool) := by
  refine ⟨?_, ⟨∅, trivial⟩, ⟨∅, trivial⟩,
    .step (Α := ∅) (Λ := ∅) (.symbolicElim rfl rfl),
    .symbolicSubtype rfl rfl (.lit rfl rfl (.refl rfl)), literal_no_symbolic_view⟩
  constructor
  · intro T td h
    cases h
  · intro f fd h
    cases h
```
Its axioms are `[propext, Classical.choice, Quot.sound]`. All source-WF,
declaration-WF, subtype-chain and shared-view premises are proved.

Positive actual-file MCP regressions:
```lean
theorem conditionalZeroLoanRegression (s : SymbolId) (b : Bool)
    (ℓ : LoanId) (α₀ α : Lifetime) (τ : BC.Value) :
    (Value.ifThenElse s b (.mutLoan true ℓ α₀ α τ []) τ).zeroLoans = [ℓ] ∧
    Read (.ifThenElse s b (.mutLoan true ℓ α₀ α τ []) τ)
      [.ifThenElse] (.mutLoan true ℓ α₀ α τ []) ∧
    PathElems.derefCount [PathElem.ifThenElse] = 0 := by
  exact ⟨rfl, .ifThenElse rfl rfl (.base rfl rfl), rfl⟩

theorem conditionalGraphBoundRegression (R : LoanId → LoanId → Prop)
    (s : SymbolId) (b : Bool) (v : Value) (τ : BC.Value) :
    (Value.ifThenElse s b v τ).BorrowBound R ↔ v.BorrowBound R := Iff.rfl

theorem conditionalReadLoanOriginRegression {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {s : SymbolId} {b : Bool} {v out : Value} {τ : BC.Value}
    (h : Subtype D Δ Γ Α Λ (.ifThenElse s b v τ) out) :
    out.zeroLoans = v.zeroLoans := h.zeroLoans
```
First two use only propext; the last has the standard three axioms.
The path-count test required explicit `PathElems.derefCount`, since field
notation on the literal list resolves its underlying List namespace.

### Final handoff — 2026-09-30 05:03 UTC

All6 bounded roots elaborate. RetargetComplete is unchanged; five sources
changed. The exact retarget/linkage/uniqueness and graph preservation results
are proved independently of false support. The two unrestricted SubtypeSteps
shared-view lifts are independently refuted: one explicit private admission,
one dependent public wrapper, no further owned taint.

| File under LLBCA/Proofs | Added | Removed |
|---|---:|---:|
| RetargetComplete.lean | 0 | 0 |
| RetargetLinks.lean | 359 | 168 |
| RetargetSharedUnique.lean | 280 | 104 |
| Sim/BorrowGraph/RetargetAcyclic.lean | 28 | 2 |
| Sim/BorrowGraph/ZeroBorrowGraph.lean | 16 | 2 |
| Sim/BorrowGraph/ReorgBorrowGraph.lean | 75 | 0 |
| **Total** | **758** | **276** |

All722 owned constants were scanned:720 standard-only, one direct admission,
one dependent false public claim. Compiled and source exclusion scans pass.
The pre-existing upstream shared-view admission is not used by the repaired
true results. No old extraction/insertion/box-peeling admission is consumed.

Final build788 jobs,3.822s; maximum file7.331s. Every root has a successful
actual-file MCP verdict (one intentional admission warning); independent
counterexample and three graph regressions are kernel-checked. Separate
lean_verify checks confirm graph/uniqueness results.

All73 frozen hashes and23 protected definitions match. Mechanical existing
theorem-header comparison finds **zero changes**. Non-theorem declaration
comparison finds exactly the documented actual-payload clauses in the three
proof-local observers `zeroLoans`, `ownerZeroKeys`, `BorrowBound`; all other
predicates/structures, including source/target WF, closure, linkage,
uniqueness, DirectBorrowDep/BorrowDep/Env.BorrowDepAcyclic and Retarget contracts,
remain exact. No old observer clause or relation/count hypothesis changed.
Substantive diffs inspected; scoped whitespace checks pass.

Scratch removed; complete counterexample/regression code retained above.
No prior report/source, reference, generator, skill, manifest, index/history,
or pending physical-place source was edited. No document generation needed.
Stop before Move/Operands/state reorg/Refinement/Call execution; sources/report
saved and ready for independent review, not a whole-repository claim.
