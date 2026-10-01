# Symbolic BC substitution, variance, and transport

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-29 23:46 UTC

Owned files: `BC/Proofs/{SubstDecl,Variance,VarianceTransport,SharedTransitivity,ToShared,SubtypeTransport}.lean`;
this report; optional reserved scratch file. Previous batches/reports are
read-only. No nested agents, semantic rule/invariant edits, or git mutations.

### 1 — Baseline

All 73 frozen hashes match with the approved presentation exceptions. The six
owned source files have no starting diff. Re-read current proof/MCP conventions.
Foundation review passed; the isolated `box_right_peel` admission must never
be used. Any newly refuted theorem will retain its statement, carry a directly
preceding `TODO(name)` block comment, and have an exact counterexample here.

Proceed topologically: SubstDecl → Variance → VarianceTransport →
SharedTransitivity → ToShared → SubtypeTransport. Actual-file MCP every
iteration; no global build loops. Sources saved: report only so far.

### Checkpoint 1 — Structural declaration substitution

**Context:** `SubstDecl.lean`, the first four `Value.induct` proofs:
`substDecl_substLifetimes`, `mem_substDecl_lifetimes`,
`substDecl_substDecl`, `ArityOk.substDecl`.

Supplied the required symbolic and conditional handlers. Symbols are fixed
by declaration/lifetime substitution. Conditionals commute branchwise; lifetime
membership splits the branch union and applies `h.elim ih₀ ih₁`; type-variable
boundedness splits `Finset.union_subset_iff`, then rewrites with both IHs.

The auxiliary `Value.ArityOk` now returns True for symbols and conjunction of
both branch arities for conditionals, preserving its "every ADT node" meaning.
`Value.WellFormed.arityOk` projects both branch WF premises and recurses.
No frozen invariant or theorem hypothesis changed.

**Verification state:** actual-file MCP range has empty diagnostics but
`success: false` (UNKNOWN). Source saved. Later missing cases still block
whole-file success; next check arity/compatibility and WF transport.

### Checkpoint 2 — SubstDecl completely verified

**Result:** actual whole-file MCP `success: true`, zero diagnostics/admissions.
All new structural and judgement cases close. Existing statements are unchanged.

`Compat.arityOk_iff` and both subtype arity equivalences use conjunction for
conditional congruence; elimination uses
`⟨fun h => ih₀.mp h.1, fun h => ⟨ih₀.mpr h, ih₁.mpr h⟩⟩`.
Compatibility substitution must first `simp only [Value.substDecl]` before
constructing `.symbolic rfl` or `.ifThenElse rfl`; attempting to infer the
symbol from a `by simp` equality left unresolved symbol metavariables.

Two private helpers now isolate conditional WF/compatibility:
`ifThenElse_wellFormed_compat` transports the existing branch compatibility
with the two branch IHs; its final compatibility uses `Compat.ofShape` only
after both source and target WF have been established.
`ifThenElseElim_wellFormed_compat` reconstructs source branch compatibility
via the common target:
```lean
⟨(ih₀.2 (ih₀.1.mpr h)).trans (ih₁.2 (ih₁.1.mpr h)).symm,
  ih₀.1.mpr h, ih₁.1.mpr h⟩
```
Both ordinary/shared `wellFormed_compat` recursors reuse these helpers.
Singleton widening uses `Compat.literalValue`, not equality of annotations.
Symbol subtype composes literal compatibility with the symbolic wrapper;
the inner reversed wrapper needs the qualified `Compat.symbolic`, since
dotted notation alone cannot infer its expected type.

**File saved:** yes. Next: Variance, no new rule/WF assumption needed.

### Checkpoint 3 — Variance modules need no source changes

`Variance.lean` and `VarianceTransport.lean` have no new constructor cases:
they induct over `WfVariance`, whose frozen grammar intentionally has no
symbolic/conditional constructors for declared types. Arbitrary substituted
arguments already flow through variance-indexed premises and the repaired
SubstDecl facts; adding language rules here would be incorrect and unnecessary.

Both files had two inconclusive actual-file MCP responses with independent
inspection between attempts. Prescribed definitive `lake env lean` checks
returned exit 0, zero diagnostics: Variance 3.672s; VarianceTransport 3.391s.
They remain unchanged. Final targeted build will refresh the full six-file
import chain, so stale oleans are not being accepted as the final validation.

**Next:** shared transitivity check; bridge cases; ordinary transport
inversions. No new admissions in this batch; source saved.

### Checkpoint 4 — Shared bridge and final transport closed

`SharedTransitivity.lean` needs no source changes. Repeated empty MCP replies
were followed by the prescribed per-file check: exit 0, no diagnostics, 3.091s.

`ToShared.lean / Subtype.toShared` adds all seven mutual-recursion handlers.
Symbolic subtype applies its literal IH with trivial literal WF. Conditional
congruence and elimination use both branch WF premises:
```lean
rw [Value.WellFormed.ifThenElse_iff] at hw₀ hw₁
exact .ifThenElse rfl rfl (ih₀ hw₀.2.1 hw₁.2.1) (ih₁ hw₀.2.2 hw₁.2.2)
```
Full actual-file MCP verifies it with no diagnostics.

`SubtypeTransport.lean / Forgettable.substDeclTrans` similarly extends the
mutual recursor. The important distinction is declared syntax versus substituted
arguments: symbolic values can be reconstructed directly; conditional values
at the head of a substituted declaration must arise from a type-variable
argument, since frozen `WfVariance` has no conditional constructor. In that
variable case the existing `hdr.varForget` transport handles arbitrary supplied
values, including conditionals. A private `WfVariance.not_ifThenElse` proves
the impossible declared-head case by 14 explicit constructor contradictions.

**Exact decisive branch:**
```lean
case fifThenElse =>
    intro Γ' Α₀ ins v τ₀ τ₁ s he h₀ h₁ ih₀ ih₁ hΓ p f hf
    have d : Forgettable D Δ Γ' Α₀ ins v := .ifThenElse he h₀ h₁
    subst he
    cases f with
    | ifThenElse s' f₀ f₁ => exact hf.variance.not_ifThenElse.elim
    | var a => exact hdr.varForget hΓ hf d
    | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
             fun _ he => by simp [Value.substDecl] at he⟩
```
The wildcard only groups constructor-disjoint impossible syntax, matching the
pre-existing inversion structure; semantic cases and recursor branches remain
explicit. Actual-file MCP returns `success: true`, no diagnostics/admissions.
All sources saved; final import-chain confirmation and axiom checks next.

### Checkpoint 5 — Explicit inversion cases and axiom boundary

For strict adherence to named-case style, expanded the two newly written
wildcard inversion branches in SubtypeTransport into all thirteen named
constructor-disjoint cases apiece. Their tactics are unchanged:
`⟨fun _ he => by simp [Value.substDecl] at he,
fun _ he => by simp [Value.substDecl] at he⟩`.
The old wildcard branches elsewhere were left alone. Actual-file MCP verifies
the final version with zero diagnostics.

**Axiom checks (`lean_verify`, all six modules):**
- `Subtype.wellFormed_compat`
- `WfVariance.substDecl`
- `SharedSubtype.substDeclTrans`
- `SharedSubtype.trans`
- `Subtype.toShared`
- `Forgettable.substDeclTrans`

Each returns exactly `propext`, `Classical.choice`, `Quot.sound`, and no
warnings. None depends on `sorryAx` or the isolated false box-peeling helper.
No new admission or false statement was encountered in this batch. All public
theorem statements are preserved; only the exhaustive auxiliary `ArityOk`
function gained datatype cases. Source saved.

### Checkpoint 6 — Final bounded handoff

**Status at 2026-09-29 23:53 UTC:** all six modules converge, ready for the
supervisor's independent review. No admissions or false-theorem blockers in
this batch. No theorem consumes the inherited box-peeling admission.

The single final targeted build succeeded (721 dependency jobs, 4.130s).
Its only warning was replayed from the read-only foundation
`BC/Proofs/Subtyping.lean:2958` (`box_right_peel`); no owned module emitted a
warning. Final actual-file MCP checks now return `success: true` and empty
diagnostics for all six modules, including the three previously inconclusive
unchanged modules after their import chain was refreshed.

| File under `lean/BorrowCheck/BC/Proofs/` | Final wall time | LoC delta |
| --- | ---: | ---: |
| `SubstDecl.lean` | 4.084 s | +195/−10 |
| `Variance.lean` | 3.473 s | unchanged |
| `VarianceTransport.lean` | 3.448 s | unchanged |
| `SharedTransitivity.lean` | 3.062 s | unchanged |
| `ToShared.lean` | 3.133 s | +21/−2 |
| `SubtypeTransport.lean` | 3.821 s | +95/−2 |

These are final per-file `lake env lean` timings against refreshed
dependencies. Each command exited 0 with no diagnostics; all are below 60s.
The final diff review found no change to public theorem hypotheses or
conclusions. The proof-only auxiliary `Value.ArityOk` was extended to new
datatype constructors; the invariant/header structures were untouched.

**Postchecks:** all 73 frozen hashes match the approved presentation baseline;
`git diff --check` passes. Source scan of all six modules has zero occurrences
of `sorry`, `axiom`, `native_decide`, `all_goals`, `any_goals`, or `<;>`.
No scratch file was needed or remains. No reference, generator, skills, previous
report, released proof module, or git index/history was modified.

**Outcome:** declaration substitution/commutation, arity and WF preservation,
ordinary-to-shared bridging, and header forgettability transport all repaired;
variance soundness and shared transitivity validated unchanged. No claim is
made about a full repository build or later proof families.

**File saved to disk:** yes (three modified proof files and this new report).
