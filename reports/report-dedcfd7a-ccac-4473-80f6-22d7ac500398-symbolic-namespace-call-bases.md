# Retarget/call bases and finite symbolic namespace support

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 03:44 UTC

### 1 — Scope and baseline

Own the eight registered Retarget/call roots, two new proof-only Symbols
modules, and this report. Prior sources/reports and all rule/invariant/main
simulation declarations remain frozen. No nested agents or git mutations.

Before edits all73 current frozen hashes and23 protected declarations match.
Each existing root's complete closure excludes all10 pending environment/core
roots and the known false extraction/shared-view helper modules.

Part1: migrate only required proofs, validating clean files unchanged.
Part2: prove algebra/support facts for existing symbol operations, plus fresh
injective namespace adaptation preserving only visible support. BC freshness
outside visible images must suffice even when hidden images collide.
No runtime renaming, Δ-symbol map, or main contract change. Report saved.

### Checkpoint 1 — Retarget/linkage/borrow-graph bases

Retarget, RetargetDefs and Entry/Fresh pass MCP unchanged. Their contracts and
fresh lifetime/type-substitution construction remain exact.
LinkedSubtype extends only proof cases: symbolic/literal leaves have no
ordinary borrow linkage; conditional congruence and elimination use the
actual child's ReadProperty IH. Every path-element split now covers the
transparent conditional step. `rootLinked` and the public linkage guarantee
are untouched.

BorrowDep extends six observer inversions to reject symbolic/conditional
roots as mutable/cyclic loans or borrows. `toBorrowCurrent` required unfolding
its `toMutOrCyclicBorrow` fallback too. Graph definitions, ZeroReach, acyclicity,
counts and premises remain unchanged. Both edited files pass full-file MCP
without diagnostics/admissions. Sources saved.

### Checkpoint 2 — Call substitution bases

Signature, Instantiation and SubstitutionLifetimes pass complete-file MCP.
Added symbolic identity/lifetime-free cases and branchwise conditional cases
to support-based substitution equality, validity, WF name transport, fixed
lifetime substitution, and substitution commutation. Existing source
symbol-freedom, binder, lifetime/type-variable and function-WF hypotheses stay
unchanged; no source contract or substitution definition was altered.

The `wellFormed_names` symbolic case needed plain `simp` to close `True → True`;
explicit WF unfolding alone left that arrow, while adding WF to full simp
produced an unused-simp-argument warning, now removed. All eight existing
roots converge with no admissions. Sources saved; begin the two new
proof-only namespace modules.

### Checkpoint 3 — Identity and fresh injective namespace extension

New BC/Proofs/Symbols currently passes whole-file MCP. Generic finite
fold-union membership/cons lemmas and `Value.substSymbols_id` are proved by
explicit structural cases, retaining constructor-layout and bottom annotations.
Identity required explicit `id_eq` at symbolic/conditional guards.

`BC.SymbolId.fresh_namespace` is fully proved:
```lean
Function.Injective σ → V ⊆ U → s ∉ V.image σ →
∃ t σ', t ∉ U ∧ Function.Injective σ' ∧ σ' t = s ∧
  ∀ u ∈ V, σ' u = σ u
```
Choose `t.id = U.sup SymbolId.id + 1`, prove freshness by `Finset.le_sup`,
and set `σ' = Equiv.swap s (σ t) ∘ σ`. Equiv injectivity preserves σ's
injectivity, swap sends σt to s, and both swapped endpoints are outside visible
images (freshness plus injectivity/V⊆U), so visible images are fixed.
There is **no assumption s∉σ''U or surjectivity**. Hidden-frame collisions
are expressly allowed. Source saved before adding remaining algebra.

### Checkpoint 4 — Complete BC symbol algebra

BC/Proofs/Symbols passes full-file MCP with:
`Value/Env.substSymbols_id`, `substSymbols_comp`, `substSymbols_congr`, and
`symbols_substSymbols`. Composition is first σ then ρ, equal to ρ∘σ.
Congruence requires equality only on the frozen finite symbol support, and
support after renaming is exactly its Finset image, without injectivity.

Explicit Value.rec/list motives avoid importing the broad BC subtyping proof
module. Constructor-layout arguments and bottom annotations are left untouched
in both the function and support proofs. A fold/image motive needed an explicit
`(v : Value)` binder on its RHS; this was ordinary elaboration information,
not a tactic issue. Source saved; next converted-support inclusion and the
visible-environment namespace corollary.

### Checkpoint 5 — Converted value support inclusion

New LLBCA/Proofs/Symbols passes full-file MCP with
`latestFuture_symbols_subset` and `Value.toBC_symbols_subset`.
The latest future is supported by the original head plus snapshot support.
Value.rec explicitly covers every physical value constructor: retained fields
use the recursive inclusion, hidden currents may disappear, and reserved
latest views are bounded by their full stored support.

Constructor ADT layouts are ignored by both converted/source symbol support;
folded ADT argument support is retained. Conditional false reverses the BC
branch order but still includes the actual payload and alternative annotation.
The ADT Bool split required explicit `↓reduceIte`; no mathematical blocker.
No WF or liveness premise is needed for this purely syntactic inclusion.
Source saved.

### Checkpoint 6 — Visible environment namespace preservation

LLBCA/Proofs/Symbols passes complete-file MCP. `Env.toBC_symbols_subset`
resolves named current-frame bindings through filterMap and uses the reviewed
current-frame binding prefix; visible support is included in all-binding
internal support, including hidden frames.

Added Value/Env identity, composition, finite-image and congruence corollaries
for the existing toBCWithSymbols functions. Congruence is available both on
the minimal converted support and on the larger internal support.

The environment allocation corollary is proved:
```lean
Function.Injective σ → Ω.symbols ⊆ U →
s ∉ (Ω.toBCWithSymbols σ).symbols →
∃ t σ', t ∉ U ∧ Function.Injective σ' ∧ σ' t = s ∧
  (∀ u ∈ Ω.toBC.symbols, σ' u = σ u) ∧
  Ω.toBCWithSymbols σ' = Ω.toBCWithSymbols σ
```
It applies fresh_namespace with `V = Ω.toBC.symbols`, then BC finite-support
congruence. Hidden images are deliberately unconstrained. No Δ is renamed,
no runtime value is substituted, and no evaluation/main simulation theorem is
asserted. No sizeOf preservation claim is made. Both new modules saved; all
ten targets now converge without admissions.

### Checkpoint 7 — Final build, timings and complete clean audit

Targeted10-root build passed **799 jobs in4.148s**. The only warning replays
the old unused private BC box-peeling admission; all owned roots elaborate
without warnings:

| Root | Seconds | Audited constants |
|---|---:|---:|
| LLBCA/Retarget | 3.054 | 13 |
| LLBCA/Typing/LinkedSubtype | 3.294 | 12 |
| LLBCA/Sim/BorrowGraph/BorrowDep | 3.109 | 82 |
| LLBCA/Sim/Reorg/RetargetDefs | 3.018 | 13 |
| LLBCA/Sim/Call/Entry/Fresh | 3.054 | 13 |
| LLBCA/Sim/Call/Instantiation/Signature | 3.378 | 88 |
| LLBCA/Sim/Call/Instantiation/Instantiation | 3.138 | 17 |
| LLBCA/Sim/Call/Instantiation/SubstitutionLifetimes | 3.151 | 8 |
| BC/Proofs/Symbols | 3.118 | 81 |
| LLBCA/Proofs/Symbols | 3.217 | 108 |

Actual-file MCP scratch audit visits every constant whose defining module is
one of these roots, including private/compiler companions, then calls
`Lean.collectAxioms`. Exact results:
```text
Audited 435 constants; sorryAx dependents: []
Other nonstandard axioms: []
Excluded imported modules: []
```
All435 constants are standard-only. No direct admissions, admission-dependent
results, false-target blockers, or unproved freshness assumptions.
Compiled exclusions include all10 pending environment/core roots plus the
known extraction/shared-view modules. Both namespace freshness theorems also
pass `lean_verify` with standard axioms and no source warnings.

### Checkpoint 8 — Namespace regressions

Three actual-file MCP regressions pass, each with precisely
`[propext, Classical.choice, Quot.sound]`:
1. A visible named binding uses internal ID1, while a hidden frame uses ID0.
   With σ=id and requested BC ID0, the corollary picks t∉{0,1}, keeps σ′1=1
   and the visible converted environment unchanged, sends t to0, and necessarily
   changes the old hidden mapping σ′0≠0. Thus it genuinely exercises a collision
   inside σ''U but outside σ''V with **nonempty visible support**.
2. σ(n)=2n is injective but not surjective; desired BC ID1 is allocated while
   visible ID0 remains mapped to0.
3. Renaming a symbol in a constructor's layout argument leaves that layout
   unchanged, using support congruence on its empty non-layout support.

The concrete environment subset/membership checks could not be proved by
raw `decide` because reduction stopped on quotient equality transports.
Explicit support/conversion simplification discharged them. The subset check
needed `Finset.subset_iff` and `or_comm`, not insert reordering. Also annotated
the nonsurjective test's existential map codomain explicitly. No tactic
implementation investigation or proof bypass was needed.

Reproducible regression code (namespace BorrowCheck.LLBCA, import the two
new Symbols proof modules):
```lean
theorem hiddenFrameNamespaceRegression :
    let Ω : Env := ⟨[.binding (.named "visible") (.symbolic ⟨1⟩ ⟨false, .bool true⟩),
      .frame, .binding (.named "hidden") (.symbolic ⟨0⟩ ⟨false, .bool true⟩)]⟩
    ∃ t σ', t ∉ ({⟨0⟩, ⟨1⟩} : Finset SymbolId) ∧ Function.Injective σ' ∧ σ' t = ⟨0⟩ ∧
      σ' ⟨1⟩ = ⟨1⟩ ∧ Ω.toBCWithSymbols σ' = Ω.toBC ∧ σ' ⟨0⟩ ≠ ⟨0⟩ := by
  dsimp only
  obtain ⟨t, σ', ht, hi, he, hfix, hΩ⟩ :=
    Env.fresh_toBCWithSymbols
      ⟨[.binding (.named "visible") (.symbolic ⟨1⟩ ⟨false, .bool true⟩),
        .frame, .binding (.named "hidden") (.symbolic ⟨0⟩ ⟨false, .bool true⟩)]⟩
      (σ := id) Function.injective_id (U := {⟨0⟩, ⟨1⟩})
      (by simp [Env.symbols, Env.bindings, Value.symbols, Finset.subset_iff, or_comm]) (s := ⟨0⟩)
      (by simp [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Value.toBC,
        Literal.toBC, BC.Env.symbols, BC.Value.symbols])
  refine ⟨t, σ', ht, hi, he, hfix ⟨1⟩ (by
    simp [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Value.toBC,
      Literal.toBC, BC.Env.symbols, BC.Value.symbols]), ?_, ?_⟩
  · simpa only [Env.toBCWithSymbols_id] using hΩ
  · intro hzero
    have heq := hi (he.trans hzero.symm)
    exact ht (by simp [heq])

theorem nonsurjectiveNamespaceRegression :
    ∃ (t : SymbolId) (σ' : SymbolId → SymbolId),
      t ≠ (⟨0⟩ : SymbolId) ∧ Function.Injective σ' ∧ σ' t = ⟨1⟩ ∧
      σ' ⟨0⟩ = ⟨0⟩ := by
  have hinj : Function.Injective (fun s : SymbolId => (⟨2 * s.id⟩ : SymbolId)) := by
    intro a b he
    cases a with
    | mk a =>
        cases b with
        | mk b =>
            have hn := congrArg BC.SymbolId.id he
            simp only at hn
            have hab : a = b := by omega
            subst b
            rfl
  obtain ⟨t, σ', ht, hi, he, hfix⟩ :=
    BC.SymbolId.fresh_namespace hinj (U := {⟨0⟩}) (V := {⟨0⟩})
      (Finset.Subset.refl _) (s := ⟨1⟩) (by decide)
  exact ⟨t, σ', by simpa using ht, hi, he, hfix ⟨0⟩ (by simp)⟩

theorem layoutNamespaceRegression :
    (BC.Value.cons "T" 0 [.symbolic ⟨0⟩ .bool] []).substSymbols (fun _ => ⟨1⟩) =
      .cons "T" 0 [.symbolic ⟨0⟩ .bool] [] := by
  have h := BC.Value.substSymbols_congr
    (BC.Value.cons "T" 0 [.symbolic ⟨0⟩ .bool] [])
    (σ := fun _ => ⟨1⟩) (ρ := id) (by simp [BC.Value.symbols])
  exact h.trans (BC.Value.substSymbols_id _)
```

### Final handoff — 2026-09-30 04:11 UTC

All10 targets pass. Five existing proof files changed, three validate unchanged,
and two new Symbols proof modules provide the reusable namespace interface.
Every one of435 owned constants is standard-axiom-only; no admissions, tainted
companions, false claims, oracle constructors, or unproved freshness assumptions.

| File under BorrowCheck | Added | Removed |
|---|---:|---:|
| LLBCA/Proofs/Retarget.lean | 0 | 0 |
| LLBCA/Proofs/Typing/LinkedSubtype.lean | 40 | 24 |
| LLBCA/Proofs/Sim/BorrowGraph/BorrowDep.lean | 6 | 0 |
| LLBCA/Proofs/Sim/Reorg/RetargetDefs.lean | 0 | 0 |
| LLBCA/Proofs/Sim/Call/Entry/Fresh.lean | 0 | 0 |
| LLBCA/Proofs/Sim/Call/Instantiation/Signature.lean | 15 | 0 |
| LLBCA/Proofs/Sim/Call/Instantiation/Instantiation.lean | 5 | 0 |
| LLBCA/Proofs/Sim/Call/Instantiation/SubstitutionLifetimes.lean | 8 | 0 |
| BC/Proofs/Symbols.lean (new) | 265 | 0 |
| LLBCA/Proofs/Symbols.lean (new) | 251 | 0 |
| **Total** | **590** | **24** |

**Core guarantee:** for injective σ, visible V⊆internal-used U, and BC s fresh
outside σ''V, choose internal t∉U and injective σ′ with σ′t=s and σ′=σ on V.
Only a target-side swap is used. The environment corollary preserves its exact
old visible conversion. Hidden images can collide with s and may change;
surjectivity and freshness outside σ''U are not assumed. Layouts remain
untouched; no sizeOf invariance is claimed.

**Validation/integrity:** ten complete-file MCP passes, final targeted build799
jobs in4.148s, maximum isolated file3.378s. Both fresh lemmas pass lean_verify;
hidden-frame collision with nonempty visible support, nonsurjective-map and
layout regressions are standard-only. All73 frozen hashes and23 protected
definitions match. Source/compiled isolation scans pass. Existing-file diffs
and both complete new modules inspected; tracked/new-file whitespace checks pass.

Scratch removed; regression code remains above. No prior source/report,
reference, generator, skills, manifest, index/history, or frozen rule/invariant
was modified. No new import into definition-layer modules or main contracts.
Full call/RetargetComplete/RetargetLinks/state simulations are deliberately
untouched. Main evolving-σ contract adaptation remains a later explicit owner
batch. This bounded support is saved and ready for independent review, with
no whole-repository claim.
