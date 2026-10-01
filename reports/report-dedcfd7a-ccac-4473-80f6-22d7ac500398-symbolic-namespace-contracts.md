# Namespace-contract groundwork

Worker: dedcfd7a-ccac-4473-80f6-22d7ac500398.

## Baseline — 2026-09-30 06:18 UTC

Owned: new `Sim/Core/NamespaceContracts.lean`, new
`Sim/Core/NamespaceBridges.lean`, and public imports only in
`LLBCA/Proofs.lean`. This report is the only report edited. Sole writer, no
nested agents or git mutations. All previous proofs/contracts are read-only.

All73 frozen hashes and23 protected declarations match before editing.
The79-module source closure of reviewed Core.Contracts and Symbols excludes
pending MoveReloc/Moveable/TupleWf/ConsWf. Core.Contracts baseline SHA256:
`b6a6ceba48c9f486b9f651784b2daa7dcde1645161e36e142f75984f8b1d170c`.
Aggregator baseline SHA256:
`041b7e82b9d8b03e86ab215774785523d88be1a3f9af532fb159f6de4c273beb`.

### 1 — Quantifier design

`Outcome.SimWithSymbols` will preserve exactly the old out-of-fuel/abort
branches. Its state branch retains the full frozen `Env.SimInvariant` and
chooses one injective result map for the entire output environment, with
unchanged result and lifetime context.

`StmtSimWithSymbols`/`BlockSimWithSymbols` will parameterize the source map and
assume its injectivity. BC starts at `Ω.toBCWithSymbols σ`; LLBCα starts at the
unchanged Ω, with exactly the same syntax and fuel as the identity contract.
The result map may differ from the source map. These are target propositions,
not universally realized simulation theorems.

`ReorgSimWithSymbols` will be a result target: a real frozen LLBCα Reorg
witness, full final invariant, and one injective map yielding the exact
requested BC environment. It will not assert that every BC derivation has a
realization. Elementary bridges only choose identity where a corresponding
old exact witness already exists; none claims arbitrary-source-map simulation.

Remaining work after this bounded task includes actual evaluation/reorganization
realization, held-prefix agreement with a shared namespace, and unchanged-code
annotation/instantiation reasoning. Renaming ignores layouts, so no general
type-variable-substitution equivariance is assumed.

**Saved:** report on disk. No proof/source changes yet.

### Checkpoint 1 — Additive targets saved

NamespaceContracts contains all four definitions exactly as designed:
`Outcome.SimWithSymbols`, `StmtSimWithSymbols`, `BlockSimWithSymbols`,
`ReorgSimWithSymbols`. Actual-file MCP passes without diagnostics.
Reorganization has empty held prefix, matching the statement/state frontier;
it does not quantify over or assert an input BC derivation. A realization
theorem must supply that separately.

NamespaceBridges now contains the five elementary bridges and the aggregator
has one public import of it (transitively exposing contracts). First MCP result
for bridges is UNKNOWN (`success:false`, no diagnostics), not a success.
Will retry before any fallback. No admissions used in either new source.
One initial relative MCP path was rejected; absolute repo paths work.

**Saved:** both new modules, aggregator import, report on disk.

### Checkpoint 2 — Five elementary bridges checked

After two UNKNOWN MCP responses, prescribed definitive per-file check exited0
without diagnostics. A further goal query at the state case of
`Outcome.Sim.withSymbols` shows:

```text
⊢ BC.Outcome.state r Γ' (Env.toBCWithSymbols id Ω') ∈ Out
```

closed by `simpa only [Env.toBCWithSymbols_id] using h.2`.

The five saved theorems are:
* `Outcome.Sim.withSymbols`: old outcome obligation implies the new one by
  explicit outcome cases and result map id.
* `Outcome.SimWithSymbols.mono`: inclusion of allowed outcome sets, retaining
  the actual invariant and the same existing result namespace.
* `StmtSim.withSymbols_id` and `BlockSim.withSymbols_id`: exact original syntax,
  n, source Ω and Γ; only SOURCE id. Rewrite the BC source using
  `Env.toBCWithSymbols_id`, invoke the supplied old simulation premise, then
  map its outcome obligation with `withSymbols`. The required identity
  injectivity antecedent does not impose a new semantic assumption.
* `ReorgSimWithSymbols.of_identity`: destruct the supplied actual exact reorg
  witness, retain its invariant and step, choose result id. No reflexive
  witness and no universal realization theorem.

No converse/equivalence or arbitrary-σ evaluation theorem is asserted.
**Saved:** yes; no remaining Lean errors in these proofs.

### 2 — Restricted FreshSymbolic operational witness design

Will use a leading named literal binding with arbitrary tail Ω (including
anonymous bindings and outer frames). Its BC-fresh s may collide with hidden
images. Apply reviewed `Env.fresh_toBCWithSymbols` to the entire source support,
obtaining t fresh in all bindings, injective σ′, σ′t=s, and unchanged old visible
conversion. Construct the frozen LLBCα FreshSymbolic rule at physical root
position0; prove the exact resulting renamed BC update. This lemma intentionally
does NOT claim final invariant preservation or general-place simulation.

### Checkpoint 3 — Real restricted FreshSymbolic witness proved

`DirectReorg.freshSymbolic_headWithSymbols` is saved and actual-file MCP passes
with zero diagnostics. Exact premises: arbitrary D/Δ/Γ/x/literal/tail Ω,
injective source σ, and s absent from the *converted visible* leading-literal
environment. Exact output:

```text
∃ t σ′,
  t ∉ source.symbols ∧ Injective σ′ ∧ σ′t=s ∧
  source.toBCWithSymbols σ′ = source.toBCWithSymbols σ ∧
  DirectReorg D Δ Γ source Γ
    ⟨binding (named x) (symbolic t v_lit) :: Ω.elems⟩ ∧
  ⟨binding (named x) (symbolic t v_lit) :: Ω.elems⟩.toBCWithSymbols σ′ =
    (source.toBCWithSymbols σ).update 0 (symbolic s v_lit.toBC)
```

Here `source = ⟨binding (named x) (lit v_lit) :: Ω.elems⟩`.
The tail is unchanged internally, even when σ′ changes its hidden images.
No invariant or realization of `ReorgSimWithSymbols` is claimed by this
operational lemma.

Proof: reviewed `source.fresh_toBCWithSymbols hinj (Finset.Subset.refl _) hs`,
then actual `.freshSymbolic ht hplace hwrite rfl`. Place is frozen
`.base ... rfl (.base rfl rfl)`, write is `.base rfl (.base rfl rfl) rfl`.
The only initial unsolved goal was root name lookup:
`List.findIdx? ... ((named x, lit v_lit)::tail) = some 0`.
`simp [source, Env.findVarPos]` does not unfold that search. Actual goal query
and multi-attempt identified the ordinary missing lemma (not a tactic bug):
`simp [source, Env.findVarPos, List.findIdx?_eq_some_iff_getElem]`.
A blank-line multi-attempt column5 was rejected; column1 with indentation works.

New private `toBCWithSymbols_named` is the exact leading-named-binding
conversion equation. Final equality uses `rw [← hsource]` then
`simp only [source, toBCWithSymbols_named, Value.toBCWithSymbols, Value.toBC,
BC.Value.substSymbols, he, BC.Env.update, List.getElem?_cons_zero,
List.set_cons_zero]`. No symbol uniqueness or hidden-image freshness required.

**Saved:** both modules and report. No errors, warnings, admissions, or blockers.

### Checkpoint 4 — Targeted build, audit, hidden-collision regression

Two-root final build passed795 jobs in3.344s, replaying only the old BC
box-peeling admission warning. Isolated elaboration: NamespaceContracts3.039s;
NamespaceBridges3.098s. Both exit0 with no diagnostics.

Actual-file scratch MCP passes. Complete `Lean.collectAxioms` scan, grouped by
`Environment.getModuleIdxFor?`, includes private/compiler constants:
NamespaceContracts5, NamespaceBridges14; all19 standard-only. No direct or
inherited admission, no nonstandard axiom. The old imported BC admission is
not consumed by any owned constant.

`hiddenCollisionFreshStepRegression` kernel-checks a concrete source:

```text
x ↦ lit ⟨false, true⟩
y ↦ symbolic 0 ⟨false, true⟩
_ ↦ symbolic 1 ⟨false, false⟩
Frame
outer ↦ symbolic 2 ⟨true, true⟩
```

Initial σ(n)=2n, requested external s=2. The tail has nonempty visible support0,
an anonymous hidden collision σ(1)=2, and an outer-frame symbol2.
The actual LLBCα FreshSymbolic step and exact BC target
`[x↦symbolic 2 bool, y↦symbolic 0 bool]` are proved. The witness satisfies
t≠1 and σ′(1)≠2, so the hidden image really must move; the internal tail stays
unchanged. All three standard axioms only.

Scratch also verifies all three outcome branches, retaining the actual full
invariant in the state regression. Initial scratch errors were ordinary
elaboration/reduction issues: `LLBCA.SymbolId` is an abbreviation, so field
projection must be `BC.SymbolId.id`; no generated ext theorem exists, use
`congrArg BC.SymbolId.mk hab`. `decide` on quotient-backed symbolic support
gets stuck on equality transport, so use ordinary `simp` unfolding the support
and conversion definitions. Exact target normalization also needs
`BC.Literal.Val.ty`. Audit counter requires an explicit `Nat` annotation to
avoid message-interpolation-driven type inference. All corrected; no tactic
bug, no hidden admission, no retained proof budget changes.

**Saved:** modules unchanged since final build; scratch regressions/audit pass.

### Checkpoint 5 — Final regressions and complete constant inventory

The scratch additionally proves the initial doubling namespace is NOT
surjective (external1 cannot be2n), and constructs the actual frozen BC
FreshSymbolic derivation from `[x↦bool,y↦symbolic 0 bool]` to
`[x↦symbolic 2 bool,y↦symbolic 0 bool]`. Thus the restricted source witness is
tested against a real matching BC step, not a synthetic reflexive shortcut.
The BC constructor required explicit `(τ_lit := .bool)` because its literal
annotation occurs only in the equality-premise subgoals. All final scratch
diagnostics are informational only; all tests standard-only.

The full owned inventory follows. Prefix ordinary names with
`BorrowCheck.LLBCA.`. For private entries, the prefix is
`_private.BorrowCheck.LLBCA.Proofs.Sim.Core.NamespaceBridges.0.BorrowCheck.LLBCA.`.
Each item was individually scanned, including generated equation lemmas for
imported definitions.

**NamespaceContracts —5:**
1. `Outcome.SimWithSymbols`
2. `Outcome.SimWithSymbols.match_1`
3. `StmtSimWithSymbols`
4. `BlockSimWithSymbols`
5. `ReorgSimWithSymbols`

**NamespaceBridges —14:**
1. `Outcome.Sim.withSymbols`
2. `Outcome.SimWithSymbols.mono`
3. `StmtSim.withSymbols_id`
4. `BlockSim.withSymbols_id`
5. `ReorgSimWithSymbols.of_identity`
6. `DirectReorg.freshSymbolic_headWithSymbols`
7. private `toBCWithSymbols_named`
8. private `DirectReorg.freshSymbolic_headWithSymbols._simp_1_1`
9. private `bindingsToBC.match_1.eq_1`
10. private `bindingsToBC.match_1.eq_2`
11. private `bindingsToBC.match_1.splitter`
12. `Value.toBCWithSymbols.eq_1`
13. `Env.toBCWithSymbols.eq_1`
14. `Env.toBC.eq_1`

All use only subsets of `{propext, Classical.choice, Quot.sound}`; the three
private `bindingsToBC` companions use no axioms. Direct admissions0, inherited
admission dependents0, nonstandard axioms0. Separate `lean_verify` on
`StmtSim.withSymbols_id` and `DirectReorg.freshSymbolic_headWithSymbols` confirms
the standard three axioms, no source warnings. Compiled pending-module
exclusion passes, as does the81-module source closure check.

### Reproducible regression source

The reserved scratch is removed at handoff; these are its complete six
regression proofs:

```lean
import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespaceBridges

open BorrowCheck BorrowCheck.LLBCA

theorem namespaceAbortRegression (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Out : Set BC.Outcome) (h : BC.Outcome.abort ∈ Out) :
    Outcome.SimWithSymbols D Δ Out .abort := h

theorem namespaceFuelRegression (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Out : Set BC.Outcome) :
    Outcome.SimWithSymbols D Δ Out .outOfFuel := True.intro

theorem namespaceStateRegression (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Out : Set BC.Outcome) (r : BC.Result) (Γ : BC.LftCtx) (Ω : Env)
    (σ : SymbolId → SymbolId) (hinj : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hmem : BC.Outcome.state r Γ (Ω.toBCWithSymbols σ) ∈ Out) :
    Outcome.SimWithSymbols D Δ Out (.state r Γ Ω) :=
  ⟨hinv, σ, hinj, hmem⟩

theorem hiddenCollisionFreshStepRegression
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    let Ω : Env := ⟨[
      .binding (.named "y") (.symbolic ⟨0⟩ ⟨false, .bool true⟩),
      .binding .anon (.symbolic ⟨1⟩ ⟨false, .bool false⟩),
      .frame,
      .binding (.named "outer") (.symbolic ⟨2⟩ ⟨true, .bool true⟩)]⟩
    ∃ (t : SymbolId) (σ' : SymbolId → SymbolId),
      t ≠ ⟨1⟩ ∧ Function.Injective σ' ∧ σ' t = ⟨2⟩ ∧ σ' ⟨1⟩ ≠ ⟨2⟩ ∧
      DirectReorg D Δ Γ
        ⟨.binding (.named "x") (.lit ⟨false, .bool true⟩) :: Ω.elems⟩ Γ
        ⟨.binding (.named "x") (.symbolic t ⟨false, .bool true⟩) :: Ω.elems⟩ ∧
      (Env.mk (.binding (.named "x") (.symbolic t ⟨false, .bool true⟩) ::
        Ω.elems)).toBCWithSymbols σ' =
        ⟨[("x", .symbolic ⟨2⟩ .bool), ("y", .symbolic ⟨0⟩ .bool)]⟩ := by
  dsimp only
  let Ω : Env := ⟨[
    .binding (.named "y") (.symbolic ⟨0⟩ ⟨false, .bool true⟩),
    .binding .anon (.symbolic ⟨1⟩ ⟨false, .bool false⟩),
    .frame,
    .binding (.named "outer") (.symbolic ⟨2⟩ ⟨true, .bool true⟩)]⟩
  let σ : SymbolId → SymbolId := fun s => ⟨2 * s.id⟩
  have hinj : Function.Injective σ := by
    intro a b he
    have hn := congrArg BC.SymbolId.id he
    have hab : a.id = b.id := by dsimp [σ] at hn; omega
    exact congrArg BC.SymbolId.mk hab
  have hfresh : (⟨2⟩ : SymbolId) ∉
      ((Env.mk (.binding (.named "x") (.lit ⟨false, .bool true⟩) ::
        Ω.elems)).toBCWithSymbols σ).symbols := by
    simp [Ω, σ, Env.toBCWithSymbols, Env.toBC, Env.curFrame, Env.bindings,
      bindingsToBC, Value.toBC, BC.Env.substSymbols, BC.Value.substSymbols,
      BC.Env.symbols, BC.Value.symbols]
  obtain ⟨t, σ', ht, hi, he, hsame, hstep, hupdate⟩ :=
    DirectReorg.freshSymbolic_headWithSymbols D Δ Γ "x" ⟨false, .bool true⟩
      Ω hinj hfresh
  have hne : t ≠ ⟨1⟩ := by
    intro heq
    subst t
    exact ht (by simp [Ω, Env.symbols, Env.bindings, Value.symbols])
  have hmoved : σ' ⟨1⟩ ≠ ⟨2⟩ := by
    intro heq
    exact hne (hi (he.trans heq.symm))
  refine ⟨t, σ', hne, hi, he, hmoved, hstep, ?_⟩
  simpa [Ω, σ, Env.toBCWithSymbols, Env.toBC, Env.curFrame, Env.bindings,
    bindingsToBC, Value.toBC, BC.Env.substSymbols, BC.Value.substSymbols,
    BC.Env.update, Literal.toBC, BC.Literal.Val.ty] using hupdate

theorem doublingNotSurjectiveRegression :
    ¬ Function.Surjective (fun s : SymbolId => (⟨2 * s.id⟩ : SymbolId)) := by
  intro h
  obtain ⟨s, hs⟩ := h ⟨1⟩
  have hn := congrArg BC.SymbolId.id hs
  dsimp at hn
  omega

theorem freshBCHeadRegression (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.DirectReorg D Δ Γ
      ⟨[("x", .lit .bool), ("y", .symbolic ⟨0⟩ .bool)]⟩ Γ
      ⟨[("x", .symbolic ⟨2⟩ .bool), ("y", .symbolic ⟨0⟩ .bool)]⟩ := by
  refine .freshSymbolic (s := ⟨2⟩) (p := ⟨"x", []⟩) (π := ⟨0, []⟩)
    (τ_lit := .bool) ?_ ?_ ?_ rfl
  · simp [BC.Env.symbols, BC.Value.symbols]
  · refine .base ?_ rfl (.base rfl rfl rfl) rfl
    simp [BC.Env.findVarPos, List.findIdx?_eq_some_iff_getElem]
  · exact .base rfl (.base rfl rfl) rfl
```

### Final handoff — 2026-09-30 06:27 UTC

| File | Assignment additions | Deletions |
|---|---:|---:|
| Sim/Core/NamespaceContracts.lean | 59 | 0 |
| Sim/Core/NamespaceBridges.lean | 111 | 0 |
| LLBCA/Proofs.lean | 1 | 0 |
| **Total source** | **171** | **0** |

Default reachability is exact:
`LLBCA.Proofs → NamespaceBridges → NamespaceContracts`; both edges public.
Removing that single added import reproduces the aggregator's baseline hash.
Old Core.Contracts is byte-for-byte unchanged. All73 frozen hashes and23
protected definitions match again. Complete new source files inspected;
no banned tactic, admission, axiom declaration or trailing whitespace.

Targeted build and per-file timings above pass (maximum3.098s); all19 constants
standard-only, all six regressions checked, source/compiled import isolation
passes. No full LLBCA aggregator build was attempted. No document annotations,
reference, generator, frozen definition/invariant, old proof/report, or
git index/history changed. No document generation needed.

**Boundary:** four target propositions, five elementary bridges, one private
conversion equation, one restricted actual operational witness. No universal
arbitrary-source-namespace statement/block/reorganization theorem is proved.
Actual realization of `StmtSimWithSymbols`/`BlockSimWithSymbols`, invariant
preservation for general FreshSymbolic places, evolving-map composition across
held values, and exact handling of unchanged source annotations/instantiation
remain future work. In particular no layout/type-variable-substitution
equivariance, Δ namespace, guessed invariant field, symbol-freedom assumption,
or implicit weakening of an old guarantee is introduced.

Saved and ready for the supervisor's independent review. Scratch removed at
handoff; reproducible regression source retained above.
