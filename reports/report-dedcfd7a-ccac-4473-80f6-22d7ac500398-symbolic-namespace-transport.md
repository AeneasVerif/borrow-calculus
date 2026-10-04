# Pure namespace transport and finite type reification

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 05:19 UTC

### 1 — Scope and baseline

Own only BC/Proofs/Symbols.lean, LLBCA/Proofs/Symbols.lean, this report and
removable scratch. All language/invariant/main simulation contracts frozen.
No pending Retarget/graph imports, nested agents, questions or git mutation.
All73 frozen hashes and23 protected declarations match before edits.

Starting Symbols hashes:
- BC: `541e905d448a2748d369b08d5caa340a0b1b2d11100560480b8765283449348a`
- LLBCA: `98c821ad255a9209b4ae8896a66c387351ab2b9926270bebd3a4e82ce8b7b9ad`

Prove syntactic path/access/copy transport, injective expansion commutation,
finite requested-name allocation, and exact reification preserving old visible
conversion. Layouts stay untouched. No unproved substitution/size equivalence.
Report saved before source edits.

### Checkpoint 1 — BC physical read/write/access/copy equivariance

BC Symbols passes complete-file MCP, no diagnostics/admissions.
Added forward `substSymbols` transport for Read, Write, EnvRead, EnvWrite,
Access, EnvAccess, Copyable and Copy, with **arbitrary σ**. Paths, source
places, capabilities, lifetime contexts and type-variable contexts are unchanged.
Copy carries renamed symbolic/conditional labels consistently on both sides.
No declaration context premise or substitution-through-layout fact is used.

Proved exact environment lookup/update/findVarPos commuting lemmas. Field
transport uses List.getElem?_map and List.map_set; constructor layouts are
unchanged and never projected by these rules.

Initial constructor applications used equation goals solved with `simp only`
before implicit untouched metadata was inferred, leaving metavariables.
Unfolding Value.substSymbols at the main goal first, then using constructor
`rfl` premises, closes them directly. This is normal equality-premise
elaboration, not a tactic bug. Sources saved before expansion/finitary work.

### Checkpoint 2 — Expansion and finite requested namespace

BC Symbols passes full-file MCP. Injective `Value/Env.substSymbols_expandSymb`
commutes renaming with conditional simplification at σs. The explicit
conditional case splits guard equality and Bool; injectivity supplies
`σs≠σs'` when the original guards differ. Symbolic literals remain unchanged
by expansion; all layout annotations remain untouched.

`SymbolId.finite_namespace` now proves, for arbitrary finite T:
```lean
Injective σ → V ⊆ U →
∃ σ' ι, Injective σ' ∧ (∀ u∈V, σ'u=σu) ∧
  (∀ s∈T, σ'(ι s)=s) ∧
  (∀ s∈T, s∉V.image σ → ι s∉U)
```
Finite induction keeps already realized preimages protected as
`V ∪ T.image ι` inside `U ∪ T.image ι`. A new visible requested name uses
its existing visible preimage. A nonvisible name is outside the current
protected image (injectivity is not replaced by surjectivity); the proved
single-name swap construction allocates fresh t, preserving all prior
requested images and original visible images. Function.update changes the
preimage map only at the added name. No freshness assumption on T itself,
and hidden images may move.

One namespace elaboration correction: inside `SymbolId.finite_namespace`,
unqualified `id` resolves the structure's Nat projection, not identity.
The empty-request preimage map is explicitly `fun s => s`. Source saved.

### Checkpoint 3 — Exact arbitrary-type reification

LLBCA Symbols now supplies `Env.finite_toBCWithSymbols` and
`Env.reifyTypeWithSymbols`. Reification's exact guarantee:
```lean
Injective σ → Ω.symbols ⊆ U →
∃ σ' τ_l, Injective σ' ∧ (∀u∈Ω.toBC.symbols, σ'u=σu) ∧
  Ω.toBCWithSymbols σ' = Ω.toBCWithSymbols σ ∧
  τ_l.substSymbols σ' = τ_r ∧
  (∀u∈τ_l.symbols, u∈U → u∈Ω.toBC.symbols)
```
Use T=τ_r.symbols and define τ_l by the existing **BC** symbol renaming
τ_r.substSymbols ι. Composition and support congruence give exact τ_r, not
compatibility. Existing layout annotations remain identical because renaming
never enters them. Fresh requested names get preimages outside U; if a
representative symbol is already in U, it must be visible—injectivity and the
fixed visible images identify its unique old preimage.

No Ω/Δ mutation, surjectivity, global inverse, type-variable substitution
commutation or symbol-free argument assumption. Two empty unsuccessful MCP
responses were UNKNOWN; the prescribed definitive per-file command exited0
without diagnostics. Source saved; regressions/final audit next.

### Checkpoint 4 — Final two-root build and complete clean axiom audit

Targeted build passed **744 jobs in3.453s**, no warnings. Individual BC Symbols
elaboration3.159s; LLBCA Symbols3.273s, both exit0 without diagnostics.

Actual-file MCP scratch traversed every constant defined by the two modules,
including private/compiler companions, then called `Lean.collectAxioms`:
```text
BC/Proofs/Symbols: 114 constants
LLBCA/Proofs/Symbols: 146 constants
Audited 260 constants; sorryAx dependents: []
Other nonstandard axioms: []
Excluded imported modules: []
```
All260 are standard-only, no direct/transitive admission dependencies.
Read/write/environment transports, Copy/Copyable, and expansion use
`[propext, Quot.sound]`; Access/EnvAccess and finite namespace/reification
also use Classical.choice. Separate lean_verify checks of finite_namespace
and reifyTypeWithSymbols report no source warnings.

Compiled exclusions cover all6 pending Retarget/graph modules, four
extraction modules, shared-view preservation and Core.Helpers. The new
syntactic tools import only definition-layer BC.EvalRvalue beyond their
previous imports; no frozen definition or aggregator changed.

### Checkpoint 5 — Required namespace/operation regressions

Four actual-file MCP regressions pass:
- initial σ(n)=2n is proved injective **and proved not surjective at1**;
  V={1}, U={0,1}, requested T={0,1,2,3}. External0 collides with a hidden old
  image, external2 is already visible, and1/3 were not initially in the image.
  The result fixes visible1→2, realizes all four requests, and gives fresh
  internal preimages outsideU to0/1/3.
- exact type reification uses a nonempty current named binding with ID1 and
  hidden frame ID0, and a tuple containing requests0,1,2, guard3 and bottom
  layout symbol99. Old visible conversion is unchanged, including1→2;
  the representative renames back to the entire requested type exactly.
- concrete tuple Read and symbolic Copy preserve σs at the same path/label.
- expansion commutation checks both Bool branches while constructor layout
  and bottom annotations contain the unrenamed original s.

First two use standard three axioms; read/copy and expansion tests only
propext/Quot.sound. All passed on first saved scratch check; no new blocker.

Exact regression code (namespace BorrowCheck; imports the two Symbols modules):
```lean
private theorem evenSymbolInjective :
    Function.Injective (fun s : BC.SymbolId => (⟨2 * s.id⟩ : BC.SymbolId)) := by
  intro a b h
  cases a with
  | mk a =>
      cases b with
      | mk b =>
          have he := congrArg BC.SymbolId.id h
          simp only at he
          have hab : a = b := by omega
          subst b
          rfl

theorem finiteNamespaceRegression :
    (¬ ∃ t : BC.SymbolId, (⟨2 * t.id⟩ : BC.SymbolId) = ⟨1⟩) ∧
    ∃ (σ' ι : BC.SymbolId → BC.SymbolId), Function.Injective σ' ∧
      σ' ⟨1⟩ = ⟨2⟩ ∧
      (∀ s ∈ ({⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩} : Finset BC.SymbolId), σ' (ι s) = s) ∧
      (∀ s ∈ ({⟨0⟩, ⟨1⟩, ⟨3⟩} : Finset BC.SymbolId),
        ι s ∉ ({⟨0⟩, ⟨1⟩} : Finset BC.SymbolId)) := by
  constructor
  · rintro ⟨t, he⟩
    have hn := congrArg BC.SymbolId.id he
    simp only at hn
    omega
  · obtain ⟨σ', ι, hi, hfix, hpre, hfresh⟩ :=
      BC.SymbolId.finite_namespace evenSymbolInjective
        (U := {⟨0⟩, ⟨1⟩}) (V := {⟨1⟩}) (by simp)
        {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
    refine ⟨σ', ι, hi, hfix ⟨1⟩ (by simp), hpre, ?_⟩
    intro s hs
    apply hfresh s
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · decide
      · decide
      · decide

theorem typeReificationRegression :
    let Ω : LLBCA.Env :=
      ⟨[.binding (.named "visible") (.symbolic ⟨1⟩ ⟨false, .bool true⟩),
        .frame, .binding (.named "hidden") (.symbolic ⟨0⟩ ⟨false, .bool false⟩)]⟩
    ∃ (σ' : BC.SymbolId → BC.SymbolId) (τ_l : BC.Value),
      Function.Injective σ' ∧ σ' ⟨1⟩ = ⟨2⟩ ∧
      Ω.toBCWithSymbols σ' = Ω.toBCWithSymbols (fun s => ⟨2 * s.id⟩) ∧
      τ_l.substSymbols σ' =
        .tuple [.symbolic ⟨0⟩ .bool, .symbolic ⟨1⟩ .bool, .symbolic ⟨2⟩ .bool,
          .ifThenElse ⟨3⟩ (.lit .bool) (.lit .bool), .bot (.symbolic ⟨99⟩ .bool)] := by
  dsimp only
  obtain ⟨σ', τ_l, hi, hfix, hΩ, he, hfresh⟩ :=
    LLBCA.Env.reifyTypeWithSymbols
      ⟨[.binding (.named "visible") (.symbolic ⟨1⟩ ⟨false, .bool true⟩),
        .frame, .binding (.named "hidden") (.symbolic ⟨0⟩ ⟨false, .bool false⟩)]⟩
      evenSymbolInjective (U := {⟨0⟩, ⟨1⟩})
      (by simp [LLBCA.Env.symbols, LLBCA.Env.bindings, LLBCA.Value.symbols,
        Finset.subset_iff, or_comm])
      (.tuple [.symbolic ⟨0⟩ .bool, .symbolic ⟨1⟩ .bool, .symbolic ⟨2⟩ .bool,
        .ifThenElse ⟨3⟩ (.lit .bool) (.lit .bool), .bot (.symbolic ⟨99⟩ .bool)])
  refine ⟨σ', τ_l, hi, hfix ⟨1⟩ ?_, hΩ, he⟩
  simp [LLBCA.Env.toBC, LLBCA.Env.curFrame, LLBCA.Env.bindings, LLBCA.bindingsToBC,
    LLBCA.Value.toBC, LLBCA.Literal.toBC, BC.Env.symbols, BC.Value.symbols]

theorem readCopyNamespaceRegression (σ : BC.SymbolId → BC.SymbolId) (s : BC.SymbolId) :
    BC.Read (.tuple [.symbolic (σ s) .bool]) [.field 0] (.symbolic (σ s) .bool) ∧
    BC.Copy BC.TyVarCtx.empty (.symbolic (σ s) .bool) (.symbolic (σ s) .bool) := by
  constructor
  · have h : BC.Read (.tuple [.symbolic s .bool]) [.field 0] (.symbolic s .bool) :=
      .fieldTuple rfl rfl rfl (.base rfl rfl)
    simpa only [BC.Value.substSymbols, List.map_cons, List.map_nil] using h.substSymbols σ
  · have h : BC.Copy BC.TyVarCtx.empty (.symbolic s .bool) (.symbolic s .bool) :=
      .symbolic rfl rfl
    simpa only [BC.Value.substSymbols] using h.substSymbols σ

theorem expansionLayoutRegression (σ : BC.SymbolId → BC.SymbolId)
    (hi : Function.Injective σ) (s : BC.SymbolId) (b : Bool) :
    ((BC.Value.ifThenElse s
      (.cons "T" 0 [.symbolic s .bool] [.symbolic s .bool])
      (.bot (.symbolic s .bool))).expandSymb s b).substSymbols σ =
      (BC.Value.ifThenElse (σ s)
        (.cons "T" 0 [.symbolic s .bool] [.symbolic (σ s) .bool])
        (.bot (.symbolic s .bool))).expandSymb (σ s) b := by
  simpa only [BC.Value.substSymbols, List.map_cons, List.map_nil] using
    BC.Value.substSymbols_expandSymb σ hi s b
      (.ifThenElse s (.cons "T" 0 [.symbolic s .bool] [.symbolic s .bool])
        (.bot (.symbolic s .bool)))
```

### Final handoff — 2026-09-30 05:28 UTC

Both owned roots pass; **260/260 constants standard-axiom-only**, with no
admissions, false targets or dependency taint.

| Owned file | Assignment additions | Deletions | Final lines |
|---|---:|---:|---:|
| BC/Proofs/Symbols.lean | 293 | 0 | 558 |
| LLBCA/Proofs/Symbols.lean | 46 | 0 | 297 |
| **Total** | **339** | **0** | **855** |

All pre-existing source text is unchanged: removing only this assignment's
new theorem blocks and BC.EvalRvalue import reconstructs the exact two starting
SHA256 hashes. No previous helper was weakened or replaced.

**Delivered interfaces:** arbitrary-map forward transport of BC Read/Write/
EnvRead/EnvWrite/Access/EnvAccess/Copy/Copyable at unchanged paths, places,
capabilities and contexts; exact lookup/update/findVarPos commutation;
injective symbol expansion commutation for values/environments; finite
requested-name realization fixing visible support while allocating nonvisible
requests outsideU; and exact arbitrary BC-type reification preserving old
visible environment conversion. Finite inverse witnesses exist only on
requested support; no global inverse/surjectivity or freshness outside hidden
images is assumed.

Final build744 jobs,3.453s; maximum file3.273s. Four required regressions and
complete owned-constant audit pass; separate finite/reification lean_verify
checks have no warnings. All73 frozen hashes and23 protected declarations
match; compiled/source pending/false-support exclusion scans pass.
Complete appended proof blocks inspected, assignment-delta and whitespace
checks pass. No sizeOf or type-variable-substitution commutation was asserted.

Scratch removed; exact regression evidence retained above. No runtime Ω/Δ
mutation, new semantics, frozen rule/invariant, main simulation contract,
reference/generator/skill/aggregator/manifest/index/history or prior report
change. Stop at pure namespace support; no evaluation/state/call simulation
repair attempted. Saved and ready for independent review, not a whole-build
or main-correspondence claim.
