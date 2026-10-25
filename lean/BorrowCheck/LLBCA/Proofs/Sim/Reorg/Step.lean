module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditionalConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.BC.Proofs.SymbolsEnding

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### BC runs in `toBC(Γ)`

The BC derivation simulated here runs in `toBC(Γ)` (`Core/Contracts`), in which the
hidden lifetimes of `Γ` are dead, while the simulation helpers state their BC premises
in the lifetime context of `Γ`, in which the hidden lifetimes are live. Every step
concludes with an LLBC^α context `Γ'` such that `toBC(Γ')` is the BC result. -/

/-- A BC access in `toBC(Γ)` is an access in the lifetime context of `Γ`. -/
theorem EnvAccess.of_toBC {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ : SymbolId → SymbolId} {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hk : ∀ β, k = .deref β → β ∉ Γ.hidden)
    (h : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols σ) p k τ π) :
    BC.EnvAccess Γ (Ω.toBCWithSymbols σ) p k τ π := by
  -- TODO(exadt-w3): the access premises (`LftLe`, `LftDead`, `LftLiveNonempty`) only
  -- mention lifetimes of the BC image of `Ω` and of `k`, which are not hidden
  -- (`HiddenWf`: named images never mention hidden lifetimes, and `hk`); on non-hidden
  -- lifetimes `toBC(Γ)` and `Γ` agree (`LftCtx.hidden_of_le`: no ordering leaves the
  -- hidden lifetimes), so an induction on the access transports it.
  sorry

/-- BC environment subtyping in `toBC(Γ)` towards an environment whose lifetimes are
    valid in `toBC(Γ)` is environment subtyping in the lifetime context of `Γ`. -/
theorem EnvSubtype.of_toBC {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ : SymbolId → SymbolId} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hall : BC.Env.AllValidLifetimes Γ.toBC Ω_r')
    (h : BC.EnvSubtype D Δ.toBC Γ.toBC (Ω.toBCWithSymbols σ) Ω_r') :
    BC.EnvSubtype D Δ.toBC Γ (Ω.toBCWithSymbols σ) Ω_r' := by
  -- TODO(exadt-w3): the endpoints mention no hidden lifetime (`HiddenWf` for the source,
  -- `hall` for the target: valid lifetimes of `toBC(Γ)` are not hidden); rename the hidden
  -- lifetimes of the derivation's intermediate types to lifetimes fresh for `Γ` (dead in
  -- both contexts, `Subtype.substLifetimes`), after which `toBC(Γ)` and `Γ` agree on every
  -- lifetime the derivation mentions.
  sorry

/-- Lifetimes valid in `toBC(Γ)` are valid in the lifetime context of `Γ`. -/
theorem envAllValidLifetimes_of_toBC {Γ : LftCtx} {Ω : BC.Env}
    (h : BC.Env.AllValidLifetimes Γ.toBC Ω) : BC.Env.AllValidLifetimes Γ Ω :=
  fun p hp => (h p hp).mono (fun _ hα => LftCtx.live_of_toBC_live hα)

private theorem envSubtype_substSymbols
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (hsub : BC.EnvSubtype D Δ Γ Ω Ω') :
    BC.EnvSubtype D Δ Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) := by
  unfold BC.EnvSubtype BC.Env.substSymbols at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbols_of_compatRec hD
        (fun hw hl => hw.compat_substSymbols hl ρ) (hw p (List.mem_cons_self ..))
        (hc p (List.mem_cons_self ..))
        ((hp.2.closed_iff hD).mp (hc p (List.mem_cons_self ..)))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hc p (List.mem_cons_of_mem _ hp)))

private theorem bindings_toBC_wellFormed {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) :
    ∀ p ∈ Ω.toBC.bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hv := (hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)).toBC hw.declsWf
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      exact he ▸ hv

theorem reorganization_subtype_sim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  exact Env.exists_retargeted_sim hinv hsub hall hD

private theorem bindings_toBC_closed {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) :
    ∀ p ∈ Ω.toBC.bindings, p.2.Closed := by
  intro p hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hv := ((hw.bindingsWf (b, v) hmem).weak hw.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      exact he ▸ hv

private theorem bindings_toBCWithSymbols_closed
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, p.2.Closed := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact BC.Value.ClosedIn.substSymbols σ (bindings_toBC_closed hw q hq)

private theorem bindings_toBCWithSymbols_wellFormed
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (bindings_toBC_wellFormed hw q hq).substSymbols
    (BC.Value.ClosedIn.toLCv (bindings_toBC_closed hw q hq)) σ

theorem reorganization_subtype_simWithSymbols {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ (Ω.toBCWithSymbols σ) Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r') (hD : D.WellFormed) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbols σ' = Ω_r' := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbols
  have hinput : Ω.toBCWithSymbols η = Ω.toBCWithSymbols σ :=
    Ω.toBCWithSymbols_congr_of_symbols hη
  rw [← hinput] at hsub
  have hw := bindings_toBCWithSymbols_wellFormed hinv.core.wellFormedAndLive η
  have hsub₀ := envSubtype_substSymbols η.symm hD hw
    (bindings_toBCWithSymbols_closed hinv.core.wellFormedAndLive η) hsub
  rw [toBCWithSymbols_perm_pullback] at hsub₀
  have hall₀ : BC.Env.AllValidLifetimes Γ (Ω_r'.substSymbols η.symm) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (allValidLifetimes_substSymbols η.symm Γ q.2).mpr (hall q hq)
  obtain ⟨Ω', hr, hi, he⟩ := reorganization_subtype_sim hinv hsub₀ hall₀ hD
  exact ⟨Ω', hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbols η) he).trans (env_substSymbols_perm_symm ..)⟩

/-- Adding a constraint between live lifetimes which are not hidden preserves the
    simulation invariant: it only adds orderings, never kills a lifetime, and leaves the
    hidden constraints alone. -/
theorem Env.SimInvariant.addConstraint {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1
      (Finset.mem_sdiff.mp hβ).1 (Finset.mem_sdiff.mp hα).2) [] Ω := by
  let Γ' := Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1
      (Finset.mem_sdiff.mp hβ).1 (Finset.mem_sdiff.mp hα).2
  have hctx : BC.Ctx.Le Γ Γ' :=
    BC.Ctx.Le.addConstraint (Γ := Γ.toLftCtx) ⟨α, β⟩
      (Finset.mem_sdiff.mp hα).1 (Finset.mem_sdiff.mp hβ).1
  have hfrozenCtx : BC.Ctx.Le Γ.frozenOnly Γ'.frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum
        (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
          ⟨hc.1, hc.2.1, hctx.lftLe hc.2.2⟩)
    · intro γ hnot
      exact BC.LftDead.mem (fun hlive => hnot (by
        simpa [Γ', LftCtx.addConstraint, BC.LftCtx.frozenOnly, BC.LftCtx.addConstraint,
          BC.LftLive] using hlive))
  have hDeadBack : ∀ γ : Option Lifetime,
      BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact BC.LftDead.empty
    | some x =>
        refine BC.LftDead.mem (fun hlive => ?_)
        exact hdead.not_live
          (by simpa [Γ', LftCtx.addConstraint, BC.LftCtx.addConstraint, BC.LftLive] using hlive)
  have hhcv : HiddenConstraintsValid Γ' Ω := by
    intro c hc
    have hc₀ : c ∈ Γ.hconstraints := by
      simp only [LftCtx.hconstraints, Finset.mem_filter] at hc ⊢
      obtain ⟨hmem, hlonger⟩ := hc
      refine ⟨?_, hlonger⟩
      simp only [Γ', LftCtx.addConstraint, BC.LftCtx.addConstraint, Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact absurd hlonger (Finset.mem_sdiff.mp hβ).2
      · exact hmem
    obtain ⟨π_l, vis, ℓ, ρ, v_l, P, v, hr, hle, hread, hadt, hmb, hrl⟩ :=
      hinv.hiddenConstraintsValid c hc₀
    exact ⟨π_l, vis, ℓ, ρ, v_l, P, v, hr, hctx.lftLe hle, hread, hadt,
      fun P₁ P₂ ℓ' α₀ a τ_p_0 τ_p v_c hP hb => hctx.lftLe (hmb P₁ P₂ ℓ' α₀ a τ_p_0 τ_p v_c hP hb),
      fun P₁ P₂ res ℓ' α₀ a τ_p v_c vis' β₀ β τ_f τs hP hb =>
        hctx.lftLe (hrl P₁ P₂ res ℓ' α₀ a τ_p v_c vis' β₀ β τ_f τs hP hb)⟩
  exact hinv.mono hctx (fun _ hγ => hγ) rfl hhcv hDeadBack (fun _ hγ => hγ)
    (fun hlookup =>
      BC.Value.AllFrozen.mono (Γ := Γ.toLftCtx) (Γ' := Γ'.toLftCtx) (fun _ hγ => hγ)
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => by
      obtain ⟨τ, hlookup, hforget⟩ :=
        hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
      exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)

/-- `toBC` commutes with adding a constraint between non-hidden lifetimes. -/
theorem LftCtx.toBC_addConstraint {Γ : LftCtx} {α β : Lifetime}
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    (Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1 (Finset.mem_sdiff.mp hβ).1
      (Finset.mem_sdiff.mp hα).2).toBC = Γ.toBC.addConstraint ⟨α, β⟩ := by
  apply BC.LftCtx.ext
  · rfl
  · rfl
  · have h1 : α ∉ Γ.hidden := (Finset.mem_sdiff.mp hα).2
    have h2 : β ∉ Γ.hidden := (Finset.mem_sdiff.mp hβ).2
    simp only [LftCtx.toBC, LftCtx.addConstraint, BC.LftCtx.addConstraint]
    ext c
    constructor
    · intro h
      obtain ⟨hmem, hs⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_insert.mp hmem with rfl | hc
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hs⟩)
    · intro h
      rcases Finset.mem_insert.mp h with rfl | hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, h1, h2⟩
      · obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hc, hs⟩

/-- `toBC` commutes with adding a fresh live lifetime which is not hidden. -/
theorem LftCtx.toBC_addLive {Γ : LftCtx} {α : Lifetime} (hα : α ∉ Γ.hidden) :
    (Γ.addLive α).toBC = Γ.toBC.addLive α := by
  apply BC.LftCtx.ext
  · simp only [LftCtx.toBC, LftCtx.addLive, BC.LftCtx.addLive]
    rw [Finset.insert_sdiff_of_notMem _ hα]
  · rfl
  · rfl

/-- A lifetime fresh for `toBC(Γ)` and not hidden is fresh for `Γ`. -/
theorem LftCtx.fresh_of_toBC {Γ : LftCtx} {α : Lifetime} (hfresh : Γ.toBC.fresh α)
    (hα : α ∉ Γ.hidden) : Γ.toLftCtx.fresh α := by
  have hlive : α ∉ Γ.live := fun h => hfresh.1 (Finset.mem_sdiff.mpr ⟨h, hα⟩)
  refine ⟨hlive, hfresh.2.1, fun c hc => ⟨?_, ?_⟩⟩
  · intro he
    exact hlive (he ▸ (Γ.liveValid c hc).1)
  · intro he
    exact hlive (he ▸ (Γ.liveValid c hc).2)

private theorem symbols_lifetimes_commute (σ : SymbolId → SymbolId)
    (ρ : Lifetime → Lifetime) (v : BC.Value) :
    (v.substLifetimes ρ).substSymbols σ = (v.substSymbols σ).substLifetimes ρ := by
  induction v using BC.Value.induct with
  | lit | var | symbolic | bot =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols, List.map_map, ih]
      congr 1
      exact List.map_congr_left ihs
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ihp, ihc]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ihp, ihc, ihf]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih | box v ih =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ih]
  | ifThenElse s t f iht ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols, iht, ihf]
  | tuple vs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | adt T αs vs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | cons T n ts vs iht ihv =>
      simp only [BC.Value.substLifetimes, BC.Value.substSymbols, List.map_map]
      congr 1
      exact List.map_congr_left ihv

private theorem env_symbols_lifetimes_commute (σ : SymbolId → SymbolId)
    (ρ : Lifetime → Lifetime) (Ω : BC.Env) :
    (Ω.substLifetimes ρ).substSymbols σ = (Ω.substSymbols σ).substLifetimes ρ := by
  simp only [BC.Env.substLifetimes, BC.Env.substSymbols, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (fun v => (p.1, v)) (symbols_lifetimes_commute σ ρ p.2)

/-- `reorganization_endLifetimes_sim` for a BC environment read through an injective
    symbol namespace `σ`. -/
theorem reorganization_endLifetimes_simWithSymbols {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) (Ω.toBCWithSymbols σ))
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) (Ω.toBCWithSymbols σ) Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.killSet Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet Alpha) [] Ω' ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbols σ' = Ω_r' := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbols
  have hinput : Ω.toBCWithSymbols η = Ω.toBCWithSymbols σ :=
    Ω.toBCWithSymbols_congr_of_symbols hη
  rw [← hinput] at hall hend
  have hw := bindings_toBCWithSymbols_wellFormed hinv.core.wellFormedAndLive η
  have hall₀ := hall.substSymbolsRec hD hw
    (bindings_toBCWithSymbols_closed hinv.core.wellFormedAndLive η) η.symm
  have hend₀ := hend.substSymbols η.symm
  rw [toBCWithSymbols_perm_pullback] at hall₀ hend₀
  obtain ⟨Ω', hr, hi, he⟩ := reorganization_endLifetimes_sim hinv hgroup hhid hall₀ hend₀
  exact ⟨Ω', hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbols η) he).trans (env_substSymbols_perm_symm ..)⟩

/-- One BC reorganization step in `toBC(Γ)`, simulated in LLBCα: the step concludes
    with an LLBC^α context `Γ'` whose BC view is the BC result. -/
theorem reorganization_step_sim {Δ : TyVarCtx} {Γ : LftCtx} {Γ'_bc : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.DirectReorg D Δ.toBC Γ.toBC (Ω.toBCWithSymbols σ) Γ'_bc Ω_r')
    (hD : D.WellFormed) :
    ∃ Γ' Ω',
      Γ'.toBC = Γ'_bc ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
        Ω'.toBCWithSymbols σ' = Ω_r') := by
  cases hbc with
  | freshSymbolic hfresh hplace hwrite hΓ =>
      subst hΓ
      obtain ⟨Ω', hr, hi, hσ'⟩ := freshSymbolic_simWithSymbols hinv hinjective
        (EnvAccess.of_toBC hinv (fun _ hk => by cases hk) hplace) hfresh hwrite
      exact ⟨Γ, Ω', rfl, hr, hi, hσ'⟩
  | addIfThenElseTrue hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      obtain ⟨Ω', hr, hi, hσ'⟩ := addIfThenElse_simWithSymbols hinjective true hinv
        (EnvAccess.of_toBC hinv (fun _ hk => by cases hk) hflag)
        (EnvAccess.of_toBC hinv (fun _ hk => by cases hk) hplace) hcompat
        (hlive.mono (fun _ hα => LftCtx.live_of_toBC_live hα)) hwf hwrite
      exact ⟨Γ, Ω', rfl, hr, hi, hσ'⟩
  | addIfThenElseFalse hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      obtain ⟨Ω', hr, hi, hσ'⟩ := addIfThenElse_simWithSymbols hinjective false hinv
        (EnvAccess.of_toBC hinv (fun _ hk => by cases hk) hflag)
        (EnvAccess.of_toBC hinv (fun _ hk => by cases hk) hplace) hcompat
        (hlive.mono (fun _ hα => LftCtx.live_of_toBC_live hα)) hwf hwrite
      exact ⟨Γ, Ω', rfl, hr, hi, hσ'⟩
  | subtype hΓ hsub hall =>
      subst hΓ
      obtain ⟨Ω', hr, hi, hσ'⟩ := reorganization_subtype_simWithSymbols hinjective hinv
        (EnvSubtype.of_toBC hinv hall hsub) (envAllValidLifetimes_of_toBC hall) hD
      exact ⟨Γ, Ω', rfl, hr, hi, hσ'⟩
  | subtypeExists hΑ hΑfrozen hΑc hΒ hC hΓ₁ hext hall hΓ =>
      -- TODO(exadt-w3): simulate BC Reorg-Subtype-Exists by the LLBCα rule of the same name:
      -- first rename the hidden lifetimes clashing with the fresh `Β` (Reorg-RenameHidden),
      -- then rehide (`Env.Rehide`) and retarget the environment along the extended
      -- environment subtyping (`ExtEnvSubtype` in `⟨toBC(Γ) ∪ C, Α ∪ Β, ∅⟩`), with
      -- `Γ''` recording `Α` as hidden; `toBC(Γ'')` is the BC result `Γ'_bc`.
      sorry
  | equiv hle hge hΩ =>
      -- TODO(exadt-w3): Reorg-Equiv with hidden lifetimes: build `Γ'` from `Γ'_bc` by adding
      -- back the hidden lifetimes of `Γ` and their constraints (`toBC(Γ') = Γ'_bc`, which
      -- has the live and frozen sets of `toBC(Γ)`), prove `Γ ≤ Γ' ≤ Γ` (`LftCtx.Le`: the
      -- orderings of `toBC(Γ)` between non-hidden lifetimes are those of `Γ`), and
      -- transport the invariant (`Env.SimInvariant.mono`, as the former
      -- `Env.SimInvariant.equiv`).
      sorry
  | freshLifetime hfresh hΓ hΩ =>
      rename_i α
      subst hΓ
      subst hΩ
      by_cases hα : α ∈ Γ.hidden
      · -- TODO(exadt-w3): the BC-fresh lifetime `α` is hidden in `Γ`: rename it first
        -- (Reorg-RenameHidden to a lifetime fresh for `Γ` and `Ω`, which keeps the BC view
        -- of `Γ` and `Ω` and the invariant), then add it as in the case below.
        sorry
      · have hfresh' := LftCtx.fresh_of_toBC hfresh hα
        exact ⟨Γ.addLive α, Ω, LftCtx.toBC_addLive hα,
          Reorg.single (DirectReorg.freshLifetime hfresh' rfl rfl),
          Env.SimInvariant.addLive hfresh' hinv, σ, hinjective, rfl⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact ⟨_, Ω, LftCtx.toBC_addConstraint hα hβ,
        Reorg.single (DirectReorg.addConstraint hα hβ rfl rfl),
        hinv.addConstraint hα hβ, σ, hinjective, rfl⟩
  | collapseLifetimes hσ heq hfrz hfix hΓ hΩ =>
      -- TODO(exadt-w3): Reorg-CollapseLifetimes with hidden lifetimes: the LLBCα context
      -- `Γ'` with `LftCtx.IsSubst σ Γ Γ'` must exist (σ collapses `α` onto `β`, both
      -- non-hidden or both hidden) with `toBC(Γ') = σ(toBC(Γ))`; the invariant follows by
      -- `Env.SimInvariant.substLifetimes` (`LftSubstCompat.of_collapse`), and the BC image
      -- by `Env.toBC_substLifetimes` and `env_symbols_lifetimes_commute`.
      sorry
  | substLifetimes hinjLft hfixes hΓ hΩ =>
      -- TODO(exadt-w3): Reorg-SubstLifetimes with hidden lifetimes: build `Γ'` with
      -- `LftCtx.IsSubst σ Γ Γ'` (σ injective, so `toBC(Γ') = σ(toBC(Γ))`); the invariant
      -- follows by `Env.SimInvariant.substLifetimes` (`LftSubstCompat.of_injective`), and the
      -- BC image by `Env.toBC_substLifetimes` and `env_symbols_lifetimes_commute`.
      sorry
  | endLifetimes hgroup hall hend hΓ =>
      -- Simulated in `Γ` with `Alpha ∖ Γ.hidden`: the hidden lifetimes of `Alpha` are dead
      -- in `toBC(Γ)`.
      subst hΓ
      rename_i Alpha
      have hhid : (Alpha \ Γ.hidden) ∩ Γ.hidden = ∅ := Finset.sdiff_inter_self _ _
      have hkill : (Γ.killSet (Alpha \ Γ.hidden)).toBC = Γ.toBC.killSet Alpha := by
        -- TODO(exadt-w3): `toBC(Γ.killSet (Alpha ∖ Γ.hidden)) = toBC(Γ).killSet Alpha`:
        -- on non-hidden lifetimes `Γ` and `toBC(Γ)` derive the same orderings
        -- (`LftCtx.hidden_of_le`), the hidden lifetimes of `Alpha` kill only themselves in
        -- `toBC(Γ)`, and the hidden lifetimes killed in `Γ` leave the hidden set.
        sorry
      have hgroup' : BC.EndableLifetimeCtx Γ (Alpha \ Γ.hidden) := by
        -- TODO(exadt-w3): `EndableLifetimeCtx` transported from `toBC(Γ)` with `Alpha` to
        -- `Γ` with `Alpha ∖ Γ.hidden` (same orderings on non-hidden lifetimes).
        sorry
      have hall' : BC.Endable D Δ.toBC (Γ.killSet (Alpha \ Γ.hidden)) (Ω.toBCWithSymbols σ) := by
        -- TODO(exadt-w3): `Endable` transported from `toBC(Γ).killSet Alpha` to the BC view
        -- `Γ.killSet (Alpha ∖ Γ.hidden)` (hidden lifetimes live there): the BC image of `Ω`
        -- mentions no hidden lifetime (`hidden_wf`, and decision D3 for anonymous bindings),
        -- and the two contexts agree on non-hidden lifetimes (as `EnvAccess.of_toBC`).
        sorry
      have hend' : BC.Env.EndLifetimes D (Γ.killSet (Alpha \ Γ.hidden)) (Ω.toBCWithSymbols σ)
          Ω_r' := by
        -- TODO(exadt-w3): `Env.EndLifetimes` transported as `hall'`.
        sorry
      obtain ⟨Ω', hr, hi, σ', hσ', he⟩ :=
        reorganization_endLifetimes_simWithSymbols hinjective hinv hgroup' hhid hall' hend' hD
      exact ⟨Γ.killSet (Alpha \ Γ.hidden), Ω', hkill, hr, hi, σ', hσ', he⟩

/-- Closure threads the selected namespace from each actual reorganization
step into the next; it does not require an identity output image. -/
private theorem reorganization_with_symbols {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Γ'_bc : BC.LftCtx} {Ω : Env} {ν : SymbolId → SymbolId} {Ω_r' : BC.Env}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.Reorg D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) Γ'_bc Ω_r') :
    ∃ Γ' Ω' ν', Γ'.toBC = Γ'_bc ∧ Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = Ω_r' := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen
        (fun a b : BC.LftCtx × BC.Env => BC.DirectReorg D Δ.toBC a.1 a.2 b.1 b.2) a b →
      ∀ {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}, Function.Injective ν →
        Env.SimInvariant D Δ Γ [] Ω → Γ.toBC = a.1 → Ω.toBCWithSymbols ν = a.2 →
        ∃ Γ' Ω' ν', Γ'.toBC = b.1 ∧ Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
          Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = b.2 := by
    intro a b hr
    induction hr using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Γ Ω ν hi hs hΓ he
        exact ⟨Γ, Ω, ν, hΓ, Reorg.refl, hs, hi, he⟩
    | single hr =>
        intro Γ Ω ν hi hs hΓ he
        rw [← hΓ, ← he] at hr
        obtain ⟨Γ', Ω', hΓ', hr', hs', ν', hi', he'⟩ := reorganization_step_sim hi hs hr hD
        exact ⟨Γ', Ω', ν', hΓ', hr', hs', hi', he'⟩
    | trans h₀ h₁ ih₀ ih₁ =>
        intro Γ Ω ν hi hs hΓ he
        obtain ⟨Γ₁, Ω₁, ν₁, hΓ₁, hr₁, hs₁, hi₁, he₁⟩ := ih₀ hi hs hΓ he
        obtain ⟨Γ₂, Ω₂, ν₂, hΓ₂, hr₂, hs₂, hi₂, he₂⟩ := ih₁ hi₁ hs₁ hΓ₁ he₁
        exact ⟨Γ₂, Ω₂, ν₂, hΓ₂, Reorg.trans hr₁ hr₂, hs₂, hi₂, he₂⟩
  exact key hbc hinj hinv rfl rfl

/-- Reorganization closure with arbitrary injective input and output namespaces. -/
alias reorganization_steps_simWithSymbols := reorganization_with_symbols

/-- Raw input erasure specializes the namespace closure at the identity;
the output retains the injective namespace selected by the actual steps. -/
theorem reorganization_steps_sim {Δ : TyVarCtx} {Γ : LftCtx} {Γ'_bc : BC.LftCtx}
    {Ω : Env} {Ω_r Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hto : Ω.toBC = Ω_r)
    (hbc : BC.Reorg D Δ.toBC Γ.toBC Ω_r Γ'_bc Ω_r')
    (hD : D.WellFormed) :
    ∃ Γ' Ω',
      Γ'.toBC = Γ'_bc ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ ν : SymbolId → SymbolId, Function.Injective ν ∧
        Ω'.toBCWithSymbols ν = Ω_r') := by
  have hbcId : BC.Reorg D Δ.toBC Γ.toBC (Ω.toBCWithSymbols id) Γ'_bc Ω_r' := by
    simpa only [Env.toBCWithSymbols_id, hto] using hbc
  obtain ⟨Γ', Ω', ν, hΓ', hr, hi, hn, he⟩ :=
    reorganization_with_symbols hD Function.injective_id hinv hbcId
  exact ⟨Γ', Ω', hΓ', hr, hi, ν, hn, he⟩

end BorrowCheck.LLBCA

end
