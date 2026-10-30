module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Collapse
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutMapTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Saturate
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ConeWeakening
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
    BC.EnvAccess Γ (Ω.toBCWithSymbols σ) p k τ π :=
  hinv.envAccess_of_toBC_of_cap hk h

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
    (hall : BC.Env.AllValidLifetimes Γ.toBC Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  exact Env.exists_retargeted_sim hinv hsub (envAllValidLifetimes_of_toBC hall)
    (BCEnvHiddenFree.of_toBC hall) hD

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

/-- The BC images of the named bindings mention no hidden lifetime outside their layout
    annotations (`hidden_wf`). -/
private theorem bindings_toBCWithSymbols_hiddenFree
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (σ : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, ∀ x ∈ p.2.lifetimes, x ∉ Γ.hidden := by
  intro p hp x hx hh
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  cases b with
  | anon => simp at he
  | named y =>
      simp only [Option.some.injEq] at he
      subst he
      have hwf := hinv.hiddenWf
      rw [Env.consAnonList_nil] at hwf
      have h3 := hwf.2.2 y v (Env.mem_bindings_of_mem_curFrame hm)
      simp only [BC.Value.lifetimes_substSymbols] at hx
      exact (Finset.eq_empty_iff_forall_notMem.mp h3) x (Finset.mem_inter.mpr ⟨hx, hh⟩)

/-- BC environment subtyping in `toBC(Γ)` towards an environment whose lifetimes are
    valid in `toBC(Γ)` is environment subtyping in the lifetime context of `Γ`: the
    endpoints mention no hidden lifetime (`hidden_wf` for the source, `hall` for the
    target), and on such types `toBC(Γ)` and `Γ` agree (`LftCtx.subtype_of_toBC`). -/
theorem EnvSubtype.of_toBC {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ : SymbolId → SymbolId} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hall : BC.Env.AllValidLifetimes Γ.toBC Ω_r')
    (h : BC.EnvSubtype D Δ.toBC Γ.toBC (Ω.toBCWithSymbols σ) Ω_r') :
    BC.EnvSubtype D Δ.toBC Γ (Ω.toBCWithSymbols σ) Ω_r' := by
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hw : ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, p.2.WellFormedL D Δ.toBC :=
    bindings_toBCWithSymbols_wellFormed hinv.core.wellFormedAndLive σ
  have hc : ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, p.2.Closed :=
    bindings_toBCWithSymbols_closed hinv.core.wellFormedAndLive σ
  have hh := bindings_toBCWithSymbols_hiddenFree hinv σ
  have hall' : ∀ q ∈ Ω_r'.bindings, q.2.AllValidLifetimes Γ.toBC := hall
  unfold BC.EnvSubtype at h ⊢
  generalize (Ω.toBCWithSymbols σ).bindings = ps at h hw hc hh
  generalize Ω_r'.bindings = qs at h hall'
  induction h with
  | nil => exact .nil
  | @cons p q ps qs hp _ ih =>
      have hcp := hc p (List.mem_cons_self ..)
      exact .cons ⟨hp.1, LftCtx.subtype_of_toBC hD (hh p (List.mem_cons_self ..))
          (LftCtx.not_hidden_of_toBC_allValid (hall' q (List.mem_cons_self ..)))
          (hw p (List.mem_cons_self ..)) hcp ((hp.2.closed_iff hD).mp hcp) hp.2⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hc p (List.mem_cons_of_mem _ hp))
          (fun p hp => hh p (List.mem_cons_of_mem _ hp))
          (fun q hq => hall' q (List.mem_cons_of_mem _ hq)))

theorem reorganization_subtype_simWithSymbols {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ (Ω.toBCWithSymbols σ) Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ.toBC Ω_r') (hD : D.WellFormed) :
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
  have hall₀ : BC.Env.AllValidLifetimes Γ.toBC (Ω_r'.substSymbols η.symm) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (allValidLifetimes_substSymbols η.symm Γ.toBC q.2).mpr (hall q hq)
  obtain ⟨Ω', hr, hi, he⟩ := reorganization_subtype_sim hinv hsub₀ hall₀ hD
  exact ⟨Ω', hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbols η) he).trans (env_substSymbols_perm_symm ..)⟩

/-- The hidden constraints of `Γ ∪ {α ≤ β}` (`α`, `β` not hidden) are those of `Γ`, and are still
    valid. -/
private theorem LftCtx.addConstraint_hconstraints {Γ : LftCtx} {α β : Lifetime}
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    (Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1 (Finset.mem_sdiff.mp hβ).1
      (Finset.mem_sdiff.mp hα).2).hconstraints ⊆ Γ.hconstraints := by
  intro c hc
  simp only [LftCtx.hconstraints, Finset.mem_filter] at hc ⊢
  obtain ⟨hmem, hlonger⟩ := hc
  refine ⟨?_, hlonger⟩
  simp only [LftCtx.addConstraint, BC.LftCtx.addConstraint, Finset.mem_insert] at hmem
  rcases hmem with rfl | hmem
  · exact absurd hlonger (Finset.mem_sdiff.mp hβ).2
  · exact hmem

/-- The simulation invariant at a hidden extension `Γ''` of `Γ ∪ {α ≤ β}` (`α`, `β` not hidden),
    given `hidden_constraints_valid` and `shc_closed` there: a one-way weakening which kills
    nothing and gives the hidden lifetimes no new upper bound (`Env.SimInvariant.mono_cone`). -/
private theorem Env.SimInvariant.addConstraint_ext {Δ : TyVarCtx}
    {Γ Γ'' : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β)
    (hext : (Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1
      (Finset.mem_sdiff.mp hβ).1 (Finset.mem_sdiff.mp hα).2).HiddenExt Γ'')
    (hhcv : HiddenConstraintsValid Γ'' Ω) (hshc : ShcClosed Γ'' Ω) :
    Env.SimInvariant D Δ Γ'' [] Ω := by
  let Γ' := Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1
      (Finset.mem_sdiff.mp hβ).1 (Finset.mem_sdiff.mp hα).2
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hctx : BC.Ctx.Le Γ Γ'' :=
    (BC.Ctx.Le.addConstraint (Γ := Γ.toLftCtx) ⟨α, β⟩
      (Finset.mem_sdiff.mp hα).1 (Finset.mem_sdiff.mp hβ).1).trans hext.ctxLe
  have hcone : ConeOn Γ.hidden Γ Γ'' :=
    (LftCtx.coneOn_of_hconstraints (Γ := Γ) (Γ' := Γ') rfl
      (LftCtx.addConstraint_hconstraints hα hβ)).trans hext.coneOn
  have hfrozen : Γ.frozen ⊆ Γ''.frozen := by
    rw [hext.2.1]
    exact fun _ h => h
  have hlive : ∀ γ, BC.LftLive Γ γ → BC.LftLive Γ'' γ := by
    intro γ hγ
    show γ ∈ Γ''.live
    rw [hext.1]
    exact hγ
  have hDeadBack : ∀ γ : Option Lifetime, BC.LftDead Γ'' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact BC.LftDead.empty
    | some x => exact BC.LftDead.mem (fun hl => hdead.not_live (hlive x hl))
  have hLe : BC.LftCtx.Le Γ.toLftCtx Γ''.toLftCtx :=
    ⟨hlive, hfrozen, fun _ _ h => hctx.lftLe h⟩
  apply hinv.mono_cone hctx hcone hfrozen hext.2.2.1 hDeadBack hlive
    (fun ht => BC.Value.AllFrozen.mono hfrozen
      (hinv.core.wellFormedAndLive.tyVarsWf.frozen ht))
    ?_ (by simpa only [Env.consAnonList_nil] using hhcv)
    (by simpa only [Env.consAnonList_nil] using hshc)
  intro name hc
  obtain ⟨τ, ht, hf⟩ := hinv.core.wellFormedAndLive.tyVarsWf.forget hc
  exact ⟨τ, ht, FrozenForget.forget_frozenOnly_mono hD hLe
    (hinv.core.wellFormedAndLive.tyVarsWf.typesWf ht)
    (hinv.core.wellFormedAndLive.tyVarsWf.frozen ht) hf⟩

/-- `hidden_constraints_valid` survives adding a constraint between lifetimes which are not
    hidden: the hidden constraints are unchanged, and their justifications only need orderings
    which are kept. -/
private theorem Env.SimInvariant.hcv_addConstraint {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    HiddenConstraintsValid (Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1
      (Finset.mem_sdiff.mp hβ).1 (Finset.mem_sdiff.mp hα).2) Ω := by
  have hctx := BC.Ctx.Le.addConstraint (Γ := Γ.toLftCtx) ⟨α, β⟩
    (Finset.mem_sdiff.mp hα).1 (Finset.mem_sdiff.mp hβ).1
  intro c hc
  obtain ⟨v_l, v, hadt, hroot, hlog⟩ :=
    hinv.hiddenConstraintsValid c (LftCtx.addConstraint_hconstraints hα hβ hc)
  exact ⟨v_l, v, hadt, hroot.mono hctx.lftLe, hlog.mono hctx⟩

/-- Adding a constraint between live lifetimes which are not hidden preserves the
    simulation invariant when `shc_closed` holds in the extended context: it only adds
    orderings, never kills a lifetime, and leaves the hidden constraints alone. A new ordering
    may change a `cross` and so record constraints `Γ` does not entail; in general the
    reorganization saturates afterwards (`Env.SimInvariant.addConstraint_sat`). -/
theorem Env.SimInvariant.addConstraint {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β)
    (hshc : ShcClosed (Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1
      (Finset.mem_sdiff.mp hβ).1 (Finset.mem_sdiff.mp hα).2) Ω) :
    Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩ (Finset.mem_sdiff.mp hα).1
      (Finset.mem_sdiff.mp hβ).1 (Finset.mem_sdiff.mp hα).2) [] Ω :=
  hinv.addConstraint_ext hα hβ (LftCtx.HiddenExt.refl _) (hinv.hcv_addConstraint hα hβ) hshc

/-- `Reorg-AddHiddenConstraint` preserves the simulation invariant: adding `λ ≤ η` with `η`
    hidden only adds orderings, never kills a lifetime, and the rule's premise is the new
    `hidden_constraints_valid`. BC takes no step (`LftCtx.toBC_addHiddenConstraint`). A single
    step may create new obligations of `shc_closed`, which the simulation discharges with further
    steps: the closure of the last one is a hypothesis. -/
theorem Env.SimInvariant.addHiddenConstraint {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {«λ» η : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlive : BC.LftLive Γ.toBC «λ») (hη : η ∈ Γ.hidden)
    (hhcv : HiddenConstraintsValid (Γ.addConstraint ⟨«λ», η⟩ (Finset.mem_sdiff.mp hlive).1
      (Γ.hiddenLive hη) (Finset.mem_sdiff.mp hlive).2) Ω)
    (hshc : ShcClosed (Γ.addConstraint ⟨«λ», η⟩ (Finset.mem_sdiff.mp hlive).1
      (Γ.hiddenLive hη) (Finset.mem_sdiff.mp hlive).2) Ω) :
    Env.SimInvariant D Δ (Γ.addConstraint ⟨«λ», η⟩ (Finset.mem_sdiff.mp hlive).1
      (Γ.hiddenLive hη) (Finset.mem_sdiff.mp hlive).2) [] Ω := by
  have hext : Γ.HiddenExt (Γ.addConstraint ⟨«λ», η⟩ (Finset.mem_sdiff.mp hlive).1
      (Γ.hiddenLive hη) (Finset.mem_sdiff.mp hlive).2) := by
    refine ⟨rfl, rfl, rfl, fun _ hc => Finset.mem_insert_of_mem hc, ?_⟩
    intro c hc hnot
    simp only [LftCtx.addConstraint, BC.LftCtx.addConstraint] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact ⟨(Finset.mem_sdiff.mp hlive).2, hη⟩
    · exact absurd hc' hnot
  exact hinv.addHidden hext (by simpa [Env.consAnonList] using hhcv)
    (by simpa [Env.consAnonList] using hshc)

/-- Adding a constraint whose longer lifetime is hidden leaves BC's view unchanged. -/
theorem LftCtx.toBC_addHiddenConstraint {Γ : LftCtx} {«λ» η : Lifetime}
    (hlive : BC.LftLive Γ.toBC «λ») (hη : η ∈ Γ.hidden) :
    (Γ.addConstraint ⟨«λ», η⟩ (Finset.mem_sdiff.mp hlive).1 (Γ.hiddenLive hη)
      (Finset.mem_sdiff.mp hlive).2).toBC = Γ.toBC := by
  apply BC.LftCtx.ext
  · rfl
  · rfl
  · simp only [LftCtx.toBC, LftCtx.addConstraint, BC.LftCtx.addConstraint]
    ext c
    constructor
    · intro h
      obtain ⟨hmem, hs⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_insert.mp hmem with rfl | hc
      · exact absurd hη hs.2
      · exact Finset.mem_filter.mpr ⟨hc, hs⟩
    · intro h
      obtain ⟨hc, hs⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hc, hs⟩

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

/-- **Reorg-AddConstraint followed by saturation** (Reorg-AddHiddenConstraint steps): the
    invariant holds at the saturated context, which BC sees as `toBC(Γ) ∪ {α ≤ β}`. -/
theorem Env.SimInvariant.addConstraint_sat {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    ∃ Γ'', Reorg D Δ Γ Ω Γ'' Ω ∧ Γ''.hidden = Γ.hidden ∧
      Γ''.toBC = Γ.toBC.addConstraint ⟨α, β⟩ ∧ Env.SimInvariant D Δ Γ'' [] Ω := by
  obtain ⟨Γ'', hr, hext, hhcv, hsat⟩ :=
    LftCtx.exists_hiddenSaturated (D := D) (Δ := Δ) (hinv.hcv_addConstraint hα hβ)
  have hctx : BC.Ctx.Le Γ Γ'' :=
    (BC.Ctx.Le.addConstraint (Γ := Γ.toLftCtx) ⟨α, β⟩
      (Finset.mem_sdiff.mp hα).1 (Finset.mem_sdiff.mp hβ).1).trans hext.ctxLe
  have hsb₀ : Env.SharedBorrowsBelowLoans Γ (Env.consAnonList [] Ω) :=
    hinv.core.wellFormedAndLive.toWellFormed.sharedBorrowsBelowLoans
  rw [Env.consAnonList_nil] at hsb₀
  have hH₀ : Ω.hiddenOf.toFinset ⊆ Γ.hidden := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf.2.1.2.2
  have hH : Ω.hiddenOf.toFinset ⊆ Γ''.hidden := by
    rw [hext.2.2.1]
    exact hH₀
  have hshc : ShcClosed Γ'' Ω := ShcClosed.of_saturated (hsb₀.mono hctx) hH hsat
  exact ⟨Γ'', Reorg.trans (Reorg.single (DirectReorg.addConstraint hα hβ rfl rfl)) hr,
    hext.2.2.1, hext.toBC_eq.trans (LftCtx.toBC_addConstraint hα hβ),
    hinv.addConstraint_ext hα hβ hext hhcv hshc⟩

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

/-! ### `σ_nl` and the BC image -/

private theorem listOfOpt_map_renameNL (σ : Lifetime → Lifetime) (l : List (Option Lifetime)) :
    (l.map (Option.map σ)).flatMap (fun a => [BC.LftVar.ofOpt a]) =
      (l.flatMap fun a => [BC.LftVar.ofOpt a]).map (Option.map (BC.LftVar.rename σ)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

private theorem latestFuture_substLifetimesNL
    (σ : Lifetime → Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture (BCValue.substLifetimesNL σ τ_f)
        (τs.map (BCValue.substLifetimesNL σ)) =
      BCValue.substLifetimesNL σ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simpa [latestFuture] using ih τ

/-- `toBC(σ_nl(v)) = σ_nl(toBC(v))`. -/
theorem ToBC.substLifetimesNL
    {v : Value} {τ : BC.Value} (σ : Lifetime → Lifetime)
    (h : v.toBC = τ) :
    (v.substLifetimesNL σ).toBC = BCValue.substLifetimesNL σ τ := by
  subst τ
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | ifThenElse s b inner τ_i_0 τ =>
          have hi := ih (sizeOf inner) (by simp at hsize; omega) rfl
          cases b with
          | false =>
              simp only [Value.substLifetimesNL,
                  Value.toBC, Bool.false_eq_true,
                if_false, BCValue.substLifetimesNL, hi]
          | true =>
              simp only [Value.substLifetimesNL,
                  Value.toBC, if_true, BCValue.substLifetimesNL, hi]
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          cases res with
          | false =>
              cases vis with
              | false => simp only [Value.substLifetimesNL,
                      Value.toBC, latestFuture_substLifetimesNL]
              | true =>
                  simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
                      BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL,
                    latestFuture_substLifetimesNL]
          | true =>
              have hc := ih (sizeOf c) (by simp at hsize; omega) rfl
              simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL,
                latestFuture_substLifetimesNL, hc]
      | resBorrow res =>
          cases res with
          | false =>
              simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL,
                latestFuture_substLifetimesNL]
          | true =>
              simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, BC.LftVar.rename, Value.toBC, BCValue.substLifetimesNL,
                latestFuture_substLifetimesNL, Option.map_some]
      | activatedResLoan | activatedResBorrow =>
          simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL]
      | ghost inner ηs =>
          have hi := ih (sizeOf inner) (by simp at hsize; omega) rfl
          simpa only [Value.substLifetimesNL, Value.toBC] using hi
      | cyclicResLoan vis =>
          cases vis with
          | false | true =>
              simp only [Value.substLifetimesNL,
                  BC.LftVar.rename, Value.toBC, BCValue.substLifetimesNL,
                latestFuture_substLifetimesNL, Option.map_some]
      | cyclicResBorrow =>
          simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL, latestFuture_substLifetimesNL]
      | lit q lv =>
          cases q with
          | none =>
              cases lv with
              | mk transparent lit =>
                  cases transparent with
                  | false | true =>
                      simp [Value.substLifetimesNL,
                          Value.toBC, Literal.toBC,
                        BCValue.substLifetimesNL]
          | some tag =>
              obtain ⟨s, vis⟩ := tag
              cases lv with
              | mk transparent lit =>
                  cases vis with
                  | false =>
                      cases transparent with
                      | false | true =>
                          simp [Value.substLifetimesNL,
                              Value.toBC, Literal.toBC,
                            BCValue.substLifetimesNL]
                  | true =>
                      cases transparent with
                      | false | true =>
                          simp [Value.substLifetimesNL,
                              Value.toBC, Literal.toBC,
                            BCValue.substLifetimesNL]
      | fnPtr f τs τ_fn τ_fn_0 =>
          simp only [Value.substLifetimesNL, Value.toBC]
      | var name inner =>
          simp only [Value.substLifetimesNL,
              Value.toBC, BCValue.substLifetimesNL]
      | tuple vs =>
          simp only [Value.substLifetimesNL,
              Value.toBC, BCValue.substLifetimesNL,
            BC.Value.tuple.injEq, List.map_map]
          apply List.map_congr_left
          intro inner hmem
          exact ih (sizeOf inner) (by
            have hlt := List.sizeOf_lt_of_mem hmem
            simp only [Value.tuple.sizeOf_spec] at hsize
            omega) rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimesNL,
                  Value.toBC, latestFuture_substLifetimesNL]
          | true =>
              simp only [Value.substLifetimesNL,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL,
                Option.map_some, latestFuture_substLifetimesNL]
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL, hi]
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL]
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimesNL,
                  Value.toBC, latestFuture_substLifetimesNL]
          | true =>
              simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL,
                latestFuture_substLifetimesNL]
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL]
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.substLifetimesNL,
              BC.LftVar.rename, Value.toBC, BCValue.substLifetimesNL,
            Option.map_some, latestFuture_substLifetimesNL]
      | fakeMutLoan α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL, hi]
      | shrLoan vis ℓ α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) rfl
          cases vis with
          | false => simp only [Value.substLifetimesNL,
                  Value.toBC, hi]
          | true => simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
                  BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL, hi]
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL]
      | deadShrBorrow α τ₀ τ => simp only [Value.substLifetimesNL, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.toBC, BCValue.substLifetimesNL]
      | box inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.substLifetimesNL,
              Value.toBC, BCValue.substLifetimesNL, hi]
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              cases αs with
              | none =>
                  simp only [Value.substLifetimesNL,
                      Option.map_none, Value.toBC, Bool.false_eq_true, if_false,
                    BCValue.substLifetimesNL, List.map_nil]
              | some lfts =>
                  simp [Value.substLifetimesNL, Value.toBC, BCValue.substLifetimesNL,
                    listOfOpt_map_renameNL]
          | true =>
              simp only [Value.substLifetimesNL,
                  Value.toBC, BCValue.substLifetimesNL, if_true,
                BC.Value.cons.injEq, true_and, List.map_map]
              apply List.map_congr_left
              intro inner hmem
              exact ih (sizeOf inner) (by
                have hlt := List.sizeOf_lt_of_mem hmem
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) rfl
      | bot inner τ =>
          cases inner with
          | none => simp only [Value.substLifetimesNL,
                Value.toBC, BCValue.substLifetimesNL]
          | some inner => simp only [Value.substLifetimesNL,
                Value.toBC, BCValue.substLifetimesNL]

/-! ### Renaming a lifetime away before `Reorg-FreshLifetime`

`Reorg-FreshLifetime` requires `α ∉ lifetimes_nl(Ω)`, while BC's lifetime `α` is only fresh for
`toBC(Γ)`: `α` may be hidden in `Γ`, and may occur in `Ω` where BC does not see it (initial
lifetimes, hidden and retained lists, the content of folded ADTs). When `α` does not occur in
the BC image of `Ω`, `Reorg-SubstLifetimes` with the swap of `α` and a lifetime fresh for
everything renames these occurrences away, leaving `toBC(Γ)` and the BC image unchanged;
otherwise `Reorg-RenameHidden` renames the non-layout ones (`freshLifetime_prepareNL`). -/

/-- `σ(Γ)` for an injective `σ`: the lifetime context of `Γ` renamed by `σ`, with the hidden
    lifetimes renamed by `σ` (`LftCtx.IsSubst σ Γ (Γ.substInj σ hinj)`). -/
def LftCtx.substInj (σ : Lifetime → Lifetime) (hinj : Function.Injective σ) (Γ : LftCtx) :
    LftCtx where
  toLftCtx := BC.LftCtx.substLifetimes σ Γ.toLftCtx
  hidden := Γ.hidden.image σ
  hiddenLive := Finset.image_subset_image Γ.hiddenLive
  hiddenFrozen := by
    change Γ.hidden.image σ ∩ Γ.frozen.image σ = ∅
    rw [← Finset.image_inter _ _ hinj, Γ.hiddenFrozen, Finset.image_empty]
  hiddenConstraints := by
    intro c hc hs
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    have hs₀ : c₀.shorter ∈ Γ.hidden := (hinj.mem_finset_image).mp hs
    exact Finset.mem_image_of_mem σ (Γ.hiddenConstraints c₀ hc₀ hs₀)

theorem LftCtx.isSubst_substInj (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    (Γ : LftCtx) : LftCtx.IsSubst σ Γ (Γ.substInj σ hinj) :=
  ⟨rfl, rfl⟩

/-- `toBC(σ(Γ)) = σ(toBC(Γ))` for an injective `σ`. -/
theorem LftCtx.toBC_substInj (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    (Γ : LftCtx) : (Γ.substInj σ hinj).toBC = BC.LftCtx.substLifetimes σ Γ.toBC := by
  apply BC.LftCtx.ext
  · change Γ.live.image σ \ Γ.hidden.image σ = (Γ.live \ Γ.hidden).image σ
    rw [Finset.image_sdiff _ _ hinj]
  · rfl
  · ext c
    simp only [LftCtx.toBC, LftCtx.substInj, BC.LftCtx.substLifetimes, Finset.mem_filter,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨c₀, hc₀, rfl⟩, hs, hl⟩
      refine ⟨c₀, ⟨hc₀, fun h => hs ⟨c₀.shorter, h, rfl⟩, fun h => hl ⟨c₀.longer, h, rfl⟩⟩, rfl⟩
    · rintro ⟨c₀, ⟨hc₀, hs, hl⟩, rfl⟩
      refine ⟨⟨c₀, hc₀, rfl⟩, ?_, ?_⟩
      · rintro ⟨y, hy, he⟩
        exact hs (hinj he ▸ hy)
      · rintro ⟨y, hy, he⟩
        exact hl (hinj he ▸ hy)

/-- The swap of two lifetimes is injective. -/
theorem lftSwap_injective (η η' : Lifetime) : Function.Injective (lftSwap η η') := by
  have hinv : ∀ x, lftSwap η η' (lftSwap η η' x) = x := by
    intro x
    by_cases hx : x = η
    · subst hx
      by_cases h : η' = x
      · simp [lftSwap, h]
      · simp [lftSwap, h]
    · by_cases hx' : x = η'
      · subst hx'
        simp [lftSwap, hx]
      · simp [lftSwap, hx, hx']
  exact Function.LeftInverse.injective hinv

theorem lftSwap_eq_swap (η η' : Lifetime) : lftSwap η η' = ⇑(Equiv.swap η η') := by
  funext x
  rw [Equiv.swap_apply_def]
  rfl

theorem lftSwap_of_ne {η η' x : Lifetime} (h : x ≠ η) (h' : x ≠ η') : lftSwap η η' x = x := by
  simp [lftSwap, h, h']

/-- Renaming a hidden lifetime `η` to a lifetime `η'` dead in `Γ` makes no lifetime other than
    `η'` hidden. -/
theorem lftSwap_image_hidden_avoid {Γ : LftCtx} {η η' x y : Lifetime} (hη' : η' ∉ Γ.live)
    (hy : y ∈ Γ.hidden) (he : lftSwap η η' y = x) (hx : x ≠ η') (hxh : x ∉ Γ.hidden) : False := by
  unfold lftSwap at he
  by_cases h₁ : y = η
  case pos =>
    rw [if_pos h₁] at he
    exact hx he.symm
  case neg =>
    rw [if_neg h₁] at he
    by_cases h₂ : y = η'
    case pos =>
      subst h₂
      exact hη' (Γ.hiddenLive hy)
    case neg =>
      rw [if_neg h₂] at he
      subst he
      exact hxh hy

private theorem optionalLifetimeSet_map (σ : Lifetime → Lifetime) (a : Option Lifetime) :
    optionalLifetimeSet (a.map σ) = (optionalLifetimeSet a).image σ := by
  cases a with
  | none => rfl
  | some a => simp [optionalLifetimeSet]

private theorem lftSetLifetimes_image (σ : Lifetime → Lifetime) (Α : BC.LftSet) :
    lftSetLifetimes (Α.image (Option.map σ)) = (lftSetLifetimes Α).image σ := by
  ext x
  simp only [lftSetLifetimes, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    rw [optionalLifetimeSet_map, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, ⟨a, ha, hy⟩, rfl⟩
  · rintro ⟨y, ⟨a, ha, hy⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by
      rw [optionalLifetimeSet_map]
      exact Finset.mem_image_of_mem σ hy⟩

private theorem foldl_union_map_image {β γ : Type} (σ : Lifetime → Lifetime) (m : β → γ)
    (f : β → Finset Lifetime) (g : γ → Finset Lifetime) (l : List β)
    (h : ∀ b ∈ l, g (m b) = (f b).image σ) (acc : Finset Lifetime) :
    (l.map m).foldl (fun acc c => acc ∪ g c) (acc.image σ) =
      (l.foldl (fun acc b => acc ∪ f b) acc).image σ := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [h b List.mem_cons_self, ← Finset.image_union]
      exact ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) _

private theorem bcFoldl_allLifetimes_substLifetimes (σ : Lifetime → Lifetime)
    (τs : List BC.Value) :
    (τs.map (BC.Value.substLifetimes σ)).foldl
        (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.allLifetimes) ∅ =
      (τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.allLifetimes) ∅).image σ :=
  BC.Values.foldl_allLifetimes_substLifetimes σ τs
    (fun τ _ => BC.Value.allLifetimes_substLifetimes σ τ)

private theorem toFinset_map' (σ : Lifetime → Lifetime) (l : List Lifetime) :
    (l.map σ).toFinset = l.toFinset.image σ := by
  ext x
  simp

private theorem flatMap_toList_map (σ : Lifetime → Lifetime) (αs : List (Option Lifetime)) :
    (αs.map (Option.map σ)).flatMap Option.toList = (αs.flatMap Option.toList).map σ := by
  induction αs with
  | nil => rfl
  | cons a αs ih =>
      cases a with
      | none => simpa using ih
      | some a => simpa using ih

private theorem adtLayout_image (σ : Lifetime → Lifetime) (αs? : Option (List (Option Lifetime))) :
    ((αs?.map (fun αs => αs.map (fun α => α.map σ))).toList.flatten.flatMap
        Option.toList).toFinset =
      ((αs?.toList.flatten.flatMap Option.toList).toFinset).image σ := by
  cases αs? with
  | none => rfl
  | some αs =>
      simp only [Option.map_some, Option.toList_some, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      rw [flatMap_toList_map, toFinset_map' σ]

mutual
/-- The lifetimes of a renamed LLBC^α value are the renamed lifetimes. -/
theorem Value.allLifetimes_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).allLifetimes = v.allLifetimes.image σ
  | .lit .. => by simp [Value.substLifetimes, Value.allLifetimes]
  | .var _ v => by
      simp only [Value.substLifetimes, Value.allLifetimes]
      exact Value.allLifetimes_substLifetimes σ v
  | .box v => by
      simp only [Value.substLifetimes, Value.allLifetimes]
      exact Value.allLifetimes_substLifetimes σ v
  | .tuple vs => by
      simp only [Value.substLifetimes, Value.allLifetimes]
      simpa using Values.allLifetimes_substLifetimes σ vs ∅
  | .mutLoan .. => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BC.Value.allLifetimes_substLifetimes,
        bcFoldl_allLifetimes_substLifetimes]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        Finset.image_singleton, BC.Value.allLifetimes_substLifetimes, optionalLifetimeSet_map,
        Value.allLifetimes_substLifetimes σ v]
  | .deadMutBorrow .. => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        BC.Value.allLifetimes_substLifetimes, optionalLifetimeSet_map, toFinset_map']
  | .cyclicMutLoan .. => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        BC.Value.allLifetimes_substLifetimes, optionalLifetimeSet_map, lftSetLifetimes_image,
        bcFoldl_allLifetimes_substLifetimes]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        BC.Value.allLifetimes_substLifetimes, optionalLifetimeSet_map, lftSetLifetimes_image,
        Value.allLifetimes_substLifetimes σ v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BC.Value.allLifetimes_substLifetimes,
        bcFoldl_allLifetimes_substLifetimes, Value.allLifetimes_substLifetimes σ v]
  | .fakeMutLoan _ v => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        optionalLifetimeSet_map, Value.allLifetimes_substLifetimes σ v]
  | .shrLoan _ _ _ v => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        optionalLifetimeSet_map, Value.allLifetimes_substLifetimes σ v]
  | .shrBorrow .. => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        Finset.image_singleton, BC.Value.allLifetimes_substLifetimes, optionalLifetimeSet_map]
  | .deadShrBorrow .. => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        BC.Value.allLifetimes_substLifetimes, optionalLifetimeSet_map]
  | .resBorrow .. => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BC.Value.allLifetimes_substLifetimes,
        optionalLifetimeSet_map, bcFoldl_allLifetimes_substLifetimes]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        BC.Value.allLifetimes_substLifetimes, optionalLifetimeSet_map,
        Value.allLifetimes_substLifetimes σ v]
  | .cyclicResBorrow .. => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        Finset.image_singleton, BC.Value.allLifetimes_substLifetimes, optionalLifetimeSet_map,
        lftSetLifetimes_image, bcFoldl_allLifetimes_substLifetimes]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BC.Value.allLifetimes_substLifetimes,
        optionalLifetimeSet_map, bcFoldl_allLifetimes_substLifetimes,
        Value.allLifetimes_substLifetimes σ v]
  | .activatedResLoan _ _ _ _ _ v _ => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        BC.Value.allLifetimes_substLifetimes, optionalLifetimeSet_map, toFinset_map',
        Value.allLifetimes_substLifetimes σ v]
  | .ghost v _ => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union, toFinset_map',
        Value.allLifetimes_substLifetimes σ v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BC.Value.allLifetimes_substLifetimes,
        lftSetLifetimes_image, bcFoldl_allLifetimes_substLifetimes,
        Value.allLifetimes_substLifetimes σ v]
  | .adt _ _ _ αs? _ vs _ => by
      have hvs := Values.allLifetimes_substLifetimes σ vs ∅
      rw [Finset.image_empty] at hvs
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        bcFoldl_allLifetimes_substLifetimes, toFinset_map', adtLayout_image σ αs?, hvs]
  | .bot none _ => by
      simp only [Value.substLifetimes, Value.allLifetimes, BC.Value.allLifetimes_substLifetimes]
  | .bot (some v) _ => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        BC.Value.allLifetimes_substLifetimes, Value.allLifetimes_substLifetimes σ v]
  | .fnPtr .. => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        BC.Value.allLifetimes_substLifetimes, bcFoldl_allLifetimes_substLifetimes]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.substLifetimes, Value.allLifetimes, Finset.image_union,
        BC.Value.allLifetimes_substLifetimes, Value.allLifetimes_substLifetimes σ v]

/-- `Value.allLifetimes_substLifetimes`, folded over a list of values. -/
theorem Values.allLifetimes_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (vs : List Value) (acc : Finset Lifetime),
      (vs.map (Value.substLifetimes σ)).foldl (fun acc v => acc ∪ v.allLifetimes) (acc.image σ) =
        (vs.foldl (fun acc v => acc ∪ v.allLifetimes) acc).image σ
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [List.map_cons, List.foldl_cons]
      rw [Value.allLifetimes_substLifetimes σ v, ← Finset.image_union]
      exact Values.allLifetimes_substLifetimes σ vs _
end

private theorem Env.bindings_substLifetimes' (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).bindings =
      Ω.bindings.map (fun (b, v) => (b, v.substLifetimes σ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.substLifetimes] using ih
          | binding b v => simpa [Env.substLifetimes] using ih

/-- `lifetimes(σ(Ω)) = σ(lifetimes(Ω))`. -/
theorem Env.lifetimeSet_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).lifetimeSet = Ω.lifetimeSet.image σ := by
  unfold Env.lifetimeSet
  rw [Env.bindings_substLifetimes']
  have h := foldl_union_map_image σ (fun (bv : Binder × Value) => (bv.1, bv.2.substLifetimes σ))
    (fun bv => bv.2.allLifetimes) (fun bv => bv.2.allLifetimes) Ω.bindings
    (fun bv _ => Value.allLifetimes_substLifetimes σ bv.2) ∅
  rw [Finset.image_empty] at h
  exact h

theorem LftVar.map_rename_eq_mapFree (σ : Lifetime → Lifetime) (α : Option BC.LftVar) :
    α.map (BC.LftVar.rename σ) = BC.LftVar.mapFree (Option.map σ) α := by
  rcases α with _ | ⟨a⟩ | b
  · rfl
  · rfl
  · rfl

/-- `σ_nl` on a BC type is the layout-preserving lifetime map of `σ`. -/
theorem BCValue.substLifetimesNL_eq_mapOpt (σ : Lifetime → Lifetime) (τ : BC.Value) :
    BCValue.substLifetimesNL σ τ = τ.mapOptLifetimesNoLayout (Option.map σ) := by
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout]
  | fnPtr n C τs τ ihs ih =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout,
        BC.LftVarConstraint.mapFree, LftVar.map_rename_eq_mapFree, ih, List.map_congr_left ihs]
  | mutBorrow α p c ihp ihc =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout,
        LftVar.map_rename_eq_mapFree, ihp, ihc]
  | resBorrow α p β f ihp ihf =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout,
        LftVar.map_rename_eq_mapFree, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout,
        LftVar.map_rename_eq_mapFree, ihp, ihc, ihf]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout,
        LftVar.map_rename_eq_mapFree, ih]
  | box v ih =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout, ih]
  | ifThenElse s t f iht ihf =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout, iht, ihf]
  | tuple vs ih =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout,
        List.map_congr_left ih]
  | adt T αs vs ih =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout,
        LftVar.map_rename_eq_mapFree, List.map_congr_left ih]
  | cons T n ts vs iht ihv =>
      simp only [BCValue.substLifetimesNL, BC.Value.mapOptLifetimesNoLayout,
        List.map_congr_left ihv]

/-- `σ_nl` leaves a BC type unchanged when it fixes its non-layout lifetimes. -/
theorem BCValue.substLifetimesNL_eq_self {σ : Lifetime → Lifetime} {τ : BC.Value}
    (h : ∀ x ∈ τ.lifetimes, σ x = x) : BCValue.substLifetimesNL σ τ = τ := by
  rw [BCValue.substLifetimesNL_eq_mapOpt,
    mapOptNoLayout_congr_lifetimes (g := fun α => α) rfl τ
      (fun x hx => by simp only [Option.map_some, h x hx])]
  exact BC.Value.mapOptLifetimesNoLayout_id τ

/-- The non-layout lifetimes of a BC type renamed by `σ_nl` are the renamed ones. -/
theorem BCValue.lifetimes_substLifetimesNL (σ : Lifetime → Lifetime) (τ : BC.Value) :
    (BCValue.substLifetimesNL σ τ).lifetimes = τ.lifetimes.image σ := by
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot =>
      simp [BCValue.substLifetimesNL, BC.Value.lifetimes]
  | tuple τs ih =>
      simp only [BCValue.substLifetimesNL, BC.Value.lifetimes]
      have h := foldl_union_map_image σ (BCValue.substLifetimesNL σ) BC.Value.lifetimes
        BC.Value.lifetimes τs ih ∅
      rwa [Finset.image_empty] at h
  | mutBorrow α p c ihp ihc =>
      simp only [BCValue.substLifetimesNL, BC.Value.lifetimes, ihp, ihc,
        BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [BCValue.substLifetimesNL, BC.Value.lifetimes, ih,
        BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | resLoan α p c β fr ihp ihc ihf =>
      simp only [BCValue.substLifetimesNL, BC.Value.lifetimes, ihp, ihc, ihf,
        BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | resBorrow α p β fr ihp ihf =>
      simp only [BCValue.substLifetimesNL, BC.Value.lifetimes, ihp, ihf,
        BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | box τ ih => simp only [BCValue.substLifetimesNL, BC.Value.lifetimes, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BCValue.substLifetimesNL, BC.Value.lifetimes, ih₀, ih₁, Finset.image_union]
  | cons T n τs υs ihτ ihυ =>
      simp only [BCValue.substLifetimesNL, BC.Value.lifetimes]
      have h := foldl_union_map_image σ (BCValue.substLifetimesNL σ) BC.Value.lifetimes
        BC.Value.lifetimes υs ihυ ∅
      rwa [Finset.image_empty] at h
  | fnPtr n C τs τ ihs ih =>
      have h := foldl_union_map_image σ (BCValue.substLifetimesNL σ) BC.Value.lifetimes
        BC.Value.lifetimes τs ihs ∅
      rw [Finset.image_empty] at h
      have hC := BC.LftVarConstraint.lifetimes_substLifetimes σ C
      simp only [BC.LftVarConstraint.substLifetimes] at hC
      simp only [BCValue.substLifetimesNL, BC.Value.lifetimes, Finset.image_union, ih, h, hC]
  | adt T αs τs ih =>
      have h := foldl_union_map_image σ (BCValue.substLifetimesNL σ) BC.Value.lifetimes
        BC.Value.lifetimes τs ih ∅
      rw [Finset.image_empty] at h
      simp only [BCValue.substLifetimesNL, BC.Value.lifetimes, Finset.image_union, h]
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, hx⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [BC.LftVar.toFree?] at hx
        · simp only [Option.map_some, BC.LftVar.rename, BC.LftVar.toFree?, Option.toList_some,
            List.mem_singleton] at hx
          subst hx
          exact ⟨a, ⟨some (.free a), hα, by simp [BC.LftVar.toFree?]⟩, rfl⟩
        · simp [BC.LftVar.rename, BC.LftVar.toFree?] at hx
      · rintro ⟨y, ⟨α, hα, hy⟩, rfl⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [BC.LftVar.toFree?] at hy
        · simp only [BC.LftVar.toFree?, Option.toList_some, List.mem_singleton] at hy
          subst hy
          exact ⟨_, ⟨some (.free y), hα, rfl⟩, by simp [BC.LftVar.rename, BC.LftVar.toFree?]⟩
        · simp [BC.LftVar.toFree?] at hy

private theorem bcFoldl_lifetimes_substLifetimesNL (σ : Lifetime → Lifetime)
    (τs : List BC.Value) :
    (τs.map (BCValue.substLifetimesNL σ)).foldl
        (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) ∅ =
      (τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) ∅).image σ := by
  have h := foldl_union_map_image σ (BCValue.substLifetimesNL σ) BC.Value.lifetimes
    BC.Value.lifetimes τs (fun τ _ => BCValue.lifetimes_substLifetimesNL σ τ) ∅
  rwa [Finset.image_empty] at h

mutual
/-- `lifetimes_nl(σ_nl(v)) = σ(lifetimes_nl(v))`. -/
theorem Value.lifetimesNL_substLifetimesNL (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimesNL σ).lifetimesNL = v.lifetimesNL.image σ
  | .lit .. => by simp [Value.substLifetimesNL, Value.lifetimesNL]
  | .var _ v => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL]
      exact Value.lifetimesNL_substLifetimesNL σ v
  | .box v => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL]
      exact Value.lifetimesNL_substLifetimesNL σ v
  | .tuple vs => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL]
      simpa using Values.lifetimesNL_substLifetimesNL σ vs ∅
  | .mutLoan .. => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BCValue.lifetimes_substLifetimesNL,
        bcFoldl_lifetimes_substLifetimesNL]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        Finset.image_singleton, BCValue.lifetimes_substLifetimesNL, optionalLifetimeSet_map,
        Value.lifetimesNL_substLifetimesNL σ v]
  | .deadMutBorrow .. => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        BCValue.lifetimes_substLifetimesNL, optionalLifetimeSet_map, toFinset_map']
  | .cyclicMutLoan .. => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        BCValue.lifetimes_substLifetimesNL, optionalLifetimeSet_map, lftSetLifetimes_image,
        bcFoldl_lifetimes_substLifetimesNL]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        BCValue.lifetimes_substLifetimesNL, optionalLifetimeSet_map, lftSetLifetimes_image,
        Value.lifetimesNL_substLifetimesNL σ v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BCValue.lifetimes_substLifetimesNL,
        bcFoldl_lifetimes_substLifetimesNL, Value.lifetimesNL_substLifetimesNL σ v]
  | .fakeMutLoan _ v => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        optionalLifetimeSet_map, Value.lifetimesNL_substLifetimesNL σ v]
  | .shrLoan _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        optionalLifetimeSet_map, Value.lifetimesNL_substLifetimesNL σ v]
  | .shrBorrow .. => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        Finset.image_singleton, BCValue.lifetimes_substLifetimesNL, optionalLifetimeSet_map]
  | .deadShrBorrow .. => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        BCValue.lifetimes_substLifetimesNL, optionalLifetimeSet_map]
  | .resBorrow .. => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BCValue.lifetimes_substLifetimesNL,
        optionalLifetimeSet_map, bcFoldl_lifetimes_substLifetimesNL]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        BCValue.lifetimes_substLifetimesNL, optionalLifetimeSet_map,
        Value.lifetimesNL_substLifetimesNL σ v]
  | .cyclicResBorrow .. => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        Finset.image_singleton, BCValue.lifetimes_substLifetimesNL, optionalLifetimeSet_map,
        lftSetLifetimes_image, bcFoldl_lifetimes_substLifetimesNL]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BCValue.lifetimes_substLifetimesNL,
        optionalLifetimeSet_map, bcFoldl_lifetimes_substLifetimesNL,
        Value.lifetimesNL_substLifetimesNL σ v]
  | .activatedResLoan _ _ _ _ _ v _ => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        BCValue.lifetimes_substLifetimesNL, optionalLifetimeSet_map, toFinset_map',
        Value.lifetimesNL_substLifetimesNL σ v]
  | .ghost v _ => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union, toFinset_map',
        Value.lifetimesNL_substLifetimesNL σ v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        Finset.image_insert, Finset.image_singleton, BCValue.lifetimes_substLifetimesNL,
        lftSetLifetimes_image, bcFoldl_lifetimes_substLifetimesNL,
        Value.lifetimesNL_substLifetimesNL σ v]
  | .adt _ _ cons αs? _ vs _ => by
      have hvs := Values.lifetimesNL_substLifetimesNL σ vs ∅
      rw [Finset.image_empty] at hvs
      cases cons with
      | false =>
          simp only [Value.substLifetimesNL, Value.lifetimesNL, Bool.false_eq_true, if_false,
            Finset.image_union, bcFoldl_lifetimes_substLifetimesNL, toFinset_map',
            adtLayout_image σ αs?, hvs]
      | true =>
          simp only [Value.substLifetimesNL, Value.lifetimesNL, if_true, Finset.image_union,
            Finset.image_empty, toFinset_map', adtLayout_image σ αs?, hvs]
  | .bot none _ => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_empty]
  | .bot (some v) _ => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL]
      exact Value.lifetimesNL_substLifetimesNL σ v
  | .fnPtr .. => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        BCValue.lifetimes_substLifetimesNL, bcFoldl_lifetimes_substLifetimesNL]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.substLifetimesNL, Value.lifetimesNL, Finset.image_union,
        BCValue.lifetimes_substLifetimesNL, Value.lifetimesNL_substLifetimesNL σ v]

/-- `Value.lifetimesNL_substLifetimesNL`, folded over a list of values. -/
theorem Values.lifetimesNL_substLifetimesNL (σ : Lifetime → Lifetime) :
    ∀ (vs : List Value) (acc : Finset Lifetime),
      (vs.map (Value.substLifetimesNL σ)).foldl (fun acc v => acc ∪ v.lifetimesNL)
          (acc.image σ) =
        (vs.foldl (fun acc v => acc ∪ v.lifetimesNL) acc).image σ
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [List.map_cons, List.foldl_cons]
      rw [Value.lifetimesNL_substLifetimesNL σ v, ← Finset.image_union]
      exact Values.lifetimesNL_substLifetimesNL σ vs _
end

private theorem Env.bindings_substLifetimesNL (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimesNL σ).bindings =
      Ω.bindings.map (fun (b, v) => (b, v.substLifetimesNL σ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.substLifetimesNL] using ih
          | binding b v => simpa [Env.substLifetimesNL] using ih

private theorem Env.curFrame_bindings_substLifetimesNL (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimesNL σ).curFrame.bindings =
      Ω.curFrame.bindings.map (fun (b, v) => (b, v.substLifetimesNL σ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => simpa [Env.substLifetimesNL] using ih

/-- `lifetimes_nl(σ_nl(Ω)) = σ(lifetimes_nl(Ω))`. -/
theorem Env.lifetimesNL_substLifetimesNL (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimesNL σ).lifetimesNL = Ω.lifetimesNL.image σ := by
  unfold Env.lifetimesNL
  rw [Env.bindings_substLifetimesNL]
  have h := foldl_union_map_image σ
    (fun (bv : Binder × Value) => (bv.1, bv.2.substLifetimesNL σ))
    (fun bv => bv.2.lifetimesNL) (fun bv => bv.2.lifetimesNL) Ω.bindings
    (fun bv _ => Value.lifetimesNL_substLifetimesNL σ bv.2) ∅
  rw [Finset.image_empty] at h
  exact h

/-- `σ_nl` does not change the BC image of a binding whose non-layout BC lifetimes it fixes. -/
theorem Value.toBC_substLifetimesNL_eq {σ : Lifetime → Lifetime} {v : Value}
    (h : ∀ x ∈ v.toBC.lifetimes, σ x = x) : (v.substLifetimesNL σ).toBC = v.toBC := by
  rw [ToBC.substLifetimesNL σ rfl]
  exact BCValue.substLifetimesNL_eq_self h

/-- `σ_nl` does not change the BC image of an environment whose non-layout BC lifetimes it
    fixes. -/
theorem Env.toBCWithSymbols_substLifetimesNL_eq {σ : Lifetime → Lifetime} {Ω : Env}
    (ν : SymbolId → SymbolId)
    (h : ∀ x v, (BC.Binder.named x, v) ∈ Ω.curFrame.bindings →
      ∀ y ∈ v.toBC.lifetimes, σ y = y) :
    (Ω.substLifetimesNL σ).toBCWithSymbols ν = Ω.toBCWithSymbols ν := by
  unfold Env.toBCWithSymbols Env.toBC
  rw [Env.curFrame_bindings_substLifetimesNL]
  congr 2
  have key : ∀ l : List (Binder × Value),
      (∀ x v, (BC.Binder.named x, v) ∈ l → ∀ y ∈ v.toBC.lifetimes, σ y = y) →
      bindingsToBC (l.map (fun (b, v) => (b, v.substLifetimesNL σ))) = bindingsToBC l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
        intro hl
        obtain ⟨b, v⟩ := p
        have ht := ih (fun x w hw => hl x w (List.mem_cons_of_mem _ hw))
        cases b with
        | anon => simpa [bindingsToBC] using ht
        | named x =>
            have hv := Value.toBC_substLifetimesNL_eq (hl x v List.mem_cons_self)
            simp only [bindingsToBC, List.map_cons, List.filterMap_cons] at ht ⊢
            rw [hv, ht]
  exact key _ h

private theorem BC.Env.allLifetimes_subset {Ω : BC.Env} {p : String × BC.Value}
    (hp : p ∈ Ω.bindings) : p.2.allLifetimes ⊆ Ω.allLifetimes := by
  unfold BC.Env.allLifetimes
  have hacc : ∀ (l : List (String × BC.Value)) (acc : Finset Lifetime),
      acc ⊆ l.foldl (fun acc (_, τ) => acc ∪ τ.allLifetimes) acc := by
    intro l
    induction l with
    | nil => intro acc; exact subset_refl _
    | cons q l ih => intro acc; exact Finset.subset_union_left.trans (ih _)
  have key : ∀ (l : List (String × BC.Value)) (acc : Finset Lifetime), p ∈ l →
      p.2.allLifetimes ⊆ l.foldl (fun acc (_, τ) => acc ∪ τ.allLifetimes) acc := by
    intro l
    induction l with
    | nil => intro acc h; cases h
    | cons q l ih =>
        intro acc h
        rcases List.mem_cons.mp h with rfl | h
        · exact Finset.subset_union_right.trans (hacc l _)
        · exact ih _ h
  exact key _ ∅ hp

/-- A renaming fixing the lifetimes of a BC environment leaves it unchanged. -/
private theorem BC.Env.substLifetimes_eq_self {Ω : BC.Env} {ρ : Lifetime → Lifetime}
    (h : ∀ x ∈ Ω.allLifetimes, ρ x = x) : Ω.substLifetimes ρ = Ω := by
  cases Ω with
  | mk bindings =>
      simp only [BC.Env.substLifetimes, BC.Env.mk.injEq]
      conv => rhs; rw [← List.map_id bindings]
      apply List.map_congr_left
      intro p hp
      exact congrArg (fun τ => (p.1, τ)) (BC.Value.substLifetimes_eq_self fun x hx =>
        h x (BC.Env.allLifetimes_subset (Ω := ⟨bindings⟩) hp hx))

/-- **Renaming the BC-fresh lifetime away** (the reorganization before `Reorg-FreshLifetime`).
    A lifetime `α` fresh for `toBC(Γ)` and absent from the BC image of `Ω` is renamed, in `Γ`
    (where it may be hidden) and in `Ω`, to a lifetime fresh for everything
    (`Reorg-SubstLifetimes` with their swap); `toBC(Γ)` and the BC image are unchanged, and
    `α` is then fresh for `Γ` and absent from `lifetimes(Ω)`. -/
theorem freshLifetime_prepare {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {σ : SymbolId → SymbolId}
    {α : Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hfresh : Γ.toBC.fresh α)
    (hbc : α ∉ (Ω.toBCWithSymbols σ).allLifetimes) :
    ∃ Γ₁ Ω₁, Γ₁.toBC = Γ.toBC ∧ Reorg D Δ Γ Ω Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
      Ω₁.toBCWithSymbols σ = Ω.toBCWithSymbols σ ∧
      α ∉ Γ₁.hidden ∧ Γ₁.toLftCtx.fresh α ∧ α ∉ Ω₁.lifetimeSet := by
  by_cases hdirect : α ∉ Γ.hidden ∧ α ∉ Ω.lifetimeSet
  · exact ⟨Γ, Ω, rfl, Reorg.refl, hinv, rfl, hdirect.1,
      LftCtx.fresh_of_toBC hfresh hdirect.1, hdirect.2⟩
  · obtain ⟨α', hα'⟩ := BC.Lifetime.exists_fresh
      (insert α (Γ.lifetimes ∪ Ω.lifetimeSet ∪ (Ω.toBCWithSymbols σ).allLifetimes))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hα'
    obtain ⟨hne, ⟨hα'Γ, hα'Ω⟩, hα'bc⟩ := hα'
    have hα'live : α' ∉ Γ.live := fun h =>
      hα'Γ (BC.LftCtx.live_sub_lifetimes Γ.toLftCtx α' h)
    have hinj := lftSwap_injective α α'
    have hfixes : ∀ x ∈ Γ.frozen, lftSwap α α' x = x := by
      intro x hx
      refine lftSwap_of_ne ?_ ?_
      · rintro rfl
        exact hfresh.2.1 hx
      · rintro rfl
        exact hα'live (Γ.frozenLive hx)
    have hΓ₁ : (Γ.substInj (lftSwap α α') hinj).toBC = Γ.toBC := by
      rw [LftCtx.toBC_substInj, lftSwap_eq_swap]
      apply BC.LftCtx.substLifetimes_eq_self
      intro x hx
      have hxl : x ∈ Γ.toBC.live := BC.LftCtx.lifetimes_sub_live Γ.toBC x hx
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl
        exact hfresh.1 hxl
      · rintro rfl
        exact hα'live (Finset.mem_sdiff.mp hxl).1
    have hΩ₁ : (Ω.substLifetimes (lftSwap α α')).toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
      unfold Env.toBCWithSymbols
      rw [Env.toBC_substLifetimes, env_symbols_lifetimes_commute]
      apply BC.Env.substLifetimes_eq_self
      intro x hx
      refine lftSwap_of_ne ?_ ?_
      · rintro rfl
        exact hbc hx
      · rintro rfl
        exact hα'bc hx
    have hpre : ∀ {y : Lifetime}, lftSwap α α' y = α → y = α' := by
      intro y hy
      apply hinj
      rw [hy]
      simp [lftSwap, hne]
    refine ⟨Γ.substInj (lftSwap α α') hinj, Ω.substLifetimes (lftSwap α α'), hΓ₁,
      Reorg.single (DirectReorg.substLifetimes hinj hfixes
        (LftCtx.isSubst_substInj _ hinj Γ) rfl),
      Env.SimInvariant.substLifetimes (lftSwap α α') hinj (LftSubstCompat.of_injective hinj)
        hfixes
        (LftCtx.isSubst_substInj _ hinj Γ) hinv,
      hΩ₁, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact hα'live (Γ.hiddenLive (hpre he ▸ hy))
    · refine BC.LftCtx.fresh_iff.mpr ?_
      intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact hα'live (hpre he ▸ hy)
    · intro h
      rw [Env.lifetimeSet_substLifetimes] at h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact hα'Ω (hpre he ▸ hy)

/-- `Reorg-RenameHidden` preserves the simulation invariant. -/
theorem Env.SimInvariant.renameHidden {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {η η' : Lifetime} (hη : η ∈ Γ.hidden ∨ Γ.toLftCtx.fresh η)
    (hη' : η' ∉ Γ.lifetimes ∪ Ω.lifetimeSet) (hΓ' : LftCtx.IsSubst (lftSwap η η') Γ Γ')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] (Ω.substLifetimesNL (lftSwap η η')) := by
  have hfixes : ∀ α ∈ Γ.frozen, lftSwap η η' α = α := by
    intro α hα
    refine lftSwap_of_ne ?_ ?_
    · rintro rfl
      rcases hη with hh | hf
      · have h := Finset.mem_inter.mpr ⟨hh, hα⟩
        rw [Γ.hiddenFrozen] at h
        exact Finset.notMem_empty _ h
      · exact hf.2.1 hα
    · rintro rfl
      exact hη' (Finset.mem_union_left _
        (BC.LftCtx.live_sub_lifetimes Γ.toLftCtx α (Γ.frozenLive hα)))
  have hsub := Env.SimInvariant.substLifetimes (lftSwap η η') (lftSwap_injective η η')
    (LftSubstCompat.of_injective (lftSwap_injective η η')) hfixes hΓ' hinv
  /- `σ_nl(Ω) = L_σ(σ(Ω))` for the involution `σ`, and the invariant of `σ(Ω)` in `σ(Γ)` is kept
     by the layout map `L_σ` (the identity when `η` occurs in no layout annotation). -/
  have hσ : ∀ x, lftSwap η η' (lftSwap η η' x) = x := by
    intro x
    rw [lftSwap_eq_swap]
    exact Equiv.swap_apply_self η η' x
  by_cases hlay : Ω.substLifetimesNL (lftSwap η η') = Ω.substLifetimes (lftSwap η η')
  case pos =>
    rw [hlay]
    exact hsub
  case neg =>
    rw [Env.substLifetimesNL_eq_layoutMap hσ]
    exact Env.SimInvariant.layoutMap (lftSwap η η') hsub

/-- `Reorg-UnwrapGhost` preserves the simulation invariant. -/
theorem Env.SimInvariant.unwrapGhost {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {π : Path}
    {v : Value} {ηs : List Lifetime}
    (hr : EnvRead Ω π (.ghost v ηs)) (hdisj : ηs.toFinset ∩ v.toBC.lifetimes = ∅)
    (hw : EnvWrite Ω π v Ω') (hgu : ghostUnused D Δ Ω π Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  -- TODO(exadt-w3): each conjunct of the simulation invariant of `Ω[π ← v]` from that of `Ω`
  -- (`Ω(π) = GH(v, η⃗)`): GH is transparent for `toBC`, well-formedness, validity, loans and
  -- cycles, so `Ω'` has the image, loans, borrows and cyclic sets of `Ω`; the holder's paths
  -- `π ++ (loan :: Q)` move to `π ++ Q` (borrow-dependency acyclicity, closed cycles, outer
  -- frames, anonymous droppability). The retained list `η⃗` disappears, so the budgets
  -- `hidden(·)` of the contents enclosing `π` lose `η⃗`. The positional typings stored at the
  -- typed hidden positions enclosing `π` are kept by `ghost_unused` (`hgu`), and
  -- `hidden_wf` / `hidden constraints valid` only constrain hidden ADT lists, which GH has not.
  -- S2 (main-agent decision): `ghost_unused` protects only `has_type`; the Lean-only stored
  -- facts whose budget is `hidden(c)` of an enclosing content may still use `η⃗` and are NOT
  -- covered: `Forgettable₀` of the VML content, of the RL content (`res = false`) and of the CRL
  -- content, the chain premises with budget `hidden(c)`, and the env clauses
  -- `cmbToCml` / `crlToCrb` / … . Needs either `ghost_unused` extended to those facts or a proof
  -- that they never bind a list of a ghost holder (no Lean simulation code constructs
  -- Reorg-UnwrapGhost).
  sorry

/-- **Renaming the BC-fresh lifetime away outside the layout annotations** (the reorganization
    before `Reorg-FreshLifetime` when `α` may occur in a layout annotation of the BC image, which
    BC's End-Bottom keeps after `α` ended). `Reorg-RenameHidden` with the swap of `α` (hidden, or
    not in `Γ`) and a lifetime fresh for everything renames the non-layout occurrences of `α` in
    `Γ` and `Ω`; `toBC(Γ)` and the BC image are unchanged, because the non-layout lifetimes of
    the BC image are live in `toBC(Γ)`, hence differ from `α`. -/
theorem freshLifetime_prepareNL {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ : SymbolId → SymbolId} {α : Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfresh : Γ.toBC.fresh α) (A : Finset Lifetime) :
    ∃ Γ₁ Ω₁, Γ₁.toBC = Γ.toBC ∧ Reorg D Δ Γ Ω Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
      Ω₁.toBCWithSymbols σ = Ω.toBCWithSymbols σ ∧
      α ∉ Γ₁.hidden ∧ Γ₁.toLftCtx.fresh α ∧ α ∉ Ω₁.lifetimesNL ∧
      (∀ x ∈ A, x ∉ Γ.hidden → x ∉ Γ₁.hidden) := by
  by_cases hdirect : α ∉ Γ.hidden ∧ α ∉ Ω.lifetimesNL
  · exact ⟨Γ, Ω, rfl, Reorg.refl, hinv, rfl, hdirect.1,
      LftCtx.fresh_of_toBC hfresh hdirect.1, hdirect.2, fun _ _ h => h⟩
  · obtain ⟨α', hα'⟩ := BC.Lifetime.exists_fresh
      (insert α (Γ.lifetimes ∪ Ω.lifetimeSet ∪ (Ω.toBCWithSymbols σ).allLifetimes ∪
        Ω.lifetimesNL ∪ A))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hα'
    obtain ⟨hne, ⟨⟨⟨hα'Γ, hα'Ω⟩, hα'bc⟩, hα'nl⟩, hα'A⟩ := hα'
    have hα'live : α' ∉ Γ.live := fun h =>
      hα'Γ (BC.LftCtx.live_sub_lifetimes Γ.toLftCtx α' h)
    have hinj := lftSwap_injective α α'
    have hη : α ∈ Γ.hidden ∨ Γ.toLftCtx.fresh α := by
      by_cases hh : α ∈ Γ.hidden
      · exact Or.inl hh
      · exact Or.inr (LftCtx.fresh_of_toBC hfresh hh)
    have hη' : α' ∉ Γ.lifetimes ∪ Ω.lifetimeSet := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hα'Γ, hα'Ω⟩
    have hΓ₁ : (Γ.substInj (lftSwap α α') hinj).toBC = Γ.toBC := by
      rw [LftCtx.toBC_substInj, lftSwap_eq_swap]
      apply BC.LftCtx.substLifetimes_eq_self
      intro x hx
      have hxl : x ∈ Γ.toBC.live := BC.LftCtx.lifetimes_sub_live Γ.toBC x hx
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl
        exact hfresh.1 hxl
      · rintro rfl
        exact hα'live (Finset.mem_sdiff.mp hxl).1
    have hvalid := hinv.image_allValid_toBC_held σ
    have hΩ₁ : (Ω.substLifetimesNL (lftSwap α α')).toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
      apply Env.toBCWithSymbols_substLifetimesNL_eq
      intro x v hmem y hy
      have hp : (x, v.toBC.substSymbols σ) ∈ (Ω.toBCWithSymbols σ).bindings := by
        simp only [Env.toBCWithSymbols, BC.Env.substSymbols, Env.toBC, bindingsToBC]
        exact List.mem_map.mpr ⟨(x, v.toBC), List.mem_filterMap.mpr ⟨_, hmem, rfl⟩, rfl⟩
      have hy' : y ∈ (v.toBC.substSymbols σ).lifetimes := by
        rw [BC.Value.lifetimes_substSymbols]
        exact hy
      refine lftSwap_of_ne ?_ ?_
      · rintro rfl
        exact hfresh.1 (BC.Value.lifetimes_allLive (hvalid _ hp) _ hy')
      · rintro rfl
        exact hα'bc (BC.Env.allLifetimes_subset hp (BC.Value.lifetimes_subset_allLifetimes _ hy'))
    have hpre : ∀ {y : Lifetime}, lftSwap α α' y = α → y = α' := by
      intro y hy
      apply hinj
      rw [hy]
      simp [lftSwap, hne]
    refine ⟨Γ.substInj (lftSwap α α') hinj, Ω.substLifetimesNL (lftSwap α α'), hΓ₁,
      Reorg.single (DirectReorg.renameHidden hη hη' rfl (LftCtx.isSubst_substInj _ hinj Γ) rfl),
      Env.SimInvariant.renameHidden hη hη' (LftCtx.isSubst_substInj _ hinj Γ) hinv,
      hΩ₁, ?_, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact hα'live (Γ.hiddenLive (hpre he ▸ hy))
    · refine BC.LftCtx.fresh_iff.mpr ?_
      intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact hα'live (hpre he ▸ hy)
    · intro h
      rw [Env.lifetimesNL_substLifetimesNL] at h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact hα'nl (hpre he ▸ hy)
    · intro x hx hxh h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact lftSwap_image_hidden_avoid hα'live hy he (fun h' => hα'A (h' ▸ hx)) hxh

/-- **`Reorg-FreshLifetime` simulated.** A lifetime `α` fresh for `toBC(Γ)` is first renamed
    away from `Γ` (where it may be hidden) and from `Ω`: when `α` occurs in the BC image of `Ω`
    (necessarily in a layout annotation, which BC's End-Bottom keeps after `α` ended), only its
    non-layout occurrences are renamed away (`Reorg-RenameHidden`); otherwise every occurrence is
    (`Reorg-SubstLifetimes`). Then `α` is added as a live lifetime. -/
theorem freshLifetime_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {σ : SymbolId → SymbolId}
    {α : Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hfresh : Γ.toBC.fresh α) :
    ∃ Γ' Ω', Γ'.toBC = Γ.toBC.addLive α ∧ Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
  obtain ⟨Γ₁, Ω₁, hΓ₁, hr₁, hi₁, hσ₁, hα, hfresh₁, hΩ₁⟩ :
      ∃ Γ₁ Ω₁, Γ₁.toBC = Γ.toBC ∧ Reorg D Δ Γ Ω Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
        Ω₁.toBCWithSymbols σ = Ω.toBCWithSymbols σ ∧
        α ∉ Γ₁.hidden ∧ Γ₁.toLftCtx.fresh α ∧ α ∉ Ω₁.lifetimesNL := by
    by_cases hbc : α ∈ (Ω.toBCWithSymbols σ).allLifetimes
    · obtain ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := freshLifetime_prepareNL hinv hfresh ∅
      exact ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    · obtain ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := freshLifetime_prepare hinv hfresh hbc
      exact ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, h₆,
        fun h => h₇ (Env.lifetimesNL_subset_lifetimeSet Ω₁ h)⟩
  refine ⟨Γ₁.addLive α, Ω₁, ?_,
    Reorg.trans hr₁ (Reorg.single (DirectReorg.freshLifetime hfresh₁ hΩ₁ rfl rfl)),
    Env.SimInvariant.addLive hfresh₁ hΩ₁ hi₁, hσ₁⟩
  rw [LftCtx.toBC_addLive hα, hΓ₁]

/-- A renaming fixing the lifetimes of a BC lifetime context leaves it unchanged (the
    function-valued form of `BC.LftCtx.substLifetimes_eq_self`). -/
private theorem BC.LftCtx.substLifetimes_eq_self_of_fix {Γ : BC.LftCtx}
    {ρ : Lifetime → Lifetime} (h : ∀ x ∈ Γ.lifetimes, ρ x = x) : Γ.substLifetimes ρ = Γ := by
  have hl : ∀ x ∈ Γ.live, ρ x = x := fun x hx =>
    h x (by simp [BC.LftCtx.lifetimes, hx])
  have hf : ∀ x ∈ Γ.frozen, ρ x = x := fun x hx =>
    h x (by simp [BC.LftCtx.lifetimes, hx])
  have hc : ∀ c ∈ Γ.constraints, BC.LftConstraint.substLifetimes ρ c = c := by
    intro c hc
    have h₁ : ρ c.shorter = c.shorter :=
      h _ (by simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]; exact Or.inr (Or.inl ⟨c, hc, rfl⟩))
    have h₂ : ρ c.longer = c.longer :=
      h _ (by simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]; exact Or.inr (Or.inr ⟨c, hc, rfl⟩))
    cases c
    simp_all [BC.LftConstraint.substLifetimes]
  ext x
  · simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [hl y hy]
    · intro hx; exact ⟨x, hx, hl x hx⟩
  · simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [hf y hy]
    · intro hx; exact ⟨x, hx, hf x hx⟩
  · simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨c, hc', rfl⟩; rwa [hc c hc']
    · intro hx; exact ⟨x, hx, hc x hx⟩

/-- `Reorg-SubstLifetimes` with an injective renaming fixing the live lifetimes of `toBC(Γ)`
    and the lifetimes of the BC image of `Ω`: `toBC(Γ)` and the BC image are unchanged. -/
theorem reorg_substLifetimes_fixing {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ : SymbolId → SymbolId} {ρ : Lifetime → Lifetime} (hinj : Function.Injective ρ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hfixΓ : ∀ x ∈ Γ.toBC.live, ρ x = x)
    (hfixΩ : ∀ x ∈ (Ω.toBCWithSymbols σ).allLifetimes, ρ x = x) :
    (Γ.substInj ρ hinj).toBC = Γ.toBC ∧
      Reorg D Δ Γ Ω (Γ.substInj ρ hinj) (Ω.substLifetimes ρ) ∧
      Env.SimInvariant D Δ (Γ.substInj ρ hinj) [] (Ω.substLifetimes ρ) ∧
      (Ω.substLifetimes ρ).toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
  have hfixes : ∀ x ∈ Γ.frozen, ρ x = x := by
    intro x hx
    refine hfixΓ x (Finset.mem_sdiff.mpr ⟨Γ.frozenLive hx, fun hh => ?_⟩)
    have h := Finset.mem_inter.mpr ⟨hh, hx⟩
    rw [Γ.hiddenFrozen] at h
    exact Finset.notMem_empty _ h
  have hΓ₁ : (Γ.substInj ρ hinj).toBC = Γ.toBC := by
    rw [LftCtx.toBC_substInj]
    apply BC.LftCtx.substLifetimes_eq_self_of_fix
    intro x hx
    exact hfixΓ x (BC.LftCtx.lifetimes_sub_live Γ.toBC x hx)
  have hΩ₁ : (Ω.substLifetimes ρ).toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
    unfold Env.toBCWithSymbols
    rw [Env.toBC_substLifetimes, env_symbols_lifetimes_commute]
    exact BC.Env.substLifetimes_eq_self hfixΩ
  exact ⟨hΓ₁, Reorg.single (DirectReorg.substLifetimes hinj hfixes
      (LftCtx.isSubst_substInj _ hinj Γ) rfl),
    Env.SimInvariant.substLifetimes ρ hinj (LftSubstCompat.of_injective hinj) hfixes
      (LftCtx.isSubst_substInj _ hinj Γ) hinv, hΩ₁⟩

/-- **Renaming a hidden lifetime to a BC-fresh one** (the reorganization before
    `Reorg-Subtype-Exists` that makes a hidden lifetime `η` revealed by the BC step carry the
    BC name `β ∈ Β`). The renaming `ρ` swaps `β` away to a lifetime `β'` fresh for everything,
    then swaps `η` and `β`. When `η` is absent from the BC image of `Ω`, a single
    `Reorg-SubstLifetimes` with `ρ` renames every occurrence. Otherwise `η` occurs in a layout
    annotation of the BC image (it is not live in `toBC(Γ)`), which must stay unchanged: the
    swap of `β` and `β'` is a `Reorg-SubstLifetimes`, the swap of `η` and `β` a
    `Reorg-RenameHidden`. `toBC(Γ)` and the BC image are unchanged, and the hidden lifetimes
    are renamed by `ρ`, which fixes the other lifetimes of `Γ` and `Ω`. -/
theorem subtypeExists_renameHidden {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ : SymbolId → SymbolId} {η β : Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hη : η ∈ Γ.hidden) (hne : η ≠ β) (hβΓ : β ∉ Γ.toBC.lifetimes)
    (hβΩ : β ∉ (Ω.toBCWithSymbols σ).allLifetimes) :
    ∃ (Γ₁ : LftCtx) (Ω₁ : Env) (ρ : Lifetime → Lifetime), Function.Injective ρ ∧ ρ η = β ∧
      (∀ x ∈ Γ.lifetimes ∪ Ω.lifetimeSet, x ≠ η → x ≠ β → ρ x = x) ∧
      Γ₁.hidden = Γ.hidden.image ρ ∧ Γ₁.live = Γ.live.image ρ ∧ Γ₁.toBC = Γ.toBC ∧
      Reorg D Δ Γ Ω Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
      Ω₁.toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
  obtain ⟨β', hβ'⟩ := BC.Lifetime.exists_fresh
    (insert η (insert β (Γ.lifetimes ∪ Ω.lifetimeSet ∪ (Ω.toBCWithSymbols σ).allLifetimes)))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hβ'
  obtain ⟨hβ'η, hβ'β, ⟨hβ'Γ, hβ'Ω⟩, hβ'bc⟩ := hβ'
  have hinj₀ := lftSwap_injective β β'
  have hinj₁ := lftSwap_injective η β
  have hinj : Function.Injective (lftSwap η β ∘ lftSwap β β') := hinj₁.comp hinj₀
  have hβ'live : β' ∉ Γ.live := fun h => hβ'Γ (BC.LftCtx.live_sub_lifetimes Γ.toLftCtx β' h)
  have hηlive : η ∉ Γ.toBC.live := fun h => (Finset.mem_sdiff.mp h).2 hη
  have hβlive : β ∉ Γ.toBC.live := fun h => hβΓ (BC.LftCtx.live_sub_lifetimes Γ.toBC β h)
  have htoBClive : ∀ {x : Lifetime}, x ∈ Γ.toBC.live → x ∈ Γ.live :=
    fun h => (Finset.mem_sdiff.mp h).1
  have hfix₀ : ∀ x, x ≠ β → x ≠ β' → lftSwap β β' x = x := fun x h₁ h₂ => lftSwap_of_ne h₁ h₂
  have hfixρ : ∀ x, x ≠ η → x ≠ β → x ≠ β' → (lftSwap η β ∘ lftSwap β β') x = x := by
    intro x h₁ h₂ h₃
    simp only [Function.comp]
    rw [hfix₀ x h₂ h₃, lftSwap_of_ne h₁ h₂]
  have hρη : (lftSwap η β ∘ lftSwap β β') η = β := by
    simp only [Function.comp]
    rw [hfix₀ η hne (Ne.symm hβ'η)]
    simp [lftSwap]
  have hfixΓΩ : ∀ x ∈ Γ.lifetimes ∪ Ω.lifetimeSet, x ≠ η → x ≠ β →
      (lftSwap η β ∘ lftSwap β β') x = x := by
    intro x hx h₁ h₂
    refine hfixρ x h₁ h₂ ?_
    rintro rfl
    rcases Finset.mem_union.mp hx with h | h
    · exact hβ'Γ h
    · exact hβ'Ω h
  by_cases hηbc : η ∈ (Ω.toBCWithSymbols σ).allLifetimes
  case neg =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := reorg_substLifetimes_fixing (σ := σ) hinj hinv
      (fun x hx => hfixρ x (by rintro rfl; exact hηlive hx) (by rintro rfl; exact hβlive hx)
        (by rintro rfl; exact hβ'live (htoBClive hx)))
      (fun x hx => hfixρ x (by rintro rfl; exact hηbc hx) (by rintro rfl; exact hβΩ hx)
        (by rintro rfl; exact hβ'bc hx))
    exact ⟨_, _, _, hinj, hρη, hfixΓΩ, rfl, rfl, h₁, h₂, h₃, h₄⟩
  case pos =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := reorg_substLifetimes_fixing (σ := σ) hinj₀ hinv
      (fun x hx => hfix₀ x (by rintro rfl; exact hβlive hx)
        (by rintro rfl; exact hβ'live (htoBClive hx)))
      (fun x hx => hfix₀ x (by rintro rfl; exact hβΩ hx) (by rintro rfl; exact hβ'bc hx))
    have hpre : ∀ {y : Lifetime}, lftSwap β β' y = β → y = β' := by
      intro y hy
      apply hinj₀
      rw [hy]
      simp [lftSwap, hβ'β]
    have hη₁ : η ∈ (Γ.substInj (lftSwap β β') hinj₀).hidden :=
      Finset.mem_image.mpr ⟨η, hη, hfix₀ η hne (Ne.symm hβ'η)⟩
    have hβ₁ : β ∉ (Γ.substInj (lftSwap β β') hinj₀).lifetimes ∪
        (Ω.substLifetimes (lftSwap β β')).lifetimeSet := by
      rw [Finset.mem_union, not_or]
      constructor
      · intro h
        have hl := BC.LftCtx.lifetimes_sub_live _ β h
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hl
        exact hβ'live (hpre he ▸ hy)
      · intro h
        rw [Env.lifetimeSet_substLifetimes] at h
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
        exact hβ'Ω (hpre he ▸ hy)
    have hsubst := LftCtx.isSubst_substInj _ hinj₁ (Γ.substInj (lftSwap β β') hinj₀)
    have hfix₁ : ∀ x ∈ Γ.toBC.live, lftSwap η β x = x := fun x hx =>
      lftSwap_of_ne (by rintro rfl; exact hηlive hx) (by rintro rfl; exact hβlive hx)
    have hΓ₂ : ((Γ.substInj (lftSwap β β') hinj₀).substInj (lftSwap η β) hinj₁).toBC =
        Γ.toBC := by
      rw [LftCtx.toBC_substInj, h₁]
      apply BC.LftCtx.substLifetimes_eq_self_of_fix
      intro x hx
      exact hfix₁ x (BC.LftCtx.lifetimes_sub_live Γ.toBC x hx)
    have hvalid := h₃.image_allValid_toBC_held σ
    have hΩ₂ : ((Ω.substLifetimes (lftSwap β β')).substLifetimesNL (lftSwap η β)).toBCWithSymbols
        σ = Ω.toBCWithSymbols σ := by
      rw [← h₄]
      apply Env.toBCWithSymbols_substLifetimesNL_eq
      intro x v hmem y hy
      have hp : (x, v.toBC.substSymbols σ) ∈
          ((Ω.substLifetimes (lftSwap β β')).toBCWithSymbols σ).bindings := by
        simp only [Env.toBCWithSymbols, BC.Env.substSymbols, Env.toBC, bindingsToBC]
        exact List.mem_map.mpr ⟨(x, v.toBC), List.mem_filterMap.mpr ⟨_, hmem, rfl⟩, rfl⟩
      have hy' : y ∈ (v.toBC.substSymbols σ).lifetimes := by
        rw [BC.Value.lifetimes_substSymbols]
        exact hy
      have hl := BC.Value.lifetimes_allLive (hvalid _ hp) _ hy'
      rw [h₁] at hl
      exact hfix₁ y hl
    refine ⟨_, _, _, hinj, hρη, hfixΓΩ, ?_, ?_, hΓ₂,
      Reorg.trans h₂ (Reorg.single (DirectReorg.renameHidden (Or.inl hη₁) hβ₁ rfl hsubst rfl)),
      Env.SimInvariant.renameHidden (Or.inl hη₁) hβ₁ hsubst h₃, hΩ₂⟩
    · change ((Γ.hidden.image (lftSwap β β')).image (lftSwap η β)) = _
      rw [Finset.image_image]
    · change ((Γ.live.image (lftSwap β β')).image (lftSwap η β)) = _
      rw [Finset.image_image]

/-- **Renaming several hidden lifetimes to BC-fresh ones** (`subtypeExists_renameHidden` for
    each pair `(η, β)` of `ps` in turn): the hidden lifetimes `η` (pairwise distinct) are renamed
    to the BC-fresh lifetimes `β` (pairwise distinct). The renaming `ρ` fixes the other live
    lifetimes of `Γ`; `toBC(Γ)` and the BC image are unchanged. -/
theorem subtypeExists_renameHiddenList {Δ : TyVarCtx} {σ : SymbolId → SymbolId} :
    ∀ (ps : List (Lifetime × Lifetime)) {Γ : LftCtx} {Ω : Env},
      Env.SimInvariant D Δ Γ [] Ω →
      (∀ p ∈ ps, p.1 ∈ Γ.hidden) → (ps.map Prod.fst).Nodup → (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, p.2 ∉ Γ.toBC.lifetimes) →
      (∀ p ∈ ps, p.2 ∉ (Ω.toBCWithSymbols σ).allLifetimes) →
      ∃ (Γ₁ : LftCtx) (Ω₁ : Env) (ρ : Lifetime → Lifetime), Function.Injective ρ ∧
        (∀ p ∈ ps, ρ p.1 = p.2) ∧
        (∀ x ∈ Γ.live, x ∉ ps.map Prod.fst → x ∉ ps.map Prod.snd → ρ x = x) ∧
        Γ₁.hidden = Γ.hidden.image ρ ∧ Γ₁.live = Γ.live.image ρ ∧ Γ₁.toBC = Γ.toBC ∧
        Reorg D Δ Γ Ω Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
        Ω₁.toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
  intro ps
  induction ps with
  | nil =>
      intro Γ Ω hinv _ _ _ _ _
      exact ⟨Γ, Ω, id, Function.injective_id, fun _ h => absurd h List.not_mem_nil,
        fun _ _ _ _ => rfl, Finset.image_id.symm, Finset.image_id.symm, rfl, Reorg.refl, hinv,
        rfl⟩
  | cons p ps ih =>
      intro Γ Ω hinv hη hηnd hβnd hβΓ hβΩ
      obtain ⟨η, β⟩ := p
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hηnd hβnd
      /- The other pairs first: `ρ₂` renames them. -/
      obtain ⟨Γ₂, Ω₂, ρ₂, hinj₂, hρ₂, hfix₂, hhid₂, hlive₂, hbc₂, hr₂, hinv₂, hΩ₂⟩ :=
        ih hinv (fun q hq => hη q (List.mem_cons_of_mem _ hq)) hηnd.2 hβnd.2
          (fun q hq => hβΓ q (List.mem_cons_of_mem _ hq))
          (fun q hq => hβΩ q (List.mem_cons_of_mem _ hq))
      have hηh : ρ₂ η ∈ Γ₂.hidden := by
        rw [hhid₂]
        exact Finset.mem_image_of_mem ρ₂ (hη _ List.mem_cons_self)
      have hβΓ₂ : β ∉ Γ₂.toBC.lifetimes := by
        rw [hbc₂]
        exact hβΓ _ List.mem_cons_self
      have hβΩ₂ : β ∉ (Ω₂.toBCWithSymbols σ).allLifetimes := by
        rw [hΩ₂]
        exact hβΩ _ List.mem_cons_self
      /- Then the first pair: `ρ₁` renames `ρ₂ η` to `β` (the identity when they coincide). -/
      obtain ⟨Γ₁, Ω₁, ρ₁, hinj₁, hρ₁η, hfix₁, hhid₁, hlive₁, hbc₁, hr₁, hinv₁, hΩ₁⟩ :
          ∃ (Γ₁ : LftCtx) (Ω₁ : Env) (ρ₁ : Lifetime → Lifetime), Function.Injective ρ₁ ∧
            ρ₁ (ρ₂ η) = β ∧ (∀ x ∈ Γ₂.live, x ≠ ρ₂ η → x ≠ β → ρ₁ x = x) ∧
            Γ₁.hidden = Γ₂.hidden.image ρ₁ ∧ Γ₁.live = Γ₂.live.image ρ₁ ∧
            Γ₁.toBC = Γ₂.toBC ∧ Reorg D Δ Γ₂ Ω₂ Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
            Ω₁.toBCWithSymbols σ = Ω₂.toBCWithSymbols σ := by
        by_cases hne : ρ₂ η = β
        case pos =>
          exact ⟨Γ₂, Ω₂, id, Function.injective_id, hne, fun _ _ _ _ => rfl,
            Finset.image_id.symm, Finset.image_id.symm, rfl, Reorg.refl, hinv₂, rfl⟩
        case neg =>
          obtain ⟨Γ₁, Ω₁, ρ₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
            subtypeExists_renameHidden (σ := σ) hinv₂ hηh hne hβΓ₂ hβΩ₂
          exact ⟨Γ₁, Ω₁, ρ₁, h₁, h₂,
            fun x hx h h' => h₃ x (Finset.mem_union_left _
              (BC.LftCtx.live_sub_lifetimes Γ₂.toLftCtx x hx)) h h', h₄, h₅, h₆, h₇, h₈, h₉⟩
      refine ⟨Γ₁, Ω₁, ρ₁ ∘ ρ₂, hinj₁.comp hinj₂, ?_, ?_, ?_, ?_, hbc₁.trans hbc₂,
        Reorg.trans hr₂ hr₁, hinv₁, hΩ₁.trans hΩ₂⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hρ₁η
        · simp only [Function.comp]
          rw [hρ₂ q hq]
          refine hfix₁ q.2 ?_ ?_ ?_
          · rw [hlive₂, ← hρ₂ q hq]
            exact Finset.mem_image_of_mem ρ₂ (Γ.hiddenLive (hη q (List.mem_cons_of_mem _ hq)))
          · intro he
            rw [← hρ₂ q hq] at he
            exact hηnd.1 q hq (hinj₂ he)
          · intro he
            exact hβnd.1 q hq he
      · intro x hx hxη hxβ
        simp only [List.map_cons, List.mem_cons, not_or] at hxη hxβ
        have h₂ : ρ₂ x = x := hfix₂ x hx hxη.2 hxβ.2
        simp only [Function.comp]
        rw [h₂]
        refine hfix₁ x (by rw [hlive₂, ← h₂]; exact Finset.mem_image_of_mem ρ₂ hx) ?_ hxβ.1
        intro he
        exact hxη.1 (hinj₂ (h₂.trans he))
      · rw [hhid₁, hhid₂, Finset.image_image]
      · rw [hlive₁, hlive₂, Finset.image_image]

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
    ∃ Γ' Ω', (Γ.killSet Alpha).HiddenExt Γ' ∧ Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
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
  obtain ⟨Γ', Ω', hext, hr, hi, he⟩ := reorganization_endLifetimes_sim hinv hgroup hhid hall₀ hend₀
  exact ⟨Γ', Ω', hext, hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbols η) he).trans (env_substSymbols_perm_symm ..)⟩

/-- `toBC` commutes with freezing: the hidden lifetimes are not frozen by `freeze(Γ)`. -/
theorem LftCtx.toBC_freeze (Γ : LftCtx) : Γ.freeze.toBC = Γ.toBC.freeze :=
  BC.LftCtx.ext rfl rfl rfl

/-- `Reorg-Equiv` read back in LLBC^α: a BC context equivalent to `toBC(Γ)` is the BC view
    of an LLBC^α context equivalent to `Γ` (the hidden lifetimes of `Γ` and the constraints
    mentioning them are added back), and the simulation invariant transports to it. -/
theorem Env.SimInvariant.equiv_of_toBC {Δ : TyVarCtx} {Γ : LftCtx} {Γ'_bc : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hle : Γ.toBC.Le Γ'_bc) (hge : Γ'_bc.Le Γ.toBC) :
    ∃ Γ' : LftCtx, Γ'.toBC = Γ'_bc ∧ Γ.Le Γ' ∧ Γ'.Le Γ ∧ Env.SimInvariant D Δ Γ' [] Ω := by
  classical
  have hlive : Γ'_bc.live = Γ.live \ Γ.hidden := by
    ext α
    exact ⟨fun h => hge.1 α h, fun h => hle.1 α h⟩
  have hfrozen : Γ'_bc.frozen = Γ.frozen := by
    ext α
    exact ⟨fun h => hge.2.1 α h, fun h => hle.2.1 α h⟩
  have hbcFree : ∀ c ∈ Γ'_bc.constraints, c.shorter ∉ Γ.hidden ∧ c.longer ∉ Γ.hidden := by
    intro c hc
    have h := Γ'_bc.liveValid c hc
    rw [hlive] at h
    exact ⟨(Finset.mem_sdiff.mp h.1).2, (Finset.mem_sdiff.mp h.2).2⟩
  let HC := Γ.constraints.filter (fun c => c.shorter ∈ Γ.hidden ∨ c.longer ∈ Γ.hidden)
  let Γ' : LftCtx :=
    { live := Γ.live
      frozen := Γ.frozen
      constraints := Γ'_bc.constraints ∪ HC
      frozenLive := Γ.frozenLive
      liveValid := by
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        · have h := Γ'_bc.liveValid c hc
          rw [hlive] at h
          exact ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩
        · exact Γ.liveValid c (Finset.mem_filter.mp hc).1
      hidden := Γ.hidden
      hiddenLive := Γ.hiddenLive
      hiddenFrozen := Γ.hiddenFrozen
      hiddenConstraints := by
        intro c hc hs
        rcases Finset.mem_union.mp hc with hc | hc
        · exact absurd hs (hbcFree c hc).1
        · exact Γ.hiddenConstraints c (Finset.mem_filter.mp hc).1 hs }
  have htoBC : Γ'.toBC = Γ'_bc := by
    apply BC.LftCtx.ext
    · exact hlive.symm
    · exact hfrozen.symm
    · ext c
      constructor
      · intro hc
        obtain ⟨hc, hs, hl⟩ := Finset.mem_filter.mp hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact hc
        · rcases (Finset.mem_filter.mp hc).2 with h | h
          · exact absurd h hs
          · exact absurd h hl
      · intro hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, hbcFree c hc⟩
  have hctx : BC.Ctx.Le Γ Γ' := by
    refine ⟨fun c hc => ?_, fun x hx => BC.LftDead.mem hx⟩
    by_cases hh : c.shorter ∈ Γ.hidden ∨ c.longer ∈ Γ.hidden
    · exact BC.LftLe.assum (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hh⟩))
    · have hcb : c ∈ Γ.toBC.constraints := Finset.mem_filter.mpr ⟨hc, not_or.mp hh⟩
      have h1 := hle.2.2 _ _ (BC.LftLe.assum hcb)
      rw [← htoBC] at h1
      exact LftLe.of_toBC_not_hidden (Γ := Γ') (not_or.mp hh).1 h1
  have hctx' : BC.Ctx.Le Γ' Γ := by
    refine ⟨fun c hc => ?_, fun x hx => BC.LftDead.mem hx⟩
    rcases Finset.mem_union.mp hc with hc | hc
    · exact LftLe.of_toBC_not_hidden (hbcFree c hc).1 (hge.2.2 _ _ (BC.LftLe.assum hc))
    · exact BC.LftLe.assum (Finset.mem_filter.mp hc).1
  have hfrozenCtx : BC.Ctx.Le Γ.frozenOnly Γ'.frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum
        (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
          ⟨hc.1, hc.2.1, hctx.lftLe hc.2.2⟩)
    · intro γ hnot
      exact BC.LftDead.mem hnot
  have hhcv : HiddenConstraintsValid Γ' Ω := by
    intro c hc
    have hc₀ : c ∈ Γ.hconstraints := by
      simp only [LftCtx.hconstraints, Finset.mem_filter] at hc ⊢
      obtain ⟨hmem, hlonger⟩ := hc
      refine ⟨?_, hlonger⟩
      rcases Finset.mem_union.mp hmem with hmem | hmem
      · exact absurd hlonger (hbcFree c hmem).2
      · exact (Finset.mem_filter.mp hmem).1
    obtain ⟨v_l, v, hadt, hroot, hlog⟩ := hinv.hiddenConstraintsValid c hc₀
    exact ⟨v_l, v, hadt, hroot.mono hctx.lftLe, hlog.mono hctx⟩
  have hDeadBack : ∀ γ : Option Lifetime, BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact BC.LftDead.empty
    | some x => exact BC.LftDead.mem (fun hl => hdead.not_live hl)
  refine ⟨Γ', htoBC, ⟨⟨fun _ h => h, fun _ h => h, fun _ _ h => hctx.lftLe h⟩, rfl⟩,
    ⟨⟨fun _ h => h, fun _ h => h, fun _ _ h => hctx'.lftLe h⟩, rfl⟩, ?_⟩
  exact hinv.mono hctx hctx' (fun _ h => h) rfl hhcv hDeadBack (fun _ h => h)
    (fun hlookup =>
      BC.Value.AllFrozen.mono (Γ := Γ.toLftCtx) (Γ' := Γ'.toLftCtx) (fun _ hγ => hγ)
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => by
      obtain ⟨τ, hlookup, hforget⟩ :=
        hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
      exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)

/-! ### Simulating `Reorg-CollapseLifetimes`

BC collapses `α` onto `β` with `toBC(Γ) ⊢ α = β`. A hidden lifetime is dead in `toBC(Γ)`, so
when one of them is hidden both are dead there; BC renames the occurrences of `α` in the layout
annotations of the BC image, where hidden lifetimes may occur. The hidden ones among `α` and `β`
are first renamed away outside the layout annotations (`Reorg-RenameHidden`,
`freshLifetime_prepareNL`), which keeps `toBC(Γ)` and the BC image; then neither is hidden, the
ordering `α = β` holds in `Γ` itself, and LLBCα's `Reorg-CollapseLifetimes` applies, fixing the
hidden lifetimes. -/

/-- `σ(Γ)` for a renaming `σ` fixing the hidden and the frozen lifetimes and mapping no other
    lifetime to a hidden one: the hidden lifetimes are kept. -/
def LftCtx.substFixHidden (σ : Lifetime → Lifetime) (Γ : LftCtx)
    (hH : ∀ x ∈ Γ.hidden, σ x = x) (hR : ∀ x, σ x ∈ Γ.hidden → x ∈ Γ.hidden)
    (hF : ∀ x ∈ Γ.frozen, σ x = x) : LftCtx where
  toLftCtx := BC.LftCtx.substLifetimes σ Γ.toLftCtx
  hidden := Γ.hidden
  hiddenLive := fun x hx => Finset.mem_image.mpr ⟨x, Γ.hiddenLive hx, hH x hx⟩
  hiddenFrozen := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hh, hf⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
    rw [hF y hy] at hh
    have h := Finset.mem_inter.mpr ⟨hh, hy⟩
    rw [Γ.hiddenFrozen] at h
    exact Finset.notMem_empty _ h
  hiddenConstraints := by
    intro c hc hs
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    have hs₀ : c₀.shorter ∈ Γ.hidden := hR _ hs
    have hl₀ := Γ.hiddenConstraints c₀ hc₀ hs₀
    change σ c₀.longer ∈ Γ.hidden
    rw [hH _ hl₀]
    exact hl₀

theorem LftCtx.isSubst_substFixHidden (σ : Lifetime → Lifetime) (Γ : LftCtx)
    (hH : ∀ x ∈ Γ.hidden, σ x = x) (hR : ∀ x, σ x ∈ Γ.hidden → x ∈ Γ.hidden)
    (hF : ∀ x ∈ Γ.frozen, σ x = x) :
    LftCtx.IsSubst σ Γ (Γ.substFixHidden σ hH hR hF) := by
  refine ⟨rfl, ?_⟩
  ext x
  constructor
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, hH x hx⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    change σ y ∈ Γ.hidden
    rw [hH y hy]
    exact hy

/-- `toBC(σ(Γ)) = σ(toBC(Γ))` when `σ` fixes the hidden lifetimes and maps no other lifetime to
    a hidden one. -/
theorem LftCtx.toBC_substFixHidden (σ : Lifetime → Lifetime) (Γ : LftCtx)
    (hH : ∀ x ∈ Γ.hidden, σ x = x) (hR : ∀ x, σ x ∈ Γ.hidden → x ∈ Γ.hidden)
    (hF : ∀ x ∈ Γ.frozen, σ x = x) :
    (Γ.substFixHidden σ hH hR hF).toBC = BC.LftCtx.substLifetimes σ Γ.toBC := by
  have hkeep : ∀ y, y ∉ Γ.hidden → σ y ∉ Γ.hidden := fun y hy h => hy (hR y h)
  have hback : ∀ y, σ y ∉ Γ.hidden → y ∉ Γ.hidden := fun y hy h => hy (by rw [hH y h]; exact h)
  apply BC.LftCtx.ext
  · ext x
    change x ∈ Γ.live.image σ \ Γ.hidden ↔ x ∈ (Γ.live \ Γ.hidden).image σ
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨y, ⟨hy, hback y hx⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyh⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hkeep y hyh⟩
  · rfl
  · ext c
    change c ∈ (Γ.constraints.image (BC.LftConstraint.substLifetimes σ)).filter
        (fun c => c.shorter ∉ Γ.hidden ∧ c.longer ∉ Γ.hidden) ↔
      c ∈ (Γ.constraints.filter (fun c => c.shorter ∉ Γ.hidden ∧ c.longer ∉ Γ.hidden)).image
        (BC.LftConstraint.substLifetimes σ)
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨c₀, hc₀, rfl⟩, hs, hl⟩
      exact ⟨c₀, ⟨hc₀, hback _ hs, hback _ hl⟩, rfl⟩
    · rintro ⟨c₀, ⟨hc₀, hs, hl⟩, rfl⟩
      exact ⟨⟨c₀, hc₀, rfl⟩, hkeep _ hs, hkeep _ hl⟩

/-- A hidden lifetime is fresh for `toBC(Γ)`. -/
theorem LftCtx.toBC_fresh_of_hidden {Γ : LftCtx} {η : Lifetime} (hη : η ∈ Γ.hidden) :
    Γ.toBC.fresh η := by
  refine ⟨fun h => (Finset.mem_sdiff.mp h).2 hη, fun h => ?_, fun c hc => ⟨?_, ?_⟩⟩
  · change η ∈ Γ.frozen at h
    have hm := Finset.mem_inter.mpr ⟨hη, h⟩
    rw [Γ.hiddenFrozen] at hm
    exact Finset.notMem_empty _ hm
  · rintro rfl
    exact (Finset.mem_filter.mp hc).2.1 hη
  · rintro rfl
    exact (Finset.mem_filter.mp hc).2.2 hη

/-- An equality of `toBC(Γ)` between lifetimes which are not hidden holds in `Γ`. -/
theorem LftEq.of_toBC_not_hidden {Γ : LftCtx} {α β : Lifetime} (hα : α ∉ Γ.hidden)
    (hβ : β ∉ Γ.hidden) (h : BC.LftEq Γ.toBC (some α) (some β)) :
    BC.LftEq Γ (some α) (some β) :=
  ⟨LftLe.of_toBC_not_hidden hα h.1, LftLe.of_toBC_not_hidden hβ h.2⟩

/-- The BC image of a renamed environment is the renamed BC image. -/
theorem Env.toBCWithSymbols_substLifetimes (σ : SymbolId → SymbolId)
    (ρ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes ρ).toBCWithSymbols σ = (Ω.toBCWithSymbols σ).substLifetimes ρ := by
  unfold Env.toBCWithSymbols
  rw [Env.toBC_substLifetimes, env_symbols_lifetimes_commute]

/-- **LLBCα's `Reorg-CollapseLifetimes`** for a collapse of two lifetimes which are not
    hidden: the hidden lifetimes are kept, and `toBC` commutes with the collapse. -/
theorem collapse_sim_visible {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Lifetime → Lifetime} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hαh : α ∉ Γ.hidden) (hβh : β ∉ Γ.hidden)
    (hmap : ρ α = β) (heq : BC.LftEq Γ.toBC (some α) (some β)) (hfrozen : α ∉ Γ.frozen)
    (hfix : ∀ α' ≠ α, ρ α' = α') :
    ∃ Γ' : LftCtx, Γ'.toBC = BC.LftCtx.substLifetimes ρ Γ.toBC ∧ Γ'.hidden = Γ.hidden ∧
      Γ'.frozen = Γ.frozen ∧
      Reorg D Δ Γ Ω Γ' (Ω.substLifetimes ρ) ∧ Env.SimInvariant D Δ Γ' [] (Ω.substLifetimes ρ) := by
  have hH : ∀ x ∈ Γ.hidden, ρ x = x := fun x hx => hfix x (fun he => hαh (he ▸ hx))
  have hR : ∀ x, ρ x ∈ Γ.hidden → x ∈ Γ.hidden := by
    intro x hx
    by_cases he : x = α
    case pos =>
      subst he
      rw [hmap] at hx
      exact absurd hx hβh
    case neg =>
      rw [hfix x he] at hx
      exact hx
  have hF : ∀ x ∈ Γ.frozen, ρ x = x := fun x hx => hfix x (fun he => hfrozen (he ▸ hx))
  have hsub := LftCtx.isSubst_substFixHidden ρ Γ hH hR hF
  have heq' := LftEq.of_toBC_not_hidden hαh hβh heq
  refine ⟨Γ.substFixHidden ρ hH hR hF, LftCtx.toBC_substFixHidden ρ Γ hH hR hF, rfl, ?_,
    Reorg.single (DirectReorg.collapseLifetimes hmap heq' hfrozen hαh hfix hsub rfl),
    Env.SimInvariant.collapse hmap heq' hfrozen hfix hαh hβh hsub hinv⟩
  ext x
  change x ∈ Γ.frozen.image ρ ↔ x ∈ Γ.frozen
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [hF y hy]
    exact hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, hF x hx⟩

/-- Renaming a lifetime `η` away when it is hidden (`freshLifetime_prepareNL`), keeping the
    lifetimes of `A` which are not hidden not hidden. -/
theorem unhide_prepareNL {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {σ : SymbolId → SymbolId}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (η : Lifetime) (A : Finset Lifetime) :
    ∃ Γ₁ Ω₁, Γ₁.toBC = Γ.toBC ∧ Reorg D Δ Γ Ω Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
      Ω₁.toBCWithSymbols σ = Ω.toBCWithSymbols σ ∧ η ∉ Γ₁.hidden ∧
      (∀ x ∈ A, x ∉ Γ.hidden → x ∉ Γ₁.hidden) := by
  by_cases hη : η ∈ Γ.hidden
  case pos =>
    obtain ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, -, -, h₈⟩ :=
      freshLifetime_prepareNL (σ := σ) hinv (LftCtx.toBC_fresh_of_hidden hη) A
    exact ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, h₈⟩
  case neg =>
    exact ⟨Γ, Ω, rfl, Reorg.refl, hinv, rfl, hη, fun _ _ h => h⟩

/-- **BC's `Reorg-CollapseLifetimes` simulated** (see the section comment). -/
theorem collapse_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {σ : SymbolId → SymbolId}
    {ρ : Lifetime → Lifetime} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hmap : ρ α = β) (heq : BC.LftEq Γ.toBC (some α) (some β)) (hfrozen : α ∉ Γ.toBC.frozen)
    (hfix : ∀ α' ≠ α, ρ α' = α') :
    ∃ Γ' Ω', Γ'.toBC = BC.LftCtx.substLifetimes ρ Γ.toBC ∧ Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω'.toBCWithSymbols σ = (Ω.toBCWithSymbols σ).substLifetimes ρ := by
  obtain ⟨Γ₁, Ω₁, hΓ₁, hr₁, hi₁, hΩ₁, hα₁, -⟩ := unhide_prepareNL (σ := σ) hinv α ∅
  obtain ⟨Γ₂, Ω₂, hΓ₂, hr₂, hi₂, hΩ₂, hβ₂, hα₂⟩ := unhide_prepareNL (σ := σ) hi₁ β {α}
  have hα₂' : α ∉ Γ₂.hidden := hα₂ α (Finset.mem_singleton_self α) hα₁
  have hctx : Γ₂.toBC = Γ.toBC := hΓ₂.trans hΓ₁
  rw [← hctx] at heq hfrozen
  obtain ⟨Γ', hΓ', -, -, hr, hi⟩ :=
    collapse_sim_visible hi₂ hα₂' hβ₂ hmap heq hfrozen hfix
  refine ⟨Γ', Ω₂.substLifetimes ρ, by rw [hΓ', hctx], Reorg.trans hr₁ (Reorg.trans hr₂ hr), hi,
    ?_⟩
  rw [Env.toBCWithSymbols_substLifetimes, hΩ₂, hΩ₁]

/-- One BC reorganization step in `toBC(Γ)`, simulated in LLBCα: the step concludes
    with an LLBC^α context `Γ'` whose BC view is the BC result. The context entails every
    hidden constraint with a witness of `hidden_constraints_valid`, the forgotten roots included
    (`HiddenRootSaturated`): before Reorg-EndLifetimes this records the forgetting assumptions
    `α^? ≤ η` of the forgotten mutable borrows (`HiddenRootSaturated.forgottenMutBorrow`). -/
theorem reorganization_step_sim {Δ : TyVarCtx} {Γ : LftCtx} {Γ'_bc : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenRootSaturated Γ Ω)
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
      obtain ⟨Ω', hr, hi, hσ'⟩ := addIfThenElse_simWithSymbols hinjective true hinv hsat.saturated
        hflag hplace hcompat hlive hwf hwrite
      exact ⟨Γ, Ω', rfl, hr, hi, hσ'⟩
  | addIfThenElseFalse hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      obtain ⟨Ω', hr, hi, hσ'⟩ := addIfThenElse_simWithSymbols hinjective false hinv hsat.saturated
        hflag hplace hcompat hlive hwf hwrite
      exact ⟨Γ, Ω', rfl, hr, hi, hσ'⟩
  | subtype hΓ hsub hall =>
      subst hΓ
      obtain ⟨Ω', hr, hi, hσ'⟩ := reorganization_subtype_simWithSymbols hinjective hinv
        (EnvSubtype.of_toBC hinv hall hsub) hall hD
      exact ⟨Γ, Ω', rfl, hr, hi, hσ'⟩
  | subtypeExists hΑ hΑfrozen hΑc hΒ hC hΓ₁ hext hall hΓ =>
      -- TODO(exadt-w3): simulate BC Reorg-Subtype-Exists by the LLBCα rule of the same name:
      -- first rename the hidden lifetimes clashing with the fresh `Β` (Reorg-RenameHidden),
      -- then rehide (`Env.Rehide`) and retarget the environment along the extended
      -- environment subtyping (`ExtEnvSubtype` in `⟨toBC(Γ) ∪ C, Α ∪ Β, ∅⟩`), with
      -- `Γ''` recording `Α` as hidden; `toBC(Γ'')` is the BC result `Γ'_bc`. A hidden
      -- constraint into a revealed lifetime rooted at a forgotten value (7e3b11d9,
      -- `HiddenRoot.anon`/`.bot`) is vacuous by the same place lemma as InstExists-Reveal
      -- (`SourceMatch.lean`): a regular-mode BC place never reaches an ADT logically below an
      -- anonymous binding or a bottom content.
      sorry
  | equiv hle hge hΩ =>
      subst hΩ
      obtain ⟨Γ', hΓ', hle', hge', hi'⟩ := hinv.equiv_of_toBC hle hge
      exact ⟨Γ', Ω, hΓ', Reorg.single (DirectReorg.equiv hle' hge' rfl), hi', σ, hinjective, rfl⟩
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Γ', Ω', hΓ', hr, hi, hσ'⟩ := freshLifetime_sim (σ := σ) hinv hfresh
      exact ⟨Γ', Ω', hΓ', hr, hi, σ, hinjective, hσ'⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Γ'', hr, -, hbc, hi⟩ := hinv.addConstraint_sat hα hβ
      exact ⟨Γ'', Ω, hbc, hr, hi, σ, hinjective, rfl⟩
  | collapseLifetimes hσ heq hfrz hfix hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Γ', Ω', hΓ', hr, hi, hΩ'⟩ := collapse_sim (σ := σ) hinv hσ heq hfrz hfix
      exact ⟨Γ', Ω', hΓ', hr, hi, σ, hinjective, hΩ'⟩
  | substLifetimes hinjLft hfixes hΓ hΩ =>
      rename_i ρ
      subst hΓ
      subst hΩ
      refine ⟨Γ.substInj ρ hinjLft, Ω.substLifetimes ρ, LftCtx.toBC_substInj ρ hinjLft Γ,
        Reorg.single (DirectReorg.substLifetimes hinjLft hfixes
          (LftCtx.isSubst_substInj ρ hinjLft Γ) rfl),
        Env.SimInvariant.substLifetimes ρ hinjLft (LftSubstCompat.of_injective hinjLft) hfixes
          (LftCtx.isSubst_substInj ρ hinjLft Γ) hinv, σ, hinjective, ?_⟩
      unfold Env.toBCWithSymbols
      rw [Env.toBC_substLifetimes, env_symbols_lifetimes_commute]
  | endLifetimes hgroup hall hend hΓ =>
      -- Simulated in `Γ` with `Alpha ∖ Γ.hidden`: the hidden lifetimes of `Alpha` are dead
      -- in `toBC(Γ)`.
      subst hΓ
      rename_i Alpha
      have hhid : (Alpha \ Γ.hidden) ∩ Γ.hidden = ∅ := Finset.sdiff_inter_self _ _
      have hkill : (Γ.killSet (Alpha \ Γ.hidden)).toBC = Γ.toBC.killSet Alpha :=
        LftCtx.toBC_killSet_sdiff_hidden Γ Alpha
      have hgroup' : BC.EndableLifetimeCtx Γ (Alpha \ Γ.hidden) := by
        rintro ⟨α, hf, hd⟩
        refine hgroup ⟨α, hf, ?_⟩
        rw [← hkill]
        cases hd with
        | mem hn => exact .mem (fun hl => hn (Finset.mem_sdiff.mp hl).1)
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
      obtain ⟨Γ', Ω', hext, hr, hi, σ', hσ', he⟩ :=
        reorganization_endLifetimes_simWithSymbols hinjective hinv hgroup' hhid hall' hend' hD
      exact ⟨Γ', Ω', hext.toBC_eq.trans hkill, hr, hi, σ', hσ', he⟩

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
        -- Saturate the hidden constraints before the step, the forgotten roots included
        -- (Reorg-AddHiddenConstraint steps, `toBC(Γ)` unchanged).
        obtain ⟨Γs, hrs, -, htoBCs, hss, hsat⟩ := hs.rootSaturate
        rw [← htoBCs] at hr
        obtain ⟨Γ', Ω', hΓ', hr', hs', ν', hi', he'⟩ := reorganization_step_sim hi hss hsat hr hD
        exact ⟨Γ', Ω', ν', hΓ', Reorg.trans hrs hr', hs', hi', he'⟩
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
