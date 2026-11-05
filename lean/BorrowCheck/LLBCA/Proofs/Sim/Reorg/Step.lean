module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditionalConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.BC.Proofs.SymbolsEnding
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Rename
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldSubtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHide
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RenameInv

@[expose] public section

namespace BorrowCheck.LLBCA

theorem reorganization_substLifetimes_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinjective : Function.Injective σ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω',
      Reorg D Δ Γ Ω (BC.LftCtx.substLifetimes σ Γ) Ω' ∧
      Env.SimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] Ω' ∧
      Ω'.toBC = BC.Env.substLifetimes σ Ω.toBC := by
  refine ⟨Ω.substLifetimes σ, Reorg.single ?_, ?_,
    Env.toBC_substLifetimes σ Ω⟩
  · exact DirectReorg.substLifetimes hinjective hfixes rfl rfl
  · exact hinv.substLifetimes_of_injective σ hinjective hfixes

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

private theorem bindings_toBC_wellFormed {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) :
    ∀ p ∈ Ω.toBC.bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hv := (hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)).toBC
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      exact he ▸ hv

theorem reorganization_subtype_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  exact Env.exists_retargeted_sim hinv hsub hall hD

private theorem bindings_toBC_closed {Δ : TyVarCtx} {Γ : BC.LftCtx}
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

/-- The BC views of the current frame's named bindings are valid in `Γ`: they are valid in
    `Γ ∪ {hidden(Ω), ∅}` and avoid the hidden lifetimes (`hidden_wf`). -/
private theorem bindings_toBC_allValid {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) :
    BC.Env.AllValidLifetimes Γ Ω.toBC := by
  intro p hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hl := hw.allLive (b, v) hmem
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst p
      have hσ := toBC_allLive ((hw.bindingsWf (_, v) hmem).weak hw.declsWf) hl rfl
      have hnh : ∀ a ∈ v.toBC.lifetimes, a ∉ Ω.hidden := hhw.not_mem_named hmem
      exact hσ.mono_on fun a ha hlive =>
        ((BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 hlive).resolve_right (hnh a ha)

/-- P7. The hidden lifetimes of `Ω` are moved away from any finite set `X` of lifetimes,
    keeping `sim_inv` and the BC view (`reports/bc3-llbca-design.md` § 4, the steps whose output
    context or collapse mentions lifetimes that may be hidden). Reorg-SubstLifetimes applies the
    permutation `ρ` exchanging the hidden lifetimes of `X` with fresh ones: it is injective and
    fixes `lifetimes(Γ)` (disjoint from `hidden(Ω)` by `hidden_wf`), so the context is unchanged.
    It also fixes the lifetimes of the BC views of the named bindings outside their layout
    annotations, so the BC view only changes in its layout annotations, and Reorg-Subtype
    restores it (layout-equivalent types are subtypes of each other). -/
theorem reorganization_renameHiddenAway_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (X : Finset Lifetime)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω.toBC ∧
      ∀ x ∈ X, x ∉ Ω'.hidden := by
  classical
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hw.declsWf
  let H : List Lifetime := Ω.hidden.filter (· ∈ X)
  let V : Finset Lifetime := (Ω.toBC.bindings.flatMap fun p => p.2.lifetimes.toList).toFinset
  obtain ⟨H', hlen, hnd', hfresh⟩ :=
    BorrowCheck.BC.Lifetime.exists_fresh_list (X ∪ Γ.lifetimes ∪ Ω.hidden.toFinset ∪ V) H.length
  let ρ := BC.Lifetime.swapList H H'
  have hnd : H.Nodup := hhw.1.filter _
  have hHhid : ∀ h ∈ H, h ∈ Ω.hidden := fun h hh => (List.mem_filter.mp hh).1
  have hdisj : ∀ h ∈ H, h ∉ H' := fun h hh hh' =>
    hfresh h hh' (by simp [hHhid h hh])
  have hfix : ∀ a, a ∉ Ω.hidden → a ∉ H' → ρ a = a := fun a ha ha' =>
    BC.Lifetime.swapList_fix (fun hh => ha (hHhid a hh)) ha'
  have hΓfix : ∀ a ∈ Γ.lifetimes, ρ a = a := by
    intro a ha
    refine hfix a (fun hh => ?_) (fun hh => hfresh a hh (by simp [ha]))
    have hmem : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, ha⟩
    rw [hhw.2.1] at hmem
    exact Finset.notMem_empty a hmem
  have hfrozen : ∀ a ∈ Γ.frozen, ρ a = a := fun a ha =>
    hΓfix a (by simp [BC.LftCtx.lifetimes, ha])
  have hΓ : BC.LftCtx.substLifetimes ρ Γ = Γ := BC.LftCtx.substLifetimes_eq_self ρ hΓfix
  have hinv₁ := hinv.substLifetimes_of_injective ρ ρ.injective hfrozen
  rw [hΓ] at hinv₁
  have hnamed : ∀ p ∈ Ω.toBC.bindings, ∀ a ∈ p.2.lifetimes, ρ a = a := by
    intro p hp a ha
    refine hfix a ?_ (fun hh => hfresh a hh (by
      simp only [Finset.mem_union]
      exact Or.inr (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simpa using ha⟩))))
    obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
    cases b with
    | anon => simp at he
    | named x =>
        simp only [Option.some.injEq] at he
        subst p
        exact hhw.not_mem_named (Env.mem_bindings_of_mem_curFrame hm) a ha
  have hsub : BC.EnvSubtype D Δ.toBC Γ (Ω.substLifetimes ρ).toBC Ω.toBC := by
    rw [Env.toBC_substLifetimes]
    unfold BC.EnvSubtype BC.Env.substLifetimes
    refine List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun p hp => ⟨rfl, ?_⟩)
    have hwf := bindings_toBC_wellFormed hw p hp
    have hcl := bindings_toBC_closed hw p hp
    have hle := BC.Value.layoutEquivalent_mapOptLifetimes hD (k := Option.map ρ) rfl p.2 hwf
      hcl (fun x hx => by simp [hnamed p hp x hx])
    rw [← BC.Value.substLifetimes_eq_mapOpt] at hle
    exact (hle.subtypeRecCS hD .regular Δ.toBC Γ ∅ hcl
      (BC.Value.ClosedIn.substLifetimes ρ _ hcl) hwf
      (BC.Value.WellFormedL.substLifetimes ρ hwf)).2
  obtain ⟨Ω₂, hret, hsubtype, hinv₂, hto⟩ :=
    Env.exists_retargeted_subtype hinv₁ hsub (bindings_toBC_allValid hw hhw) hD
  have hhw₁ : Env.HiddenWf Γ (Ω.substLifetimes ρ) := by
    simpa [Env.consAnonList] using hinv₁.hiddenWf
  have hsubH := (hret.hiddenWf_selfref hhw₁).1
  refine ⟨Ω₂, (Reorg.single (DirectReorg.substLifetimes ρ.injective hfrozen hΓ rfl)).trans
    (Reorg.single (DirectReorg.subtype rfl hsubtype hinv₂.core.wellFormedAndLive.allLive)),
    hinv₂, hto, ?_⟩
  intro x hx hxH
  have hx₁ := hsubH x hxH
  rw [Env.hidden_substLifetimes] at hx₁
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx₁
  by_cases hH : h ∈ H
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
    have hρ : ρ H[i] = H'[i]'(hlen ▸ hi) :=
      BC.Lifetime.swapList_getElem hnd hnd' hdisj hlen.symm i hi
    rw [hρ] at hx
    exact hfresh _ (List.getElem_mem _)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  · have hh' : h ∉ H' := fun hh' => hfresh h hh' (by simp [hh])
    rw [show ρ h = h from BC.Lifetime.swapList_fix hH hh'] at hx
    exact hH (List.mem_filter.mpr ⟨hh, by simpa using hx⟩)

/-- `Reorg-CollapseLifetimes`. The hidden lifetimes are first moved away from
    `α` and `β` (`reorganization_renameHiddenAway_sim`); the witness is then the substituted
    environment, as for `Reorg-SubstLifetimes`, and the invariant transport is
    `Env.SimInvariant.substLifetimes_of_collapse`. The frozen guard
    `∀ α ∈ Γ.frozen, σ α = α` that `Reorg-SubstLifetimes` states as a premise is here a
    consequence of `α ∉ Γ.frozen`: every frozen lifetime differs from `α`, hence is fixed by
    `σ`. -/
theorem reorganization_collapseLifetimes_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {σ : Lifetime → Lifetime}
    {α β : Lifetime}
    (hσ : σ α = β)
    (heq : BC.LftEq Γ (some α) (some β))
    (hfrz : α ∉ Γ.frozen)
    (hfix : ∀ α' ≠ α, σ α' = α')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω',
      Reorg D Δ Γ Ω (BC.LftCtx.substLifetimes σ Γ) Ω' ∧
      Env.SimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] Ω' ∧
      Ω'.toBC = BC.Env.substLifetimes σ Ω.toBC := by
  have hfixes : ∀ γ ∈ Γ.frozen, σ γ = γ :=
    fun γ hγ => hfix γ (fun hγα => hfrz (hγα ▸ hγ))
  obtain ⟨Ω₁, hr₁, hinv₁, hbc₁, hX⟩ := reorganization_renameHiddenAway_sim {α, β} hinv
  have hαH : α ∉ Ω₁.hidden := hX α (by simp)
  have hβH : β ∉ Ω₁.hidden := hX β (by simp)
  refine ⟨Ω₁.substLifetimes σ, hr₁.trans (Reorg.single ?_), ?_, ?_⟩
  · exact DirectReorg.collapseLifetimes hσ heq hfrz hfix hαH hβH rfl rfl
  · exact hinv₁.substLifetimes_of_collapse σ hσ heq hfix hfixes hαH hβH
  · rw [Env.toBC_substLifetimes, hbc₁]

private theorem bindings_toBCWithSymbols_closed
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, p.2.Closed := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact BC.Value.ClosedIn.substSymbols σ (bindings_toBC_closed hw q hq)

private theorem bindings_toBCWithSymbols_wellFormed
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (bindings_toBC_wellFormed hw q hq).substSymbols
    (BC.Value.ClosedIn.toLCv (bindings_toBC_closed hw q hq)) σ

theorem reorganization_subtype_simWithSymbols {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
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

theorem reorganization_endLifetimes_simWithSymbols {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) (Ω.toBCWithSymbols σ))
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) (Ω.toBCWithSymbols σ) Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧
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
  obtain ⟨Ω', hr, hi, he⟩ := reorganization_endLifetimes_sim hinv hgroup hall₀ hend₀
  exact ⟨Ω', hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbols η) he).trans (env_substSymbols_perm_symm ..)⟩

/-- `hidden_wf` only reads the lifetimes of the context, which are its live lifetimes. -/
theorem Env.HiddenWf.of_live {Γ Γ' : BC.LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    (hl : ∀ a, a ∈ Γ'.live → a ∈ Γ.live) : Env.HiddenWf Γ' Ω := by
  obtain ⟨hnd, hdisj, hnamed, hanc⟩ := h
  refine ⟨hnd, ?_, hnamed, hanc⟩
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hah, hal⟩ := Finset.mem_inter.mp ha
  have hmem : a ∈ Γ.lifetimes :=
    (BC.LftCtx.mem_lifetimes_iff_live Γ).mpr (hl a ((BC.LftCtx.mem_lifetimes_iff_live Γ').mp hal))
  exact Finset.notMem_empty a (hdisj ▸ Finset.mem_inter.mpr ⟨hah, hmem⟩)

/-- **The simulation invariant transports along a two-way lifetime-context
    inclusion.** Every component of `Env.SimInvariant` that mentions the
    lifetime context does so through `Γ ⊢ α`, `Γ ⊢ α ≤ β`, `Γ ⊢ dead(α)`, or
    `Γ.frozen`, and mutual `LftCtx.Le` equates all four: the live sets and the
    frozen sets are equal by double inclusion, and the derivable orderings are
    equal by the third component, hence so are the dead lifetimes. The transport
    is therefore `Env.SimInvariant.mono` applied in the forward direction, with
    the backward inclusion supplying the anti-monotone side conditions
    `hDeadBack`. Context validity is intrinsic. -/
theorem Env.SimInvariant.equiv {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hle : BC.LftCtx.Le Γ Γ') (hge : BC.LftCtx.Le Γ' Γ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  /- `LftCtx.frozenOnly` only reads `Γ.frozen` and the derivable orderings, so
     it too is preserved; the forgettability of the type-variable
     concretizations follows by `Forgettable.mono`. -/
  have hfrozenCtx : BC.Ctx.Le Γ.frozenOnly Γ'.frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum
        (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
          ⟨hle.2.1 _ hc.1, hle.2.1 _ hc.2.1, hle.2.2 _ _ hc.2.2⟩)
    · intro x hx
      exact BC.LftDead.mem (fun hfrozen => hx (hge.2.1 x hfrozen))
  refine hinv.mono (BC.Ctx.Le.of_lftCtxLe hle hge) hle.2.1
    (fun _ hdead => (BC.Ctx.Le.of_lftCtxLe hge hle).lftDead hdead)
    hle.1
    (fun hlookup =>
      BC.Value.AllFrozen.mono hle.2.1
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => ?_) (hinv.hiddenWf.of_live (fun a ha => hge.1 a ha))
  obtain ⟨τ, hlookup, hforget⟩ :=
    hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
  exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩

/-- `Reorg-Equiv`. The environment is untouched, so the LLBCα witness is `Ω`
    itself and `Ω.toBC = Ω_r'` holds by reflexivity; the whole content of the
    case is `Env.SimInvariant.equiv`. -/
private theorem reorganization_equiv_sim {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hle : BC.LftCtx.Le Γ Γ') (hge : BC.LftCtx.Le Γ' Γ) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω'.toBC = Ω.toBC :=
  ⟨Ω, Reorg.single (DirectReorg.equiv hle hge rfl),
    Env.SimInvariant.equiv hle hge hinv, rfl⟩

private theorem reorganization_freshLifetime_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hfresh : Γ.fresh α) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addLive α) Ω' ∧
      Env.SimInvariant D Δ (Γ.addLive α) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  obtain ⟨Ω₁, hr₁, hinv₁, hbc₁, hX⟩ := reorganization_renameHiddenAway_sim {α} hinv
  exact ⟨Ω₁, hr₁.trans (Reorg.single (DirectReorg.freshLifetime hfresh rfl rfl)),
    Env.SimInvariant.addLive hfresh (hX α (Finset.mem_singleton_self α)) hinv₁, hbc₁⟩

/-- Adding a constraint between live lifetimes preserves the simulation
    invariant: it only adds orderings and never kills a lifetime. -/
theorem Env.SimInvariant.addConstraint {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
    Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩) [] Ω := by
  let Γ' := Γ.addConstraint ⟨α, β⟩
  have hctx : BC.Ctx.Le Γ Γ' :=
    BC.Ctx.Le.addConstraint ⟨α, β⟩
  have hlive : ∀ γ, BC.LftLive Γ γ → BC.LftLive Γ' γ :=
    fun _ hγ => hγ
  have hfrozenCtx : BC.Ctx.Le Γ.frozenOnly Γ'.frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum
        (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
          ⟨hc.1, hc.2.1, hctx.lftLe hc.2.2⟩)
    · intro γ hnot
      exact BC.LftDead.mem (fun hlive => hnot (by
        simpa [Γ', BC.LftCtx.frozenOnly, BC.LftCtx.addConstraint,
          BC.LftLive] using hlive))
  /- Adding a constraint leaves the live set alone, so it can only *add*
     lifetime orderings, never kill a lifetime: in the well-formed extended
     context deadness is exactly non-liveness. -/
  have hDeadBack : ∀ γ : Option Lifetime,
      BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact BC.LftDead.empty
    | some x =>
        refine BC.LftDead.mem (fun hlive => ?_)
        exact hdead.not_live
          (by simpa [Γ', BC.LftCtx.addConstraint, BC.LftLive] using hlive)
  exact hinv.mono hctx (fun _ hγ => hγ) hDeadBack hlive
    (fun hlookup => by
      exact BC.Value.AllFrozen.mono (Γ := Γ) (Γ' := Γ') (fun _ hγ => hγ)
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => by
      obtain ⟨τ, hlookup, hforget⟩ :=
        hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
      exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)
    (hinv.hiddenWf.of_live (fun _ ha => ha))

private theorem reorganization_addConstraint_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω' ∧
      Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩) [] Ω' ∧
      Ω'.toBC = Ω.toBC :=
  ⟨Ω, Reorg.single (DirectReorg.addConstraint hα hβ rfl rfl), hinv.addConstraint hα hβ, rfl⟩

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

/-- One BC reorganization step, simulated in LLBCα. -/
theorem reorganization_step_sim {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.DirectReorg D Δ.toBC Γ (Ω.toBCWithSymbols σ) Γ' Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
        Ω'.toBCWithSymbols σ' = Ω_r') := by
  cases hbc with
  | @fold p π τ τ' γs hacc hfold hlive hfrz hcons hend hwrite hΓ hvalid =>
      by_cases hγ : γs = []
      · /- A fold hiding no lifetime is Subtype-Cons-Adt at a place reached with `mut`, i.e. a
           BC Reorg-Subtype step. -/
        subst hγ
        rw [hΓ, List.toFinset_nil, killSet_emptyset_eq] at hvalid ⊢
        exact reorganization_subtype_simWithSymbols hinjective hinv
          (bcEnvSubtype_of_access_write hacc hwrite (bcFold_nil_subtype hfold)) hvalid hD
      · have hh : HideCtx Γ γs := ⟨hlive, hfrz, hcons⟩
        subst hΓ
        obtain ⟨Ω', hr, hi, hs⟩ := reorganization_fold_hide_sim hinjective hh
          (hinv.equiv hh.le_base hh.base_le) hacc hfold (hend hγ) hwrite hvalid
        have heq : DirectReorg D Δ Γ Ω (hideBase Γ γs) Ω := .equiv hh.le_base hh.base_le rfl
        exact ⟨Ω', Relation.ReflTransGen.head (b := (hideBase Γ γs, Ω)) heq hr, hi, hs⟩
  | @unfold p π T αs τs T_d γs hacc hT hone hfresh hΓ hwrite =>
      by_cases hex : T_d.ctorExists 0 = []
      · /- Unfolding a structure without existential lifetimes reveals nothing: it is
           Subtype-Adt-Struct at a place reached with `mut`, i.e. a BC Reorg-Subtype step. -/
        have hγ : γs = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hfresh.1, hex, List.length_nil])
        subst hγ
        rw [hΓ, BC.LftCtx.extend_nil_nil]
        have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
        have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
        have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbols
        have hinput : Ω.toBCWithSymbols η = Ω.toBCWithSymbols σ :=
          Ω.toBCWithSymbols_congr_of_symbols hη
        have haccη := hacc
        rw [← hinput] at haccη
        have hwfa := access_toBCWithSymbols_wellFormed η hw haccη
        simp only [BC.Value.WellFormedL] at hwfa
        obtain ⟨⟨T_d', hT', hlenα, -⟩, -⟩ := hwfa
        obtain rfl := hT.unique hT'
        have hva := BC.Value.AllValidLifetimes_adt.mp (access_toBCWithSymbols_valid η hw hhw haccη)
        have hroot : BC.Env.AllValidLifetimes Γ (Ω.toBCWithSymbols σ) := by
          intro q hq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          exact (allValidLifetimes_substSymbols σ Γ r.2).mpr (bindings_toBC_allValid hw hhw r hr)
        have hnew : (BC.Value.cons T 0 τs
            (T_d.fieldTypes 0 αs τs (([] : List BC.Lifetime).map some))).AllValidLifetimes Γ :=
          BC.Value.AllValidLifetimes_cons.mpr fun υ hυ =>
            BC.TypeDecl.fieldTypes_allLive hD hT
              (fun α hα => BC.LftLiveOptV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))) hva.2 0
              (by simp) hυ
        exact reorganization_subtype_simWithSymbols hinjective hinv
          (bcEnvSubtype_of_access_write hacc hwrite
            (bcUnfold_nil_subtype hT hone hex (by simpa using hlenα.symm)))
          (bcEnvWrite_allValid hwrite hroot hnew) hD
      · /- TODO(selfref): Reorg-Unfold of a structure with existential lifetimes. The reveal's
           renaming is handled by `unfold_reveal_reduce` (Reorg/RenameInv: Reorg-SubstLifetimes
           mapping `η⃗` to BC's `γ⃗`, then LLBCα Reorg-Unfold with `η⃗ = γ⃗`, identity renaming), so
           no equivariance of `sim_inv` under `ρ · Ω` is needed. Missing: (i) the LLBCα value
           at the BC place is a folded ADT `Adt(T, 0, false, αs, τs, υs, η⃗, ∅, φ)`
           (`access_toBC_mut_supported_of_namespace`; excluded: a hidden `SL`/`RL`/`CRL` wrapper
           whose BC view is the ADT); (ii) `sim_inv` in `Γ ∪ {γ⃗, ∅}` after the plain unfold
           write (the reverse of `fold_hide_sim`; the newly visible borrows must have their
           initial lifetimes unhidden or be pinned first, policy P fix (a)); (iii) Reorg-Subtype
           from the normalized fields and layouts to BC's `fieldTypes(0, αs, τs, γ⃗)`. -/
        sorry
  | @forgetMutBorrow p π β τ_p τ_c n Pis γss τs υs υs' H hacc hlenPi hlenγ hlenτ hlenυ hlenυ'
      h0 hH hsteps hnd hlive hfrz hβ hcons hdisj hend hkill hforg hwrite hΓ hvalid =>
      by_cases hHe : H = ∅
      · /- Forgetting a borrow hiding no lifetime: its folds hide nothing, so they are
           Subtype-Cons-Adt along borrow-free paths, and the forget is Subtype-Bot at a place
           reached with `mut`, i.e. a BC Reorg-Subtype step. -/
        subst hHe
        rw [hΓ, killSet_emptyset_eq] at hvalid ⊢
        exact reorganization_subtype_simWithSymbols hinjective hinv
          (bcForget_nil_envSubtype hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hsteps hkill hforg
            hwrite) hvalid hD
      · /- TODO(selfref): Reorg-Forget-MutableBorrow hiding `H ≠ ∅`: LLBCα
           Reorg-Forget-MutableBorrow folds only the constructors with existential lifetimes
           (`reports/bc3-w1-r1.md`), so BC's folds with `γ⃗_k = []` must first be realized as
           LLBCα subtyping of the current in `kill(Γ, β)`; then the pins of policy P (premise
           from `H ≠ ∅ ⇒ endable(Γ, Ω)`), `frozen_kill_steps` for the MBs left below the bottom
           (its forgettability), and the move of the invariant to `kill(Γ, H)` (P1, P5). Since
           the live-form clause is restricted to folded values visible up to folded values, the
           bottom's folded values no longer ask the live form of live borrows (CE-L1); the
           `frozen_kill_steps` part needs the same row lemmas as `fold_hide_frozenKillSteps_new`
           (`reports/bc3-fks-rows.md`, § Reorg-Forget-MutableBorrow), with `ζ = β` in the side
           obligation `Γ ∪ {η⃗, {ζ ≤ η}} → Γ ∪ hidden`. -/
        sorry
  | freshSymbolic hfresh hplace hwrite hΓ =>
      subst hΓ
      exact freshSymbolic_simWithSymbols hinv hinjective hplace hfresh hwrite
  | addIfThenElseTrue hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      exact addIfThenElse_simWithSymbols hinjective true hinv
        hflag hplace hcompat hlive hwf hwrite
  | addIfThenElseFalse hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      exact addIfThenElse_simWithSymbols hinjective false hinv
        hflag hplace hcompat hlive hwf hwrite
  | subtype hΓ hsub hall =>
      subst hΓ
      exact reorganization_subtype_simWithSymbols hinjective hinv hsub hall hD
  | equiv hle hge hΩ =>
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_equiv_sim hinv hle hge
      exact ⟨Ω', hr, hi, σ, hinjective, congrArg (BC.Env.substSymbols σ) he⟩
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_freshLifetime_sim hinv hfresh
      exact ⟨Ω', hr, hi, σ, hinjective, congrArg (BC.Env.substSymbols σ) he⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_addConstraint_sim hinv hα hβ
      exact ⟨Ω', hr, hi, σ, hinjective, congrArg (BC.Env.substSymbols σ) he⟩
  | collapseLifetimes hσ heq hfrz hfix hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_collapseLifetimes_sim
        hσ heq hfrz hfix hinv
      exact ⟨Ω', hr, hi, σ, hinjective,
        (congrArg (BC.Env.substSymbols σ) he).trans (env_symbols_lifetimes_commute _ _ _)⟩
  | substLifetimes hinjLft hfixes hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_substLifetimes_sim _ hinjLft hfixes hinv
      exact ⟨Ω', hr, hi, σ, hinjective,
        (congrArg (BC.Env.substSymbols σ) he).trans (env_symbols_lifetimes_commute _ _ _)⟩
  | endLifetimes hgroup hall hend hΓ =>
      subst hΓ
      exact reorganization_endLifetimes_simWithSymbols hinjective hinv hgroup hall hend hD

/-- Closure threads the selected namespace from each actual reorganization
step into the next; it does not require an identity output image. -/
private theorem reorganization_with_symbols {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env} {ν : SymbolId → SymbolId} {Ω_r' : BC.Env}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.Reorg D Δ.toBC Γ (Ω.toBCWithSymbols ν) Γ' Ω_r') :
    ∃ Ω' ν', Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = Ω_r' := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen
        (fun a b : BC.LftCtx × BC.Env => BC.DirectReorg D Δ.toBC a.1 a.2 b.1 b.2) a b →
      ∀ {Ω : Env} {ν : SymbolId → SymbolId}, Function.Injective ν →
        Env.SimInvariant D Δ a.1 [] Ω → Ω.toBCWithSymbols ν = a.2 →
        ∃ Ω' ν', Reorg D Δ a.1 Ω b.1 Ω' ∧ Env.SimInvariant D Δ b.1 [] Ω' ∧
          Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = b.2 := by
    intro a b hr
    induction hr using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Ω ν hi hs he
        exact ⟨Ω, ν, Reorg.refl, hs, hi, he⟩
    | single hr =>
        intro Ω ν hi hs he
        rw [← he] at hr
        obtain ⟨Ω', hr', hs', ν', hi', he'⟩ := reorganization_step_sim hi hs hr hD
        exact ⟨Ω', ν', hr', hs', hi', he'⟩
    | trans h₀ h₁ ih₀ ih₁ =>
        intro Ω ν hi hs he
        obtain ⟨Ω₁, ν₁, hr₁, hs₁, hi₁, he₁⟩ := ih₀ hi hs he
        obtain ⟨Ω₂, ν₂, hr₂, hs₂, hi₂, he₂⟩ := ih₁ hi₁ hs₁ he₁
        exact ⟨Ω₂, ν₂, Reorg.trans hr₁ hr₂, hs₂, hi₂, he₂⟩
  exact key hbc hinj hinv rfl

/-- Reorganization closure with arbitrary injective input and output namespaces. -/
alias reorganization_steps_simWithSymbols := reorganization_with_symbols

/-- Raw input erasure specializes the namespace closure at the identity;
the output retains the injective namespace selected by the actual steps. -/
theorem reorganization_steps_sim {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hto : Ω.toBC = Ω_r)
    (hbc : BC.Reorg D Δ.toBC Γ Ω_r Γ' Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ ν : SymbolId → SymbolId, Function.Injective ν ∧
        Ω'.toBCWithSymbols ν = Ω_r') := by
  have hbcId : BC.Reorg D Δ.toBC Γ (Ω.toBCWithSymbols id) Γ' Ω_r' := by
    simpa only [Env.toBCWithSymbols_id, hto] using hbc
  obtain ⟨Ω', ν, hr, hi, hn, he⟩ :=
    reorganization_steps_simWithSymbols hD Function.injective_id hinv hbcId
  exact ⟨Ω', hr, hi, ν, hn, he⟩

end BorrowCheck.LLBCA

end
