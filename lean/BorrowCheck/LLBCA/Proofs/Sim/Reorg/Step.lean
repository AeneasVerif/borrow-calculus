module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditionalConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.BC.Proofs.SymbolsEnding
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransportEnd

@[expose] public section

namespace BorrowCheck.LLBCA

theorem BC.Value.AllFrozen.mono
    {Γ Γ' : BC.LftCtx} {τ : BC.Value}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (h : τ.AllFrozen Γ) :
    τ.AllFrozen Γ' := by
  have hopt : ∀ α : Option BC.LftVar,
      BC.LftFrozenOptOrBound Γ α → BC.LftFrozenOptOrBound Γ' α := by
    intro α hα
    match α, hα with
    | none, hα => exact hα
    | some (.free a), hα => exact hfrozen hα
    | some (.bound b), hα => exact hα
  induction τ using BC.Value.induct with
  | lit | symbolic | var | bot =>
      simp only [BC.Value.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨fun α hα => hfrozen (h.1 α hα), fun τ' hmem => ihs τ' hmem (h.2.1 τ' hmem),
        ih h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      intro τ hmem
      exact ihs τ hmem (h τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1,
        ihp h.2.1, ihc h.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, ih h.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ih h
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      refine ⟨fun α hmem => hopt α (h.1 α hmem), fun τ hmem => ?_⟩
      exact ihs τ hmem (h.2 τ hmem)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact fun υ hmem => ihυ υ hmem (h υ hmem)

theorem reorganization_substLifetimes_sim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinjective : Function.Injective σ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω',
      Reorg D Δ Γ Ω (LftCtx.substLifetimes σ Γ) Ω' ∧
      Env.SimInvariant D Δ (LftCtx.substLifetimes σ Γ) [] Ω' ∧
      Ω'.toBC = BC.Env.substLifetimes σ Ω.toBC := by
  refine ⟨Ω.substLifetimes σ, Reorg.single ?_, ?_,
    Env.toBC_substLifetimes σ Ω⟩
  · exact DirectReorg.substLifetimes hinjective hfixes rfl rfl
  · exact hinv.substLifetimes σ
      (LftSubstCompat.of_injective hinjective) hfixes (fun _ _ h _ => hinjective h)

/-- Under the first point of `hidden_wf`, a hidden lifetime is unconstrained, hence
    below no other lifetime. -/
theorem LftCtx.hidden_le_eq {Γ : LftCtx}
    (hhid : Γ.hidden ⊆ Γ.live ∧ Γ.hidden ∩ Γ.frozen = ∅ ∧
      ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden)
    {a b : Lifetime} (ha : a ∈ Γ.hidden) (hab : BC.LftLe Γ (some a) (some b)) : a = b := by
  have h := LftCtx.le_eq_of_unconstrained (hhid.1 ha)
    (fun x y hc hxa => (hhid.2.2 x y hc).1 (hxa ▸ ha)) hab
  exact (Option.some.inj h).symm

/-- A collapse merges no hidden lifetime with another lifetime: a hidden lifetime is
    equivalent to no other lifetime. -/
theorem collapse_hidden_inj {Γ : LftCtx}
    (hhid : Γ.hidden ⊆ Γ.live ∧ Γ.hidden ∩ Γ.frozen = ∅ ∧
      ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden)
    {σ : Lifetime → Lifetime} {α β : Lifetime}
    (hσ : σ α = β) (heq : BC.LftEq Γ (some α) (some β))
    (hfix : ∀ α' ≠ α, σ α' = α') :
    ∀ a b, σ a = σ b → a ∈ Γ.hidden → a = b := by
  intro a b hab ha
  by_cases haα : a = α
  · subst haα
    have hαβ : a = β := LftCtx.hidden_le_eq hhid ha heq.1
    by_cases hbα : b = a
    · exact hbα.symm
    · rw [hσ, hfix b hbα] at hab
      exact hαβ.trans hab
  · rw [hfix a haα] at hab
    by_cases hbα : b = α
    · subst hbα
      rw [hσ] at hab
      subst hab
      exact (haα (LftCtx.hidden_le_eq hhid ha heq.2)).elim
    · rwa [hfix b hbα] at hab

/-- `Reorg-CollapseLifetimes`. The witness is the same as for
    `Reorg-SubstLifetimes` — substitute the environment — and so is the
    invariant transport: `LftSubstCompat` is all `Env.SimInvariant.substLifetimes`
    ever needed of `σ`, and a collapse satisfies it because the lifetime it
    merges away is `Γ`-equivalent to its image (`LftSubstCompat.of_collapse`).
    The frozen guard `∀ α ∈ Γ.frozen, σ α = α` that `Reorg-SubstLifetimes`
    states as a premise is here a consequence of `α ∉ Γ.frozen`: every frozen
    lifetime differs from `α`, hence is fixed by `σ`. -/
theorem reorganization_collapseLifetimes_sim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {σ : Lifetime → Lifetime}
    {α β : Lifetime}
    (hσ : σ α = β)
    (heq : BC.LftEq Γ (some α) (some β))
    (hfrz : α ∉ Γ.frozen)
    (hfix : ∀ α' ≠ α, σ α' = α')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω',
      Reorg D Δ Γ Ω (LftCtx.substLifetimes σ Γ) Ω' ∧
      Env.SimInvariant D Δ (LftCtx.substLifetimes σ Γ) [] Ω' ∧
      Ω'.toBC = BC.Env.substLifetimes σ Ω.toBC := by
  have hfixes : ∀ γ ∈ Γ.frozen, σ γ = γ :=
    fun γ hγ => hfix γ (fun hγα => hfrz (hγα ▸ hγ))
  have hσhid := collapse_hidden_inj hinv.core.hiddenWf.1 hσ heq hfix
  refine ⟨Ω.substLifetimes σ, Reorg.single ?_, ?_,
    Env.toBC_substLifetimes σ Ω⟩
  · exact DirectReorg.collapseLifetimes hσ heq hfrz hfix rfl rfl
  · exact hinv.substLifetimes σ
      (LftSubstCompat.of_collapse hσ heq hfix)
      hfixes hσhid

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

theorem reorganization_subtype_sim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r')
    (havoid : BCEnvAvoids Γ.hidden Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  exact Env.exists_retargeted_sim hinv hsub hall havoid hD

private theorem bindings_toBCWithSymbols_closed
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, p.2.Closed :=
  fun p hp => (hw.toBCWithSymbols_wellFormedL σ p hp).2

private theorem bindings_toBCWithSymbols_wellFormed
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols σ).bindings, p.2.WellFormedL D Δ.toBC :=
  fun p hp => (hw.toBCWithSymbols_wellFormedL σ p hp).1

theorem reorganization_subtype_simWithSymbols {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ (Ω.toBCWithSymbols σ) Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r') (havoid : BCEnvAvoids Γ.hidden Ω_r')
    (hD : D.WellFormed) :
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
  have havoid₀ : BCEnvAvoids Γ.hidden (Ω_r'.substSymbols η.symm) := by
    intro p hp z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [bcValue_lifetimes_substSymbols]
    exact havoid q hq z hz
  obtain ⟨Ω', hr, hi, he⟩ := reorganization_subtype_sim hinv hsub₀ hall₀ havoid₀ hD
  exact ⟨Ω', hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbols η) he).trans (env_substSymbols_perm_symm ..)⟩

theorem reorganization_endLifetimes_simWithSymbols {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hdisj : Alpha ∩ Γ.hidden = ∅)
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
  obtain ⟨Ω', hr, hi, he⟩ := reorganization_endLifetimes_sim hinv hgroup hdisj hall₀ hend₀
  exact ⟨Ω', hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbols η) he).trans (env_substSymbols_perm_symm ..)⟩

/-- **The simulation invariant transports along a two-way lifetime-context
    inclusion.** Every component of `Env.SimInvariant` that mentions the
    lifetime context does so through `Γ ⊢ α`, `Γ ⊢ α ≤ β`, `Γ ⊢ dead(α)`, or
    `Γ.frozen`, and mutual `LftCtx.Le` equates all four: the live sets and the
    frozen sets are equal by double inclusion, and the derivable orderings are
    equal by the third component, hence so are the dead lifetimes. The transport
    is therefore `Env.SimInvariant.mono` applied in the forward direction, with
    the backward inclusion supplying the anti-monotone side conditions
    `hDeadBack`. Context validity is intrinsic. -/
theorem Env.SimInvariant.equiv {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hle' : Γ.Le Γ') (hge' : Γ'.Le Γ)
    (hcons : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Γ'.constraints →
      a ∉ Γ'.hidden ∧ b ∉ Γ'.hidden)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  have hle := hle'.1
  have hge := hge'.1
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
  have hhidWf : Env.HiddenWf Γ' Ω := by
    have h := hinv.core.hiddenWf
    simp only [Env.consAnonList_nil] at h
    refine h.ctx ⟨?_, ?_, ?_⟩ hge'.2
    · rw [hge'.2]
      exact h.1.1.trans hle.1
    · rw [hge'.2, ← Finset.subset_empty]
      intro x hx
      obtain ⟨hxh, hxf⟩ := Finset.mem_inter.mp hx
      rw [← h.1.2.1]
      exact Finset.mem_inter.mpr ⟨hxh, hge.2.1 _ hxf⟩
    · exact hcons
  refine hinv.mono (BC.Ctx.Le.of_lftCtxLe hle hge) hle.2.1 hle'.2.subset
    (fun _ hdead => (BC.Ctx.Le.of_lftCtxLe hge hle).lftDead hdead)
    hle.1
    (fun hlookup =>
      BC.Value.AllFrozen.mono hle.2.1
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => ?_) hhidWf
  obtain ⟨τ, hlookup, hforget⟩ :=
    hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
  exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩

/-- `Reorg-Equiv`. The environment is untouched, so the LLBCα witness is `Ω`
    itself and `Ω.toBC = Ω_r'` holds by reflexivity; the whole content of the
    case is `Env.SimInvariant.equiv`. -/
private theorem reorganization_equiv_sim {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hle : Γ.Le Γ') (hge : Γ'.Le Γ)
    (hcons : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Γ'.constraints →
      a ∉ Γ'.hidden ∧ b ∉ Γ'.hidden) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω'.toBC = Ω.toBC :=
  ⟨Ω, Reorg.single (DirectReorg.equiv hle hge rfl),
    Env.SimInvariant.equiv hle hge hcons hinv, rfl⟩

private theorem reorganization_freshLifetime_sim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hfresh : Γ.fresh α) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addLive α) Ω' ∧
      Env.SimInvariant D Δ (Γ.addLive α) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  exact ⟨Ω, Reorg.single
    (DirectReorg.freshLifetime hfresh rfl rfl),
    Env.SimInvariant.addLive hfresh hinv, rfl⟩

/-- A lifetime live in the BC view is live. -/
theorem LftCtx.live_of_toBC_live {Γ : LftCtx} {α : Lifetime} (h : BC.LftLive Γ.toBC α) :
    α ∈ Γ.live := by
  simp only [BC.LftLive, LftCtx.toBC, bcLftCtxRecord] at h
  split at h
  · exact (Finset.mem_sdiff.mp h).1
  · exact h

/-- Under the first point of `hidden_wf`, a lifetime live in the BC view is not
    hidden. -/
theorem LftCtx.not_hidden_of_toBC_live {Γ : LftCtx} {α : Lifetime}
    (hwf : Γ.hidden ∩ Γ.frozen = ∅ ∧
      ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Γ.constraints → a ∉ Γ.hidden ∧ b ∉ Γ.hidden)
    (h : BC.LftLive Γ.toBC α) : α ∉ Γ.hidden := by
  simp only [BC.LftLive, LftCtx.toBC, bcLftCtxRecord] at h
  split at h
  · exact (Finset.mem_sdiff.mp h).2
  · rename_i hn
    exfalso
    apply hn
    refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Γ.frozenLive hx, fun hh => ?_⟩, fun c hc => ?_⟩
    · have hmem : x ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hh, hx⟩
      rw [hwf.1] at hmem
      exact Finset.notMem_empty x hmem
    · obtain ⟨a, b⟩ := c
      have hab := hwf.2 a b hc
      exact ⟨Finset.mem_sdiff.mpr ⟨(Γ.liveValid _ hc).1, hab.1⟩,
        Finset.mem_sdiff.mpr ⟨(Γ.liveValid _ hc).2, hab.2⟩⟩

/-- Adding a constraint between live lifetimes preserves the simulation
    invariant: it only adds orderings and never kills a lifetime. -/
theorem Env.SimInvariant.addConstraint {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩ hα hβ) [] Ω := by
  let Γ' := Γ.addConstraint ⟨α, β⟩ hα hβ
  have hctx : BC.Ctx.Le Γ Γ' :=
    BC.Ctx.Le.addConstraint ⟨α, β⟩ (LftCtx.live_of_toBC_live hα) (LftCtx.live_of_toBC_live hβ)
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
        simpa [Γ', BC.LftCtx.frozenOnly, LftCtx.addConstraint, BC.LftCtx.addConstraint,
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
          (by simpa [Γ', LftCtx.addConstraint, BC.LftCtx.addConstraint, BC.LftLive] using hlive)
  have hhidWf : Env.HiddenWf Γ' Ω := by
    have h := hinv.core.hiddenWf
    simp only [Env.consAnonList_nil] at h
    refine h.ctx ⟨h.1.1, h.1.2.1, ?_⟩ rfl
    intro a b hc
    simp only [Γ', LftCtx.addConstraint, BC.LftCtx.addConstraint, Finset.mem_insert] at hc
    rcases hc with hc | hc
    · cases hc
      exact ⟨LftCtx.not_hidden_of_toBC_live (Γ := Γ) h.1.2 hα,
        LftCtx.not_hidden_of_toBC_live (Γ := Γ) h.1.2 hβ⟩
    · exact h.1.2.2 a b hc
  exact hinv.mono hctx (fun _ hγ => hγ) subset_rfl hDeadBack hlive
    (fun hlookup => by
      exact BC.Value.AllFrozen.mono (Γ := Γ) (Γ' := Γ') (fun _ hγ => hγ)
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => by
      obtain ⟨τ, hlookup, hforget⟩ :=
        hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
      exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩) hhidWf

private theorem reorganization_addConstraint_sim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩ hα hβ) Ω' ∧
      Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩ hα hβ) [] Ω' ∧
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

/-- The lifetimes `lifetimes_nl` of the bindings of a BC environment. Proof-only. -/
def bcEnvLifetimes (Ω : BC.Env) : Finset Lifetime :=
  Ω.bindings.foldr (fun p acc => p.2.lifetimes ∪ acc) ∅

theorem mem_bcEnvLifetimes {Ω : BC.Env} {p : String × BC.Value} (hp : p ∈ Ω.bindings)
    {x : Lifetime} (hx : x ∈ p.2.lifetimes) : x ∈ bcEnvLifetimes Ω := by
  unfold bcEnvLifetimes
  generalize Ω.bindings = ps at hp
  induction ps with
  | nil => exact absurd hp List.not_mem_nil
  | cons q qs ih =>
      simp only [List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.mp hp with hpq | hqs
      · subst hpq
        exact Or.inl hx
      · exact Or.inr (ih hqs)

/-- A lifetime renaming fixing `lifetimes_nl` of every binding only changes the layout
    annotations: the renamed environment is a subtype of the original one, in any context. -/
private theorem envSubtype_substLifetimes_layout {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {ρ : Lifetime → Lifetime} {Ω : BC.Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (hw' : ∀ p ∈ (Ω.substLifetimes ρ).bindings, p.2.WellFormedL D Δ)
    (hc' : ∀ p ∈ (Ω.substLifetimes ρ).bindings, p.2.Closed)
    (hfix : ∀ p ∈ Ω.bindings, ∀ x ∈ p.2.lifetimes, ρ x = x) :
    BC.EnvSubtype D Δ Γ (Ω.substLifetimes ρ) Ω := by
  unfold BC.EnvSubtype BC.Env.substLifetimes at *
  generalize Ω.bindings = ps at *
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hw hc hw' hc' hfix ⊢
      refine .cons ⟨rfl, ?_⟩ (ih hw.2 hc.2 hw'.2 hc'.2 hfix.2)
      have he : BC.Value.LayoutEquivalent D p.2 (p.2.substLifetimes ρ) := by
        rw [BC.Value.substLifetimes_eq_mapOpt]
        exact BC.Value.layoutEquivalent_mapOptLifetimes hD rfl p.2 hw.1 hc.1
          (fun x hx => by simp [hfix.1 x hx])
      exact (he.subtypeRecCS hD .regular Δ Γ ∅ hc.1 hc'.1 hw.1 hw'.1).2

/-- Under the simulation invariant, the bindings of the BC view have valid lifetimes in
    the LLBCα context. -/
private theorem Env.SimInvariant.toBCWithSymbols_allValid {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols ν).bindings, BC.Value.AllValidLifetimes Γ.toLftCtx p.2 := by
  have hw := hinv.core.wellFormedAndLive
  simp only [Env.consAnonList_nil] at hw
  intro p hp
  simp only [Env.toBCWithSymbols, Env.toBC, BC.Env.substSymbols] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact (allValidLifetimes_substSymbols ν _ _).mpr
        (toBC_allLive ((hw.bindingsWf _ hmem).weak hw.declsWf) (hw.allLive _ hmem) rfl)

/-- **Renaming lifetimes invisible to BC.** An injective `ρ` that fixes every visible
    live lifetime of `Γ` and the lifetimes `lifetimes_nl` of the BC view of `Ω` is
    realized by Reorg-SubstLifetimes followed by a Reorg-Subtype step restoring the
    layout annotations of the BC view (layout-equivalent types are subtypes of each
    other). Neither BC view changes; the hidden set becomes `ρ(Γ.hidden)`. -/
theorem reorganization_renameInvisible_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ν : SymbolId → SymbolId} (hD : D.WellFormed) (hν : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {ρ : Equiv.Perm Lifetime}
    (hfixΓ : ∀ x ∈ Γ.live, x ∉ Γ.hidden → ρ x = x)
    (hfixΩ : ∀ p ∈ (Ω.toBCWithSymbols ν).bindings, ∀ x ∈ p.2.lifetimes, ρ x = x) :
    ∃ (Ω' : Env) (ν' : SymbolId → SymbolId),
      Reorg D Δ Γ Ω (LftCtx.substLifetimes ρ Γ) Ω' ∧
      Env.SimInvariant D Δ (LftCtx.substLifetimes ρ Γ) [] Ω' ∧
      (LftCtx.substLifetimes ρ Γ).toBC = Γ.toBC ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = Ω.toBCWithSymbols ν := by
  have hctx := hinv.hiddenCtxWf
  have hfixF : ∀ x ∈ Γ.frozen, ρ x = x := by
    intro x hx
    refine hfixΓ x (Γ.frozenLive hx) (fun hh => ?_)
    have hm : x ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hh, hx⟩
    rw [hctx.2.1] at hm
    exact Finset.notMem_empty x hm
  obtain ⟨Ω₁, hr₁, hi₁, he₁⟩ := reorganization_substLifetimes_sim ρ ρ.injective hfixF hinv
  have hΓ₁ : (LftCtx.substLifetimes ρ Γ).toBC = Γ.toBC := by
    rw [hctx.toBC_substLifetimes ρ.injective]
    refine BC.LftCtx.substLifetimes_eq_self ρ fun x hx => ?_
    have hl := (hctx.toBC_live_iff).mp (BC.LftCtx.lifetimes_sub_live _ x hx)
    exact hfixΓ x hl.1 hl.2
  have hΩ₁ : Ω₁.toBCWithSymbols ν = (Ω.toBCWithSymbols ν).substLifetimes ρ := by
    simp only [Env.toBCWithSymbols, he₁]
    exact env_symbols_lifetimes_commute ν ρ Ω.toBC
  have hw₀ := hinv.core.wellFormedAndLive
  have hw₁ := hi₁.core.wellFormedAndLive
  simp only [Env.consAnonList_nil] at hw₀ hw₁
  have hsub : BC.EnvSubtype D Δ.toBC (LftCtx.substLifetimes ρ Γ).toLftCtx
      (Ω₁.toBCWithSymbols ν) (Ω.toBCWithSymbols ν) := by
    rw [hΩ₁]
    have hw' := bindings_toBCWithSymbols_wellFormed hw₁ ν
    have hc' := bindings_toBCWithSymbols_closed hw₁ ν
    rw [hΩ₁] at hw' hc'
    exact envSubtype_substLifetimes_layout hD (bindings_toBCWithSymbols_wellFormed hw₀ ν)
      (bindings_toBCWithSymbols_closed hw₀ ν) hw' hc' hfixΩ
  have hallBC : BC.Env.AllValidLifetimes (LftCtx.substLifetimes ρ Γ).toBC
      (Ω.toBCWithSymbols ν) := by
    intro p hp
    have hv := hctx.allValid_toBC (hinv.toBCWithSymbols_allValid ν p hp)
      (hinv.toBC_avoids ν p hp)
    rw [← hΓ₁] at hv
    exact hv
  obtain ⟨Ω₂, hr₂, hi₂, ν', hν', he₂⟩ :=
    reorganization_subtype_simWithSymbols hν hi₁ hsub (hi₁.hiddenCtxWf.envAllValid hallBC)
      (hi₁.hiddenCtxWf.envAvoids_of_allValid hallBC) hD
  exact ⟨Ω₂, ν', hr₁.trans hr₂, hi₂, hΓ₁, hν', he₂⟩

/-- **Renaming a hidden lifetime away.** A hidden lifetime `γ` is swapped with a
    lifetime fresh for `Γ`, for the BC view of `Ω` and for `T`
    (`reorganization_renameInvisible_sim`); the BC views are unchanged and no lifetime of
    `T` becomes hidden. When `γ` is not hidden, nothing is done. -/
theorem reorganization_hideAway_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ν : SymbolId → SymbolId} (hD : D.WellFormed) (hν : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (γ : Lifetime) (T : Finset Lifetime) :
    ∃ (Γ' : LftCtx) (Ω' : Env) (ν' : SymbolId → SymbolId),
      Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Γ'.toBC = Γ.toBC ∧ Γ'.sealed = false ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = Ω.toBCWithSymbols ν ∧
      γ ∉ Γ'.hidden ∧ ∀ x ∈ T, x ∉ Γ.hidden → x ∉ Γ'.hidden := by
  by_cases hγ : γ ∈ Γ.hidden
  · have hctx := hinv.hiddenCtxWf
    obtain ⟨γ', hγ'⟩ := Infinite.exists_notMem_finset
      (Γ.live ∪ bcEnvLifetimes (Ω.toBCWithSymbols ν) ∪ T)
    simp only [Finset.mem_union, not_or] at hγ'
    obtain ⟨⟨hγ'l, hγ'Ω⟩, hγ'T⟩ := hγ'
    have hγ'h : γ' ∉ Γ.hidden := fun h => hγ'l (hctx.1 h)
    have hne : γ' ≠ γ := fun h => hγ'h (h ▸ hγ)
    have hswap : ∀ x, x ≠ γ → x ≠ γ' → Equiv.swap γ γ' x = x :=
      fun x h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
    have hmem : ∀ x, x ∈ Γ.hidden.image (Equiv.swap γ γ') ↔ Equiv.swap γ γ' x ∈ Γ.hidden := by
      intro x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rwa [Equiv.swap_apply_self]
      · intro hx
        exact Finset.mem_image.mpr ⟨_, hx, Equiv.swap_apply_self _ _ _⟩
    obtain ⟨Ω', ν', hr, hi, hΓ', hν', he⟩ :=
      reorganization_renameInvisible_sim hD hν hinv (ρ := Equiv.swap γ γ')
        (fun x hx hxh => hswap x (fun h => hxh (h ▸ hγ)) (fun h => hγ'l (h ▸ hx)))
        (fun p hp x hx => hswap x (fun h => hinv.toBC_avoids ν p hp γ hγ (h ▸ hx))
          (fun h => hγ'Ω (h ▸ mem_bcEnvLifetimes hp hx)))
    refine ⟨_, Ω', ν', hr, hi, hΓ', rfl, hν', he, ?_, ?_⟩
    · change γ ∉ Γ.hidden.image (Equiv.swap γ γ')
      rw [hmem, Equiv.swap_apply_left]
      exact hγ'h
    · intro x hx hxh
      change x ∉ Γ.hidden.image (Equiv.swap γ γ')
      rw [hmem]
      by_cases hxγ : x = γ
      · subst hxγ
        rw [Equiv.swap_apply_left]
        exact hγ'h
      · rw [hswap x hxγ (fun h => hγ'T (h ▸ hx))]
        exact hxh
  · exact ⟨Γ, Ω, ν, .refl, hinv, rfl, hseal, hν, rfl, hγ, fun _ _ h => h⟩

/-- **Renaming a finite set of hidden lifetimes away** (`reorganization_hideAway_sim`
    for each member of `S`): afterwards no lifetime of `S` is hidden, and both BC views are
    unchanged. This clears the names BC picks fresh for `toBC(Γ)` only (Reorg-FreshLifetime,
    Reorg-Subtype-Exists' `Β`, Eval-Match-Adt's `γ⃗_k`). -/
theorem reorganization_hideAwaySet_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ν : SymbolId → SymbolId} (hD : D.WellFormed) (hν : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (S : Finset Lifetime) :
    ∃ (Γ' : LftCtx) (Ω' : Env) (ν' : SymbolId → SymbolId),
      Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Γ'.toBC = Γ.toBC ∧ Γ'.sealed = false ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = Ω.toBCWithSymbols ν ∧
      ∀ x ∈ S, x ∉ Γ'.hidden := by
  induction S using Finset.induction_on generalizing Γ Ω ν with
  | empty =>
      exact ⟨Γ, Ω, ν, .refl, hinv, rfl, hseal, hν, rfl, fun _ hx => absurd hx (by simp)⟩
  | @insert a S haS ih =>
      obtain ⟨Γ₁, Ω₁, ν₁, hr₁, hi₁, hΓ₁, hs₁, hν₁, he₁, hS₁⟩ := ih hν hinv hseal
      obtain ⟨Γ₂, Ω₂, ν₂, hr₂, hi₂, hΓ₂, hs₂, hν₂, he₂, ha₂, hT₂⟩ :=
        reorganization_hideAway_sim hD hν₁ hi₁ hs₁ a S
      refine ⟨Γ₂, Ω₂, ν₂, hr₁.trans hr₂, hi₂, hΓ₂.trans hΓ₁, hs₂, hν₂, he₂.trans he₁, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact ha₂
      · exact hT₂ x hxS (hS₁ x hxS)

/-- One BC reorganization step, simulated in LLBCα. The BC step runs in the BC
    view `toBC(Γ)` of `Γ`; the LLBCα reorganization reaches a context whose BC view
    is the BC result context. -/
theorem reorganization_step_sim {Δ : TyVarCtx} {Γ : LftCtx} {Γ'_r : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolId → SymbolId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (hbc : BC.DirectReorg D Δ.toBC Γ.toBC (Ω.toBCWithSymbols σ) Γ'_r Ω_r')
    (hD : D.WellFormed) :
    ∃ (Γ' : LftCtx) (Ω' : Env),
      Γ'.toBC = Γ'_r ∧ Γ'.sealed = false ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
        Ω'.toBCWithSymbols σ' = Ω_r') := by
  have hctx := hinv.hiddenCtxWf
  have havoid := hinv.toBC_avoids σ
  cases hbc with
  | freshSymbolic hfresh hplace hwrite hΓ =>
      subst hΓ
      obtain ⟨hplace, -⟩ := hctx.envAccess hplace havoid (CapaAvoids.of_ne_deref (by simp))
      exact ⟨Γ, freshSymbolic_simWithSymbols hinv hinjective hplace hfresh hwrite |>.imp
        fun _ h => ⟨rfl, hseal, h⟩⟩
  | addIfThenElseTrue hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      obtain ⟨hflag, -⟩ := hctx.envAccess hflag havoid (CapaAvoids.of_ne_deref (by simp))
      obtain ⟨hplace, hτH⟩ := hctx.envAccess hplace havoid (CapaAvoids.of_ne_deref (by simp))
      have hΩH := bcEnvWrite_avoids hwrite havoid
        (BCAvoids.ifThenElse hτH (hctx.avoids_of_allValid hlive))
      exact ⟨Γ, addIfThenElse_simWithSymbols hinjective true hinv
        hflag hplace hcompat (hctx.allValid hlive) hwf hwrite hΩH |>.imp
          fun _ h => ⟨rfl, hseal, h⟩⟩
  | addIfThenElseFalse hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      obtain ⟨hflag, -⟩ := hctx.envAccess hflag havoid (CapaAvoids.of_ne_deref (by simp))
      obtain ⟨hplace, hτH⟩ := hctx.envAccess hplace havoid (CapaAvoids.of_ne_deref (by simp))
      have hΩH := bcEnvWrite_avoids hwrite havoid
        (BCAvoids.ifThenElse (hctx.avoids_of_allValid hlive) hτH)
      exact ⟨Γ, addIfThenElse_simWithSymbols hinjective false hinv
        hflag hplace hcompat (hctx.allValid hlive) hwf hwrite hΩH |>.imp
          fun _ h => ⟨rfl, hseal, h⟩⟩
  | subtype hΓ hsub hall =>
      subst hΓ
      have hsub' := hctx.envSubtype hD hsub
        (hinv.core.wellFormedAndLive.toBCWithSymbols_wellFormedL σ) havoid
        (hctx.envAvoids_of_allValid hall)
      exact ⟨Γ, reorganization_subtype_simWithSymbols hinjective hinv hsub'
        (hctx.envAllValid hall) (hctx.envAvoids_of_allValid hall) hD
          |>.imp fun _ h => ⟨rfl, hseal, h⟩⟩
  | subtypeExists hΑ hΑfrozen hcons hΒ hC hΓ₁ hsub hall hΓ =>
      -- TODO(selfref): O8 simulate BC Reorg-Subtype-Exists in `toBC(Γ)` (fold of `Α`, reveal of fresh `Β` with the lower bounds `𝒞`): the hidden lifetimes clashing with `Β` can be renamed away (`reorganization_hideAwaySet_sim`); missing are (1) the fold/unfold reflection (O4) of BC's `ExtEnvSubtype` step, which also determines the hidden lists to rename onto `Β` by LLBCα Reorg-SubstLifetimes, and (2) `Env.SimInvariant` after LLBCα Reorg-Subtype-Exists, whose result context `{live = Γ.live, hidden = (Γ.hidden ∖ Β) ∪ Α, …}` has BC view `{live = (toBC(Γ).live ∖ Α) ∪ Β, …}`: `hidden_wf` is `Env.HiddenWf.subtypeExists`; missing is the transport of `Value.WellFormed` of the unchanged bindings to that context (hidden set not growing; new constraints `𝒞` on `Β`).
      sorry
  | equiv hle hge hΩ =>
      subst hΩ
      have hH : ∀ x ∈ Γ.hidden, x ∉ Γ'_r.live :=
        fun x hx hl => hctx.not_hidden (hge.1 x hl) hx
      let Γ' : LftCtx := LftCtx.ofBCHidden Γ'_r Γ.hidden
      have hctx' : Γ'.HiddenCtxWf := LftCtx.ofBCHidden_hiddenCtxWf hH
      have hto' : Γ'.toBC = Γ'_r := LftCtx.ofBCHidden_toBC hH
      have hle' : Γ.Le Γ' := LftCtx.le_of_toBC_le hctx hctx' rfl (hto' ▸ hle)
      have hge' : Γ'.Le Γ := LftCtx.le_of_toBC_le hctx' hctx rfl (hto' ▸ hge)
      obtain ⟨Ω', hr, hi, he⟩ :=
        reorganization_equiv_sim (Γ' := Γ') hinv hle' hge' hctx'.2.2
      exact ⟨Γ', Ω', hto', rfl, hr, hi, σ, hinjective, congrArg (BC.Env.substSymbols σ) he⟩
  | @freshLifetime α hfresh hΓ hΩ =>
      subst hΓ
      subst hΩ
      /- BC's `α` is fresh for `toBC(Γ)` only and may be hidden in `Γ`: rename it away
         first, keeping both BC views. -/
      obtain ⟨Γ₁, Ω₁, ν₁, hr₁, hi₁, hΓ₁, -, hν₁, he₁, hαh, -⟩ :=
        reorganization_hideAway_sim hD hinjective hinv hseal α ∅
      have hctx₁ := hi₁.hiddenCtxWf
      rw [← hΓ₁] at hfresh
      have hfresh' : Γ₁.fresh α := by
        refine ⟨fun hl => ?_, fun hf => ?_, fun c hc => ?_⟩
        · exact hfresh.1 (hctx₁.toBC_live_iff.mpr ⟨hl, hαh⟩)
        · exact hfresh.2.1 (by rw [hctx₁.toBC_frozen]; exact hf)
        · exact hfresh.2.2 c (by rw [hctx₁.toBC_constraints]; exact hc)
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_freshLifetime_sim hi₁ hfresh'
      exact ⟨_, Ω', by rw [hctx₁.toBC_addLive hαh, hΓ₁], rfl, hr₁.trans hr, hi, ν₁, hν₁,
        (congrArg (BC.Env.substSymbols ν₁) he).trans he₁⟩
  | @addConstraint α β hα hβ hΓ hΩ =>
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_addConstraint_sim hinv hα hβ
      refine ⟨_, Ω', ?_, rfl, hr, hi, σ, hinjective, congrArg (BC.Env.substSymbols σ) he⟩
      rw [hΓ]
      exact hctx.toBC_addConstraint _ hα hβ
  | @collapseLifetimes σ_l α β hσ heq hfrz hfix hΓ hΩ =>
      subst hΓ
      subst hΩ
      /- One of `α`, `β` may be hidden in `Γ` (dead in `toBC(Γ)`): rename both away
         first, keeping both BC views. -/
      obtain ⟨Γ₁, Ω₁, ν₁, hr₁, hi₁, hΓ₁, hs₁, hν₁, he₁, hαh₁, -⟩ :=
        reorganization_hideAway_sim hD hinjective hinv hseal α ∅
      obtain ⟨Γ₂, Ω₂, ν₂, hr₂, hi₂, hΓ₂, -, hν₂, he₂, hβh, hT₂⟩ :=
        reorganization_hideAway_sim hD hν₁ hi₁ hs₁ β {α}
      have hαh : α ∉ Γ₂.hidden := hT₂ α (Finset.mem_singleton_self α) hαh₁
      have hctx₂ := hi₂.hiddenCtxWf
      have hΓ₂₀ : Γ₂.toBC = Γ.toBC := hΓ₂.trans hΓ₁
      rw [← hΓ₂₀] at heq hfrz ⊢
      have havα : BC.LftAvoids Γ₂.hidden (some α) := by
        intro z hz he; cases he; exact hαh hz
      have havβ : BC.LftAvoids Γ₂.hidden (some β) := by
        intro z hz he; cases he; exact hβh hz
      have heq' : BC.LftEq Γ₂.toLftCtx (some α) (some β) :=
        ⟨hctx₂.lftLe heq.1 havα, hctx₂.lftLe heq.2 havβ⟩
      have hfrz' : α ∉ Γ₂.frozen := by rw [← hctx₂.toBC_frozen]; exact hfrz
      have hfixH : ∀ x ∈ Γ₂.hidden, σ_l x = x :=
        fun x hx => hfix x (fun he => hαh (he ▸ hx))
      have hpres : ∀ x ∈ Γ₂.live, σ_l x ∈ Γ₂.hidden.image σ_l → x ∈ Γ₂.hidden := by
        intro x _ hm
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
        rw [hfixH y hy] at hyx
        by_cases hxα : x = α
        · subst hxα
          rw [hσ] at hyx
          exact absurd (hyx ▸ hy) hβh
        · rw [hfix x hxα] at hyx
          exact hyx ▸ hy
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_collapseLifetimes_sim
        hσ heq' hfrz' hfix hi₂
      refine ⟨_, Ω', hctx₂.toBC_substLifetimes_of hpres, rfl, hr₁.trans (hr₂.trans hr), hi,
        ν₂, hν₂, ?_⟩
      rw [← he₁, ← he₂]
      exact (congrArg (BC.Env.substSymbols ν₂) he).trans (env_symbols_lifetimes_commute _ _ _)
  | substLifetimes hinjLft hfixes hΓ hΩ =>
      subst hΓ
      subst hΩ
      have hfixes' : ∀ α ∈ Γ.frozen, _ := fun α hα => hfixes α (by rw [hctx.toBC_frozen]; exact hα)
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_substLifetimes_sim _ hinjLft hfixes' hinv
      exact ⟨_, Ω', hctx.toBC_substLifetimes hinjLft, rfl, hr, hi, σ, hinjective,
        (congrArg (BC.Env.substSymbols σ) he).trans (env_symbols_lifetimes_commute _ _ _)⟩
  | @endLifetimes Alpha hgroup hall hend hΓ =>
      subst hΓ
      /- BC ends `Α` in `toBC(Γ)`; LLBCα ends `Α ∖ hidden(Γ)`: the hidden lifetimes are
         dead in `toBC(Γ)` and unconstrained, so they kill nothing there. -/
      have hctx' := hctx.killSet Alpha
      have hH := hctx.killSet_hidden Alpha
      have hto := hctx.toBC_killSet Alpha
      have hdisj : (Alpha \ Γ.hidden) ∩ Γ.hidden = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp Finset.sdiff_disjoint
      rw [← hto] at hall hend
      have havoid' : BCEnvAvoids (Γ.killSet (Alpha \ Γ.hidden)).hidden
          (Ω.toBCWithSymbols σ) := by
        rw [hH]; exact havoid
      have hall' := hctx'.endable hD hall
        (hinv.core.wellFormedAndLive.toBCWithSymbols_wellFormedL σ) havoid'
      have hend' := hctx'.envEndLifetimes hend havoid'
      obtain ⟨Ω', hr, hi, σ', hσ', he⟩ := reorganization_endLifetimes_simWithSymbols
        hinjective hinv (hctx.noOutliveFrozen hgroup) hdisj hall' hend' hD
      exact ⟨Γ.killSet (Alpha \ Γ.hidden), Ω', hto, rfl, hr, hi, σ', hσ', he⟩

/-- Closure threads the selected namespace from each actual reorganization
step into the next; it does not require an identity output image. -/
private theorem reorganization_with_symbols {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Γ'_r : BC.LftCtx} {Ω : Env} {ν : SymbolId → SymbolId} {Ω_r' : BC.Env}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (hbc : BC.Reorg D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) Γ'_r Ω_r') :
    ∃ (Γ' : LftCtx) (Ω' : Env) (ν' : SymbolId → SymbolId), Γ'.toBC = Γ'_r ∧ Γ'.sealed = false ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = Ω_r' := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen
        (fun a b : BC.LftCtx × BC.Env => BC.DirectReorg D Δ.toBC a.1 a.2 b.1 b.2) a b →
      ∀ {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}, Γ.toBC = a.1 → Γ.sealed = false →
        Function.Injective ν →
        Env.SimInvariant D Δ Γ [] Ω → Ω.toBCWithSymbols ν = a.2 →
        ∃ (Γ' : LftCtx) (Ω' : Env) (ν' : SymbolId → SymbolId), Γ'.toBC = b.1 ∧
          Γ'.sealed = false ∧
          Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
          Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = b.2 := by
    intro a b hr
    induction hr using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Γ Ω ν hΓ hsl hi hs he
        exact ⟨Γ, Ω, ν, hΓ, hsl, Reorg.refl, hs, hi, he⟩
    | single hr =>
        intro Γ Ω ν hΓ hsl hi hs he
        rw [← he, ← hΓ] at hr
        obtain ⟨Γ', Ω', hΓ', hsl', hr', hs', ν', hi', he'⟩ :=
          reorganization_step_sim hi hs hsl hr hD
        exact ⟨Γ', Ω', ν', hΓ', hsl', hr', hs', hi', he'⟩
    | trans h₀ h₁ ih₀ ih₁ =>
        intro Γ Ω ν hΓ hsl hi hs he
        obtain ⟨Γ₁, Ω₁, ν₁, hΓ₁, hsl₁, hr₁, hs₁, hi₁, he₁⟩ := ih₀ hΓ hsl hi hs he
        obtain ⟨Γ₂, Ω₂, ν₂, hΓ₂, hsl₂, hr₂, hs₂, hi₂, he₂⟩ := ih₁ hΓ₁ hsl₁ hi₁ hs₁ he₁
        exact ⟨Γ₂, Ω₂, ν₂, hΓ₂, hsl₂, Reorg.trans hr₁ hr₂, hs₂, hi₂, he₂⟩
  exact key hbc rfl hseal hinj hinv rfl

/-- Reorganization closure with arbitrary injective input and output namespaces. -/
alias reorganization_steps_simWithSymbols := reorganization_with_symbols

/-- Raw input erasure specializes the namespace closure at the identity;
the output retains the injective namespace selected by the actual steps. -/
theorem reorganization_steps_sim {Δ : TyVarCtx} {Γ : LftCtx} {Γ'_r : BC.LftCtx}
    {Ω : Env} {Ω_r Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (hto : Ω.toBC = Ω_r)
    (hbc : BC.Reorg D Δ.toBC Γ.toBC Ω_r Γ'_r Ω_r')
    (hD : D.WellFormed) :
    ∃ (Γ' : LftCtx) (Ω' : Env),
      Γ'.toBC = Γ'_r ∧ Γ'.sealed = false ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ ν : SymbolId → SymbolId, Function.Injective ν ∧
        Ω'.toBCWithSymbols ν = Ω_r') := by
  have hbcId : BC.Reorg D Δ.toBC Γ.toBC (Ω.toBCWithSymbols id) Γ'_r Ω_r' := by
    simpa only [Env.toBCWithSymbols_id, hto] using hbc
  obtain ⟨Γ', Ω', ν, hΓ', hsl, hr, hi, hn, he⟩ :=
    reorganization_steps_simWithSymbols hD Function.injective_id hinv hseal hbcId
  exact ⟨Γ', Ω', hΓ', hsl, hr, hi, ν, hn, he⟩

end BorrowCheck.LLBCA

end
