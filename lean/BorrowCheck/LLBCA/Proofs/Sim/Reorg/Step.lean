module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditionalConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.BC.Proofs.SymbolsEnding
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransportEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExistsUnfold
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExistsFold
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Symbols
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTwist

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

/-! ### Reorg-Subtype-Exists -/

/-- The unfold stage relates compatible types as soon as one end is well formed. -/
theorem SpineUnfolds.extCompat {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {R : Finset Lifetime} {τ u : BC.Value} (h : SpineUnfolds D R τ u) :
    BC.ExtCompat D Δ τ u := by
  induction h with
  | refl hu =>
      subst hu
      exact .of_compat (.refl rfl)
  | box h₀ h₁ _ ih =>
      subst h₀ h₁
      exact BC.ExtCompat.box ih
  | mutBorrow h₀ h₁ _ ih =>
      subst h₀ h₁
      exact BC.ExtCompat.mutBorrow (.of_compat (.refl rfl)) ih
  | mutLoan h₀ h₁ _ ih =>
      subst h₀ h₁
      exact (BC.ExtCompat.mutLoanDeadLeft ih).trans hD
        (BC.ExtCompat.mutLoanRight (.of_compat (.refl rfl)))
  | resLoan h₀ h₁ _ ih =>
      subst h₀ h₁
      exact BC.ExtCompat.resLoan hD (.of_compat (.refl rfl)) ih (.of_compat (.refl rfl))
  | ifThenElse h₀ h₁ _ _ ih₀ ih₁ =>
      subst h₀ h₁
      exact BC.ExtCompat.ifThenElse ih₀ ih₁
  | tuple h₀ h₁ hlen _ _ _ ih =>
      subst h₀ h₁
      exact BC.ExtCompat.tuple hlen fun i hi => ih i hi
  | cons h₀ h₁ hlen _ _ _ ih =>
      subst h₀ h₁
      exact BC.ExtCompat.cons rfl (fun _ _ => .refl rfl) hlen fun k hk => ih k hk
  | adtStruct h₀ h₁ hd hlenα hone _ _ _ hτf hlenυ _ _ _ ih =>
      subst h₀ h₁ hτf
      exact BC.ExtCompat.adtStruct hD hd hlenα hone rfl (fun _ _ => .refl rfl) hlenυ
        fun k hk hk' => ih k hk hk'

/-- The unfold stage preserves the well-formedness of the bindings. -/
theorem EnvUnfolds.wellFormedV {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx} :
    ∀ {R : Finset Lifetime} {Ω Ωu : BC.Env}, EnvUnfolds D R Ω Ωu →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) → ∀ q ∈ Ωu.bindings, q.2.WellFormedV D Δ
  | _, ⟨[]⟩, ⟨[]⟩, _, _ => by simp
  | _, ⟨(x, τ) :: Ω⟩, ⟨(x', u) :: Ωu⟩, h, hw => by
      simp only [EnvUnfolds] at h
      obtain ⟨-, R₁, R₂, -, -, -, hτ, hrest⟩ := h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hτ.extCompat hD).fwd hD (hw _ List.mem_cons_self)
      · exact EnvUnfolds.wellFormedV hD hrest (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          q hq
  | _, ⟨[]⟩, ⟨_ :: _⟩, h, _ => by simp [EnvUnfolds] at h
  | _, ⟨_ :: _⟩, ⟨[]⟩, h, _ => by simp [EnvUnfolds] at h

/-- Reorg-FreshLifetime for each member of a finite set of lifetimes not live in `Γ`. -/
private theorem reorganization_freshSet_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (V : Finset Lifetime) (hV : ∀ x ∈ V, x ∉ Γ.live) :
    ∃ (Γ' : LftCtx) (Ω' : Env), Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω' = Ω ∧ Γ'.live = Γ.live ∪ V ∧ Γ'.frozen = Γ.frozen ∧
      Γ'.constraints = Γ.constraints ∧ Γ'.hidden = Γ.hidden ∧ Γ'.sealed = false := by
  induction V using Finset.induction_on with
  | empty => exact ⟨Γ, Ω, .refl, hinv, rfl, by simp, rfl, rfl, rfl, hseal⟩
  | @insert a V haV ih =>
      obtain ⟨Γ₁, Ω₁, hr₁, hi₁, he₁, hl₁, hf₁, hc₁, hh₁, -⟩ :=
        ih fun x hx => hV x (Finset.mem_insert_of_mem hx)
      have haΓ : a ∉ Γ.live := hV a (Finset.mem_insert_self a V)
      have hal : a ∉ Γ₁.live := by
        rw [hl₁, Finset.mem_union]
        rintro (h | h)
        · exact haΓ h
        · exact haV h
      have hfresh : Γ₁.fresh a := by
        refine ⟨hal, fun hf => hal (Γ₁.frozenLive hf), fun c hc => ⟨?_, ?_⟩⟩
        · intro he
          exact hal (he ▸ (Γ₁.liveValid c hc).1)
        · intro he
          exact hal (he ▸ (Γ₁.liveValid c hc).2)
      subst he₁
      refine ⟨Γ₁.addLive a, Ω₁, hr₁.trans (Reorg.single (DirectReorg.freshLifetime hfresh rfl rfl)),
        Env.SimInvariant.addLive hfresh hi₁, rfl, ?_, hf₁, hc₁, hh₁, rfl⟩
      change insert a Γ₁.live = Γ.live ∪ insert a V
      rw [hl₁]
      ext x
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto

/-- Reorg-AddConstraint for each member of a finite set of constraints between lifetimes
    live in `toBC(Γ)`. -/
private theorem reorganization_addConstraintSet_sim {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (C : Finset BC.LftConstraint) (hC : ∀ c ∈ C, BC.LftLive Γ.toBC c.shorter ∧ BC.LftLive Γ.toBC c.longer) :
    ∃ (Γ' : LftCtx) (Ω' : Env), Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω' = Ω ∧ Γ'.live = Γ.live ∧ Γ'.frozen = Γ.frozen ∧
      Γ'.constraints = Γ.constraints ∪ C ∧ Γ'.hidden = Γ.hidden ∧ Γ'.sealed = false := by
  induction C using Finset.induction_on with
  | empty => exact ⟨Γ, Ω, .refl, hinv, rfl, rfl, rfl, by simp, rfl, hseal⟩
  | @insert c C hcC ih =>
      obtain ⟨Γ₁, Ω₁, hr₁, hi₁, he₁, hl₁, hf₁, hc₁, hh₁, -⟩ :=
        ih fun x hx => hC x (Finset.mem_insert_of_mem hx)
      have hlive : ∀ x, BC.LftLive Γ.toBC x → BC.LftLive Γ₁.toBC x := by
        intro x hx
        rw [hinv.hiddenCtxWf.toBC_live_iff] at hx
        rw [hi₁.hiddenCtxWf.toBC_live_iff, hl₁, hh₁]
        exact hx
      obtain ⟨a, b⟩ := c
      have hab := hC _ (Finset.mem_insert_self _ C)
      subst he₁
      refine ⟨_, Ω₁, hr₁.trans (Reorg.single (DirectReorg.addConstraint (hlive _ hab.1)
        (hlive _ hab.2) rfl rfl)), hi₁.addConstraint (hlive _ hab.1) (hlive _ hab.2), rfl, hl₁,
        hf₁, ?_, hh₁, rfl⟩
      change insert _ Γ₁.constraints = Γ.constraints ∪ insert _ C
      rw [hc₁]
      ext x
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto

namespace Call

/-- A lifetime renaming fixing `lifetimes_nl` of every binding is a layout equivalence. -/
theorem bcEnv_layout_substLifetimes {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {σ : Lifetime → Lifetime} {Ω : BC.Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ ∧ p.2.Closed)
    (hfix : ∀ p ∈ Ω.bindings, ∀ x ∈ p.2.lifetimes, σ x = x) :
    BC.Env.LayoutEquivalent D Ω (Ω.substLifetimes σ) := by
  unfold BC.Env.LayoutEquivalent BC.Env.substLifetimes
  generalize Ω.bindings = ps at hw hfix ⊢
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hw hfix
      obtain ⟨x, τ⟩ := p
      refine .cons ⟨rfl, ?_⟩ (ih hw.2 hfix.2)
      show BC.Value.LayoutEquivalent D τ (τ.substLifetimes σ)
      rw [BC.Value.substLifetimes_eq_mapOpt]
      exact BC.Value.layoutEquivalent_mapOptLifetimes hD rfl τ hw.1.1 hw.1.2
        (fun y hy => by simp [hfix.1 y hy])

end Call

/-- **Residual of the simulation of Reorg-Subtype-Exists.** A BC Reorg-Subtype-Exists step
    in `toBC(Γ)`, on the BC view of `Ω` without symbol renaming, reached by LLBCα, framed: the
    newly hidden lifetimes are taken in the infinite pool `P`, the outer frames are transported
    and the frozen payloads of the type variables are kept. Used only by the negative branches
    of `reorganization_subtypeExists_core` and of its framed caller-level counterpart, i.e. for
    the steps outside the covered case. -/
theorem reorganization_subtypeExists_residual {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Γ'_r : BC.LftCtx} {Ω_r' : BC.Env} (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (P : Set Lifetime) (hP : P.Infinite)
    (hbc : BC.DirectReorg D Δ.toBC Γ.toBC Ω.toBC Γ'_r Ω_r') :
    ∃ (Γ' : LftCtx) (Ω' : Env), Γ'.toBC = Γ'_r ∧ Γ'.sealed = false ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBC = Ω_r' ∧
      (∀ x ∈ Γ'.hidden, x ∈ Γ.hidden ∨ x ∈ P) ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ Γ₀ : LftCtx, Γ₀.frozen ⊆ Γ.frozen →
        (∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀) →
        ∀ b ∈ Ω'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀ := by
  -- TODO(selfref): O8 residual of BC Reorg-Subtype-Exists hiding `Α` / revealing `Β` (route R2, `reports/report-reveal.md` Checkpoints 25–30); `reorganization_subtypeExists_core` proves every step whose factorization (`BC.ExtEnvSubtype.factor`) can be chosen with (a) its unfold nodes on plain LLBCα paths (`BindingsPlainUnfolds`), (b) its forget nodes neither hiding nor revealing (`EnvFolds … false`), (c) its fold nodes, after the plain stage, on plain LLBCα paths (`BindingsPlainFolds`). Missing: (1) forgets that hide (ExtSubtype-Bot, -MutableLoan-Right, -ReservedLoan-Activate whose ExtForgettable kill-step folds with lifetimes of `Α`): no LLBCα counterpart under the current rules, widening Forgettable-MutableBorrow / -ReservedLoan breaks the forgettability stored by `Value.WellFormed` and `Env.AnonDroppable` (Checkpoints 22 §4, 23, 24), an owner decision; (2) unfold and fold positions outside plain paths (Checkpoint 26 §2): under hidden loans (`shrLoan false`, `mutLoan false`, `resLoan false`), inside stored BC types (dead borrows' currents, `latest(τ_f, τ⃗)`), in `ifThenElse` values (the type branch would go through Subtype-Ghost, `Subtype.ifThenElse_ghost`), and unfolds nested under an unfold node; (3) the dead borrow below a live shared loan (`/Users/sonho/Projects/borrow-check3/reports/dbsl-design.md`): not met by the covered route, which ends no borrow before the fold since `Env.SimInvariant` does not carry `Env.CurFrameInitsKept`, so it arises only if (1) or (2) is closed through Reorg-EndDeadBorrow. (4) in a callee (`runtime_subtypeExists_framed`), a hidden lifetime of the saved caller environment listed by no outer frame: the renaming `σ⁻¹` of the unfold stage may move it (a caller's hidden loan whose borrow sits in an unfolded callee ADT), which breaks the heads clause of `FrameTransport` (`reports/report-reveal.md` Checkpoint 35). Cyclic loans and borrows (Reorg-EndDeadReservedLoan does not apply to them) stay with design G (#19).
  sorry

/-- **Reorg-Subtype-Exists, the covered case** (route R2). BC's step factors
    (`BC.ExtEnvSubtype.factor`) into unfolds at binders of `Β`, plain subtyping in `Γ₁.ctx` and
    folds at binders of `Α`. When the unfolds lie on plain LLBCα paths, the forget nodes neither
    hide nor reveal, the folds lie on plain LLBCα paths after the plain stage, and every hidden
    lifetime of the avoided set `K` is listed by an outer frame, LLBCα runs: the unfold stage
    (`EnvPlainUnfolds.sim`, `unfoldStage_rename`), Reorg-FreshLifetime for the members of `Β` no
    unfold node reveals, Reorg-AddConstraint for `𝒞`, one Reorg-Subtype step for the plain stage
    and the forgets (`EnvFolds.preForget`), Reorg-Equiv dropping the reflexive constraints on `Α`,
    one Reorg-Subtype-Exists step hiding `Α` (`foldStage_sim`), Reorg-SubstLifetimes renaming the
    hidden `Α` into the pool `P` away from `K`, and one Reorg-Subtype step re-annotating the
    bottoms that mention `Α`. The run only rewrites the current frame, up to the two renamings,
    which fix every lifetime of an environment fixed on `K` (the saved caller environment of a
    callee). The other steps go to `reorganization_subtypeExists_residual`. -/
theorem reorganization_subtypeExists_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Α Β : Finset Lifetime} {C : Finset BC.LftConstraint} {Γ₁ : BC.ExtLftCtx}
    {Γ'' : BC.LftCtx} {Ω'₀ : BC.Env}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (hΒh : ∀ x ∈ Β, x ∉ Γ.hidden)
    (P : Set Lifetime) (hP : P.Infinite) (K : Finset Lifetime)
    (hΒK : ∀ x ∈ Β, x ∉ K) (hΑK : ∀ x ∈ Α, x ∉ K)
    (hΑ : Α ⊆ Γ.toBC.live) (hΑfrozen : Α ∩ Γ.toBC.frozen = ∅)
    (hcons : ∀ c ∈ Γ.toBC.constraints, c.shorter ≠ c.longer → c.shorter ∉ Α ∧ c.longer ∉ Α)
    (hΒ : Β ∩ Γ.toBC.lifetimes = ∅)
    (hC : (↑C : Set BC.LftConstraint) ⊆
      {c | ∃ «λ» ∈ Γ.toBC.live \ Α, ∃ β ∈ Β, c = ⟨«λ», β⟩})
    (hl₁ : Γ₁.ctx.live = Γ.toBC.live ∪ Β) (hf₁ : Γ₁.ctx.frozen = Γ.toBC.frozen)
    (hc₁ : Γ₁.ctx.constraints = Γ.toBC.constraints ∪ C)
    (hl'' : Γ''.live = (Γ.toBC.live \ Α) ∪ Β) (hf'' : Γ''.frozen = Γ.toBC.frozen)
    (hc'' : Γ''.constraints =
      Γ.toBC.constraints.filter (fun c => c.shorter ∉ Α ∧ c.longer ∉ Α) ∪ C)
    (hall : BC.Env.AllValidLifetimes Γ'' Ω'₀)
    (hbc : BC.DirectReorg D Δ.toBC Γ.toBC Ω.toBC Γ'' Ω'₀) :
    ∃ (Γ' : LftCtx) (Ω' : Env), Γ'.toBC = Γ'' ∧ Γ'.sealed = false ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBC = Ω'₀ ∧
      (∀ x ∈ Γ'.hidden, x ∈ Γ.hidden ∨ x ∈ P) ∧
      Call.FrameStep (K ∪ Γ.frozen) Ω Ω' ∧
      ∀ Γ₀ : LftCtx, Γ₀.frozen ⊆ Γ.frozen →
        (∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀) →
        ∀ b ∈ Ω'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀ := by
  classical
  have hctx := hinv.hiddenCtxWf
  have hwfΩ := hinv.core.wellFormedAndLive
  rw [Env.consAnonList_nil] at hwfΩ
  by_cases hcov : (∃ Ωu Ωp : BC.Env, EnvUnfolds D Β Ω.toBC Ωu ∧
      BindingsPlainUnfolds D Β Ω.curFrame.bindings Ωu.bindings ∧
      BC.EnvSubtype D Δ.toBC Γ₁.ctx Ωu Ωp ∧ EnvFolds .strict D Δ.toBC Γ₁.ctx false Α Ωp Ω'₀) ∧
      ∀ x ∈ Γ.hidden, x ∈ K → ∃ b ∈ Ω.outFrames.bindings, x ∈ b.2.hiddenLists
  swap
  · obtain ⟨Γ', Ω', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
      reorganization_subtypeExists_residual hD hinv hseal P hP hbc
    exact ⟨Γ', Ω', h₁, h₂, h₃, h₄, h₅, h₆, .of_transport h₇, h₈⟩
  obtain ⟨⟨Ωu, Ωp, hU, hPU, hPs, hF⟩, hKH⟩ := hcov
  -- the unfold stage
  have hΒlive : ∀ γ ∈ Β, γ ∉ Γ.live := by
    intro γ hγ hl
    have hv : γ ∈ Γ.toBC.live := by
      rw [hctx.toBC_live]
      exact Finset.mem_sdiff.mpr ⟨hl, hΒh γ hγ⟩
    have hm : γ ∈ Β ∩ Γ.toBC.lifetimes := Finset.mem_inter.mpr ⟨hγ,
      by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hv)⟩
    rw [hΒ] at hm
    exact Finset.notMem_empty γ hm
  obtain ⟨S, Ω₂, σl, hr₂, hi₂, hlay₂, hS, hsupp, hsymm, hvk₂, hof₂⟩ :=
    EnvPlainUnfolds.sim hD hPU hinv hseal hΒlive
  obtain ⟨Ω₃, hΩ₃, hr₃, hi₃, hlay₃, hlive₃, hfrz₃, hcons₃⟩ :=
    unfoldStage_rename hi₂ hctx hS hΒlive hsupp hlay₂
  set Γ₃ := LftCtx.substLifetimes σl.symm (Γ.revealSet S) with hΓ₃
  have hctx₃ := hi₃.hiddenCtxWf
  -- the members of `Β` that no unfold node reveals
  have hΒ'live : ∀ x ∈ Β \ S.image σl.symm, x ∉ Γ₃.live := by
    intro x hx hl
    obtain ⟨hxΒ, hxS⟩ := Finset.mem_sdiff.mp hx
    change x ∈ Γ.live.image σl.symm at hl
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hl
    have hz' : z = σl x := by
      rw [← hzx]
      simp
    subst hz'
    by_cases hfix : σl x = x
    · exact hΒlive x hxΒ (hfix ▸ hz)
    · have hmoved : σl (σl x) ≠ σl x := fun h => hfix (σl.injective h)
      by_cases hR : σl x ∈ Β
      · exact hΒlive _ hR hz
      · by_cases hSm : σl x ∈ S
        · exact hxS (Finset.mem_image.mpr ⟨σl x, hSm, by simp⟩)
        · exact hmoved (hsupp _ hR hSm)
  obtain ⟨Γ₄, Ω₄, hr₄, hi₄, he₄, hl₄, hf₄, hc₄, hh₄, hs₄⟩ :=
    reorganization_freshSet_sim hi₃ rfl (Β \ S.image σl.symm) hΒ'live
  have hctx₄ := hi₄.hiddenCtxWf
  have hlive₄ : Γ₄.toBC.live = Γ.toBC.live ∪ Β := by
    have h₃ := hlive₃
    rw [hctx₃.toBC_live] at h₃
    rw [hctx₄.toBC_live, hl₄, hh₄]
    ext x
    have hSΒ : x ∈ S.image σl.symm → x ∈ Β := by
      intro hm
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
      exact hsymm z hz
    have hx₃ := congrArg (x ∈ ·) h₃
    simp only [eq_iff_iff, Finset.mem_sdiff, Finset.mem_union] at hx₃
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hl | ⟨hxΒ, -⟩, hh⟩
      · rcases hx₃.mp ⟨hl, hh⟩ with h | h
        · exact Or.inl h
        · exact Or.inr (hSΒ h)
      · exact Or.inr hxΒ
    · rintro (h | h)
      · have := hx₃.mpr (Or.inl h)
        exact ⟨Or.inl this.1, this.2⟩
      · by_cases hm : x ∈ S.image σl.symm
        · have := hx₃.mpr (Or.inr hm)
          exact ⟨Or.inl this.1, this.2⟩
        · exact ⟨Or.inr ⟨h, hm⟩, fun hh => hΒ'live x (Finset.mem_sdiff.mpr ⟨h, hm⟩)
            (hctx₃.1 hh)⟩
  have hfrozen₄ : Γ₄.toBC.frozen = Γ.toBC.frozen := by
    rw [hctx₄.toBC_frozen, hf₄, ← hctx₃.toBC_frozen, hfrz₃]
  have hcons₄ : Γ₄.toBC.constraints = Γ.toBC.constraints := by
    rw [hctx₄.toBC_constraints, hc₄, ← hctx₃.toBC_constraints, hcons₃]
  -- the constraints `𝒞`
  have hCl : ∀ c ∈ C, BC.LftLive Γ₄.toBC c.shorter ∧ BC.LftLive Γ₄.toBC c.longer := by
    intro c hc
    obtain ⟨«λ», hlam, β, hβ, rfl⟩ := hC (Finset.mem_coe.mpr hc)
    refine ⟨?_, ?_⟩
    · change «λ» ∈ Γ₄.toBC.live
      rw [hlive₄]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hlam).1
    · change β ∈ Γ₄.toBC.live
      rw [hlive₄]
      exact Finset.mem_union_right _ hβ
  obtain ⟨Γ₅, Ω₅, hr₅, hi₅, he₅, hl₅, hf₅, hc₅, hh₅, hs₅⟩ :=
    reorganization_addConstraintSet_sim hi₄ hs₄ C hCl
  have hctx₅ := hi₅.hiddenCtxWf
  have hΓ₅ : Γ₅.toBC = Γ₁.ctx := by
    apply bcLftCtx_ext
    · rw [hl₁, ← hlive₄, hctx₅.toBC_live, hctx₄.toBC_live, hl₅, hh₅]
    · rw [hf₁, ← hfrozen₄, hctx₅.toBC_frozen, hctx₄.toBC_frozen, hf₅]
    · rw [hc₁, ← hcons₄, hctx₅.toBC_constraints, hctx₄.toBC_constraints, hc₅]
  have hΩ₅' : Ω₅ = Ω₃ := he₅.trans he₄
  have hΩ₅ : Ω₅.toBC = Ω₃.toBC := by rw [hΩ₅']
  -- the plain stage, with the forgets of the fold stage moved in
  have hwΩ : ∀ p ∈ Ω.toBC.bindings, p.2.WellFormedV D Δ.toBC := fun p hp =>
    (hwfΩ.toBC_wellFormedL p hp).toV (hwfΩ.toBC_closed p hp)
  have hwfΩ₅ := hi₅.core.wellFormedAndLive
  rw [Env.consAnonList_nil] at hwfΩ₅
  have hwΩ₅ : ∀ p ∈ Ω₅.toBC.bindings, p.2.WellFormedV D Δ.toBC := fun p hp =>
    (hwfΩ₅.toBC_wellFormedL p hp).toV (hwfΩ₅.toBC_closed p hp)
  have hwu := EnvUnfolds.wellFormedV hD hU hwΩ
  obtain ⟨Ω'', hPF, hCF⟩ := EnvFolds.preForget hF
  have hsubu : BC.EnvSubtype D Δ.toBC Γ₁.ctx Ωu Ω'' := hPs.trans hPF
  have hlay : BC.Env.LayoutEquivalent D Ω₅.toBC Ωu := by
    rw [hΩ₅]
    exact hlay₃.symm
  have hsub₅ : BC.EnvSubtype D Δ.toBC Γ₅.toBC Ω₅.toBC Ω'' := by
    rw [hΓ₅]
    exact hlay.subtype_leftV hD hwΩ₅ hwu hsubu
  have hΑ₅ : ∀ γ ∈ Α, BC.LftLive Γ₅.toBC γ := by
    intro γ hγ
    change γ ∈ Γ₅.toBC.live
    rw [hΓ₅, hl₁]
    exact Finset.mem_union_left _ (hΑ hγ)
  have hall₅ : BC.Env.AllValidLifetimes Γ₅.toBC Ω'₀ := by
    intro p hp
    refine BC.Value.AllValidLifetimes.monoLive (fun x hx => ?_) (hall p hp)
    change x ∈ Γ₅.toBC.live
    change x ∈ Γ''.live at hx
    rw [hΓ₅, hl₁]
    rw [hl''] at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1
    · exact Finset.mem_union_right _ h
  have hvalid'' : BC.Env.AllValidLifetimes Γ₅.toBC Ω'' := hCF.allValid hD hΑ₅ hall₅
  have hsub₅' := hctx₅.envSubtype hD hsub₅
    (fun p hp => ⟨hwfΩ₅.toBC_wellFormedL p hp, hwfΩ₅.toBC_closed p hp⟩)
    (by simpa using hi₅.toBC_avoids id) (hctx₅.envAvoids_of_allValid hvalid'')
  obtain ⟨out₆, -, hsub₆, hi₆, he₆⟩ := Env.exists_retargeted_subtype_withCurFrame hi₅ hsub₅'
    (hctx₅.envAllValid hvalid'') (hctx₅.envAvoids_of_allValid hvalid'') hD
  set Ω₆ := Ω₅.withCurFrame out₆ with hΩ₆
  have hr₆ : Reorg D Δ Γ₅ Ω₅ Γ₅ Ω₆ :=
    .single (.subtype rfl hsub₆ hi₆.core.wellFormedAndLive.allLive)
  have hof₆ : Ω₆.outFrames = Ω₅.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω₅ out₆)
  -- the fold stage
  by_cases hfold : BindingsPlainFolds D Α Ω₆.curFrame.bindings Ω'₀.bindings
  swap
  · obtain ⟨Γ', Ω', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
      reorganization_subtypeExists_residual hD hinv hseal P hP hbc
    exact ⟨Γ', Ω', h₁, h₂, h₃, h₄, h₅, h₆, .of_transport h₇, h₈⟩
  -- drop the reflexive constraints on `Α` (Reorg-Equiv), then fold
  have hc₅' : Γ₅.constraints = Γ.toBC.constraints ∪ C := by
    rw [← hctx₅.toBC_constraints, hΓ₅, hc₁]
  have hCΑ : ∀ c ∈ C, c.shorter ∉ Α ∧ c.longer ∉ Α := by
    intro c hc
    obtain ⟨«λ», hlam, β, hβ, rfl⟩ := hC (Finset.mem_coe.mpr hc)
    refine ⟨(Finset.mem_sdiff.mp hlam).2, fun hβΑ => ?_⟩
    have hm : β ∈ Β ∩ Γ.toBC.lifetimes := Finset.mem_inter.mpr ⟨hβ,
      by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl (hΑ hβΑ))⟩
    rw [hΒ] at hm
    exact Finset.notMem_empty β hm
  have hrefl : ∀ c ∈ Γ₅.constraints, ¬ (c.shorter ∉ Α ∧ c.longer ∉ Α) →
      c.shorter = c.longer := by
    intro c hc hne
    rw [hc₅'] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · by_contra h
      exact hne (hcons c hc h)
    · exact absurd (hCΑ c hc) hne
  set Γ₇ := Γ₅.dropConstraints Α with hΓ₇
  have hle₇ : Γ₅.Le Γ₇ := by
    refine ⟨⟨fun _ h => h, fun _ h => h, fun a b hab => ?_⟩, rfl⟩
    induction hab with
    | refl h => exact .refl h
    | @assum x y hc =>
        by_cases hk : (⟨x, y⟩ : BC.LftConstraint).shorter ∉ Α ∧
            (⟨x, y⟩ : BC.LftConstraint).longer ∉ Α
        · exact .assum (Finset.mem_filter.mpr ⟨hc, hk⟩)
        · have := hrefl _ hc hk
          exact .refl (congrArg some this)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd =>
        refine .deadLe ?_
        cases hd with
        | mem h => exact .mem h
        | empty => exact .empty
  have hge₇ : Γ₇.Le Γ₅ := by
    refine ⟨⟨fun _ h => h, fun _ h => h, fun a b hab => ?_⟩, rfl⟩
    induction hab with
    | refl h => exact .refl h
    | assum hc => exact .assum (Finset.mem_filter.mp hc).1
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd =>
        refine .deadLe ?_
        cases hd with
        | mem h => exact .mem h
        | empty => exact .empty
  have hcons₇ : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Γ₇.constraints →
      a ∉ Γ₇.hidden ∧ b ∉ Γ₇.hidden :=
    fun a b hab => hctx₅.2.2 a b (Finset.mem_filter.mp hab).1
  have hi₇ : Env.SimInvariant D Δ Γ₇ [] Ω₆ := Env.SimInvariant.equiv hle₇ hge₇ hcons₇ hi₆
  have hctx₇ := hi₇.hiddenCtxWf
  have hlive₇ : Γ₇.toBC.live = Γ.toBC.live ∪ Β := by
    rw [hctx₇.toBC_live, ← hl₁, ← hΓ₅, hctx₅.toBC_live]
    rfl
  have hΑ₇ : Α ⊆ Γ₇.toBC.live := by
    rw [hlive₇]
    exact fun x hx => Finset.mem_union_left _ (hΑ hx)
  have hfrozen₇ : Γ₇.frozen = Γ.toBC.frozen := by
    rw [← hf₁, ← hΓ₅, hctx₅.toBC_frozen]
    rfl
  have hΑfrozen₇ : Α ∩ Γ₇.frozen = ∅ := by
    rw [hfrozen₇]
    exact hΑfrozen
  have hconsΑ₇ : ∀ c ∈ Γ₇.constraints, c.shorter ∉ Α ∧ c.longer ∉ Α :=
    fun c hc => (Finset.mem_filter.mp hc).2
  have hΓf : (Γ₇.hideSet Α).toBC = Γ'' := by
    have hwf : (Γ₇.hideSet Α).HiddenCtxWf := by
      refine ⟨fun x hx => ?_, Finset.eq_empty_of_forall_notMem fun x hx => ?_,
        fun a b hab => ?_⟩
      · rcases Finset.mem_union.mp hx with h | h
        · exact hctx₇.1 h
        · exact (hctx₇.toBC_live_iff.mp (hΑ₇ h)).1
      · obtain ⟨hxh, hxf⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp hxh with h | h
        · have hm : x ∈ Γ₇.hidden ∩ Γ₇.frozen := Finset.mem_inter.mpr ⟨h, hxf⟩
          rw [hctx₇.2.1] at hm
          exact Finset.notMem_empty x hm
        · have hm : x ∈ Α ∩ Γ₇.frozen := Finset.mem_inter.mpr ⟨h, hxf⟩
          rw [hΑfrozen₇] at hm
          exact Finset.notMem_empty x hm
      · have h₁ := hcons₇ a b hab
        have h₂ := hconsΑ₇ _ hab
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases Finset.mem_union.mp h with h | h
          · exact h₁.1 h
          · exact h₂.1 h
        · rcases Finset.mem_union.mp h with h | h
          · exact h₁.2 h
          · exact h₂.2 h
    apply bcLftCtx_ext
    · rw [hwf.toBC_live, hl'']
      change Γ₇.live \ (Γ₇.hidden ∪ Α) = _
      have h₇ := hlive₇
      rw [hctx₇.toBC_live] at h₇
      ext x
      have hx₇ := congrArg (x ∈ ·) h₇
      simp only [eq_iff_iff, Finset.mem_sdiff, Finset.mem_union] at hx₇
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      constructor
      · rintro ⟨hl, hh, hxΑ⟩
        rcases hx₇.mp ⟨hl, hh⟩ with h | h
        · exact Or.inl ⟨h, hxΑ⟩
        · exact Or.inr h
      · rintro (⟨h, hxΑ⟩ | h)
        · obtain ⟨hl, hh⟩ := hx₇.mpr (Or.inl h)
          exact ⟨hl, hh, hxΑ⟩
        · have hxΑ : x ∉ Α := by
            intro hxΑ
            have hm : x ∈ Β ∩ Γ.toBC.lifetimes := Finset.mem_inter.mpr ⟨h,
              by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl (hΑ hxΑ))⟩
            rw [hΒ] at hm
            exact Finset.notMem_empty x hm
          obtain ⟨hl, hh⟩ := hx₇.mpr (Or.inr h)
          exact ⟨hl, hh, hxΑ⟩
    · rw [hwf.toBC_frozen, hf'']
      exact hfrozen₇
    · rw [hwf.toBC_constraints, hc'']
      change Γ₅.constraints.filter _ = _
      rw [hc₅', Finset.filter_union, Finset.filter_true_of_mem hCΑ]
  obtain ⟨Ω_f, hr_f, hi_f, he_f, hvk_f, hof_f⟩ :=
    foldStage_sim hD hi₇ rfl hΑ₇ hΑfrozen₇ hconsΑ₇ hfold (hΓf ▸ hall)
  set Γf := Γ₇.hideSet Α with hΓfdef
  have hctxf : Γf.HiddenCtxWf := hi_f.hiddenCtxWf
  have hΑ₇l : ∀ x ∈ Α, x ∈ Γ₇.live ∧ x ∉ Γ₇.hidden := by
    intro x hx
    have h := hΑ₇ hx
    rw [hctx₇.toBC_live, Finset.mem_sdiff] at h
    exact h
  have hΑfr : ∀ x ∈ Α, x ∉ Γ₇.frozen := by
    intro x hx hf
    have hm : x ∈ Α ∩ Γ₇.frozen := Finset.mem_inter.mpr ⟨hx, hf⟩
    rw [hΑfrozen₇] at hm
    exact Finset.notMem_empty x hm
  -- the pool stage: a copy `A'` of `Α` in `P`, away from `K`
  obtain ⟨A', hA'P, hA'card, hA'F⟩ : ∃ A' : Finset Lifetime, (↑A' : Set Lifetime) ⊆ P ∧
      A'.card = Α.card ∧ Disjoint A' (Γ₇.live ∪ K ∪ Α ∪ Γ''.live) := by
    obtain ⟨t, ht, hc⟩ :=
      (hP.sdiff (Γ₇.live ∪ K ∪ Α ∪ Γ''.live).finite_toSet).exists_subset_card_eq Α.card
    exact ⟨t, fun x hx => (ht hx).1, hc, Finset.disjoint_left.mpr fun x hx hm => (ht hx).2 hm⟩
  have hA' : ∀ x ∈ A', x ∉ Γ₇.live ∧ x ∉ K ∧ x ∉ Α ∧ x ∉ Γ''.live := by
    intro x hx
    have h := Finset.disjoint_left.mp hA'F hx
    simp only [Finset.mem_union, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  set ρ : Equiv.Perm Lifetime := BC.Lifetime.swapList Α.toList A'.toList with hρ
  have hρfix : ∀ x, x ∉ Α → x ∉ A' → ρ x = x := fun x h₁ h₂ =>
    BC.Lifetime.swapList_fix (fun h => h₁ (Finset.mem_toList.mp h))
      (fun h => h₂ (Finset.mem_toList.mp h))
  have hρΑ : ∀ x ∈ Α, ρ x ∈ A' := by
    intro x hx
    have hmap := BC.Lifetime.swapList_map (Finset.nodup_toList Α) (Finset.nodup_toList A')
      (fun β hβ hβ' => (hA' β (Finset.mem_toList.mp hβ')).2.2.1 (Finset.mem_toList.mp hβ))
      (by simp only [Finset.length_toList, hA'card])
    have hm : ρ x ∈ Α.toList.map ρ := List.mem_map_of_mem (Finset.mem_toList.mpr hx)
    rw [hmap] at hm
    exact Finset.mem_toList.mp hm
  have hρfrozen : ∀ x ∈ Γ₇.frozen, ρ x = x := fun x hx =>
    hρfix x (fun h => hΑfr x h hx) (fun h => (hA' x h).1 (Γ₇.frozenLive hx))
  have hρhidden : ∀ x ∈ Γ₇.hidden, ρ x = x := fun x hx =>
    hρfix x (fun h => (hΑ₇l x h).2 hx) (fun h => (hA' x h).1 (hctx₇.1 hx))
  have hρK : ∀ x ∈ K, ρ x = x := fun x hx =>
    hρfix x (fun h => hΑK x h hx) (fun h => (hA' x h).2.1 hx)
  have hρHF : ∀ x ∈ Γ₇.hiddenFrozen.frozen, ρ x = x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hρfrozen x h
    · exact hρhidden x h
  have hρlive'' : ∀ x ∈ Γ''.live, ρ x = x := by
    intro x hx
    refine hρfix x (fun hxΑ => ?_) (fun h => (hA' x h).2.2.2 hx)
    rw [hl''] at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp h).2 hxΑ
    · have hm : x ∈ Β ∩ Γ.toBC.lifetimes := Finset.mem_inter.mpr ⟨h,
        by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl (hΑ hxΑ))⟩
      rw [hΒ] at hm
      exact Finset.notMem_empty x hm
  have hρfrozen'' : ∀ x ∈ Γ''.frozen, ρ x = x := by
    intro x hx
    apply hρfrozen
    rw [hfrozen₇, ← hf'']
    exact hx
  -- Reorg-SubstLifetimes `ρ`
  have hρfrozenf : ∀ x ∈ Γf.frozen, ρ x = x := hρfrozen
  have hr_g : Reorg D Δ Γf Ω_f (LftCtx.substLifetimes ρ Γf) (Ω_f.substLifetimes ρ) :=
    Reorg.single (DirectReorg.substLifetimes ρ.injective hρfrozenf rfl rfl)
  have hi_g := hi_f.substLifetimes ρ (LftSubstCompat.of_injective ρ.injective) hρfrozenf
    (fun _ _ h _ => ρ.injective h)
  set Γg := LftCtx.substLifetimes ρ Γf with hΓgdef
  set Ω_g := Ω_f.substLifetimes ρ with hΩgdef
  have hctxg : Γg.HiddenCtxWf := hi_g.hiddenCtxWf
  have hΓg : Γg.toBC = Γ'' := by
    rw [hctxf.toBC_substLifetimes ρ.injective, hΓf]
    apply bcLftCtx_ext
    · change Γ''.live.image ρ = Γ''.live
      conv_rhs => rw [← Finset.image_id (s := Γ''.live)]
      exact Finset.image_congr (fun z hz => hρlive'' z hz)
    · change Γ''.frozen.image ρ = Γ''.frozen
      conv_rhs => rw [← Finset.image_id (s := Γ''.frozen)]
      exact Finset.image_congr (fun z hz => hρfrozen'' z hz)
    · change Γ''.constraints.image (BC.LftConstraint.substLifetimes ρ) = Γ''.constraints
      conv_rhs => rw [← Finset.image_id (s := Γ''.constraints)]
      refine Finset.image_congr (fun c hc => ?_)
      have hv := Γ''.liveValid c hc
      simp only [BC.LftConstraint.substLifetimes, hρlive'' _ hv.1, hρlive'' _ hv.2, id_eq]
  -- Reorg-Subtype re-annotating the bottoms
  have hwff := hi_f.core.wellFormedAndLive
  rw [Env.consAnonList_nil] at hwff
  have hwfg := hi_g.core.wellFormedAndLive
  rw [Env.consAnonList_nil] at hwfg
  have hwf₀ : ∀ p ∈ Ω'₀.bindings, p.2.WellFormedL D Δ.toBC ∧ p.2.Closed := by
    rw [← he_f]
    exact fun p hp => ⟨hwff.toBC_wellFormedL p hp, hwff.toBC_closed p hp⟩
  have hfix₀ : ∀ p ∈ Ω'₀.bindings, ∀ x ∈ p.2.lifetimes, ρ x = x := fun p hp x hx =>
    hρlive'' x (BC.Value.AllValidLifetimes.live_of_mem _ (hall p hp) hx)
  have hlayg : BC.Env.LayoutEquivalent D Ω_g.toBC Ω'₀ := by
    rw [hΩgdef, Env.toBC_substLifetimes, he_f]
    exact (Call.bcEnv_layout_substLifetimes hD hwf₀ hfix₀).symm
  have hwg : ∀ p ∈ Ω_g.toBC.bindings, p.2.WellFormedV D Δ.toBC := fun p hp =>
    (hwfg.toBC_wellFormedL p hp).toV (hwfg.toBC_closed p hp)
  have hw₀ : ∀ p ∈ Ω'₀.bindings, p.2.WellFormedV D Δ.toBC := fun p hp =>
    (hwf₀ p hp).1.toV (hwf₀ p hp).2
  have hrefl₀ : BC.EnvSubtype D Δ.toBC Γg.toBC Ω'₀ Ω'₀ :=
    List.forall₂_same.mpr fun _ _ => ⟨rfl, BC.SubtypeM.refl rfl⟩
  have hsubg : BC.EnvSubtype D Δ.toBC Γg.toBC Ω_g.toBC Ω'₀ :=
    hlayg.subtype_leftV hD hwg hw₀ hrefl₀
  have hallg : BC.Env.AllValidLifetimes Γg.toBC Ω'₀ := by
    rw [hΓg]
    exact hall
  have hsubg' := hctxg.envSubtype hD hsubg
    (fun p hp => ⟨hwfg.toBC_wellFormedL p hp, hwfg.toBC_closed p hp⟩)
    (by simpa using hi_g.toBC_avoids id) (hctxg.envAvoids_of_allValid hallg)
  obtain ⟨out_h, -, hsub_h, hi_h, he_h⟩ := Env.exists_retargeted_subtype_withCurFrame hi_g
    hsubg' (hctxg.envAllValid hallg) (hctxg.envAvoids_of_allValid hallg) hD
  set Ω_h := Ω_g.withCurFrame out_h with hΩh
  have hr_h : Reorg D Δ Γg Ω_g Γg Ω_h :=
    .single (.subtype rfl hsub_h hi_h.core.wellFormedAndLive.allLive)
  have hof_h : Ω_h.outFrames = Ω_g.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω_g out_h)
  -- the renaming `σ⁻¹` of the unfold stage
  have hσfix : ∀ z, z ∉ Β → z ∉ S → σl.symm z = z := fun z h₁ h₂ =>
    (Equiv.symm_apply_eq σl).mpr (hsupp z h₁ h₂).symm
  have hhid₂ : Env.HiddenWf (Γ.revealSet S) Ω₂ := by
    simpa only [Env.consAnonList_nil] using hi₂.core.hiddenWf
  have hσHF : ∀ α ∈ (Γ.revealSet S).hiddenFrozen.frozen, σl.symm α = α := by
    intro α ha
    rcases Finset.mem_union.mp ha with h | h
    · change α ∈ Γ.frozen at h
      refine hσfix α (fun hΒ' => hΒlive α hΒ' (Γ.frozenLive h)) (fun hSα => ?_)
      have hm : α ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hS hSα, h⟩
      rw [hctx.2.1] at hm
      exact Finset.notMem_empty α hm
    · change α ∈ Γ.hidden \ S at h
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp h
      exact hσfix α (fun hΒ' => hΒlive α hΒ' (hctx.1 h₁)) h₂
  have hσK : ∀ a ∈ K, σl.symm a = a := by
    intro a ha
    refine hσfix a (fun h => hΒK a h ha) (fun hSa => ?_)
    obtain ⟨b, hb, hab⟩ := hKH a (hS hSa) ha
    rw [← hof₂] at hb
    have hsub : a ∈ Γ.hidden \ S :=
      hhid₂.hiddenLists_subset_of_mem (Env.mem_bindings_of_mem_outFrames hb) hab
    exact (Finset.mem_sdiff.mp hsub).2 hSa
  -- the framing
  have hframe : Call.FrameStep (K ∪ Γ.frozen) Ω Ω_h := by
    refine ⟨σl.symm.trans ρ, fun a ha => ?_, ?_⟩
    · rcases Finset.mem_union.mp ha with ha | ha
      · simp only [Equiv.trans_apply, hσK a ha, hρK a ha]
      · have h₁ : σl.symm a = a := hσHF a (Finset.mem_union_left _ ha)
        have h₂ : a ∈ Γ₇.frozen := by
          rw [hfrozen₇, hctx.toBC_frozen]
          exact ha
        simp only [Equiv.trans_apply, h₁, hρfrozen a h₂]
    · have h₃₆ : Ω₆.outFrames = Ω₃.outFrames := by rw [hof₆, hΩ₅']
      have hg : Ω_h.outFrames = (Ω.substLifetimes (σl.symm.trans ρ)).outFrames := by
        rw [hof_h, hΩgdef, Call.rename_outFrames, Call.rename_outFrames, hof_f, h₃₆, hΩ₃,
          Call.rename_outFrames, hof₂, Call.Env.substLifetimes_comp, Equiv.coe_trans]
      rw [hg]
      exact .refl _
  have hhid_out : ∀ x ∈ Γg.hidden, x ∈ Γ.hidden ∨ x ∈ P := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy | hy
    · rw [hρhidden y hy]
      have hy₃ : y ∈ Γ₃.hidden := by
        rw [← hh₄, ← hh₅]
        exact hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy₃
      have hz' : z ∈ Γ.hidden \ S := hz
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hz'
      rw [hσfix z (fun h => hΒlive z h (hctx.1 h₁)) h₂]
      exact Or.inl h₁
    · exact Or.inr (hA'P (hρΑ y hy))
  have hvars : ∀ Γ₀ : LftCtx, Γ₀.frozen ⊆ Γ.frozen →
      (∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀) →
      ∀ b ∈ Ω_h.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀ := by
    intro Γ₀ hΓ₀ hv
    have v₃ := Call.rename_env_var_frozen (σ := σl.symm)
      (fun α ha => hσHF α (Finset.mem_union_left _ (hΓ₀ ha))) (hvk₂ Γ₀ hv)
    rw [← hΩ₃, ← hΩ₅'] at v₃
    have v_f := hvk_f Γ₀ (Call.envSubtype_preserves_var_frozen hsub₆ v₃)
    have v_g := Call.rename_env_var_frozen (σ := ρ) (fun α ha => hρfrozen α (by
      rw [hfrozen₇, hctx.toBC_frozen]
      exact hΓ₀ ha)) v_f
    exact Call.envSubtype_preserves_var_frozen hsub_h v_g
  refine ⟨Γg, Ω_h, hΓg, rfl, ?_, hi_h, he_h, hhid_out, hframe, hvars⟩
  exact hr₂.trans (hr₃.trans (hr₄.trans (hr₅.trans (hr₆.trans
    ((Reorg.single (DirectReorg.equiv hle₇ hge₇ rfl)).trans (hr_f.trans (hr_g.trans hr_h)))))))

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
  | @subtypeExists Α Β C Γ₁ Γ'' hΑ hΑfrozen hend hcons hΒ hC hΓ₁ hsub hΓ'' hall hΓ =>
      by_cases hΑΒ : Α = ∅ ∧ Β = ∅
      · /- Hiding and revealing nothing: `𝒞 = ∅`, both contexts are `toBC(Γ)` and the
           step is a Reorg-Subtype step. -/
        obtain ⟨rfl, rfl⟩ := hΑΒ
        have hCe : C = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
          obtain ⟨_, _, β, hβ, _⟩ := hC (Finset.mem_coe.mpr hc)
          exact Finset.notMem_empty β hβ
        subst hCe
        have hctx₁ : Γ₁.ctx = Γ.toBC := by
          rw [hΓ₁]
          exact BC.LftCtx.ext (by simp) rfl (by simp)
        have hΓ''e : Γ'' = Γ.toBC := by
          rw [hΓ'']
          exact BC.LftCtx.ext (by simp) rfl (by simp)
        rw [hΓ''e] at hall
        rw [hΓ, hΓ''e]
        have hsubBC := hsub.erase (by rw [hΓ₁]) (by rw [hΓ₁])
        rw [hctx₁] at hsubBC
        have hsub' := hctx.envSubtype hD hsubBC
          (hinv.core.wellFormedAndLive.toBCWithSymbols_wellFormedL σ) havoid
          (hctx.envAvoids_of_allValid hall)
        exact ⟨Γ, reorganization_subtype_simWithSymbols hinjective hinv hsub'
          (hctx.envAllValid hall) (hctx.envAvoids_of_allValid hall) hD
            |>.imp fun _ h => ⟨rfl, hseal, h⟩⟩
      /- Rename the hidden lifetimes that BC picks fresh in `Β` away, and work on the BC view
         without symbol renaming. -/
      obtain ⟨Γa, Ωa, νa, hra, hia, hΓa, hsa, hνa, hea, hΒa⟩ :=
        reorganization_hideAwaySet_sim hD hinjective hinv hseal Β
      obtain ⟨η, hη⟩ := exists_namespace_permutation hνa Ωa.symbols
      have hinput : Ωa.toBCWithSymbols η = Ω.toBCWithSymbols σ :=
        (Ωa.toBCWithSymbols_congr_of_symbols hη).trans hea
      rw [← hinput] at hsub hend
      have hwη : ∀ p ∈ (Ωa.toBCWithSymbols η).bindings, p.2.WellFormedV D Δ.toBC := fun p hp =>
        (bindings_toBCWithSymbols_wellFormed hia.core.wellFormedAndLive η p hp).toV
          (bindings_toBCWithSymbols_closed hia.core.wellFormedAndLive η p hp)
      have ht : Γ₁.Tidy := by
        subst hΓ₁
        refine ⟨fun x hx => ?_, fun x hx hr => ?_, fun x _ hc => ?_⟩
        · simp only [BC.ExtLftCtx.exists, Finset.mem_union] at hx
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          rcases hx with hx | hx
          · exact Finset.mem_union_left _ (hΑ hx)
          · exact Finset.mem_union_right _ hx
        · exact Finset.eq_empty_iff_forall_notMem.mp hΒ x
            (Finset.mem_inter.mpr ⟨hr, Finset.mem_union_left _ (Finset.mem_union_left _ (hΑ hx))⟩)
        · exact Finset.notMem_empty x hc
      have hsub₀ := BC.ExtEnvSubtype.substSymbols hD η.symm ht hsub hwη
        (BC.ExtEnvSubtype.wellFormedV hD hsub hwη)
      rw [toBCWithSymbols_perm_pullback] at hsub₀
      have hall₀ : BC.Env.AllValidLifetimes Γ'' (Ω_r'.substSymbols η.symm) := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact (allValidLifetimes_substSymbols η.symm Γ'' q.2).mpr (hall q hq)
      have hend₀ : Α ≠ ∅ → BC.Endable D Δ.toBC Γ.toBC Ωa.toBC := by
        intro hne
        have h := (hend hne).substSymbolsRec hD (fun p hp => (hwη p hp).toL)
          (fun p hp => (hwη p hp).1) η.symm
        rwa [toBCWithSymbols_perm_pullback] at h
      have hbc₀ : BC.DirectReorg D Δ.toBC Γa.toBC Ωa.toBC Γ'' (Ω_r'.substSymbols η.symm) := by
        rw [hΓa]
        exact .subtypeExists hΑ hΑfrozen hend₀ hcons hΒ hC hΓ₁ hsub₀ hΓ'' hall₀ rfl
      obtain ⟨Γ', Ω', hΓ', hs', hr', hi', he', -⟩ :=
        reorganization_subtypeExists_core (Α := Α) (Β := Β) (C := C) (Γ₁ := Γ₁) (Γ'' := Γ'')
          hD hia hsa
          (fun x hx => hΒa x hx) Set.univ Set.infinite_univ ∅ (fun _ _ => Finset.notMem_empty _)
          (fun _ _ => Finset.notMem_empty _) (by rw [hΓa]; exact hΑ) (by rw [hΓa]; exact hΑfrozen)
          (by rw [hΓa]; exact hcons) (by rw [hΓa]; exact hΒ) (by rw [hΓa]; exact hC)
          (by rw [hΓa, hΓ₁]) (by rw [hΓa, hΓ₁]) (by rw [hΓa, hΓ₁])
          (by rw [hΓa, hΓ'']) (by rw [hΓa, hΓ'']) (by rw [hΓa, hΓ'']) hall₀ hbc₀
      refine ⟨Γ', Ω', hΓ'.trans hΓ.symm, hs', hra.trans hr', hi', η, η.injective, ?_⟩
      rw [Env.toBCWithSymbols, he']
      exact env_substSymbols_perm_symm η Ω_r'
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
