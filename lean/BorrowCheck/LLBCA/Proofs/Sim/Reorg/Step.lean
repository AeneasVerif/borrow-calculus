module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditionalConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.BC.Proofs.SymbolsEnding

@[expose] public section

namespace BorrowCheck.LLBCA

theorem BC.Ty.AllFrozen.mono
    {Γ Γ' : BC.LftCtx} {τ : BC.Ty}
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
  induction τ using BC.Ty.induct with
  | lit | symbolic | var | bot =>
      simp only [BC.Ty.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨fun α hα => hfrozen (h.1 α hα), fun τ' hmem => ihs τ' hmem (h.2.1 τ' hmem),
        ih h.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | tuple τs ihs =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      intro τ hmem
      exact ihs τ hmem (h τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hopt α h.1,
        ihp h.2.1, ihc h.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, hopt β h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, ih h.2⟩
  | box τ ih =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact ih h
  | adt T αs τs ihs =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      refine ⟨fun α hmem => hopt α (h.1 α hmem), fun τ hmem => ?_⟩
      exact ihs τ hmem (h.2 τ hmem)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact fun υ hmem => ihυ υ hmem (h υ hmem)
  | variants T τs V ihτ ihV =>
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact fun υs hυs υ hmem => ihV υs hυs υ hmem (h υs hυs υ hmem)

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
  · exact hinv.substLifetimes σ
      (LftSubstCompat.of_injective hinjective) hfixes

/-- `Reorg-CollapseLifetimes`. The witness is the same as for
    `Reorg-SubstLifetimes` — substitute the environment — and so is the
    invariant transport: `LftSubstCompat` is all `Env.SimInvariant.substLifetimes`
    ever needed of `σ`, and a collapse satisfies it because the lifetime it
    merges away is `Γ`-equivalent to its image (`LftSubstCompat.of_collapse`).
    The frozen guard `∀ α ∈ Γ.frozen, σ α = α` that `Reorg-SubstLifetimes`
    states as a premise is here a consequence of `α ∉ Γ.frozen`: every frozen
    lifetime differs from `α`, hence is fixed by `σ`. -/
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
  refine ⟨Ω.substLifetimes σ, Reorg.single ?_, ?_,
    Env.toBC_substLifetimes σ Ω⟩
  · exact DirectReorg.collapseLifetimes hσ heq hfrz hfix rfl rfl
  · exact hinv.substLifetimes σ
      (LftSubstCompat.of_collapse hσ heq hfix)
      hfixes

private theorem envSubtype_substSymbolicIds
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (hsub : BC.Env.Subtype D Δ Γ Ω Ω') :
    BC.Env.Subtype D Δ Γ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
  unfold BC.Env.substSymbolicIds
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbolicIds_of_compatRec hD
        (fun hw hl => hw.compat_substSymbolicIds hl ρ) (hw p (List.mem_cons_self ..))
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
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r')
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

private theorem bindings_toBCWithSymbolicIds_closed
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ p ∈ (Ω.toBCWithSymbolicIds σ).bindings, p.2.Closed := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact BC.Ty.ClosedIn.substSymbolicIds σ (bindings_toBC_closed hw q hq)

private theorem bindings_toBCWithSymbolicIds_wellFormed
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ p ∈ (Ω.toBCWithSymbolicIds σ).bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (bindings_toBC_wellFormed hw q hq).substSymbolicIds
    (BC.Ty.ClosedIn.toLCv (bindings_toBC_closed hw q hq)) σ

theorem reorganization_subtype_simWithSymbolicIds {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.Env.Subtype D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ) Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r') (hD : D.WellFormed) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbolicIds σ' = Ω_r' := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
  rw [← hinput] at hsub
  have hw := bindings_toBCWithSymbolicIds_wellFormed hinv.core.wellFormedAndLive η
  have hsub₀ := envSubtype_substSymbolicIds η.symm hD hw
    (bindings_toBCWithSymbolicIds_closed hinv.core.wellFormedAndLive η) hsub
  rw [toBCWithSymbolicIds_perm_pullback] at hsub₀
  have hall₀ : BC.Env.ValidLifetimes Γ (Ω_r'.substSymbolicIds η.symm) := by
    intro x τ hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact (allValidLifetimes_substSymbolicIds η.symm Γ q.2).mpr (hall q.1 q.2 hq)
  obtain ⟨Ω', hr, hi, he⟩ := reorganization_subtype_sim hinv hsub₀ hall₀ hD
  exact ⟨Ω', hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbolicIds η) he).trans (env_substSymbolicIds_perm_symm ..)⟩

theorem reorganization_endLifetimes_simWithSymbolicIds {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) (Ω.toBCWithSymbolicIds σ))
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) (Ω.toBCWithSymbolicIds σ) Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbolicIds σ' = Ω_r' := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
  rw [← hinput] at hall hend
  have hw := bindings_toBCWithSymbolicIds_wellFormed hinv.core.wellFormedAndLive η
  have hall₀ := hall.substSymbolicIdsRec hD hw
    (bindings_toBCWithSymbolicIds_closed hinv.core.wellFormedAndLive η) η.symm
  have hend₀ := hend.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hall₀ hend₀
  obtain ⟨Ω', hr, hi, he⟩ := reorganization_endLifetimes_sim hinv hgroup hall₀ hend₀
  exact ⟨Ω', hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbolicIds η) he).trans (env_substSymbolicIds_perm_symm ..)⟩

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
      exact BC.LftDead.dead rfl (fun hfrozen => hx (hge.2.1 x hfrozen))
  refine hinv.mono (BC.Ctx.Le.of_lftCtxLe hle hge) hle.2.1
    (fun _ hdead => (BC.Ctx.Le.of_lftCtxLe hge hle).lftDead hdead)
    hle.1
    (fun hlookup =>
      BC.Ty.AllFrozen.mono hle.2.1
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => ?_)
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
  exact ⟨Ω, Reorg.single
    (DirectReorg.freshLifetime hfresh rfl rfl),
    Env.SimInvariant.addLive hfresh hinv, rfl⟩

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
      exact BC.LftDead.dead rfl (fun hlive => hnot (by
        simpa [Γ', BC.LftCtx.frozenOnly, BC.LftCtx.addConstraint,
          BC.LftLive] using hlive))
  /- Adding a constraint leaves the live set alone, so it can only *add*
     lifetime orderings, never kill a lifetime: in the well-formed extended
     context deadness is exactly non-liveness. -/
  have hDeadBack : ∀ γ : Option Lifetime,
      BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact (BC.LftDead.emptyDead rfl)
    | some x =>
        refine BC.LftDead.dead rfl (fun hlive => ?_)
        exact hdead.not_live
          (by simpa [Γ', BC.LftCtx.addConstraint, BC.LftLive] using hlive)
  exact hinv.mono hctx (fun _ hγ => hγ) hDeadBack hlive
    (fun hlookup => by
      exact BC.Ty.AllFrozen.mono (Γ := Γ) (Γ' := Γ') (fun _ hγ => hγ)
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => by
      obtain ⟨τ, hlookup, hforget⟩ :=
        hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
      exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)

private theorem reorganization_addConstraint_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω' ∧
      Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩) [] Ω' ∧
      Ω'.toBC = Ω.toBC :=
  ⟨Ω, Reorg.single (DirectReorg.addConstraint hα hβ rfl rfl), hinv.addConstraint hα hβ, rfl⟩

private theorem symbolicIds_lifetimes_commute (σ : SymbolicId → SymbolicId)
    (ρ : Lifetime → Lifetime) (v : BC.Ty) :
    (v.substLifetimes ρ).substSymbolicIds σ = (v.substSymbolicIds σ).substLifetimes ρ := by
  induction v using BC.Ty.induct with
  | lit | var | symbolic | bot =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, List.map_map, ih]
      congr 1
      exact List.map_congr_left ihs
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihp, ihc]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihp, ihc, ihf]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih | box v ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ih]
  | ifThenElse s t f iht ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, iht, ihf]
  | tuple vs ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | adt T αs vs ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | cons T n ts vs iht ihv =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, List.map_map]
      congr 1
      exact List.map_congr_left ihv
  | variants T ts V iht ihV =>
      rw [BC.Ty.substLifetimes_variants, BC.Ty.substSymbolicIds_variants,
        BC.Ty.substSymbolicIds_variants, BC.Ty.substLifetimes_variants,
        BC.Variants.map_optMap_map, BC.Variants.map_optMap_map]
      congr 1
      exact BC.Variants.map_optMap_congr fun υs hυs =>
        List.map_congr_left fun υ hυ => ihV υs hυs υ hυ

private theorem env_symbolicIds_lifetimes_commute (σ : SymbolicId → SymbolicId)
    (ρ : Lifetime → Lifetime) (Ω : BC.Env) :
    (Ω.substLifetimes ρ).substSymbolicIds σ = (Ω.substSymbolicIds σ).substLifetimes ρ := by
  simp only [BC.Env.substLifetimes, BC.Env.substSymbolicIds, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (fun v => (p.1, v)) (symbolicIds_lifetimes_commute σ ρ p.2)

/-- One BC reorganization step, simulated in LLBCα. -/
theorem reorganization_step_sim {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.DirectReorg D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ) Γ' Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ σ' : SymbolicId → SymbolicId, Function.Injective σ' ∧
        Ω'.toBCWithSymbolicIds σ' = Ω_r') := by
  cases hbc with
  | freshSymbolic hfresh hplace hwrite hΓ =>
      subst hΓ
      exact freshSymbolic_simWithSymbolicIds hinv hinjective hplace hfresh hwrite
  | addIfThenElseTrue hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      exact addIfThenElse_simWithSymbolicIds hinjective true hinv
        hflag hplace hcompat hlive hwf hwrite
  | addIfThenElseFalse hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      exact addIfThenElse_simWithSymbolicIds hinjective false hinv
        hflag hplace hcompat hlive hwf hwrite
  | subtype hΓ hsub hall =>
      subst hΓ
      exact reorganization_subtype_simWithSymbolicIds hinjective hinv hsub hall hD
  | equiv hle hge hΩ =>
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_equiv_sim hinv hle hge
      exact ⟨Ω', hr, hi, σ, hinjective, congrArg (BC.Env.substSymbolicIds σ) he⟩
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_freshLifetime_sim hinv hfresh
      exact ⟨Ω', hr, hi, σ, hinjective, congrArg (BC.Env.substSymbolicIds σ) he⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_addConstraint_sim hinv hα hβ
      exact ⟨Ω', hr, hi, σ, hinjective, congrArg (BC.Env.substSymbolicIds σ) he⟩
  | collapseLifetimes hσ heq hfrz hfix hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_collapseLifetimes_sim
        hσ heq hfrz hfix hinv
      exact ⟨Ω', hr, hi, σ, hinjective,
        (congrArg (BC.Env.substSymbolicIds σ) he).trans (env_symbolicIds_lifetimes_commute _ _ _)⟩
  | substLifetimes hinjLft hfixes hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_substLifetimes_sim _ hinjLft hfixes hinv
      exact ⟨Ω', hr, hi, σ, hinjective,
        (congrArg (BC.Env.substSymbolicIds σ) he).trans (env_symbolicIds_lifetimes_commute _ _ _)⟩
  | endLifetimes hgroup hall hend hΓ =>
      subst hΓ
      exact reorganization_endLifetimes_simWithSymbolicIds hinjective hinv hgroup hall hend hD

/-- Closure threads the selected namespace from each actual reorganization
step into the next; it does not require an identity output image. -/
private theorem reorganization_with_symbolicIds {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId} {Ω_r' : BC.Env}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.Reorg D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) Γ' Ω_r') :
    ∃ Ω' ν', Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbolicIds ν' = Ω_r' := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen
        (fun a b : BC.LftCtx × BC.Env => BC.DirectReorg D Δ.toBC a.1 a.2 b.1 b.2) a b →
      ∀ {Ω : Env} {ν : SymbolicId → SymbolicId}, Function.Injective ν →
        Env.SimInvariant D Δ a.1 [] Ω → Ω.toBCWithSymbolicIds ν = a.2 →
        ∃ Ω' ν', Reorg D Δ a.1 Ω b.1 Ω' ∧ Env.SimInvariant D Δ b.1 [] Ω' ∧
          Function.Injective ν' ∧ Ω'.toBCWithSymbolicIds ν' = b.2 := by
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
  exact key hbc.toRTG hinj hinv rfl

/-- Reorganization closure with arbitrary injective input and output namespaces. -/
alias reorganization_steps_simWithSymbolicIds := reorganization_with_symbolicIds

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
      (∃ ν : SymbolicId → SymbolicId, Function.Injective ν ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r') := by
  have hbcId : BC.Reorg D Δ.toBC Γ (Ω.toBCWithSymbolicIds id) Γ' Ω_r' := by
    simpa only [Env.toBCWithSymbolicIds_id, hto] using hbc
  obtain ⟨Ω', ν, hr, hi, hn, he⟩ :=
    reorganization_steps_simWithSymbolicIds hD Function.injective_id hinv hbcId
  exact ⟨Ω', hr, hi, ν, hn, he⟩

end BorrowCheck.LLBCA

end
