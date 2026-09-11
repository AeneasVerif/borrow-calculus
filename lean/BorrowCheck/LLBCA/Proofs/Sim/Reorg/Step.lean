module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run

@[expose] public section

namespace BorrowCheck.LLBCA

theorem BC.Value.AllFrozen.mono
    {Γ Γ' : BC.LftCtx} {τ : BC.Value}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (h : τ.AllFrozen Γ) :
    τ.AllFrozen Γ' := by
  have hopt : ∀ α : Option Lifetime,
      BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' α := by
    intro α hα
    cases α with
    | none => exact hα
    | some α => exact hfrozen hα
  cases τ with
  | lit | var | bot =>
      simp only [BC.Value.AllFrozen]
  | tuple τs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      intro τ hmem
      exact BC.Value.AllFrozen.mono hfrozen (h τ hmem)
  | mutBorrow α τ_p τ_c =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1,
        BC.Value.AllFrozen.mono hfrozen h.2.1,
        BC.Value.AllFrozen.mono hfrozen h.2.2⟩
  | shrBorrow α τ
  | mutLoan α τ
  | shrLoan α τ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact ⟨hopt α h.1, BC.Value.AllFrozen.mono hfrozen h.2⟩
  | box τ =>
      simp only [BC.Value.AllFrozen] at h ⊢
      exact BC.Value.AllFrozen.mono hfrozen h
  | adt T αs τs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      refine ⟨fun α hmem => hopt α (h.1 α hmem), fun τ hmem => ?_⟩
      exact BC.Value.AllFrozen.mono hfrozen (h.2 τ hmem)
  | cons T n αs τs υs =>
      simp only [BC.Value.AllFrozen] at h ⊢
      refine ⟨fun α hmem => hopt α (h.1 α hmem),
        fun τ hmem => ?_, fun υ hmem => ?_⟩
      · exact BC.Value.AllFrozen.mono hfrozen (h.2.1 τ hmem)
      · exact BC.Value.AllFrozen.mono hfrozen (h.2.2 υ hmem)
termination_by sizeOf τ
decreasing_by
  subst_vars
  all_goals
    first
    | obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      first
      | exact BC.Value.getElem_size_lt _ _ hi
      | (have := BC.Values.getElem_sizeOf_lt _ _ hi; simp at *; omega)
    | decreasing_tactic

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
    Env.toBC_substLifetimes σ Ω (fun p hp =>
      Value.WellFormed.consIndexed _
        (hinv.core.wellFormedAndLive.bindingsWf p (by
          simpa [Env.consAnonList] using hp)))⟩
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
    Env.toBC_substLifetimes σ Ω (fun p hp =>
      Value.WellFormed.consIndexed _
        (hinv.core.wellFormedAndLive.bindingsWf p (by
          simpa [Env.consAnonList] using hp)))⟩
  · exact DirectReorg.collapseLifetimes hσ heq hfrz hfix rfl rfl
  · exact hinv.substLifetimes σ
      (LftSubstCompat.of_collapse hσ heq hfix)
      hfixes

private theorem reorganization_subtype_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllValidLifetimes Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  exact Env.exists_retargeted_sim hinv hsub hall hD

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

private theorem reorganization_addConstraint_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω' ∧
      Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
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
  exact ⟨Ω, Reorg.single
    (DirectReorg.addConstraint hα hβ rfl rfl),
    hinv.mono hctx (fun _ hγ => hγ) hDeadBack hlive
      (fun hlookup => by
        exact BC.Value.AllFrozen.mono (Γ := Γ) (Γ' := Γ') (fun _ hγ => hγ)
          (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
      (fun hconstraint => by
        obtain ⟨τ, hlookup, hforget⟩ :=
          hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
        exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩),
    rfl⟩
/-- One BC reorganization step, simulated in LLBCα. -/
theorem reorganization_step_sim {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.DirectReorg D Δ.toBC Γ Ω.toBC Γ' Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  cases hbc with
  | subtype hΓ hsub hall =>
      subst hΓ
      exact reorganization_subtype_sim hinv hsub hall hD
  | equiv hle hge hΩ =>
      subst hΩ
      exact reorganization_equiv_sim hinv hle hge
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact reorganization_freshLifetime_sim hinv hfresh
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact reorganization_addConstraint_sim hinv hα hβ
  | collapseLifetimes hσ heq hfrz hfix hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact reorganization_collapseLifetimes_sim
        hσ heq hfrz hfix hinv
  | substLifetimes hinjective hfixes hΓ hΩ =>
      subst hΓ
      subst hΩ
      exact reorganization_substLifetimes_sim _ hinjective hfixes hinv
  | endLifetimes hgroup hall hend hΓ =>
      subst hΓ
      exact reorganization_endLifetimes_sim hinv hgroup hall hend

theorem reorganization_steps_sim {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hto : Ω.toBC = Ω_r)
    (hbc : BC.Reorg D Δ.toBC Γ Ω_r Γ' Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  let r := fun s t : BC.LftCtx × BC.Env =>
    BC.DirectReorg D Δ.toBC s.1 s.2 t.1 t.2
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen r s t →
      ∀ {Ω : Env}, Env.SimInvariant D Δ s.1 [] Ω →
        Ω.toBC = s.2 →
        ∃ Ω', Reorg D Δ s.1 Ω t.1 Ω' ∧
          Env.SimInvariant D Δ t.1 [] Ω' ∧ Ω'.toBC = t.2 := by
    intro s t h
    induction h using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Ω hinv hto
        exact ⟨Ω, Reorg.refl, hinv, hto⟩
    | @single a b hstep =>
        intro Ω hinv hto
        obtain ⟨Γ₀, Ω₀⟩ := a
        obtain ⟨Γ₁, Ω₁⟩ := b
        simp only [r] at hstep hto ⊢
        rw [← hto] at hstep
        exact reorganization_step_sim hinv hstep hD
    | @trans a b c h₀ h₁ ih₀ ih₁ =>
        intro Ω hinv hto
        obtain ⟨Ω₁, hreorg₁, hinv₁, hto₁⟩ := ih₀ hinv hto
        obtain ⟨Ω₂, hreorg₂, hinv₂, hto₂⟩ := ih₁ hinv₁ hto₁
        exact ⟨Ω₂, Reorg.trans hreorg₁ hreorg₂, hinv₂, hto₂⟩
  exact key hbc hinv hto

end BorrowCheck.LLBCA

end
