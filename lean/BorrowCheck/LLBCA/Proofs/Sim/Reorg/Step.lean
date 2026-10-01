module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic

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
  induction τ using BC.Value.induct with
  | lit | symbolic | var | bot =>
      simp only [BC.Value.AllFrozen]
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
  | freshSymbolic hfresh hplace hwrite hΓ =>
      subst hΓ
      rename_i s p π τ
      by_cases hruntime : s ∉ Ω.symbols
      · exact freshSymbolic_sim_of_runtime_fresh hinv hplace hruntime hwrite
      · /- TODO (owner decision): this exact-identity conclusion is false.
        Tests/SymbolicIdentityReorgCounterexamples.lean proves
        opaque_payload_refutes_exact_identity_freshSymbolic with full source
        invariant, well-formed declarations, genuine BC mutable literal
        access/write and visible freshness. Every finite actual Reorg,
        including arbitrary intermediate contexts and ending phases, retains
        the hidden symbolic-true occurrence originating in var X. Every full-invariant
        exact-image endpoint forces symbolic-false with the same ID, violating
        symbolic agreement. Runtime freshness or an existential result map
        suffices for separate proved theorems, not this frozen statement. -/
        sorry
  | addIfThenElseTrue hflag hplace hcompat hlive hwf hwrite hΓ
  | addIfThenElseFalse hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      /- TODO (owner decision): both original exact-identity cases are false.
      Tests/SymbolicIdentityConditionalCounterexamples.lean proves
      frozen_opaque_shared_flag_refutes_exact_identity_conditional for both
      Boolean flags, with every original premise and the full source invariant.
      A frozen shared loan under var X retains an unresolved conditional.
      Every finite actual Reorg, including arbitrary intermediate contexts and
      ending phases, preserves the absence of accessible literals/symbolic
      flags and of physical conditionals outside var. The exact BC endpoint
      requires a new named-root conditional; the entire final invariant rules
      out hidden-loan alternatives. This refutes the full existential, not
      merely direct flag reflection or one preparatory strategy. -/
      sorry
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
