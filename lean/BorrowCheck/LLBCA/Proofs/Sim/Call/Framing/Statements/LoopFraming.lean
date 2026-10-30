module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Loop
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ConeWeakening

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Choose the actual source-context loop subtype inside the current frame,
then transport the full invariant to the guarded fixed-point context, saturated with the
justified hidden constraints (a hidden extension `Γ_f'` of `Γ_f`: BC sees `Γ_f`, and the loop
still enters a weakening of `Γ`). -/
theorem loop_entry_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ Γ_f : LftCtx}
    {Ω : Env} {Ω_f : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γ_f) (hhc : Γ_f.hconstraints ⊆ Γ.hconstraints)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_f)
    (hall : BC.Env.AllValidLifetimes Γ_f Ω_f) (hnh : BCEnvHiddenFree Γ Ω_f) :
    ∃ Γ_f' Ω₁, Γ.Le Γ_f' ∧ Γ_f'.toBC = Γ_f.toBC ∧
      EnvSubtype D Δ (.ext Γ) Ω Ω₁ ∧ Env.SimInvariant D Δ Γ_f' [] Ω₁ ∧
      Ω₁.toBC = Ω_f ∧ Ω₁.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hlive := LftCtxWellFormed.live_eq_of_le hle.1
  have hallSource : BC.Env.AllValidLifetimes Γ Ω_f := by
    intro p hp
    exact BC.Value.AllValidLifetimes.monoLive
      (fun α hα => by simpa only [BC.LftLive, hlive] using hα) (hall p hp)
  have hD := hinv.core.wellFormedAndLive.declsWf
  obtain ⟨bs, hretarget, hstep, hi, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv hsub hallSource hnh hD
  have hout : (Ω.withCurFrame bs).outFrames = Ω.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω bs)
  have hc : BC.Ctx.Le Γ Γ_f := by
    constructor
    · intro c hc
      exact hle.1.2.2 _ _ (.assum hc)
    · intro α hn
      exact .leDead .empty (hle.1.2.2 _ _ (.deadLe (.mem hn)))
  have hhcv : HiddenConstraintsValid Γ_f (Ω.withCurFrame bs) := by
    intro c hcm
    obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hle', hadt, hlog⟩ :=
      hi.hiddenConstraintsValid c (hhc hcm)
    exact ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hc.lftLe hle', hadt, hlog.mono hc⟩
  -- Saturate the loop context with the justified hidden constraints, which gives `shc_closed`.
  obtain ⟨Γ_f', -, hext, hhcv', hsat⟩ :=
    LftCtx.exists_hiddenSaturated (D := D) (Δ := Δ) hhcv
  have hc' : BC.Ctx.Le Γ Γ_f' := hc.trans hext.ctxLe
  have hhid' : Γ_f'.hidden = Γ.hidden := hext.2.2.1.trans hle.2.symm
  have hH : (Ω.withCurFrame bs).hiddenOf.toFinset ⊆ Γ_f'.hidden := by
    rw [hhid']
    simpa only [Env.consAnonList_nil] using hi.hiddenWf.2.1.2.2
  have hsb₀ : Env.SharedBorrowsBelowLoans Γ (Env.consAnonList [] (Ω.withCurFrame bs)) :=
    hi.core.wellFormedAndLive.toWellFormed.sharedBorrowsBelowLoans
  rw [Env.consAnonList_nil] at hsb₀
  have hshc : ShcClosed Γ_f' (Ω.withCurFrame bs) :=
    ShcClosed.of_saturated (hsb₀.mono hc') hH hsat
  have hcone : ConeOn Γ.hidden Γ Γ_f' := by
    have h₁ := LftCtx.coneOn_of_hconstraints hle.2.symm hhc
    have h₂ := hext.coneOn
    rw [← hle.2] at h₂
    exact h₁.trans h₂
  have hfrozen : Γ.frozen ⊆ Γ_f'.frozen := by
    rw [hext.2.1]
    exact hle.1.2.1
  have hliveF : ∀ α, BC.LftLive Γ α → BC.LftLive Γ_f' α := by
    intro α hα
    show α ∈ Γ_f'.live
    rw [hext.1]
    exact hle.1.1 α hα
  have hdF : ∀ α : Option Lifetime, BC.LftDead Γ_f' α → BC.LftDead Γ α := by
    intro α hdα
    cases α with
    | none => exact .empty
    | some α => exact .mem (fun hl => hdα.not_live (hliveF α hl))
  have hLe : BC.LftCtx.Le Γ.toLftCtx Γ_f'.toLftCtx :=
    ⟨hliveF, hfrozen, fun _ _ h => hc'.lftLe h⟩
  have hi' : Env.SimInvariant D Δ Γ_f' [] (Ω.withCurFrame bs) := by
    apply hi.mono_cone hc' hcone hfrozen hhid' hdF hliveF
      (fun ht => BC.Value.AllFrozen.mono hfrozen
        (hi.core.wellFormedAndLive.tyVarsWf.frozen ht))
      ?_ (by simpa only [Env.consAnonList_nil] using hhcv')
      (by simpa only [Env.consAnonList_nil] using hshc)
    intro name hcf
    obtain ⟨τ, ht, hf⟩ := hi.core.wellFormedAndLive.tyVarsWf.forget hcf
    exact ⟨τ, ht, FrozenForget.forget_frozenOnly_mono hD hLe
      (hi.core.wellFormedAndLive.tyVarsWf.typesWf ht)
      (hi.core.wellFormedAndLive.tyVarsWf.frozen ht) hf⟩
  exact ⟨Γ_f', Ω.withCurFrame bs, ⟨hLe, hhid'.symm⟩, hext.toBC_eq, hstep, hi', hb, hout,
    envSubtype_preserves_var_frozen hstep hvars⟩

end BorrowCheck.LLBCA.Call
