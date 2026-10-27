module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Loop
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Choose the actual source-context loop subtype inside the current frame,
then transport the full invariant to the guarded fixed-point context. -/
theorem loop_entry_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ Γ_f : LftCtx}
    {Ω : Env} {Ω_f : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γ_f) (hhc : Γ_f.hconstraints ⊆ Γ.hconstraints)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_f)
    (hall : BC.Env.AllValidLifetimes Γ_f Ω_f) :
    ∃ Ω₁, EnvSubtype D Δ (.ext Γ) Ω Ω₁ ∧ Env.SimInvariant D Δ Γ_f [] Ω₁ ∧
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
    Env.exists_retargeted_subtype_withCurFrame hinv hsub hallSource hD
  have hout : (Ω.withCurFrame bs).outFrames = Ω.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω bs)
  have hc : BC.Ctx.Le Γ Γ_f := by
    constructor
    · intro c hc
      exact hle.1.2.2 _ _ (.assum hc)
    · intro α hn
      exact .leDead .empty (hle.1.2.2 _ _ (.deadLe (.mem hn)))
  have hd : ∀ α : Option Lifetime, BC.LftDead Γ_f α → BC.LftDead Γ α := by
    intro α hd
    cases α with
    | none => exact .empty
    | some α => exact .mem (fun hl => hd.not_live (hle.1.1 α hl))
  have hhcv : HiddenConstraintsValid Γ_f (Ω.withCurFrame bs) := by
    intro c hcm
    obtain ⟨π_l, vis, ℓ, ρ, v_l, P, v, hr, hle', hread, hadt, hmb, hrl⟩ :=
      hi.hiddenConstraintsValid c (hhc hcm)
    exact ⟨π_l, vis, ℓ, ρ, v_l, P, v, hr, hc.lftLe hle', hread, hadt,
      fun P₁ P₂ ℓ' α₀ a τ_p_0 τ_p v_c hP hb => hc.lftLe (hmb P₁ P₂ ℓ' α₀ a τ_p_0 τ_p v_c hP hb),
      fun P₁ P₂ res ℓ' α₀ a τ_p v_c vis' β₀ β τ_f τs hP hb =>
        hc.lftLe (hrl P₁ P₂ res ℓ' α₀ a τ_p v_c vis' β₀ β τ_f τs hP hb)⟩
  have hi' : Env.SimInvariant D Δ Γ_f [] (Ω.withCurFrame bs) := by
    -- TODO(exadt-w3): the reverse weakening `Ctx.Le Γ_f Γ` (`Env.SimInvariant.mono`: pinned
    -- views and hidden-payload typings transport only between mutually weakening contexts); the
    -- loop context `Γ_f` is a one-way weakening of `Γ`. Needs a transport specific to the
    -- loop-entry weakening.
    apply hi.mono hc sorry hle.1.2.1 hle.2.symm hhcv hd hle.1.1
    · intro name τ ht
      exact BC.Value.AllFrozen.mono hle.1.2.1
        (hi.core.wellFormedAndLive.tyVarsWf.frozen ht)
    · intro name hc
      obtain ⟨τ, ht, hf⟩ := hi.core.wellFormedAndLive.tyVarsWf.forget hc
      exact ⟨τ, ht, FrozenForget.forget_frozenOnly_mono hD hle.1
        (hi.core.wellFormedAndLive.tyVarsWf.typesWf ht)
        (hi.core.wellFormedAndLive.tyVarsWf.frozen ht) hf⟩
  exact ⟨Ω.withCurFrame bs, hstep, hi', hb, hout,
    envSubtype_preserves_var_frozen hstep hvars⟩

end BorrowCheck.LLBCA.Call
