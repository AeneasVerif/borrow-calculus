module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Loop
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Choose the actual source-context loop subtype inside the current frame,
then transport the full invariant to the guarded fixed-point context. -/
theorem loop_entry_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ_f : BC.LftCtx}
    {Ω : Env} {Ω_f : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γ_f)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_f)
    (hall : BC.Env.ValidLifetimes Γ_f Ω_f) :
    ∃ Ω₁, EnvSubtype D Δ Γ Ω Ω₁ ∧ Env.SimInvariant D Δ Γ_f [] Ω₁ ∧
      Ω₁.toBC = Ω_f ∧ Ω₁.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hlive := LftCtxWellFormed.live_eq_of_le hle
  have hallSource : BC.Env.ValidLifetimes Γ Ω_f := by
    intro x τ hp
    exact BC.Ty.ValidLifetimes.monoLive
      (fun α hα => by simpa only [BC.LftLive, hlive] using hα) (hall x τ hp)
  have hD := hinv.core.wellFormedAndLive.declsWf
  obtain ⟨bs, hretarget, hstep, hi, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv hsub hallSource hD
  have hout : (Ω.withCurFrame bs).outFrames = Ω.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω bs)
  have hc : BC.Ctx.Le Γ Γ_f := by
    constructor
    · intro c hc
      exact hle.2.2 _ _ (.assum hc)
    · intro α hn
      refine .dead rfl ?_
      rw [hlive]
      exact hn
  have hd : ∀ α : Option Lifetime, BC.LftDead Γ_f α → BC.LftDead Γ α := by
    intro α hd
    cases α with
    | none => exact (.emptyDead rfl)
    | some α => exact .dead rfl (fun hl => hd.not_live (hle.1 α hl))
  have hi' : Env.SimInvariant D Δ Γ_f [] (Ω.withCurFrame bs) := by
    apply hi.mono hc hle.2.1 hd hle.1
    · intro name τ ht
      exact BC.Ty.AllFrozen.mono hle.2.1
        (hi.core.wellFormedAndLive.tyVarsWf.frozen ht)
    · intro name hc
      obtain ⟨τ, ht, hf⟩ := hi.core.wellFormedAndLive.tyVarsWf.forget hc
      exact ⟨τ, ht, FrozenForget.forget_frozenOnly_mono hD hle
        (hi.core.wellFormedAndLive.tyVarsWf.typesWf ht)
        (hi.core.wellFormedAndLive.tyVarsWf.frozen ht) hf⟩
    · exact hi.hiddenWf.of_live (fun a ha => by simpa only [hlive] using ha)
  exact ⟨Ω.withCurFrame bs, hstep, hi', hb, hout,
    envSubtype_preserves_var_frozen hstep hvars⟩

end BorrowCheck.LLBCA.Call
