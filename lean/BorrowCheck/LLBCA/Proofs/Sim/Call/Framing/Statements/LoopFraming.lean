module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Loop
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Choose the actual source-context loop subtype inside the current frame,
then transport the full invariant to the guarded fixed-point context. -/
theorem loop_entry_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ_f : BC.LftCtx}
    {Ω : Env} {Ω_f : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γ_f)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_f)
    (hall : BC.Env.AllValidLifetimes Γ_f Ω_f) :
    ∃ Ω₁, EnvSubtype D Δ Γ Ω Ω₁ ∧ Env.SimInvariant D Δ Γ_f [] Ω₁ ∧
      Ω₁.BorrowDepAcyclic ∧ Ω₁.toBC = Ω_f ∧ Ω₁.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hlive := LftCtxWellFormed.live_eq_of_le hle
  have hallSource : BC.Env.AllValidLifetimes Γ Ω_f := by
    intro p hp
    exact BC.Value.AllValidLifetimes.monoLive
      (fun α hα => by simpa only [BC.LftLive, hlive] using hα) (hall p hp)
  have hD := hinv.core.wellFormedAndLive.declsWf
  obtain ⟨bs, hretarget, hstep, hi, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv hsub hallSource hD
  have ha' : (Ω.withCurFrame bs).BorrowDepAcyclic :=
    hretarget.borrowDepAcyclic hD hinv.core.wellFormedAndLive.toWellFormed
      hi.core.wellFormedAndLive.toWellFormed ha
  have hout : (Ω.withCurFrame bs).outFrames = Ω.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω bs)
  have hc : BC.Ctx.Le Γ Γ_f := by
    constructor
    · intro c hc
      exact hle.2.2 _ _ (.assum hc)
    · intro α hn
      exact .leDead .empty (hle.2.2 _ _ (.deadLe (.mem hn)))
  have hd : ∀ α, BC.LftDead Γ_f α → BC.LftDead Γ α := by
    intro α hd
    cases α with
    | none => exact .empty
    | some α => exact .mem (fun hl => hd.not_live (hle.1 α hl))
  have hi' : Env.SimInvariant D Δ Γ_f [] (Ω.withCurFrame bs) := by
    apply hi.mono hc hle.2.1 hd hle.1
    · intro name τ ht
      exact BC.Value.AllFrozen.mono hle.2.1
        (hi.core.wellFormedAndLive.tyVarsWf.frozen ht)
    · intro name inside hc
      obtain ⟨τ, ht, hf⟩ := hi.core.wellFormedAndLive.tyVarsWf.forget hc
      exact ⟨τ, ht, FrozenForget.forget_frozenOnly_mono hD hle
        (hi.core.wellFormedAndLive.tyVarsWf.typesWf ht)
        (hi.core.wellFormedAndLive.tyVarsWf.frozen ht) hf⟩
  exact ⟨Ω.withCurFrame bs, hstep, hi', ha', hb, hout,
    envSubtype_preserves_var_frozen hstep hvars⟩

end BorrowCheck.LLBCA.Call
