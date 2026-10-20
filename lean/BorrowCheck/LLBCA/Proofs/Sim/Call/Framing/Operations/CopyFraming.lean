module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Select the actual shared-access copy with original opaque-payload
provenance. The copy runs at Γ itself; the opaque payloads of the copied value
are copies of the source's at their own types, so they stay frozen in `Γ₀`
(`Value.ExactCopyResult`). -/
theorem shared_copy_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {ρ : Path} {v : Value} {τ τ' : BC.Value}
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (ha : Ω.BorrowDepAcyclic)
    (hvars : ∀ p ∈ Ω.bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Γ₀)
    (hr : EnvRead Ω ρ v)
    (hrel : SharedSubtypeVT D Δ Γ v τ)
    (hal : BC.Value.AllValidLifetimes Γ τ)
    (hcopy : BC.Copy Δ.toBC τ τ') :
    ∃ out,
      Copy D Δ Γ v out ∧ out.toBC = τ' ∧
      Env.WellFormedAndLive D Δ Γ (Env.consAnon out Ω) ∧
      (∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
        Read p.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨out, hcopied, hto, hvf, hout⟩ :=
    Value.sharedCopy hw.declsWf hw hc ha hr (hw.allLive_of_envRead hr) hrel hal hcopy
  have hsrc : v.VarsFrozen Γ₀ := by
    obtain ⟨hl, hrd⟩ := hr
    obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
    intro P name w hrv
    exact hvars (b, _) hb (hrd.append hrv)
  have houtVars : ∀ p ∈ (Env.consAnon out Ω).bindings, ∀ {P name w},
      Read p.2 P (.var name w) → w.Frozen Γ₀ := by
    intro p hp P name w hrv
    simp only [Env.consAnon, Env.bindings, List.filterMap_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hvf Γ₀ hsrc P name w hrv
    · exact hvars p hp hrv
  exact ⟨out, hcopied, hto, hout, houtVars⟩

/-- Held operand copying selects the original-provenance witness and leaves
the environment literally unchanged, including every caller frame. -/
theorem opCopy_sim_held_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LLBCA.LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Value} {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcopy : BC.Copy Δ.toBC τ τ') :
    ∃ out,
      EvalOp D Δ Γ (Env.consAnonList held Ω) (.copy p) out (Env.consAnonList held Ω) ∧
      Env.SimInvariant D Δ Γ (out :: held) Ω ∧
      out.toBC = τ' ∧
      (∀ b ∈ (Env.consAnonList (out :: held) Ω).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨⟨hw, hanon, houter⟩, hc, ha, hrgm⟩ := hinv
  have haccHeld : BC.EnvAccess Γ (Env.consAnonList held Ω).toBC p .immut τ π := by
    simpa using hacc
  obtain ⟨v, π', ρ, hp, hrel, hr, hal⟩ := access_shared hw ha haccHeld
  have halτ := access_toBC_allLive hw haccHeld
  obtain ⟨out, hcopied, hto, hout, houtVars⟩ :=
    shared_copy_framed hw hc ha hvars hr hrel halτ hcopy
  have houtInv : Env.SimInvariant D Δ Γ (out :: held) Ω :=
    ⟨⟨by simpa [Env.consAnonList] using hout, hanon, houter⟩,
      Env.ClosedCycles.consAnon hc hcopied.closedCycles,
      ha.consAnon_noMutOrCyclicBorrow hcopied.noMutOrCyclicBorrow, hrgm⟩
  exact ⟨out, .copy rfl hp hcopied rfl,
    houtInv, hto, houtVars⟩

/-- The actual body-context constructor supplies both contextual inputs to
framed copying, for arbitrary source context, substitution and held values. -/
theorem opCopy_sim_held_liftContext {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {held : List Value} {Ω : Env}
    {p : BC.Place} {τ τ' : BC.Value} {π : BC.Path}
    (hinv : Env.SimInvariant D Δ (liftContext Γ₀ Ξ σ) held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.EnvAccess (liftContext Γ₀ Ξ σ) Ω.toBC p .immut τ π)
    (hcopy : BC.Copy Δ.toBC τ τ') :
    ∃ out,
      EvalOp D Δ (liftContext Γ₀ Ξ σ) (Env.consAnonList held Ω)
        (.copy p) out (Env.consAnonList held Ω) ∧
      Env.SimInvariant D Δ (liftContext Γ₀ Ξ σ) (out :: held) Ω ∧
      out.toBC = τ' ∧
      (∀ b ∈ (Env.consAnonList (out :: held) Ω).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) :=
  opCopy_sim_held_framed hinv hvars hacc hcopy

end BorrowCheck.LLBCA.Call

end
