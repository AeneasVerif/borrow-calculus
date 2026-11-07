module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration

/-!
# The return of the carried covers of `outer_revealed_covered`

Proof-only (`reports/bc3-hcs-design-v16.md` §5.10, case `callBodyReturn`). The covers carried
through a callee body (`Env.RevealCarry`, `Env.KillCarry`) give, at the return, the part of the
caller's `outer_revealed_covered` that the callee's invariant does not carry
(`Env.CallerRevealedCovered`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The carried covers of the hard initial lifetimes in `F` that a context `Γ` does not freeze give
    the clauses of `outer_revealed_covered` in `Γ` of the lifetimes of `F`, with fewer hidden
    lifetimes. -/
theorem Env.RevealPayload.callerRevealedCovered {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {F : Finset Lifetime} {X X' : List Lifetime} {E Ω : Env}
    (h : Env.RevealPayload D Δ (Γ.extend X []) (F \ Γ.frozen) E)
    (hout : Ω.outFrames = E.outFrames) (hX : ∀ a ∈ X', a ∈ X) :
    Env.CallerRevealedCovered D Δ Γ F X' Ω := by
  intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, hF, hfz, _⟩
  rw [hout] at hmem
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x root Q₀ e R y c u hmem hvis hy hct hyc hu
    hfree hmb ⟨a, ha, Finset.mem_sdiff.mpr ⟨hF, hfz⟩⟩
  exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono (BC.Ctx.Le.extend_nil_subset Γ hX)⟩

end BorrowCheck.LLBCA.Call

end
