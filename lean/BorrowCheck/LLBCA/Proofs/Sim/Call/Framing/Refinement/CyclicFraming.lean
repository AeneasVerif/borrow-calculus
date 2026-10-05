module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.CyclicSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem cyclic_snapshot_refines_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (houter : Env.OuterFramesFrozen Γ₀ Ω.outFrames) :
    ∃ bases : LoanId → BC.Value,
      (∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τp τc : BC.Value} {c : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τp τc c) → bases ℓ = c.toBC) ∧
      CyclicPreparation D Δ Γ Ω (Ω.cyclicSnapshot bases) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshot bases) ∧
      (Ω.cyclicSnapshot bases).outFrames.toBC = Ω.outFrames.toBC ∧
      (∀ b ∈ (Ω.cyclicSnapshot bases).bindings, ∀ {Q name w},
        Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      Env.OuterFramesFrozen Γ₀ (Ω.cyclicSnapshot bases).outFrames := by
  obtain ⟨bases, ht, hr, hi, hv, himages, hlen, hbc⟩ :=
    hinv.cyclicSnapshot_refines
  obtain ⟨hlives, hvars'⟩ := snapshot_binding_provenance hinv ht hvars
  have hframes := refine_frames hr
  have hcaller := (bindingImages_frame_images Ω.elems (Ω.cyclicSnapshot bases).elems
    hframes.symm himages).2
  exact ⟨bases, ht, ⟨hr, hv, himages, hlen⟩, hi, hcaller, hvars',
    binding_validity_caller_frozen hframes.symm hlives houter⟩

end BorrowCheck.LLBCA.Call
