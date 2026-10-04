module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.InitialSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Full selected initial-refinement step with the caller's exact BC image,
original opaque payloads, and original older-outer-frame validity. -/
theorem initial_refine_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ'₀ τ : BC.Value} {α : Option Lifetime}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w},
      Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (houter : Env.OuterFramesFrozen Γ₀ Ω.outFrames)
    (hr : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hs : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hlive : ∀ Ξ, τ₀.AllValidLifetimes Ξ → τ'₀.AllValidLifetimes Ξ)
    (hguard : BCValueAllFrozenDeep Γ τ₀ → BCValueAllFrozenDeep Γ τ'₀)
    (hlink : (Value.shrBorrow ℓ P α₀ τ'₀ α τ).SharedBorrowLinked D Δ Γ S Ω)
    (hw : EnvWrite Ω π (.shrBorrow ℓ P α₀ τ'₀ α τ) Ω') :
    Refine D Δ Γ S Ω Ω' ∧ Env.SimInvariant D Δ Γ S [] Ω' ∧
      Ω'.outFrames.toBC = Ω.outFrames.toBC ∧
      (∀ b ∈ Ω'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      Env.OuterFramesFrozen Γ₀ Ω'.outFrames := by
  have href := hw.initialRefine hinv hr hs hlive hguard hlink
  have hi := href.preserves hinv
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hold := Env.wellFormed_read_at hwf.bindingsWf hr
  have hsR := ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S hs
    ((hs.wellFormed_iff hwf.declsWf).mpr hold.2.2.1)
  have hviews := hw.initialViews_at hr hsR
  have hframes := write_frames hw
  have hcaller := (bindingImages_frame_images Ω.elems Ω'.elems hframes.symm
    hviews.bindingImages).2
  exact ⟨href, hi, hcaller, initial_write_var_frozen hf hlive hguard hvars hr hw,
    binding_validity_caller_frozen hframes.symm
      (initial_write_binding_validity hlive hr hw) houter⟩

end BorrowCheck.LLBCA.Call
