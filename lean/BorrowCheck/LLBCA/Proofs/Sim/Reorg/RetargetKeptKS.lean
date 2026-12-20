module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KeptKitKS
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # The kill-step kit across a one-binding retarget, `Env.RetargetFacts` form (round m197A)

`Env.SimKitKS.of_keptOne_m197A` (`Reorg/KeptKitKS.lean`) read off `Env.RetargetFacts`: m193C's
`Env.RetargetFacts.simKitKS_kept_m193C` (`reports/bc3-wC-m193.md` cp. 2.4). Round m200B:
`Env.RetargetFacts.simInvariantKept` calls `Env.SimKitKS.of_keptOne_m197A` directly. -/

variable {D : BC.DeclCtx}

/-- **`Env.SimKitKS` across a retarget of one binding `i`, the borrows of `i` off `C` kept**:
    the candidate replacement of the row `Env.SimKitOpen.subtypeRetargetKS` in
    `Env.RetargetFacts.simInvariantKept` (same `hkept`; `hresK` is the kill-step twin of `hres`). -/
theorem Env.RetargetFacts.simKitKS_kept_m193C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?) (C : PathElems → Prop)
    (hkept : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), π'.pos = i → ¬ C π'.projs →
      Ω'.OutsideCurFrame π' → EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ Ω'.VisiblePath π' → Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩)
    (hresK : Env.PassRowsKS_m193C D Δ Γ Ω' i C) :
    Env.SimKitKS D Δ Γ [] Ω' :=
  Env.SimKitKS.of_keptOne_m197A hinv h.bindings.anchors_eq h.hidden
    (h.bindings.hctx_eq (hu := h.upEq)) h.curLen hrest C hkept hresK

end BorrowCheck.LLBCA

end
