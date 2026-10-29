/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeDerefB — dereferencing a shared borrow in a
  bounded shared view (Lean-only proof device).

  The view of a shared loan's value at the initial type `τ₀` of a borrow, in
  `shared-exists(α₀)`, composes with a BC step `&α₀ τ₀ ≤ &β τ'` of the borrow type: the step is
  a chain of ExtSubtype-SharedBorrow steps of decreasing lifetimes
  (`BC.ExtSubtype.shrCore_chain`), and each one composes with the view lowered to its lifetime
  (SharedSubtype-Lower, bounded since the lifetimes stay below `α₀`) by
  `SharedSubtypeVTB.trans`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtShrSpine
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeUpToSatB

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLe)

/-- **Dereferencing a shared borrow in a bounded shared view**: the loan's value, seen at the
    borrow's initial type `τ₀` in `shared-exists(α)` with `α` bounded by `U`, is seen at `τ'` in
    `shared-exists(β)` when the shared borrow type `&α τ₀` is below `&β τ'` in a shared mode
    whose lifetime, if any, is not dead. -/
theorem SharedSubtypeVTB.shrBorrow_deref {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool} {m : BC.ExtSubtypeMode}
    (hm : m.IsShared) (hmlive : ∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ)
    (hD : D.WellFormed) {v : Value} {α β : Option Lifetime} {τ₀ τ' : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (hαU : ∀ u ∈ U, LftLe Γ α u)
    (hsatU : Value.SatBelowModes Γ ∅ U v) (hal : Value.AllValidLifetimes Γ v)
    (hv : SharedSubtypeVTB U D Δ Γ (.sharedExists α) v τ₀)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow α τ₀) (.shrBorrow β τ')) :
    SharedSubtypeVTB U D Δ Γ (.sharedExists β) v τ' := by
  have hfn : m ≠ .fnptr := by
    rcases hm with rfl | ⟨ρ, rfl⟩
    case inl => intro h; cases h
    case inr => intro h; cases h
  obtain ⟨-, hchain⟩ := hs.shrCore_chain ⟨rfl, rfl⟩ hmlive hfn trivial
  simp only [BC.Value.shrCore] at hchain
  have key : ∀ {x y : BC.Value}, BC.ShrCoreChain D Δ.toBC Γ.toLftCtx x y →
      ∀ {a : Option Lifetime} {σ : BC.Value}, x = .shrBorrow a σ → (∀ u ∈ U, LftLe Γ a u) →
      SharedSubtypeVTB U D Δ Γ (.sharedExists a) v σ →
      ∃ (b : Option Lifetime) (σ' : BC.Value), y = .shrBorrow b σ' ∧ (∀ u ∈ U, LftLe Γ b u) ∧
        SharedSubtypeVTB U D Δ Γ (.sharedExists b) v σ' := by
    intro x y hxy
    induction hxy with
    | refl =>
        intro a σ hx haU hva
        exact ⟨a, σ, hx, haU, hva⟩
    | tail _ hst ih =>
        intro a σ hx haU hva
        obtain ⟨b, σ₁, hy, hbU, hvb⟩ := ih hx haU hva
        obtain ⟨b₁, c, σ₂, σ₃, hy', hz, hge, hstep⟩ := hst
        rw [hy] at hy'
        simp only [BC.Value.shrBorrow.injEq, BC.LftVar.monadLift_inj] at hy'
        obtain ⟨rfl, rfl⟩ := hy'
        have hcU : ∀ u ∈ U, LftLe Γ c u := fun u hu => BC.LftLe.trans hge (hbU u hu)
        have hlow : SharedSubtypeVTB U D Δ Γ (.sharedExists c) v _ :=
          .lower rfl hge hbU hvb
        exact ⟨c, σ₃, hz, hcU, SharedSubtypeVTB.trans (BC.ExtSubtypeMode.isShared_sharedExists c)
          hD hwf (hsatU.atAny hcU) hsatU (fun _ _ => hal) hlow hstep⟩
  obtain ⟨b, σ', hy, -, hvb⟩ := key hchain rfl hαU hv
  simp only [BC.Value.shrBorrow.injEq, BC.LftVar.monadLift_inj] at hy
  obtain ⟨rfl, rfl⟩ := hy
  exact hvb

end BorrowCheck.LLBCA

end
