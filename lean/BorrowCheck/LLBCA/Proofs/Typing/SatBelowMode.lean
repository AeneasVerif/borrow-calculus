/-
  BorrowCheck.LLBCA.Proofs.Typing.SatBelowMode — basic lemmas on `Value.SatBelowMode` (the hidden
  constraints recorded below the mode hold), the hypothesis of `SharedSubtypeVT.trans` and of the
  view transports. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.ViewSat
public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints

@[expose] public section

namespace BorrowCheck.LLBCA

namespace Value.SatBelowMode

variable {Γ' : LftCtx} {H : Finset Lifetime}

theorem sharedStrict {v : Value} : Value.SatBelowMode Γ' H .sharedStrict v := by
  intro ρ h
  cases h

theorem modeStrict {m : BC.ExtSubtypeMode} {v : Value} :
    Value.SatBelowMode Γ' H m.strict v := by
  intro ρ h
  cases m with
  | sharedExists _ => cases h
  | regular => cases h
  | fnptr => cases h
  | sharedStrict => cases h

/-- A component whose recorded constraints (in every `shared-exists(λ)`) are among those of
    `v`. -/
theorem sub {m : BC.ExtSubtypeMode} {v w : Value}
    (hsub : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w ⊆
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v)
    (h : Value.SatBelowMode Γ' H m v) : Value.SatBelowMode Γ' H m w :=
  fun ρ hm «λ» hlam hle c hc => h ρ hm «λ» hlam hle c (hsub «λ» hc)

/-- A component recording the same constraints as `v` in every `shared-exists(λ)`. -/
theorem child {m : BC.ExtSubtypeMode} {v w : Value}
    (heq : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v =
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w)
    (h : Value.SatBelowMode Γ' H m v) : Value.SatBelowMode Γ' H m w :=
  h.sub (fun «λ» => (heq «λ»).symm.subset)

/-- The content `w` of a mutable borrow or a reserved loan `v` of initial lifetime `α₀`, seen
    in the mode `cross(Γ', shared-exists(ρ), γ)` for a witness `γ ≤ α₀`. -/
theorem cross {ρ γ : Option Lifetime} {α₀ : Lifetime} {v w : Value}
    (hγ : BC.LftLe Γ' γ (some α₀))
    (heq : ∀ «λ» : Lifetime, BC.LftLe Γ' (some «λ») (some α₀) →
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v =
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w)
    (h : Value.SatBelowMode Γ' H (.sharedExists ρ) v) :
    Value.SatBelowMode Γ' H (BC.ExtSubtypeMode.cross Γ' (.sharedExists ρ) γ) w := by
  intro ρc hc «λ» hlam hle c hcm
  simp only [BC.ExtSubtypeMode.cross] at hc
  by_cases h₁ : BC.LftLe Γ' ρ γ
  case pos =>
    rw [if_pos h₁] at hc
    cases hc
    have hα : BC.LftLe Γ' (some «λ») (some α₀) := (hle.trans h₁).trans hγ
    rw [← heq «λ» hα] at hcm
    exact h ρc rfl «λ» hlam hle c hcm
  case neg =>
    rw [if_neg h₁] at hc
    by_cases h₂ : BC.LftLe Γ' γ ρ
    case pos =>
      rw [if_pos h₂] at hc
      cases hc
      cases ρ with
      | none => exact absurd (BC.LftLe.deadLe BC.LftDead.empty) h₁
      | some ρ₀ =>
          have hα : BC.LftLe Γ' (some «λ») (some α₀) := hle.trans hγ
          rw [← heq «λ» hα] at hcm
          exact h ρ₀ rfl «λ» hlam (hle.trans h₂) c hcm
    case neg =>
      rw [if_neg h₂] at hc
      cases hc

end Value.SatBelowMode

/-- The content of a mutable borrow of initial lifetime `α₀`, seen in the mode reached by
    crossing it with a witness `γ ≤ α₀` (`SharedSubtype-MutableBorrow-Exists`). -/
theorem Value.SatBelowMode.crossMutBorrow {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} {ρ γ : Option Lifetime} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hm : m = .sharedExists ρ) (hγ : BC.LftLe Γ' γ (some α₀))
    (h : Value.SatBelowMode Γ' H m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    Value.SatBelowMode Γ' H (BC.ExtSubtypeMode.cross Γ' m γ) v_c := by
  subst hm
  exact h.cross hγ (fun «λ» hα => by
    simp only [Value.sharedHiddenConstraints, BC.ExtSubtypeMode.cross, if_pos hα])

/-- The content of a reserved loan of initial lifetime `α₀`, seen in the mode reached by
    crossing it with a witness `γ ≤ α₀` (`SharedSubtype-ReservedLoan-Exists`). -/
theorem Value.SatBelowMode.crossResLoan {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} {ρ γ : Option Lifetime} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (hm : m = .sharedExists ρ) (hγ : BC.LftLe Γ' γ (some α₀))
    (h : Value.SatBelowMode Γ' H m (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) :
    Value.SatBelowMode Γ' H (BC.ExtSubtypeMode.cross Γ' m γ) v_c := by
  subst hm
  exact h.cross hγ (fun «λ» hα => by
    simp only [Value.sharedHiddenConstraints, BC.ExtSubtypeMode.cross, if_pos hα])

/-- With no excluded lifetime, the hypothesis gives the recorded constraints of `v` in its own
    mode (the hypothesis of `SharedSubtypeVT.trans`). -/
theorem Value.SatBelowMode.shc {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    (h : Value.SatBelowMode Γ' ∅ m v) :
    ∀ c ∈ Value.sharedHiddenConstraints Γ' m v, BC.LftLe Γ' (some c.shorter) (some c.longer) := by
  intro c hc
  obtain ⟨ρ, hm, -⟩ := Value.sharedHiddenConstraints_witness v m c hc
  subst hm
  exact h ρ rfl ρ (Finset.notMem_empty ρ) (BC.LftLe.refl rfl) c hc

/-- **The hypothesis of `SharedSubtypeVT.trans` from the provenance of the mode**: the
    saturation below the mode lifetime gives the recorded constraints below it. -/
theorem Value.ShcProv.satBelowMode {Γ : LftCtx} {Ω : Env} {m : BC.ExtSubtypeMode} {v : Value}
    (h : Value.ShcProv Γ Ω m v) : Value.SatBelowMode Γ ∅ m v := by
  intro ρ hm «λ» _ hle
  exact Value.ShcProv.shc (m := .sharedExists (some «λ»)) (fun ρ' hρ' => by
    cases hρ'
    exact (h ρ hm).mono hle)

end BorrowCheck.LLBCA

end
