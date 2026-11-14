/-
  BorrowCheck.BC.Proofs.BotPremises — the premises of Subtype-Bot from any trans-free derivation
  reaching a `⊥`, for a well-formed source.

  Used for the fold-field WRAP of an activated reserved loan (crate EO3): the field typing may
  reach the `⊥` from the reserved-loan type through Subtype-ReservedLoan-Left (activate, then
  `mut_loan β τ_f ≤ ⊥ A`) rather than by Subtype-Bot; the reserved-loan type is still forgettable,
  by Forgettable-Subtype against the forgettable `⊥ A` (Forgettable-Bot).
-/
module

public import BorrowCheck.BC.Proofs.TransFree

@[expose] public section

namespace BorrowCheck.BC

/-- **The premises of Subtype-Bot hold for any source below a `⊥`**: when `τ ≤ ⊥ A` (trans-free,
    by any rule) and `τ` is well formed, `τ` is forgettable (Forgettable-Subtype against
    Forgettable-Bot), compatible with `A`, and `A` is well formed. -/
theorem SubtypeTF.bot_premises {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ A : Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (h : SubtypeTF D Δ Γ Α τ (.bot A)) :
    Forgettable D Δ Γ Α false τ ∧ Compat D A τ ∧ A.WellFormed D Δ := by
  have hs := h.toSubtype
  have hc : Compat D τ (.bot A) := hs.wf_compat hD hw
  have hcA : Compat D (.bot A) A := .bot rfl (.refl rfl)
  exact ⟨.subtype hs (.bot rfl), .symm (.trans hc hcA),
    Value.WellFormed.bot_iff.mp (hs.wf_fwd hD hw)⟩

/-- **The reserved-loan type is forgettable from the premises of Subtype-ReservedLoan-Left**
    reaching a `⊥`: the activated future `mut_loan β τ_f ≤ ⊥ A`, with `τ_c ≤ e` (at the index
    filtered by `α`), `Forgettable(&∅ mut (τ_p | e))` and the compatibilities. The rule's
    derivation itself is `res(α, τ_p, τ_c, β, τ_f) ≤ ⊥ A`, so `SubtypeTF.bot_premises` applies. -/
theorem SubtypeTF.resLoanLeft_bot_premises {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α β : Option Lifetime} {τ_p τ_c τ_f e A : Value} (hD : D.WellFormed)
    (hw : (Value.resLoan α τ_p τ_c β τ_f).WellFormed D Δ)
    (hpc : Compat D τ_p τ_c) (hcf : Compat D τ_c τ_f)
    (hs : Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e) (hce : Compat D τ_c e)
    (hf : Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e))
    (hml : SubtypeTF D Δ Γ Α (.mutLoan β τ_f) (.bot A)) (hwp : τ_p.WellFormed D Δ) :
    Forgettable D Δ Γ Α false (.resLoan α τ_p τ_c β τ_f) ∧
      Compat D A (.resLoan α τ_p τ_c β τ_f) ∧ A.WellFormed D Δ :=
  SubtypeTF.bot_premises hD hw (.resLoanLeft rfl hpc hcf hs hce hf hml hwp)

end BorrowCheck.BC

end
