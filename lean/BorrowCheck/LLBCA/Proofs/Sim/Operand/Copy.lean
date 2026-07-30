/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy — Copy typing, canonical-form, and conversion
  infrastructure used by the operand simulation.
-/
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-! ### ToBC / subtyping inversions for shared borrows and loans -/

theorem toBC_shrBorrow_inv {v : Value} {α : Lifetime} {τ_b : BC.Value}
    (h : ToBC v (.shrBorrow α τ_b)) :
    ∃ ℓ P, v = .shrBorrow ℓ P α τ_b := by
  cases h with
  | shrBorrow hv hτ => injection hτ with h1 h2; subst h1; subst h2; exact ⟨_, _, hv⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

/-- Inversion of subtyping into a shared-borrow type. Either the subtype is a shared borrow, or a
    loan under a dead lifetime. -/
theorem subtype_shrBorrow_right_inv {Γ : LftCtx} {σ : BC.Value} {β : Lifetime} {τ' : BC.Value}
    (h : BC.Subtype Γ σ (.shrBorrow β τ')) :
    (∃ α τ, σ = .shrBorrow α τ)
    ∨ (∃ α τ, σ = .mutLoan α τ ∧ BC.LftDead Γ α)
    ∨ (∃ α τ, σ = .shrLoan α τ ∧ BC.LftDead Γ α)
    ∨ (BC.Forgettable Γ none σ ∧ BC.LftDead Γ β ∧
      BC.Compat σ (.shrBorrow β τ')) := by
  cases h with
  | refl he => exact Or.inl ⟨_, _, he⟩
  | shrBorrow hv0 _ _ _ => exact Or.inl ⟨_, _, hv0⟩
  | mutBorrow _ hb _ _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | mutBorrowDeadRight he _ _ _ => cases he
  | shrBorrowDeadRight he hdead hforget hc =>
      injection he with hβ hτ
      subst hβ
      subst hτ
      exact Or.inr (Or.inr (Or.inr ⟨hforget, hdead, hc⟩))
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-- Inversion of subtyping into a shared-loan type. Either the subtype is a shared loan (`refl`
    or `Subtype-SharedLoan`), a value subtyping the loan body (`Subtype-SharedLoan-Right`), or a
    loan under a dead lifetime. -/
theorem subtype_shrLoan_right_inv {Γ : LftCtx} {σ : BC.Value} {β : Lifetime} {τ' : BC.Value}
    (h : BC.Subtype Γ σ (.shrLoan β τ')) :
    (∃ α τ, σ = .shrLoan α τ ∧ BC.Subtype Γ τ τ')
    ∨ (BC.Subtype Γ σ τ')
    ∨ (∃ α τ, σ = .mutLoan α τ ∧ BC.LftDead Γ α)
    ∨ (∃ α τ, σ = .shrLoan α τ ∧ BC.LftDead Γ α) := by
  cases h with
  | refl he => subst he; exact Or.inl ⟨_, _, rfl, BC.Subtype.refl rfl⟩
  | shrLoan hv0 hv1 _ hs => injection hv1 with hβ hτ; subst hβ; subst hτ; exact Or.inl ⟨_, _, hv0, hs⟩
  | shrLoanRight hv0 hv1 hs =>
      subst hv0; injection hv1 with _ hτ; subst hτ; exact Or.inr (Or.inl hs)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he _ _ _ => cases he
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, hv0, hdead⟩))
  | mutLoanRight _ hb _ => simp at hb

/-- **Canonical forms for shared borrows.** Under the liveness invariant, a value of
    shared-borrow type is a shared borrow. -/
theorem canonical_forms_shrBorrow {Γ : LftCtx} {Ω : Env}
    {v : Value} {β : Lifetime} {τ_b : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v) (hβ : BC.LftLive Γ β)
    (h : HasType Γ Ω v (.shrBorrow β τ_b)) :
    ∃ ℓ P α τ, v = .shrBorrow ℓ P α τ := by
  cases h with
  | intro hsub hto =>
    obtain ⟨ℓ, P, htarget⟩ := toBC_shrBorrow_inv hto
    cases hsub
    case refl he =>
      subst_vars
      exact ⟨_, _, _, _, rfl⟩
    case shrBorrow hle hs hsource htarget' =>
      exact ⟨_, _, _, _, hsource⟩
    case mutBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case bot => simp_all
    case botBotEmpty => simp_all
    case botBotSameValue hc htoInner hcompatInner hsource htarget' =>
      have hfalse := htarget.symm.trans htarget'
      simp at hfalse
    case botBotValue => simp_all
    case mutLoanRight => simp_all
    case shrLoanRight => simp_all
/-
  obtain ⟨σ, hto, hsub⟩ := h
  rcases subtype_shrBorrow_right_inv hsub with
    ⟨α, τ, hσ⟩ |
    ⟨α, τ, hml, hdead⟩ |
    ⟨α, τ, hsl, hdead⟩ |
    ⟨_, hdead, _⟩
  · subst hσ; obtain ⟨ℓ, P, hv⟩ := toBC_shrBorrow_inv hto; exact ⟨_, _, _, _, hv⟩
  · rcases toBC_mutLoan_inv (hml ▸ hto) with
      ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩
    · subst hv; exact absurd hal.2.1 (lftDead_not_live hwf hdead)
    · subst hv; exact absurd hal.2.1 (lftDead_not_live hwf hdead)
  · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv
    exact absurd hal.1 (lftDead_not_live hwf hdead)
  · exact absurd hβ (lftDead_not_live hwf hdead)
-/

end BorrowCheck.LLBCA
