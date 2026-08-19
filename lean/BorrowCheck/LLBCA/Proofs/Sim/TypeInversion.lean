import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Helpers

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem toBC_box_inv {v : Value} {τ : BC.Value}
    (h : ToBC v (.box τ)) :
    ∃ v', v = .box v' ∧ ToBC v' τ := by
  cases h with
  | box hv hc hτ =>
      injection hτ with hτ'
      subst hτ'
      exact ⟨_, hv, hc⟩
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

theorem toBC_cons_inv {v : Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs μs : List BC.Value}
    (h : ToBC v (.cons T n αs τs μs)) :
    ∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Value)
      (vs : List Value),
      v = .adt T (some n) true αs₀ τs₀ αs τs vs ∧
      vs.length = μs.length ∧
      ∀ k (hk : k < vs.length) (hk' : k < μs.length),
        ToBC vs[k] μs[k] := by
  cases h with
  | cons hv hlen htos hτ =>
      injection hτ with hT hn hα hτ' hμ
      subst hT
      subst hn
      subst hα
      subst hτ'
      subst hμ
      exact ⟨_, _, _, hv, hlen, fun k hk _ => htos k hk⟩
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | box _ _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ

theorem toBC_tuple_inv {v : Value} {τs : List BC.Value}
    (h : ToBC v (.tuple τs)) :
    ∃ vs, v = .tuple vs ∧
      vs.length = τs.length ∧
      ∀ i (hi : i < vs.length) (hi' : i < τs.length),
        ToBC vs[i] τs[i] := by
  cases h with
  | tuple hv hτ hlen htos =>
      injection hτ with hτs
      subst hτs
      exact ⟨_, hv, hlen, fun i hi _ => htos i hi⟩
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

theorem toBC_mutBorrow_inv {v : Value} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} (h : ToBC v (.mutBorrow α τ_p τ_c)) :
    (∃ ℓ α₀ v_cur,
      v = .mutBorrow ℓ α₀ α τ_p v_cur ∧ ToBC v_cur τ_c) ∨
    (∃ v_inner, v = .deadMutBorrow α τ_p τ_c v_inner) := by
  cases h with
  | mutBorrow hv hc hτ =>
      injection hτ with hα hτp hτc
      subst hα
      subst hτp
      subst hτc
      exact Or.inl ⟨_, _, _, hv, hc⟩
  | deadMutBorrow hv hτ =>
      injection hτ with hα hτp hτc
      subst hα
      subst hτp
      subst hτc
      exact Or.inr ⟨_, hv⟩
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

theorem toBC_mutLoan_inv {v : Value} {α : Option Lifetime}
    {τ : BC.Value} (h : ToBC v (.mutLoan α τ)) :
    (∃ ℓ α₀ α' τ_f τs,
      v = .mutLoan ℓ α₀ α' τ_f τs ∧
      α = some α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ α₀ α' v_inner τ_f τs,
      v = .virtualMutLoan α₀ α' v_inner τ_f τs ∧
      α = some α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ v_inner, v = .fakeMutLoan α v_inner ∧ ToBC v_inner τ) := by
  cases h with
  | mutLoan hv hτ =>
      injection hτ with hα hfuture
      exact Or.inl ⟨_, _, _, _, _, hv, hα, hfuture.symm⟩
  | virtualMutLoan hv hτ =>
      injection hτ with hα hfuture
      exact Or.inr (Or.inl
        ⟨_, _, _, _, _, hv, hα, hfuture.symm⟩)
  | fakeMutLoan hv hinner hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact Or.inr (Or.inr ⟨_, hv, hinner⟩)
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

theorem toBC_shrLoan_inv {v : Value} {α : Option Lifetime}
    {τ : BC.Value} (h : ToBC v (.shrLoan α τ)) :
    ∃ ℓ v_inner, v = .shrLoan ℓ α v_inner ∧ ToBC v_inner τ := by
  cases h with
  | shrLoan hv hc hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact ⟨_, _, hv, hc⟩
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

theorem toBC_shrBorrow_inv {v : Value} {α : Option Lifetime}
    {τ_b : BC.Value} (h : ToBC v (.shrBorrow α τ_b)) :
    (∃ ℓ P α₀ τ₀,
      v = .shrBorrow ℓ P α₀ τ₀ α τ_b) ∨
    (∃ v_inner, v = .deadShrBorrow α τ_b v_inner) := by
  cases h with
  | shrBorrow hv hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact Or.inl ⟨_, _, _, _, hv⟩
  | deadShrBorrow hv hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact Or.inr ⟨_, hv⟩
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

end BorrowCheck.LLBCA
