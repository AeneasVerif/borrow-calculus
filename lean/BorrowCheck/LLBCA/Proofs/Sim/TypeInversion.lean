import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

theorem subtype_box_right_inv {Δ : TyVarCtx} {Γ : LftCtx} {σ τ : BC.Value}
    (h : BC.Subtype D Δ.toBC Γ σ (.box τ)) :
    (∃ σ', σ = .box σ' ∧ BC.Subtype D Δ.toBC Γ σ' τ) ∨
    (∃ α τ0, σ = .mutLoan α τ0 ∧ LftDead Γ α) ∨
    (∃ α τ0, σ = .shrLoan α τ0 ∧ LftDead Γ α) := by
  cases h with
  | refl he =>
      exact Or.inl ⟨τ, he, .refl rfl⟩
  | box hv0 hv1 hs =>
      injection hv1 with hτ
      subst hτ
      exact Or.inl ⟨_, hv0, hs⟩
  | mutLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | tuple _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he _ _ _ _ => cases he
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ _ => simp at hb
  | mutLoanSame _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb
  | adt _ hb _ _ _ _ _ _ _ => simp at hb
  | cons _ hb _ _ _ => simp at hb
  | consAdt _ hb _ _ _ _ _ => simp at hb
  | adtStruct _ hb _ _ _ _ _ _ => simp at hb

theorem subtype_tuple_right_inv {Δ : TyVarCtx} {Γ : LftCtx} {σ : BC.Value}
    {τs : List BC.Value}
    (h : BC.Subtype D Δ.toBC Γ σ (.tuple τs)) :
    (∃ σs, σ = .tuple σs ∧
      σs.length = τs.length ∧
      ∀ i (hi : i < σs.length) (hi' : i < τs.length),
        BC.Subtype D Δ.toBC Γ σs[i] τs[i]) ∨
    (∃ α τ0, σ = .mutLoan α τ0 ∧ LftDead Γ α) ∨
    (∃ α τ0, σ = .shrLoan α τ0 ∧ LftDead Γ α) := by
  cases h with
  | refl he =>
      exact Or.inl ⟨τs, he, rfl, fun _ _ _ => .refl rfl⟩
  | tuple hv0 hv1 hlen hsubs =>
      injection hv1 with hτs
      subst hτs
      exact Or.inl ⟨_, hv0, hlen, fun i hi _ => hsubs i hi⟩
  | mutLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he _ _ _ _ => cases he
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ _ => simp at hb
  | mutLoanSame _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb
  | adt _ hb _ _ _ _ _ _ _ => simp at hb
  | cons _ hb _ _ _ => simp at hb
  | consAdt _ hb _ _ _ _ _ => simp at hb
  | adtStruct _ hb _ _ _ _ _ _ => simp at hb

theorem subtype_mutBorrow_right_inv {Δ : TyVarCtx} {Γ : LftCtx} {σ : BC.Value}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : BC.Subtype D Δ.toBC Γ σ (.mutBorrow α τ_p τ_c)) :
    (∃ β σ_p σ_c, σ = .mutBorrow β σ_p σ_c ∧
      BC.Subtype D Δ.toBC Γ σ_c τ_c) ∨
    (∃ γ τ0, σ = .mutLoan γ τ0 ∧ LftDead Γ γ) ∨
    (∃ γ τ0, σ = .shrLoan γ τ0 ∧ LftDead Γ γ) ∨
    (BC.Forgettable D Δ.toBC Γ false σ ∧ LftDead Γ α ∧
      BC.Compat D σ (.mutBorrow α τ_p τ_c)) := by
  cases h with
  | refl he =>
      exact Or.inl ⟨α, τ_p, τ_c, he, .refl rfl⟩
  | mutBorrow hv0 hv1 _ _ hsc =>
      injection hv1 with _ _ h3
      subst h3
      exact Or.inl ⟨_, _, _, hv0, hsc⟩
  | mutLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | mutBorrowDeadRight he hdead hforget _ hc =>
      injection he with hα hτp hτc
      subst hα
      subst hτp
      subst hτc
      exact Or.inr (Or.inr (Or.inr ⟨hforget, hdead, hc⟩))
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | tuple _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ _ => simp at hb
  | mutLoanSame _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb
  | adt _ hb _ _ _ _ _ _ _ => simp at hb
  | cons _ hb _ _ _ => simp at hb
  | consAdt _ hb _ _ _ _ _ => simp at hb
  | adtStruct _ hb _ _ _ _ _ _ => simp at hb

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
