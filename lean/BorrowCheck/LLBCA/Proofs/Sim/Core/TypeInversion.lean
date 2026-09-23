module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A hidden mutable loan whose functional image is the supplied BC value. -/
def Value.HiddenMutLoan (v : Value) (τ : BC.Value) : Prop :=
  ∃ (ℓ : LoanId) (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value),
    v = .mutLoan false ℓ α₀ α τ_f τs ∧ latestFuture τ_f τs = τ

/-- Well-formedness and liveness exclude a hidden ordinary mutable loan. -/
theorem Value.HiddenMutLoan.absurd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (h : v.HiddenMutLoan τ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hal : v.AllValidLifetimes Γ) :
    False := by
  obtain ⟨ℓ, α₀, α, τ_f, τs, rfl, -⟩ := h
  exact (hwf.2.1 rfl).not_live hal.2.1

/-- A hidden cyclic mutable loan with the supplied functional image. -/
def Value.HiddenCyclicMutLoan (v : Value) (τ : BC.Value) : Prop :=
  ∃ (ℓ : LoanId) (α : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value),
    v = .cyclicMutLoan false ℓ α τ_f τs ∧ latestFuture τ_f τs = τ

private theorem Value.HiddenCyclicMutLoan.empty_lifetime {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : v.HiddenCyclicMutLoan τ)
    (hwf : v.WellFormed D Δ Γ Α)
    (hal : v.AllValidLifetimes Γ) :
    ∃ (ℓ : LoanId) (τ_f : BC.Value) (τs : List BC.Value),
      v = .cyclicMutLoan false ℓ none τ_f τs ∧ latestFuture τ_f τs = τ := by
  obtain ⟨ℓ, α, τ_f, τs, rfl, hlatest⟩ := h
  cases α with
  | none => exact ⟨ℓ, τ_f, τs, rfl, hlatest⟩
  | some a => exact absurd hal.1 (hwf.1 rfl).not_live

/-- A hidden shared loan exposes its payload's total functional image. -/
def Value.HiddenShrLoan (v : Value) (τ : BC.Value) : Prop :=
  ∃ (ℓ : LoanId) (α : Option Lifetime) (v_inner : Value),
    v = .shrLoan false ℓ α v_inner ∧ v_inner.toBC = τ

theorem toBC_box_inv {v : Value} {τ : BC.Value}
    (h : v.toBC = .box τ) :
    (∃ v', v = .box v' ∧ v'.toBC = τ) ∨
    v.HiddenMutLoan (.box τ) ∨
    v.HiddenCyclicMutLoan (.box τ) ∨
    v.HiddenShrLoan (.box τ) := by
  apply Value.toBC_cases h
  case box =>
    intro inner image hv hinner hτ
    cases BC.Value.box.inj hτ
    exact Or.inl ⟨inner, hv, hinner⟩
  case mutLoanHidden =>
    intro ℓ α₀ α τ_f τs hv hτ
    exact Or.inr (Or.inl ⟨ℓ, α₀, α, τ_f, τs, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
    intro ℓ α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, α, τ_f, τs, hv, hτ.symm⟩))
  case shrLoanHidden =>
    intro ℓ α inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr ⟨ℓ, α, inner, hv, hinner⟩))
  case lit | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | bot =>
    intros
    simp only [BC.Literal.Val.toType, reduceCtorEq] at *

/-- Raw constructor inversion retains the optional lifetime list, which
    conversion ignores. Only a separate WF premise forces that list to None. -/
theorem toBC_cons_inv {v : Value} {T : String} {n : Nat}
    {τs μs : List BC.Value}
    (h : v.toBC = .cons T n τs μs) :
    (∃ (αs? : Option (List (Option Lifetime))) (vs : List Value),
      v = .adt T n true αs? τs vs ∧
      vs.length = μs.length ∧
      ∀ k (hk : k < vs.length) (hk' : k < μs.length),
        vs[k].toBC = μs[k]) ∨
    v.HiddenMutLoan (.cons T n τs μs) ∨
    v.HiddenCyclicMutLoan (.cons T n τs μs) ∨
    v.HiddenShrLoan (.cons T n τs μs) := by
  apply Value.toBC_cases h
  case cons =>
    intro T' n' αs' τs' vs fields hv hlen hfields hτ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := BC.Value.cons.inj hτ
    exact Or.inl ⟨αs', vs, hv, hlen, fun k hk _ => hfields k hk⟩
  case mutLoanHidden =>
    intro ℓ α₀ α τ_f τs hv hτ
    exact Or.inr (Or.inl ⟨ℓ, α₀, α, τ_f, τs, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
    intro ℓ α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, α, τ_f, τs, hv, hτ.symm⟩))
  case shrLoanHidden =>
    intro ℓ α inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr ⟨ℓ, α, inner, hv, hinner⟩))
  case lit | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [BC.Literal.Val.toType, reduceCtorEq] at *

theorem toBC_tuple_inv {v : Value} {τs : List BC.Value}
    (h : v.toBC = .tuple τs) :
    (∃ vs, v = .tuple vs ∧
      vs.length = τs.length ∧
      ∀ i (hi : i < vs.length) (hi' : i < τs.length),
        vs[i].toBC = τs[i]) ∨
    v.HiddenMutLoan (.tuple τs) ∨
    v.HiddenCyclicMutLoan (.tuple τs) ∨
    v.HiddenShrLoan (.tuple τs) := by
  apply Value.toBC_cases h
  case tuple =>
    intro vs fields hv hτ hlen hfields
    cases BC.Value.tuple.inj hτ
    exact Or.inl ⟨vs, hv, hlen, fun i hi _ => hfields i hi⟩
  case mutLoanHidden =>
    intro ℓ α₀ α τ_f τs hv hτ
    exact Or.inr (Or.inl ⟨ℓ, α₀, α, τ_f, τs, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
    intro ℓ α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, α, τ_f, τs, hv, hτ.symm⟩))
  case shrLoanHidden =>
    intro ℓ α inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr ⟨ℓ, α, inner, hv, hinner⟩))
  case lit | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [BC.Literal.Val.toType, reduceCtorEq] at *

theorem toBC_mutBorrow_inv {v : Value} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} (h : v.toBC = .mutBorrow α τ_p τ_c) :
    (∃ ℓ α₀ v_cur,
      v = .mutBorrow ℓ α₀ α τ_p v_cur ∧ v_cur.toBC = τ_c) ∨
    (∃ v_inner, v = .deadMutBorrow α τ_p τ_c v_inner) ∨
    (∃ ℓ v_c, v = .cyclicMutBorrow ℓ α τ_p τ_c v_c) ∨
    v.HiddenMutLoan (.mutBorrow α τ_p τ_c) ∨
    v.HiddenCyclicMutLoan (.mutBorrow α τ_p τ_c) ∨
    v.HiddenShrLoan (.mutBorrow α τ_p τ_c) := by
  apply Value.toBC_cases h
  case mutBorrow =>
    intro ℓ α₀ α' promise inner current hv hinner hτ
    obtain ⟨rfl, rfl, rfl⟩ := BC.Value.mutBorrow.inj hτ
    exact Or.inl ⟨ℓ, α₀, inner, hv, hinner⟩
  case deadMutBorrow =>
    intro α' promise current inner hv hτ
    obtain ⟨rfl, rfl, rfl⟩ := BC.Value.mutBorrow.inj hτ
    exact Or.inr (Or.inl ⟨inner, hv⟩)
  case cyclicMutBorrow =>
    intro ℓ α' promise current inner hv hτ
    obtain ⟨rfl, rfl, rfl⟩ := BC.Value.mutBorrow.inj hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, inner, hv⟩))
  case mutLoanHidden =>
    intro ℓ α₀ α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α₀, α, τ_f, τs, hv, hτ.symm⟩)))
  case cyclicMutLoanHidden =>
    intro ℓ α τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α, τ_f, τs, hv, hτ.symm⟩))))
  case shrLoanHidden =>
    intro ℓ α inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ℓ, α, inner, hv, hinner⟩))))
  case lit | var | tuple | mutLoanVisible | adt | cons | virtualMutLoan
      | cyclicMutLoanVisible | fakeMutLoan | shrLoanVisible | shrBorrow
      | deadShrBorrow | box | bot =>
    intros
    simp only [BC.Literal.Val.toType, reduceCtorEq] at *

theorem toBC_mutLoan_inv {v : Value} {α : Option Lifetime}
    {τ : BC.Value} (h : v.toBC = .mutLoan α τ) :
    (∃ ℓ α₀ α' τ_f τs,
      v = .mutLoan true ℓ α₀ α' τ_f τs ∧
      α = some α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ ℓ α' τ_f τs,
      v = .cyclicMutLoan true ℓ α' τ_f τs ∧
      α = α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ α₀ α' v_inner τ_f τs,
      v = .virtualMutLoan α₀ α' v_inner τ_f τs ∧
      α = some α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ v_inner, v = .fakeMutLoan α v_inner ∧ v_inner.toBC = τ) ∨
    v.HiddenMutLoan (.mutLoan α τ) ∨
    v.HiddenCyclicMutLoan (.mutLoan α τ) ∨
    v.HiddenShrLoan (.mutLoan α τ) := by
  apply Value.toBC_cases h
  case mutLoanVisible =>
    intro ℓ α₀ α' τ_f τs hv hτ
    obtain ⟨hα, hfuture⟩ := BC.Value.mutLoan.inj hτ
    exact Or.inl ⟨ℓ, α₀, α', τ_f, τs, hv, hα, hfuture.symm⟩
  case cyclicMutLoanVisible =>
    intro ℓ α' τ_f τs hv hτ
    obtain ⟨hα, hfuture⟩ := BC.Value.mutLoan.inj hτ
    exact Or.inr (Or.inl ⟨ℓ, α', τ_f, τs, hv, hα, hfuture.symm⟩)
  case virtualMutLoan =>
    intro α₀ α' inner τ_f τs hv hτ
    obtain ⟨hα, hfuture⟩ := BC.Value.mutLoan.inj hτ
    exact Or.inr (Or.inr (Or.inl ⟨α₀, α', inner, τ_f, τs, hv, hα, hfuture.symm⟩))
  case fakeMutLoan =>
    intro α' inner image hv hinner hτ
    obtain ⟨rfl, rfl⟩ := BC.Value.mutLoan.inj hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨inner, hv, hinner⟩)))
  case mutLoanHidden =>
    intro ℓ α₀ α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α₀, α', τ_f, τs, hv, hτ.symm⟩))))
  case cyclicMutLoanHidden =>
    intro ℓ α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨ℓ, α', τ_f, τs, hv, hτ.symm⟩)))))
  case shrLoanHidden =>
    intro ℓ α' inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ℓ, α', inner, hv, hinner⟩)))))
  case lit | var | tuple | mutBorrow | adt | cons | deadMutBorrow
      | cyclicMutBorrow | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [BC.Literal.Val.toType, reduceCtorEq] at *

theorem toBC_shrLoan_inv {v : Value} {α : Option Lifetime}
    {τ : BC.Value} (h : v.toBC = .shrLoan α τ) :
    (∃ ℓ v_inner, v = .shrLoan true ℓ α v_inner ∧ v_inner.toBC = τ) ∨
    v.HiddenMutLoan (.shrLoan α τ) ∨
    v.HiddenCyclicMutLoan (.shrLoan α τ) ∨
    v.HiddenShrLoan (.shrLoan α τ) := by
  apply Value.toBC_cases h
  case shrLoanVisible =>
    intro ℓ α' inner image hv hinner hτ
    obtain ⟨rfl, rfl⟩ := BC.Value.shrLoan.inj hτ
    exact Or.inl ⟨ℓ, inner, hv, hinner⟩
  case mutLoanHidden =>
    intro ℓ α₀ α' τ_f τs hv hτ
    exact Or.inr (Or.inl ⟨ℓ, α₀, α', τ_f, τs, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
    intro ℓ α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, α', τ_f, τs, hv, hτ.symm⟩))
  case shrLoanHidden =>
    intro ℓ α' inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr ⟨ℓ, α', inner, hv, hinner⟩))
  case lit | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrBorrow | deadShrBorrow | box | bot =>
    intros
    simp only [BC.Literal.Val.toType, reduceCtorEq] at *

theorem toBC_shrBorrow_inv {v : Value} {α : Option Lifetime}
    {τ_b : BC.Value} (h : v.toBC = .shrBorrow α τ_b) :
    (∃ ℓ P α₀ τ₀, v = .shrBorrow ℓ P α₀ τ₀ α τ_b) ∨
    (∃ v_inner, v = .deadShrBorrow α τ_b v_inner) ∨
    v.HiddenMutLoan (.shrBorrow α τ_b) ∨
    v.HiddenCyclicMutLoan (.shrBorrow α τ_b) ∨
    v.HiddenShrLoan (.shrBorrow α τ_b) := by
  apply Value.toBC_cases h
  case shrBorrow =>
    intro ℓ P α₀ τ₀ α' image hv hτ
    obtain ⟨rfl, rfl⟩ := BC.Value.shrBorrow.inj hτ
    exact Or.inl ⟨ℓ, P, α₀, τ₀, hv⟩
  case deadShrBorrow =>
    intro α' image inner hv hτ
    obtain ⟨rfl, rfl⟩ := BC.Value.shrBorrow.inj hτ
    exact Or.inr (Or.inl ⟨inner, hv⟩)
  case mutLoanHidden =>
    intro ℓ α₀ α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, α₀, α', τ_f, τs, hv, hτ.symm⟩))
  case cyclicMutLoanHidden =>
    intro ℓ α' τ_f τs hv hτ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, α', τ_f, τs, hv, hτ.symm⟩)))
  case shrLoanHidden =>
    intro ℓ α' inner image hv hinner hτ
    subst hτ
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ℓ, α', inner, hv, hinner⟩)))
  case lit | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
      | shrLoanVisible | box | bot =>
    intros
    simp only [BC.Literal.Val.toType, reduceCtorEq] at *

end BorrowCheck.LLBCA

end
