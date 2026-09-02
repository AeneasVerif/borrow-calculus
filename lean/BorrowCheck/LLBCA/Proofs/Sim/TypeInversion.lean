module

public import BorrowCheck.LLBCA.Proofs.Sim.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `v` is a mutable loan hidden from the BC view, whose BC image is `τ`.

    `ToBc-MutLoan-Hidden` erases the loan wrapper, so a hidden loan's BC image is
    an *arbitrary* BC value rather than a constructor application. A hidden loan
    is therefore a possible source of every BC shape, and appears as an extra
    alternative in each inversion of the conversion judgement below. -/
def Value.HiddenMutLoan (v : Value) (τ : BC.Value) : Prop :=
  ∃ (ℓ : LoanId) (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value),
    v = .mutLoan false ℓ α₀ α τ_f τs ∧ latestFuture τ_f τs = τ

/-- Outside reorganization every mutable loan is visible, so the hidden
    alternative of the inversions below is vacuous there: `Value.WellFormed`
    forces a hidden loan's current lifetime to be dead, while
    `Value.AllValidLifetimes` requires that same lifetime to be live in the
    *same* `Γ`. -/
theorem Value.HiddenMutLoan.absurd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (h : v.HiddenMutLoan τ)
    (hΓ : LftCtxWellFormed Γ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hal : v.AllValidLifetimes Γ) :
    False := by
  obtain ⟨ℓ, α₀, α, τ_f, τs, rfl, -⟩ := h
  exact hΓ.not_live_of_dead (hwf.2.1 rfl) hal.2.1

/-- `v` is a *cyclic* mutable loan hidden from the BC view, whose BC image is
    `τ`. `ToBc-CyclicMutLoan-Hidden` erases the loan wrapper exactly as
    `ToBc-MutLoan-Hidden` does, so it is a second source of every BC shape and
    appears as one more alternative in each inversion below. -/
def Value.HiddenCyclicMutLoan (v : Value) (τ : BC.Value) : Prop :=
  ∃ (ℓ : LoanId) (α : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value),
    v = .cyclicMutLoan false ℓ α τ_f τs ∧ latestFuture τ_f τs = τ

/-- Unlike a hidden *mutable* loan, a hidden **cyclic** mutable loan cannot be
    refuted outright. `Value.WellFormed` forces its current lifetime to be dead
    and `Value.AllValidLifetimes` forces it to be live, but a cyclic loan's
    lifetime is optional and `BC.LftLiveOpt Γ none` is `True`, so `α = ∅`
    satisfies both. What does follow is that the lifetime *is* `∅`. -/
private theorem Value.HiddenCyclicMutLoan.empty_lifetime {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : v.HiddenCyclicMutLoan τ)
    (hΓ : LftCtxWellFormed Γ)
    (hwf : v.WellFormed D Δ Γ Α)
    (hal : v.AllValidLifetimes Γ) :
    ∃ (ℓ : LoanId) (τ_f : BC.Value) (τs : List BC.Value),
      v = .cyclicMutLoan false ℓ none τ_f τs ∧ latestFuture τ_f τs = τ := by
  obtain ⟨ℓ, α, τ_f, τs, rfl, hlatest⟩ := h
  cases α with
  | none => exact ⟨ℓ, τ_f, τs, rfl, hlatest⟩
  | some a => exact absurd hal.1 (hΓ.not_live_of_dead (hwf.1 rfl))

/-- `v` is a shared loan hidden from the BC view, whose payload converts to `τ`.

    `ToBc-SharedLoan-Hidden` erases the loan wrapper exactly as the two
    mutable-loan hidden rules do, so it is a third source of every BC shape and
    appears as one more alternative in each inversion below.

    Unlike `Value.HiddenMutLoan` this alternative cannot be refuted from the BC
    shape alone: `Value.WellFormed`'s side condition on `.shrLoan false …` is
    that the loan is subsumed by an enclosing one recorded in `Α`, which says
    nothing about the payload's shape. Consumers peel the loan and recurse: the
    payload is a strict subterm and converts to the same BC value. -/
def Value.HiddenShrLoan (v : Value) (τ : BC.Value) : Prop :=
  ∃ (ℓ : LoanId) (α : Option Lifetime) (v_inner : Value),
    v = .shrLoan false ℓ α v_inner ∧ ToBC v_inner τ

theorem toBC_box_inv {v : Value} {τ : BC.Value}
    (h : ToBC v (.box τ)) :
    (∃ v', v = .box v' ∧ ToBC v' τ) ∨
    v.HiddenMutLoan (.box τ) ∨
    v.HiddenCyclicMutLoan (.box τ) ∨
    v.HiddenShrLoan (.box τ) := by
  cases h with
  | box hv hc hτ =>
      injection hτ with hτ'
      subst hτ'
      exact Or.inl ⟨_, hv, hc⟩
  | mutLoanHidden hv hτ =>
      exact Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩)
  | cyclicMutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hv, hτ.symm⟩))
  | cyclicMutLoanVisible _ hτ => simp at hτ
  | cyclicMutBorrow _ hτ => simp at hτ
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | mutLoanVisible _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoanVisible _ _ hτ => simp at hτ
  | shrLoanHidden hv hinner hτ =>
      subst hτ
      exact Or.inr (Or.inr (Or.inr (⟨_, _, _, hv, hinner⟩)))
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

theorem toBC_cons_inv {v : Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs μs : List BC.Value}
    (h : ToBC v (.cons T n αs τs μs)) :
    (∃ (vs : List Value),
      v = .adt T (some n) true αs τs vs ∧
      vs.length = μs.length ∧
      ∀ k (hk : k < vs.length) (hk' : k < μs.length),
        ToBC vs[k] μs[k]) ∨
    v.HiddenMutLoan (.cons T n αs τs μs) ∨
    v.HiddenCyclicMutLoan (.cons T n αs τs μs) ∨
    v.HiddenShrLoan (.cons T n αs τs μs) := by
  cases h with
  | cons hv hlen htos hτ =>
      injection hτ with hT hn hα hτ' hμ
      subst hT
      subst hn
      subst hα
      subst hτ'
      subst hμ
      exact Or.inl ⟨_, hv, hlen, fun k hk _ => htos k hk⟩
  | mutLoanHidden hv hτ =>
      exact Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩)
  | cyclicMutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hv, hτ.symm⟩))
  | cyclicMutLoanVisible _ hτ => simp at hτ
  | cyclicMutBorrow _ hτ => simp at hτ
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | mutLoanVisible _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoanVisible _ _ hτ => simp at hτ
  | shrLoanHidden hv hinner hτ =>
      subst hτ
      exact Or.inr (Or.inr (Or.inr (⟨_, _, _, hv, hinner⟩)))
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | box _ _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ

theorem toBC_tuple_inv {v : Value} {τs : List BC.Value}
    (h : ToBC v (.tuple τs)) :
    (∃ vs, v = .tuple vs ∧
      vs.length = τs.length ∧
      ∀ i (hi : i < vs.length) (hi' : i < τs.length),
        ToBC vs[i] τs[i]) ∨
    v.HiddenMutLoan (.tuple τs) ∨
    v.HiddenCyclicMutLoan (.tuple τs) ∨
    v.HiddenShrLoan (.tuple τs) := by
  cases h with
  | tuple hv hτ hlen htos =>
      injection hτ with hτs
      subst hτs
      exact Or.inl ⟨_, hv, hlen, fun i hi _ => htos i hi⟩
  | mutLoanHidden hv hτ =>
      exact Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩)
  | cyclicMutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hv, hτ.symm⟩))
  | cyclicMutLoanVisible _ hτ => simp at hτ
  | cyclicMutBorrow _ hτ => simp at hτ
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | box _ _ hτ => simp at hτ
  | mutLoanVisible _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoanVisible _ _ hτ => simp at hτ
  | shrLoanHidden hv hinner hτ =>
      subst hτ
      exact Or.inr (Or.inr (Or.inr (⟨_, _, _, hv, hinner⟩)))
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

theorem toBC_mutBorrow_inv {v : Value} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} (h : ToBC v (.mutBorrow α τ_p τ_c)) :
    (∃ ℓ α₀ v_cur,
      v = .mutBorrow ℓ α₀ α τ_p v_cur ∧ ToBC v_cur τ_c) ∨
    (∃ v_inner, v = .deadMutBorrow α τ_p τ_c v_inner) ∨
    (∃ ℓ v_c, v = .cyclicMutBorrow ℓ α τ_p τ_c v_c) ∨
    v.HiddenMutLoan (.mutBorrow α τ_p τ_c) ∨
    v.HiddenCyclicMutLoan (.mutBorrow α τ_p τ_c) ∨
    v.HiddenShrLoan (.mutBorrow α τ_p τ_c) := by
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
      exact Or.inr (Or.inl ⟨_, hv⟩)
  | cyclicMutBorrow hv hτ =>
      injection hτ with hα hτp hτc
      subst hα
      subst hτp
      subst hτc
      exact Or.inr (Or.inr (Or.inl ⟨_, _, hv⟩))
  | cyclicMutLoanVisible _ hτ => simp at hτ
  | mutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩)))
  | cyclicMutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hv, hτ.symm⟩))))
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoanVisible _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoanVisible _ _ hτ => simp at hτ
  | shrLoanHidden hv hinner hτ =>
      subst hτ
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, _, hv, hinner⟩)))))
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

theorem toBC_mutLoan_inv {v : Value} {α : Option Lifetime}
    {τ : BC.Value} (h : ToBC v (.mutLoan α τ)) :
    (∃ ℓ α₀ α' τ_f τs,
      v = .mutLoan true ℓ α₀ α' τ_f τs ∧
      α = some α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ ℓ α' τ_f τs,
      v = .cyclicMutLoan true ℓ α' τ_f τs ∧
      α = α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ α₀ α' v_inner τ_f τs,
      v = .virtualMutLoan α₀ α' v_inner τ_f τs ∧
      α = some α' ∧ latestFuture τ_f τs = τ) ∨
    (∃ v_inner, v = .fakeMutLoan α v_inner ∧ ToBC v_inner τ) ∨
    v.HiddenMutLoan (.mutLoan α τ) ∨
    v.HiddenCyclicMutLoan (.mutLoan α τ) ∨
    v.HiddenShrLoan (.mutLoan α τ) := by
  cases h with
  | mutLoanVisible hv hτ =>
      injection hτ with hα hfuture
      exact Or.inl ⟨_, _, _, _, _, hv, hα, hfuture.symm⟩
  | cyclicMutLoanVisible hv hτ =>
      injection hτ with hα hfuture
      exact Or.inr (Or.inl ⟨_, _, _, _, hv, hα, hfuture.symm⟩)
  | virtualMutLoan hv hτ =>
      injection hτ with hα hfuture
      exact Or.inr (Or.inr (Or.inl
        ⟨_, _, _, _, _, hv, hα, hfuture.symm⟩))
  | fakeMutLoan hv hinner hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hv, hinner⟩)))
  | mutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩))))
  | cyclicMutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨_, _, _, _, hv, hτ.symm⟩)))))
  | cyclicMutBorrow _ hτ => simp at hτ
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | shrLoanVisible _ _ hτ => simp at hτ
  | shrLoanHidden hv hinner hτ =>
      subst hτ
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, _, hv, hinner⟩))))))
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

theorem toBC_shrLoan_inv {v : Value} {α : Option Lifetime}
    {τ : BC.Value} (h : ToBC v (.shrLoan α τ)) :
    (∃ ℓ v_inner, v = .shrLoan true ℓ α v_inner ∧ ToBC v_inner τ) ∨
    v.HiddenMutLoan (.shrLoan α τ) ∨
    v.HiddenCyclicMutLoan (.shrLoan α τ) ∨
    v.HiddenShrLoan (.shrLoan α τ) := by
  cases h with
  | shrLoanVisible hv hc hτ =>
      injection hτ with hα hτ
      subst hα
      subst hτ
      exact Or.inl ⟨_, _, hv, hc⟩
  | shrLoanHidden hv hinner hτ =>
      subst hτ
      exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hv, hinner⟩))
  | mutLoanHidden hv hτ =>
      exact Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩)
  | cyclicMutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hv, hτ.symm⟩))
  | cyclicMutLoanVisible _ hτ => simp at hτ
  | cyclicMutBorrow _ hτ => simp at hτ
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoanVisible _ hτ => simp at hτ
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
    (∃ v_inner, v = .deadShrBorrow α τ_b v_inner) ∨
    v.HiddenMutLoan (.shrBorrow α τ_b) ∨
    v.HiddenCyclicMutLoan (.shrBorrow α τ_b) ∨
    v.HiddenShrLoan (.shrBorrow α τ_b) := by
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
      exact Or.inr (Or.inl ⟨_, hv⟩)
  | mutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩))
  | cyclicMutLoanHidden hv hτ =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hv, hτ.symm⟩)))
  | cyclicMutLoanVisible _ hτ => simp at hτ
  | cyclicMutBorrow _ hτ => simp at hτ
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoanVisible _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoanVisible _ _ hτ => simp at hτ
  | shrLoanHidden hv hinner hτ =>
      subst hτ
      exact Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, _, hv, hinner⟩))))
  | bot _ hτ => simp at hτ
  | adt _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

end BorrowCheck.LLBCA

end
