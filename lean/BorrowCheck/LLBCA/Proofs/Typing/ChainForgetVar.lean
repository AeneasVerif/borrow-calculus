module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetBox

@[expose] public section

/-!
# The `chain_forget` head decomposition at a type variable (D-N3)

A chain from `var(a)` can only wrap it in loans, step the wrappers, remove them, or forget the
wrapped variable (a *stop*): no rule relates `var(a)` to another type except reflexivity. So
every type of the chain is `var(a)` under loan wrappers (`VarWrapped a`), or the variable is
forgettable; forgetting a wrapped variable forgets the variable. Hence `chain_forget` of
`var(a)` gives `TyVarForget Δ a`, the premise of Forgettable-Var, in any context.

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- `τ` is the type variable `a` under loan wrappers. Proof-only. -/
inductive VarWrapped (a : String) : BC.Value → Prop where
  | head {τ : BC.Value} : τ = .var a → VarWrapped a τ
  | mutLoan {τ τ' : BC.Value} {α : Option BC.LftVar} :
      τ = .mutLoan α τ' → VarWrapped a τ' → VarWrapped a τ
  | resLoan {τ τ' τ_p τ_c : BC.Value} {α β : Option BC.LftVar} :
      τ = .resLoan α τ_p τ_c β τ' → VarWrapped a τ' → VarWrapped a τ
  | shrLoan {τ τ' : BC.Value} {α : Option BC.LftVar} :
      τ = .shrLoan α τ' → VarWrapped a τ' → VarWrapped a τ

/-- The heads a `VarWrapped` type may have. -/
def VarWrappedHead : BC.Value → Prop
  | .var _ => True
  | .mutLoan _ _ => True
  | .shrLoan _ _ => True
  | .resLoan _ _ _ _ _ => True
  | _ => False

namespace VarWrapped

variable {a : String}

theorem head_ok {τ : BC.Value} (h : VarWrapped a τ) : VarWrappedHead τ := by
  cases h with
  | head he => subst he; trivial
  | mutLoan he _ => subst he; trivial
  | resLoan he _ => subst he; trivial
  | shrLoan he _ => subst he; trivial

theorem mutLoan_inv {α : Option BC.LftVar} {τ : BC.Value} (h : VarWrapped a (.mutLoan α τ)) :
    VarWrapped a τ := by
  cases h with
  | mutLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact hi
  | head he => cases he
  | resLoan he _ => cases he
  | shrLoan he _ => cases he

theorem resLoan_inv {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Value}
    (h : VarWrapped a (.resLoan α τ_p τ_c β τ_f)) : VarWrapped a τ_f := by
  cases h with
  | resLoan he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact hi
  | head he => cases he
  | mutLoan he _ => cases he
  | shrLoan he _ => cases he

theorem shrLoan_inv {α : Option BC.LftVar} {τ : BC.Value} (h : VarWrapped a (.shrLoan α τ)) :
    VarWrapped a τ := by
  cases h with
  | shrLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact hi
  | head he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he

end VarWrapped

/-- Replacing dead lifetimes keeps a `VarWrapped` head. -/
theorem VarWrappedHead.replaceDead_ne_fnPtr {τ : BC.Value} (h : VarWrappedHead τ)
    {Γ : BC.LftCtx} {γ : Lifetime} {n : Nat} {C : List BC.LftVarConstraint}
    {τs : List BC.Value} {τ' : BC.Value} :
    BC.Value.replaceDead Γ γ τ ≠ .fnPtr n C τs τ' := by
  cases τ with
  | var _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | mutLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | shrLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | resLoan _ _ _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | lit _ | tuple _ | ifThenElse _ _ _ | mutBorrow _ _ _ | shrBorrow _ _ | resBorrow _ _ _ _
  | bot _ | fnPtr _ _ _ _ | adt _ _ _ | cons _ _ _ _ | symbolic _ _ | box _ =>
    simp [VarWrappedHead] at h

theorem _root_.BorrowCheck.BC.ExtForgettable.var_inv' {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {inside : Bool} {a : String}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.var a)) : BC.TyVarForget Δ a := by
  cases h with
  | var hv htv => cases hv; exact htv
  | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

/-- **Forgetting a wrapped type variable forgets the variable.** -/
theorem VarWrapped.xf {a : String} :
    ∀ {τ : BC.Value}, VarWrapped a τ → ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {inside : Bool}, BC.ExtForgettable D Δ Γ μ Α inside τ →
      BC.TyVarForget Δ a := by
  intro τ h
  induction h with
  | head he =>
    intro Γ μ Α inside hf
    subst he
    exact hf.var_inv'
  | mutLoan he _ ih =>
    intro Γ μ Α inside hf
    subst he
    exact ih hf.mutLoan_inv'
  | resLoan he _ ih =>
    intro Γ μ Α inside hf
    subst he
    exact ih hf.resLoan_inv'.mutLoan_inv'
  | shrLoan he _ ih =>
    intro Γ μ Α inside hf
    subst he
    cases hf with
    | shrLoan hv _ hτ _ =>
      injection hv with _ hτ'
      subst hτ'
      exact ih hτ
    | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
    | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
    | symbolic hv | ifThenElse hv => cases hv

/-- **One step from a wrapped type variable**, in a regular-mode context: the result is a wrapped
    type variable, or the variable is forgettable. -/
theorem VarWrapped.step {a : String} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (h : BC.ExtSubtype D Δ Γ Α m τ τ')
    (hm : m = .regular) (hR : VarWrapped a τ) : VarWrapped a τ' ∨ BC.TyVarForget Δ a := by
  revert hR
  revert hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun _ _ m τ τ' _ => m = .regular → VarWrapped a τ →
      VarWrapped a τ' ∨ BC.TyVarForget Δ a)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | ifThenElse | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype
    | box =>
    intros
    subst_vars
    exact absurd ‹VarWrapped _ _›.head_ok (by simp [VarWrappedHead])
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    subst_vars
    exact absurd ‹BC.ExtSubtypeMode.IsShared _› (by simp [BC.ExtSubtypeMode.IsShared])
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    contradiction
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    exact absurd hrep ‹VarWrapped _ _›.head_ok.replaceDead_ne_fnPtr
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ hR
    subst he₀ he₁
    exact Or.inl hR
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hm hR
    rcases ih₀ hm hR with hR₁ | hv
    case inl => exact ih₁ hm hR₁
    case inr => exact Or.inr hv
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hxf _ _ _ _ hR
    subst he₀
    exact Or.inr (hR.xf hxf)
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ _ _ _ _ hxf _ _ _ hR
    subst he₀
    exact Or.inr (hR.xf hxf)
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm hR
    subst he₀ he₁ hm
    rcases ih rfl hR.mutLoan_inv with hR' | hv
    case inl => exact Or.inl (.mutLoan rfl hR')
    case inr => exact Or.inr hv
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hR
    subst he₀ he₁ hm
    rcases ih rfl hR with hR' | hv
    case inl => exact Or.inl (.mutLoan rfl hR')
    case inr => exact Or.inr hv
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm hR
    subst he₀ he₁ hm
    rcases ihf rfl hR.resLoan_inv with hR' | hv
    case inl => exact Or.inl (.resLoan rfl hR')
    case inr => exact Or.inr hv
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm hR
    subst he₀ he₁ hm
    rcases ihf rfl hR.resLoan_inv with hR' | hv
    case inl => exact Or.inl (.mutLoan rfl hR')
    case inr => exact Or.inr hv
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ hR
    subst he₀ he₁
    exact Or.inl (.resLoan rfl hR.mutLoan_inv)
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hR
    subst he₀ he₁ hm
    exact ih rfl hR.mutLoan_inv
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm hR
    subst he₀ he₁ hm
    rcases ih rfl hR.shrLoan_inv with hR' | hv
    case inl => exact Or.inl (.shrLoan rfl hR')
    case inr => exact Or.inr hv
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hm hR
    subst he₀ he₁ hm
    exact ih rfl hR.shrLoan_inv
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hR
    subst he₀ he₁ hm
    exact ih rfl hR.shrLoan_inv
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hR
    subst he₀ he₁ hm
    rcases ih rfl hR with hR' | hv
    case inl => exact Or.inl (.shrLoan rfl hR')
    case inr => exact Or.inr hv

section ChainLevel

variable {Δ : TyVarCtx}

/-- **The `chain_forget` decomposition at a type variable**: a `chain_forget` of `var(a)`, in
    any context, gives the premise `TyVarForget Δ a` of Forgettable-Var. -/
theorem chainForget.var_inv {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {a : String}
    (h : chainForget D Δ Γ μ Α Y inside (.var a)) : BC.TyVarForget Δ.toBC a := by
  obtain ⟨Y₁, X, τ', _, _, hc, hxf⟩ := h
  have hP := Chain.induction (fun τ => VarWrapped a τ ∨ BC.TyVarForget Δ.toBC a) hc
    (Or.inl (.head rfl)) (fun _ _ _ _ hs hP => by
      rcases hP with hR | hv
      case inl => exact hR.step hs rfl
      case inr => exact Or.inr hv)
  rcases hP with hR | hv
  case inl => exact hR.xf hxf
  case inr => exact hv

end ChainLevel

end BorrowCheck.LLBCA

end
