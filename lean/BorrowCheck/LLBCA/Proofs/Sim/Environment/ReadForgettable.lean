module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A BC forgettability at any position also holds inside a mutable borrow. -/
private theorem bcForgettable_to_inside_true {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {τ : BC.Ty}
    (h : BC.Forgettable D Δ Γ Α inside τ) :
    BC.Forgettable D Δ Γ Α true τ := by
  cases inside with
  | false => exact h.inside_true
  | true => exact h

/-- Forgettability at any position also holds inside a mutable borrow (`inside = true`). -/
theorem Forgettable.to_inside_true {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α true v := by
  induction h with
  | var hv hconstraint => exact .var hv hconstraint
  | lit hv => exact .lit hv
  | deadMutBorrow hv hsub => exact .deadMutBorrow hv hsub
  | mutLoan hv hbc => exact .mutLoan hv (bcForgettable_to_inside_true hbc)
  | cyclicMutLoan hv hbc => exact .cyclicMutLoan hv (bcForgettable_to_inside_true hbc)
  | cyclicMutBorrow hv hsub hc _ => exact .cyclicMutBorrow hv hsub hc
  | pinnedMutBorrow hv hsub hc _ => exact .pinnedMutBorrow hv hsub hc
  | virtualMutLoan hv hbc _ ih =>
      subst hv
      exact .virtualMutLoan rfl (bcForgettable_to_inside_true hbc) ih
  | fakeMutLoan hv _ _ ih =>
      subst hv
      exact .fakeMutLoan rfl (Or.inl rfl) ih
  | shrLoan hv _ _ ih =>
      subst hv
      exact .shrLoan rfl (fun _ => Or.inl rfl) ih
  | shrBorrow hv => exact .shrBorrow hv
  | deadShrBorrow hv => exact .deadShrBorrow hv
  | resLoan hv ht hp hbc _ => exact .resLoan hv ht hp (bcForgettable_to_inside_true hbc)
  | resBorrow hv hf => exact .resBorrow hv (bcForgettable_to_inside_true hf)
  | activatedResLoan hv hf _ ih =>
      subst hv
      exact .activatedResLoan rfl hf ih
  | activatedResBorrow hv hf _ ih =>
      subst hv
      exact .activatedResBorrow rfl (bcForgettable_to_inside_true hf) ih
  | cyclicResLoan hv hf => exact .cyclicResLoan hv (bcForgettable_to_inside_true hf)
  | cyclicResBorrow hv hf => exact .cyclicResBorrow hv (bcForgettable_to_inside_true hf)
  | box hv hi _ => exact .box hv hi
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | tuple hv _ ih =>
      subst hv
      exact .tuple rfl ih
  | mutBorrow hv hsub hi _ => exact .mutBorrow hv hsub hi
  | adt hv hd hshape hlenτ hm hlenvs hclause hΓh _ ih =>
      exact .adt hv hd hshape hlenτ hm hlenvs
        (fun hc => by
          obtain ⟨αs, θ₀, hsome, hlenα, hforget⟩ := hclause hc
          exact ⟨αs, θ₀, hsome, hlenα, bcForgettable_to_inside_true hforget⟩)
        hΓh ih
  | variants hv _ hbc ih => exact .variants hv ih (bcForgettable_to_inside_true hbc)
  | ifThenElse he hv ht ih => exact .ifThenElse he ih (bcForgettable_to_inside_true ht)

/-- Forgettability with any enclosing shared-loan set holds inside a mutable borrow with the
    empty set. -/
theorem Forgettable.inside_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ ∅ true v :=
  h.to_inside_true.change_alpha_inside

end BorrowCheck.LLBCA

end
