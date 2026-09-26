module

public import BorrowCheck.BC.Compatibility
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.BC

/-- Constructor information added to an initial annotation, preserving its own
    arguments, borrow/loan lifetimes, and promises. Only empty mutable loans and nonempty
    borrows admit changes underneath; the remaining opaque forms stay fixed. -/
def ConstructorRefines (D : DeclCtx) (old new : Value) : Prop :=
  match old, new with
  | .box σ, .box η => ConstructorRefines D σ η
  | .mutBorrow (some α) promise σ, .mutBorrow (some β) promise' η =>
      β = α ∧ promise' = promise ∧ ConstructorRefines D σ η
  | .shrBorrow (some α) σ, .shrBorrow (some β) η =>
      β = α ∧ ConstructorRefines D σ η
  | .mutLoan none σ, .mutLoan none η => ConstructorRefines D σ η
  | .shrLoan α σ, .shrLoan β η => β = α ∧ ConstructorRefines D σ η
  | .tuple σs, .tuple ηs =>
      σs.length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ConstructorRefines D σs[i] ηs[i]
  | .cons T c τs σs, .cons U n υs ηs =>
      U = T ∧ n = c ∧ υs = τs ∧
      σs.length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ConstructorRefines D σs[i] ηs[i]
  | .adt T αs τs, .cons U n υs ηs =>
      U = T ∧ υs = τs ∧ ∃ T_d, D.HasTypeDecl T T_d ∧
      n < T_d.constructors.length ∧
      (T_d.fieldTypes n αs τs).length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < (T_d.fieldTypes n αs τs).length),
        ConstructorRefines D (T_d.fieldTypes n αs τs)[i] ηs[i]
  | _, _ => new = old
termination_by sizeOf new
decreasing_by
  all_goals
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

end BorrowCheck.BC

end
