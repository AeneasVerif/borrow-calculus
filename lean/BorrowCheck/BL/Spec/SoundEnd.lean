module

public import BorrowCheck.BL.Spec.Sound
public import BorrowCheck.BL.Spec.FnCodesSubst
public import BorrowCheck.BL.Spec.FnResolveSub
public import BorrowCheck.BC.Proofs.SubstId
public import BorrowCheck.BL.Spec.FnServeOpen

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! Shares of loans and pointers, and the owner's order of regular subtyping at no enclosing shared loan. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts] {A : Type} {ι : Interp A}

theorem shareIn_shrLoan' {γ : Option LftVar} {τ : Ty} :
    shareIn ι (.shrLoan γ τ) = .life .show (ι.lft (LftVar.toFree? γ)) (shareIn ι τ) := rfl

theorem shareIn_shrBorrow' {γ : Option LftVar} {τ : Ty} :
    shareIn ι (.shrBorrow γ τ) = .ptr (.shrBorrow (ι.shapeOf τ))
      (.life (.read (shareIn ι τ)) (ι.lft (LftVar.toFree? γ)) (.none (ι.layoutOf τ))) := rfl

theorem shareIn_fnPtr' {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
    shareIn ι (.fnPtr n C τs τ) = .fn (.ty (.ty (((Ty.fnPtr n C τs τ).resolve ι.sym).skelIn ι.args.codeSk)
      (ι.shapeOf (.fnPtr n C τs τ))))
      (((Ty.fnPtr n C τs τ).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms) (ι.shapeOf (.fnPtr n C τs τ)) := rfl

end BorrowCheck.BL.Sound
