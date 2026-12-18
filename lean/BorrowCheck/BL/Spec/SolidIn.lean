module

public import BorrowCheck.BL.Spec.Interp

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! Solidity at the end: once every atom is dead, the share of every BC type has a head, given that the shares of
    its type arguments do. No exception: a function pointer is a complete leaf. -/

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC

variable [Adts] {A : Type}

theorem Share.silent_absurdOf {K B : Type} [Leaf K B] {d : A → Bool} (L : Layout B) :
    (Share.absurdOf L : Share A K B).silent d = false := by
  cases L <;> rfl

theorem shareR_solid {lft : Option Lifetime → A} {shp : String → Shape} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} (hty : ∀ a, (ty a).silent (fun _ => true) = false) :
    ∀ τ : Ty, (shareR lft shp ck ca ty sym τ).silent (fun _ => true) = false
  | .var a => hty a
  | .symbolic _ _ => by simp only [shareR, symLeaf]; split <;> rfl
  | .ifThenElse _ τ₀ τ₁ => by
    simp only [shareR]
    split
    · split
      · exact shareR_solid hty τ₀
      · exact shareR_solid hty τ₁
    · rfl
  | .mutLoan _ τ | .shrLoan _ τ => by simp only [shareR, Share.silent]; simpa using shareR_solid hty τ
  | .resLoan _ _ _ _ τ_f => by
    simp only [shareR]
    split
    · simp only [Share.silent]; simpa using shareR_solid hty τ_f
    · exact Share.silent_absurdOf _
  | .lit _ | .tuple _ | .box _ | .mutBorrow _ _ _ | .resBorrow _ _ _ _ | .shrBorrow _ _ | .bot _ | .cons _ _ _ _
  | .variants _ _ _ | .adt _ _ _ | .fnPtr _ _ _ _ => rfl

/-- The share of every BC type is solid once every atom is dead, given that the shares of the type arguments are. -/
theorem shareIn_solid (ι : Interp A) (hty : ∀ a, (ι.args.ty a).silent (fun _ => true) = false) (τ : Ty) :
    (shareIn ι τ).silent (fun _ => true) = false :=
  shareR_solid hty τ

end BorrowCheck.BL
