import BorrowCheck.BC.Proofs.Transitivity.GenNodes

namespace BorrowCheck.BC
namespace TwentiethView

/-- A block element's declared type is an ADT application. `base` carries no
    declared type; `flip` and `both` recurse into their children. -/
def Gen.BlockAdtShaped {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {p : Variance} → {a b : Value} → Gen D Δ Γ p a b → Prop
  | _, _, _, .base _ => True
  | _, _, _, .subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      (Value.adtArgs? σ).isSome = true
  | _, _, _, .declSub _ σ_c σ_p _ _ _ _ _ _ _ _ _ _ =>
      (Value.adtArgs? σ_c).isSome = true ∧
        (Value.adtArgs? σ_p).isSome = true
  | _, _, _, .flip g => Gen.BlockAdtShaped g
  | _, _, _, .both g g' =>
      Gen.BlockAdtShaped g ∧ Gen.BlockAdtShaped g'

section Audit

#print axioms BorrowCheck.BC.TwentiethView.Gen.BlockAdtShaped

end Audit

end TwentiethView
end BorrowCheck.BC
