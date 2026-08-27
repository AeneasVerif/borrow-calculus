import BorrowCheck.BC.Proofs.SharedTransitivity

namespace BorrowCheck.BC
namespace TransPortInfra

/-- The IH bundle carried for a sub-derivation `Subtype D Δ Γ₀ x y`:
    `.1` composes on the left and `.2` composes on the right. -/
def Bundle (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx)
    (x y : Value) : Prop :=
  (∀ (n : Nat) {Γ' : LftCtx} {z : Value},
      Ctx.Le Γ₀ Γ' → sizeOf z < n →
      Subtype D Δ Γ' y z → Subtype D Δ Γ' x z) ∧
  (∀ (n : Nat) {Γ' : LftCtx} {w : Value},
      Ctx.Le Γ₀ Γ' → sizeOf w < n →
      Subtype D Δ Γ' w x → Subtype D Δ Γ' w y)

/-- Public counterpart of `SharedSubtype` transitivity's private
    `sizeOf_adt_lt_cons`, for the `Subtype` transitivity port. -/
theorem sizeOf_adt_lt_cons {T : String} {m n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value}
    (h : sizeOf (Value.cons T m αs τs υs) < n + 1) :
    sizeOf (Value.adt T αs τs) < n := by
  have hpos : 0 < sizeOf υs := by
    cases υs with
    | nil => simp
    | cons a as =>
        simp only [List.cons.sizeOf_spec]
        omega
  simp only [Value.cons.sizeOf_spec, Value.adt.sizeOf_spec] at h ⊢
  omega

end TransPortInfra
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.TransPortInfra.Bundle
#print axioms BorrowCheck.BC.Subtype.mono
#print axioms BorrowCheck.BC.SubtypeV.mono
#print axioms BorrowCheck.BC.SharedSubtype.trans
#print axioms BorrowCheck.BC.TransPortInfra.sizeOf_adt_lt_cons
end Audit
