/- T8 helper: a subtype of (loans around) the constructor `T::#n` is (loans around) `T::#n`, when `T` is not a struct. -/
import BorrowCheck.BC.Subtyping

namespace BorrowCheck.BL.Corpus.Ledger.T8

open BorrowCheck.BC

/-- `τ` is, under mutable / shared / reserved loans, the constructor `T::#n`. -/
def IsCons (T : String) (n : Nat) : Ty → Prop
  | .cons T' n' _ _ => T' = T ∧ n' = n
  | .shrLoan _ τ => IsCons T n τ
  | .mutLoan _ τ => IsCons T n τ
  | .resLoan _ _ _ _ τ_f => IsCons T n τ_f
  | _ => False

theorem isCons_rd {T : String} {n : Nat} {Γ : LftCtx} {γ : Lifetime} {τ τ' : Ty} {k : Nat}
    {C : List LftVarConstraint} {τs : List Ty} (h : IsCons T n τ) : Ty.replaceDead Γ γ τ ≠ .fnPtr k C τs τ' := by
  cases τ <;> simp_all [IsCons, Ty.replaceDead, Ty.mapOptLifetimes]

set_option maxHeartbeats 1000000 in
theorem isCons_of_le {D : DeclCtx} {Δ : TyVarCtx} (T : String) (n : Nat) {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ₀ τ₁ : Ty} (hT : ∀ T_d, D.HasTypeDecl T T_d → T_d.constructors.length ≠ 1)
    (h : SubtypeM D Δ Γ Α m τ₀ τ₁) : IsCons T n τ₁ → IsCons T n τ₀ := by
  apply SubtypeM.rec (motive_1 := fun _ _ _ τ₀ τ₁ _ => IsCons T n τ₁ → IsCons T n τ₀)
    (motive_2 := fun _ _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ => True) (t := h)
  all_goals intros
  all_goals first
    | trivial
    | (subst_vars; simp_all [IsCons])
  case literalValue lit _ => cases lit <;> simp_all [Literal.Val.toType, IsCons]
  case fnPtr =>
    exfalso
    rename_i _ h10 _ _ _ _ h7 _ _ _ _ _ _ _
    exact isCons_rd h7 h10

theorem not_le_of_isCons {D : DeclCtx} {Δ : TyVarCtx} (T : String) (n : Nat) {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ₀ τ₁ : Ty} (hT : ∀ T_d, D.HasTypeDecl T T_d → T_d.constructors.length ≠ 1)
    (h₀ : ¬ IsCons T n τ₀) (h₁ : IsCons T n τ₁) : ¬ SubtypeM D Δ Γ Α m τ₀ τ₁ :=
  fun h => h₀ (isCons_of_le T n hT h h₁)

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.isCons_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCons_of_le

end BorrowCheck.BL.Corpus.Ledger.T8
