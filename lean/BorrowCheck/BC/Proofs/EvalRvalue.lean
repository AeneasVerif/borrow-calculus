import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.BC

theorem Copy.implies_isCopyable (v v' : Value) (h : Copy v v') :
    v.isCopyable := by
  induction h with
  | lit hv _ =>
      subst hv
      rfl
  | shrBorrow hv _ =>
      subst hv
      rfl
  | pair hv _ _ _ ih₁ ih₂ =>
      subst hv
      simp only [Value.isCopyable, Bool.and_eq_true]
      exact ⟨ih₁, ih₂⟩
  | shrLoan hv _ ih =>
      subst hv
      simpa only [Value.isCopyable] using ih

end BorrowCheck.BC
