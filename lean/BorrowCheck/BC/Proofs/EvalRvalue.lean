import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.BC

theorem Copy.implies_isCopyable (Δ : TyVarCtx)
    (v v' : Value) (h : Copy Δ v v') :
    v.isCopyable Δ := by
  induction h with
  | lit hv _ =>
      subst hv
      simp only [Value.isCopyable]
  | var hv _ hcopy =>
      subst hv
      simpa only [Value.isCopyable] using hcopy
  | shrBorrow hv _ =>
      subst hv
      simp only [Value.isCopyable]
  | tuple hv _ _ _ ih =>
      subst hv
      simp only [Value.isCopyable]
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact ih i hi
  | shrLoan hv _ ih =>
      subst hv
      simpa only [Value.isCopyable] using ih

end BorrowCheck.BC
