import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.BC

/-- Moveability of a tuple is pointwise moveability of its components. -/
theorem Value.isMoveable_tuple {D : DeclCtx} {Δ : TyVarCtx} {vs : List Value} :
    Value.isMoveable D Δ (.tuple vs) ↔ ∀ v ∈ vs, v.isMoveable D Δ := by
  induction vs with
  | nil => simp [Value.isMoveable, Values.isMoveable]
  | cons v vs ih =>
      simp only [Value.isMoveable, Values.isMoveable] at *
      constructor
      · rintro ⟨hv, hvs⟩ w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hv
        · exact ih.1 hvs w hw
      · intro h
        exact ⟨h v (List.mem_cons_self ..),
          ih.2 (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩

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
