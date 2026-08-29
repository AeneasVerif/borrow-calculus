module

public import BorrowCheck.BC.EvalRvalue

@[expose] public section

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

/-- `Copy` only ever applies to a copyable type: `Copy-*` and `Copyable-*` match
    the same value forms, rule for rule (`doc/BC/09-operand.typ`). -/
theorem Copy.implies_copyable (Δ : TyVarCtx)
    (v v' : Value) (h : Copy Δ v v') :
    Copyable Δ v := by
  induction h with
  | lit hv _ => exact .lit hv
  | var hv _ hcopy => exact .var hv hcopy
  | shrBorrow hv _ => exact .shrBorrow hv
  | tuple hv _ _ _ ih => exact .tuple hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih

end BorrowCheck.BC

end
