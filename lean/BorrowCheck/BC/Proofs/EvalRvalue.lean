module

public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Proofs.Moveable

@[expose] public section

namespace BorrowCheck.BC

/-- A type satisfying `is_literal_type` *is* a literal type. -/
theorem Ty.IsLitType.exists_lit {τ : Ty} (h : τ.IsLitType) :
    ∃ ty, τ = .lit ty := by
  cases τ with
  | lit ty => exact ⟨ty, rfl⟩
  | var _ => exact h.elim
  | tuple _ => exact h.elim
  | mutBorrow _ _ _ => exact h.elim
  | shrBorrow _ _ => exact h.elim
  | mutLoan _ _ => exact h.elim
  | shrLoan _ _ => exact h.elim
  | resLoan _ _ _ _ _ => exact h.elim
  | resBorrow _ _ _ _ => exact h.elim
  | box _ => exact h.elim
  | adt _ _ _ => exact h.elim
  | cons _ _ _ _ => exact h.elim
  | bot _ => exact h.elim
  | fnPtr _ _ => exact h.elim
  | symbolic _ _ => exact h.elim
  | ifThenElse _ _ _ => exact h.elim
  | variants _ _ _ => exact h.elim

/-- `Copy` only ever applies to a copyable type: `Copy-*` and `Copyable-*` match
    the same value forms, rule for rule (`doc/BC/10-operand.typ`). -/
theorem Copy.implies_copyable (D : DeclCtx) (Δ : TyVarCtx)
    (v v' : Ty) (h : Copy D Δ v v') :
    Copyable D Δ v := by
  induction h with
  | lit hv _ => exact .lit hv
  | var hv _ hcopy => exact .var hv hcopy
  | shrBorrow hv _ => exact .shrBorrow hv
  | tuple hv _ _ _ ih => exact .tuple hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | symbolic hv _ => exact .symbolic hv
  | ifThenElse hv _ _ _ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁
  | fnPtr hv _ => exact .fnPtr hv
  | adt hv _ hT hC hτs hargs => exact .adt hv hT hC hτs hargs
  | cons hv _ _ _ ih => exact .cons hv ih
  | variants hv _ _ hnone hlen _ ih =>
    refine .variants hv fun n υs h k hk => ?_
    obtain ⟨υs', h'⟩ := Option.ne_none_iff_exists'.mp
      (fun h' => absurd ((hnone n).mpr h') (by simp [h]))
    exact ih n υs υs' ⟨h, h'⟩ k hk (by rw [← hlen n υs υs' ⟨h, h'⟩]; exact hk)

end BorrowCheck.BC

end
