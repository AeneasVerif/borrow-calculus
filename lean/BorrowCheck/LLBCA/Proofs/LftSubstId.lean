module

public import BorrowCheck.LLBCA.Reorganization
@[expose] public section

namespace BorrowCheck.LLBCA

theorem _root_.BorrowCheck.BC.LftCtx.substLifetimes_id' (Γ : BC.LftCtx) :
    BC.LftCtx.substLifetimes id Γ = Γ := by
  obtain ⟨live, frozen, constraints, hfl, hlv⟩ := Γ
  have hc : constraints.image (BC.LftConstraint.substLifetimes id) = constraints := by
    conv => rhs; rw [← Finset.image_id (s := constraints)]
    exact Finset.image_congr (fun c _ => by cases c; rfl)
  simp only [BC.LftCtx.substLifetimes, Finset.image_id, hc]

/-- The identity renaming relates every context to itself. -/
theorem LftCtx.isSubst_id (Γ : LftCtx) : LftCtx.IsSubst id Γ Γ :=
  ⟨(BC.LftCtx.substLifetimes_id' Γ.toLftCtx).symm, by simp⟩

end BorrowCheck.LLBCA

end
