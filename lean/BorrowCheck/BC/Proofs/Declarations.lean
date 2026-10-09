/-
  BorrowCheck.BC.Proofs.Declarations — facts about declaration lookup.
-/
module

public import BorrowCheck.BC.Declarations

@[expose] public section

namespace BorrowCheck.BC

/-- Type-declaration lookup is functional. -/
theorem DeclCtx.HasTypeDecl.unique {D : DeclCtx} {T : String} {T_d T_d' : TypeDecl}
    (h : D.HasTypeDecl T T_d) (h' : D.HasTypeDecl T T_d') : T_d = T_d' := by
  unfold DeclCtx.HasTypeDecl at h h'
  rw [h] at h'
  exact Option.some.inj h'

/-- Function-declaration lookup is functional. -/
theorem DeclCtx.HasFunDecl.unique {D : DeclCtx} {f : String} {f_d f_d' : FunDecl}
    (h : D.HasFunDecl f f_d) (h' : D.HasFunDecl f f_d') : f_d = f_d' := by
  unfold DeclCtx.HasFunDecl at h h'
  rw [h] at h'
  exact Option.some.inj h'

end BorrowCheck.BC

end
