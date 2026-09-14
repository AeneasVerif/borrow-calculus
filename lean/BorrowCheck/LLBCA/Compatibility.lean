/-
  BorrowCheck.LLBCA.Compatibility — Compatibility between LLBC^α values

  Compatibility is BC compatibility of the total conversion results.
-/
module

public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.BC.Compatibility
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Compatibility between two LLBC^α values:
    two values are compatible if their BC conversions are compatible. -/
@[typst "jcompat" [true, true, true]]
def Compat (D : BC.DeclCtx) (v v' : Value) : Prop :=
  BC.Compat D v.toBC v'.toBC

/-- Compatibility between an LLBC^α value and a BC type, `v ~ τ`. -/
@[typst "jcompat" [true, true, true]]
def CompatType (D : BC.DeclCtx) (v : Value) (τ : BC.Value) : Prop :=
  BC.Compat D v.toBC τ

/-! ### DocGen annotations -/

end BorrowCheck.LLBCA

end
