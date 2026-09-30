module

public import BorrowCheck.PL.Env
public import BorrowCheck.BC.Compatibility

@[expose] public section

namespace BorrowCheck.PL

/-- Layout is undefined for an undeclared ADT, including inside a tuple. -/
@[typst "llbcLayout" [true, true] false]
def Value.layout (D : BC.DeclCtx) : Value → Option BC.Value
  | .lit lv => some lv.toType
  | .tuple vs => do
      let τs ← vs.mapM (Value.layout D)
      return .tuple τs
  | .adt T _ τs _ => do
      let T_d ← D.types T
      return .adt T (List.replicate T_d.lifetimes.length none) τs
  | .bot τ | .ptr _ τ => some τ

@[typst "llbcHasLayout" [true, true, true] false]
def Value.HasLayout (D : BC.DeclCtx) (v : Value) (τ : BC.Value) : Prop :=
  v.layout D = some τ

@[typst "llbcCompatible" [true, true, true] false]
def Value.Compatible (D : BC.DeclCtx) (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v, v.HasLayout D τ_v ∧ BC.Compat D τ_v τ

@[typst "llbcValuesCompatible" [true, true, true] false]
def ValuesCompatible (D : BC.DeclCtx) (v w : Value) : Prop :=
  ∃ τ_v τ_w, v.HasLayout D τ_v ∧ w.HasLayout D τ_w ∧ BC.Compat D τ_v τ_w

end BorrowCheck.PL

end
