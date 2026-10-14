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
  | .fnPtr f τs => do
      let f_d ← D.funs f
      return (f_d.sig 0 (List.replicate f_d.lifetimes.length none) τs).type

@[typst "llbcHasLayout" [true, true, true] false]
def Value.HasLayout (D : BC.DeclCtx) (v : Value) (τ : BC.Value) : Prop :=
  v.layout D = some τ

@[typst "jcompat" [true, true, true] false,
  equations "PL value compatibility"]
def Value.Compatible (D : BC.DeclCtx) (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ', v.HasLayout D τ' ∧ BC.Compat D τ' τ

@[typst "plIsPointerOf" [true, true, true] false,
  equations "PL pointer types"]
def IsPointerOf (D : BC.DeclCtx) (τ_ptr τ : BC.Value) : Prop :=
  (∃ α τ_p, BC.Compat D τ_ptr (.mutBorrow α τ_p τ)) ∨
  (∃ α, BC.Compat D τ_ptr (.shrBorrow α τ)) ∨
  (∃ α β τ_f, BC.Compat D τ_ptr (.resBorrow α τ β τ_f)) ∨
  BC.Compat D τ_ptr (.box τ)

@[typst "llbcValuesCompatible" [true, true, true] false]
def ValuesCompatible (D : BC.DeclCtx) (v w : Value) : Prop :=
  ∃ τ_v τ_w, v.HasLayout D τ_v ∧ w.HasLayout D τ_w ∧ BC.Compat D τ_v τ_w

end BorrowCheck.PL

end
