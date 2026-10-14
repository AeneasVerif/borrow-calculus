module

public import BorrowCheck.LLBC.Env
public import BorrowCheck.BC.Compatibility

@[expose] public section

namespace BorrowCheck.LLBC

/-- An erased lifetime used only in layout witnesses. It renders as `'_`, like
    the erased lifetime *argument* `LLBC.erasedLifetimeArg` (and its PL
    counterpart `PL.erasedLifetimeArg`); the two are kept distinct because this
    one is an optional lifetime (`none`) while the argument is a concrete one. -/
@[typst "lerased"]
def erasedLifetime : Option BC.Lifetime := none

/-- Canonical layout. An undeclared physical ADT (or function) makes the
    operation undefined, rather than inventing a declaration or a layout for it.
    A function pointer has the layout of the signature of its function,
    instantiated with erased lifetimes and its type arguments. -/
@[typst "llbcLayout" [true, true] false]
def Value.layout (D : BC.DeclCtx) : Value → Option BC.Value
  | .lit lv => some lv.toType
  | .tuple vs => do
      let τs ← vs.mapM (Value.layout D)
      return .tuple τs
  | .mutLoan _ τ | .cyclicMutLoan _ τ | .cyclicMutBorrow _ τ _ | .bot τ => some τ
  | .mutBorrow _ v => do
      let τ ← v.layout D
      return .mutBorrow erasedLifetime τ τ
  | .resBorrow _ τ | .cyclicResBorrow _ τ =>
      some (.mutBorrow erasedLifetime τ τ)
  | .resLoan _ _ τ | .cyclicResLoan _ τ _ => some τ
  | .shrLoan _ v => v.layout D
  | .shrBorrow _ τ => some (.shrBorrow erasedLifetime τ)
  | .box _ v => do
      let τ ← v.layout D
      return .box τ
  | .adt T _ τs _ => do
      let T_d ← D.types T
      return .adt T (List.replicate T_d.lifetimes.length erasedLifetime) τs
  | .fnPtr f τs => do
      let f_d ← D.funs f
      return (f_d.sig 0 (List.replicate f_d.lifetimes.length erasedLifetime) τs).type

@[typst "llbcHasLayout" [true, true, true] false]
def Value.HasLayout (D : BC.DeclCtx) (v : Value) (τ : BC.Value) : Prop :=
  v.layout D = some τ

@[typst "llbcCompatible" [true, true, true] false]
def Value.Compatible (D : BC.DeclCtx) (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v, v.HasLayout D τ_v ∧ BC.Compat D τ_v τ

@[typst "llbcValuesCompatible" [true, true, true] false]
def ValuesCompatible (D : BC.DeclCtx) (v w : Value) : Prop :=
  ∃ τ_v τ_w, v.HasLayout D τ_v ∧ w.HasLayout D τ_w ∧ BC.Compat D τ_v τ_w

end BorrowCheck.LLBC

end
