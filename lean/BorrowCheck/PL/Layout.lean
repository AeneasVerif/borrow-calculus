module

public import BorrowCheck.PL.Env
public import BorrowCheck.BC.Compatibility

@[expose] public section

namespace BorrowCheck.PL

/-- The erased lifetime argument `'_` passed to `Call-Init` when calling a
    function pointer. The reference allows any lifetime for an erased lifetime;
    `Call-Init` takes concrete lifetimes, so we pick a fixed one. Duplicate of
    `LLBC.erasedLifetimeArg`; see also the layout
    lifetime `LLBC.erasedLifetime`, which also renders as `'_`. -/
@[typst "lerased"]
def erasedLifetimeArg : BC.Lifetime := ⟨"'_"⟩

/-- `erased-args(f_d)`: one erased lifetime per lifetime parameter of `f_d`. -/
@[typst "erased-args" [true] false]
def FunDecl.erasedArgs (f_d : BC.FunDecl) : List BC.Lifetime :=
  List.replicate f_d.lifetimes.length erasedLifetimeArg

/-- `erased-args(f_d)`, as optional lifetimes: one erased (`∅`) lifetime per
    lifetime parameter of `f_d`, used as the lifetime arguments of the layout of
    a function pointer. -/
@[typst "erased-args" [true] false]
def FunDecl.erasedLayoutArgs (f_d : BC.FunDecl) : List (Option BC.Lifetime) :=
  List.replicate f_d.lifetimes.length none

/-- Layout is undefined for an undeclared ADT, including inside a tuple. -/
@[typst "llbcLayout" [true, true] false]
def Value.layout (D : BC.DeclCtx) : Value → Option BC.Value
  | .lit lv => some lv.toType
  | .tuple vs => do
      let τs ← vs.mapM (Value.layout D)
      return .tuple τs
  | .adt T _ τs _ => do
      let T_d ← D.types.find? (·.name = T)
      return .adt T (List.replicate T_d.lifetimes.length none) τs
  | .bot τ | .ptr _ τ => some τ
  | .fnPtr f τs => do
      let f_d ← D.funs.find? (·.name = f)
      return f_d.sig (FunDecl.erasedArgs f_d) (FunDecl.erasedLayoutArgs f_d) τs

@[typst "llbcHasLayout" [true, true, true] false]
def Value.HasLayout (D : BC.DeclCtx) (v : Value) (τ : BC.Value) : Prop :=
  v.layout D = some τ

@[typst "jcompat" [true, true, true] false,
  equations "PL value compatibility"]
def Value.Compatible (D : BC.DeclCtx) (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ', v.HasLayout D τ' ∧ BC.Compat D τ' τ

/-- `is_pointer_of(𝒟, τ_ptr, τ)`. The lifetimes of the pointer types are optional
    free lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[typst "plIsPointerOf" [true, true, true] false,
  equations "PL pointer types"]
def IsPointerOf (D : BC.DeclCtx) (τ_ptr τ : BC.Value) : Prop :=
  (∃ (α : Option BC.Lifetime) (τ_p : BC.Value), BC.Compat D τ_ptr (.mutBorrow α τ_p τ)) ∨
  (∃ α : Option BC.Lifetime, BC.Compat D τ_ptr (.shrBorrow α τ)) ∨
  (∃ (α β : Option BC.Lifetime) (τ_f : BC.Value), BC.Compat D τ_ptr (.resBorrow α τ β τ_f)) ∨
  BC.Compat D τ_ptr (.box τ)

@[typst "llbcValuesCompatible" [true, true, true] false]
def ValuesCompatible (D : BC.DeclCtx) (v w : Value) : Prop :=
  ∃ τ_v τ_w, v.HasLayout D τ_v ∧ w.HasLayout D τ_w ∧ BC.Compat D τ_v τ_w

end BorrowCheck.PL

end
