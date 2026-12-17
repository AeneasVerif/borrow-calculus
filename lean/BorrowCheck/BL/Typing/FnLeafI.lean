module

public import BorrowCheck.BL.Typing.HeapPL

@[expose] public section

/-! The reading of a pointer leaf at PL: a pointer to a declared function, fitting the cell of its shape. -/

namespace BorrowCheck.BL

open BorrowCheck.PL
open BorrowCheck.BC (DeclCtx)

/-- `v` is a pointer to a function declared in `D`, of the layout of the shape `s`. What a call through it
    needs is stated at the level of statements. -/
def FnValI (D : DeclCtx) (s : BC.Shape) (v : Value) : Prop :=
  ∃ f f_d, v = .fnPtr f [] ∧ D.HasFunDecl f f_d ∧ Fits D v (Layout.ofShape s)

theorem FnValI.fits {D : DeclCtx} {s : BC.Shape} {v : Value} (h : FnValI D s v) : Fits D v (Layout.ofShape s) :=
  let ⟨_, _, _, _, hf⟩ := h; hf

/-- The function pointers that a witness code denotes: the item `g` at the shapes `shs` denotes PL's `fnPtr g τs`
    at closed well-formed type arguments of those shapes; no other code denotes a value. -/
def FnCodeVal (D : DeclCtx) : FromBC.BCLeaf → Value → Prop
  | .item g shs, v => ∃ τs, v = .fnPtr g τs ∧ τs.map BC.Ty.shape = shs ∧ ∀ τ ∈ τs, τ.WellFormed D .empty
  | _, _ => False

/-- The cell of a witness: the value its code denotes, a pointer to a function declared in `D`, fitting a cell of
    the shape `s`. -/
def FnWitVal (D : DeclCtx) (k : FromBC.BCLeaf) (s : BC.Shape) (v : Value) : Prop :=
  FnCodeVal D k v ∧ (∃ f τs f_d, v = .fnPtr f τs ∧ D.HasFunDecl f f_d) ∧ Fits D v (.base s)

end BorrowCheck.BL
