module

public import BorrowCheck.BC.Rvalue
public import BorrowCheck.DocGen.Attr
public import Mathlib.Data.Finmap

@[expose] public section

namespace BorrowCheck.PL

/-! Values and states from `doc/Proofs/pl.typ`. -/

structure BlockId where
  id : Nat
  deriving DecidableEq, Inhabited

inductive PathElem where
  | field : Nat → PathElem
  deriving DecidableEq, Inhabited

abbrev PathElems := List PathElem

structure Path where
  bid : BlockId
  projs : PathElems
  deriving DecidableEq, Inhabited

instance : HAppend Path PathElems Path where
  hAppend π Pi := ⟨π.bid, π.projs ++ Pi⟩

abbrev Literal := BC.Literal.Val

/-- Pointer annotations describe the full pointer, not its pointee. -/
inductive Value where
  | lit : Literal → Value
  | tuple : List Value → Value
  | adt : String → Nat → List BC.Value → List Value → Value
  | bot : BC.Value → Value
  | ptr : Path → BC.Value → Value
  deriving Inhabited

inductive Block where
  | value : Value → Block
  | freed : Block
  deriving Inhabited

/-- A finite partial map; freed entries remain in its domain. -/
abbrev Heap := Finmap (fun _ : BlockId => Block)

@[typst "plHeapLookup" [true, true] false]
def Heap.lookup (H : Heap) (bid : BlockId) : Option Block :=
  Finmap.lookup bid H

@[typst "plHeapUpdate" [true, true, true] false]
def Heap.update (H : Heap) (bid : BlockId) (block : Block) : Heap :=
  Finmap.insert bid block H

@[typst "plDom" [true] false]
def Heap.dom (H : Heap) : Finset BlockId :=
  H.keys

inductive EnvElem where
  | binding : String → BlockId → EnvElem
  | frame : EnvElem
  deriving DecidableEq, Inhabited

abbrev Env := List EnvElem

/-- Lookup is undefined at the first frame delimiter. -/
@[typst "plLookup" [true, true] false]
def Env.lookup : Env → String → Option BlockId
  | [], _ | .frame :: _, _ => none
  | .binding y bid :: Ω, x =>
      if x = y then some bid else Env.lookup Ω x

structure State where
  heap : Heap
  env : Env
  deriving Inhabited

attribute [typst "pfield" [true] false] PathElem.field
attribute [typst "tpath" [true, true] false] Path.mk
attribute [typst "avlit" [true] false] Value.lit
attribute [typst "ttuple" [true] false] Value.tuple
attribute [typst "plAdt" [true, true, true, true]] Value.adt
attribute [typst "vbot" [true] false] Value.bot
attribute [typst "plPtr" [true, true]] Value.ptr
attribute [typst "plBlockValue" [true] false] Block.value
attribute [typst "plFreed"] Block.freed
attribute [typst "ebinding" [true, true]] EnvElem.binding
attribute [typst "eframe"] EnvElem.frame
attribute [typst "plState" [true, true] false] State.mk

end BorrowCheck.PL

end
