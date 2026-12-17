module

public import BorrowCheck.BL.Typing.HeapPL
public import BorrowCheck.BL.Sem.RawI
public import BorrowCheck.BL.Typing.FnLeafI

@[expose] public noncomputable section

/-! L6: what the rules ask of the leaf: BC's literal types are read as PL's literals of those types. -/

set_option linter.concreteInstances false

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC BorrowCheck.BL.RawI
open BorrowCheck.PL.Logic (PLHeapGS)
open Iris Iris.BI

/-- The value types are read as PL's literals. -/
class LeafValI (GF : BundledGFunctors) [PLHeapGS GF] (D : DeclCtx) [PLDecls D] [LeafI GF BCK] : Prop where
  lit : ∀ (k : BC.Literal.Ty) (v : PL.Value),
    LeafI.interp (GF := GF) PLoc BC.Shape (.lit k : BCK) v ⊣⊢ ⌜∃ c : BC.Literal.Val, v = .lit c ∧ c.HasType (.lit k)⌝

/-- What the function pointers of PL are at the witness codes: a witness denotes the value of its code, and that
    value, pointing to a declared function and fitting the cell, is made at it. -/
class LeafFnI (GF : BundledGFunctors) [PLHeapGS GF] (D : DeclCtx) [PLDecls D] [LeafI GF BCK] : Prop where
  read : ∀ (k : BCK) (b : BC.Shape) (v : PL.Value), LeafI.fnInterp (GF := GF) PLoc k b v ⊢ ⌜FnCodeVal D k v⌝
  make : ∀ (k : BCK) (b : BC.Shape) (v : PL.Value), FnWitVal D k b v → ⊢ LeafI.fnInterp (GF := GF) PLoc k b v

end BorrowCheck.BL.RulesI
