module

public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BC.Rvalue
public import BorrowCheck.BC.Proofs.Shapes

@[expose] public section

/-! What a place projection crosses in the heap. -/

namespace BorrowCheck.BL

open BorrowCheck.BC (Proj Shape)
open Iris Iris.BI

variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape]

/-- What is crossed from `ℓ` along projections, and where they end: the heads of tuples and of constructors,
    and the pointer cells. -/
def crossed (ℓ : Loc) : List Proj → Loc → IProp GF
  | [], ℓ' => iprop(⌜ℓ' = ℓ⌝)
  | .tupleField i :: P, ℓ' => iprop(∃ n, ⌜i < n⌝ ∗ Mem.node ℓ n ∗ crossed (Mem.field GF ℓ i) P ℓ')
  | .consField T n i :: P, ℓ' =>
    iprop(∃ ss m, ⌜i < m⌝ ∗ Mem.cnode ℓ (.adt T ss) n m ∗ crossed (Mem.cfield GF ℓ n i) P ℓ')
  | .deref :: P, ℓ' => iprop(∃ b ℓ₁ L, Mem.ptr ℓ b ℓ₁ L ∗ Mem.boxTok b ℓ₁ ∗ crossed ℓ₁ P ℓ')

theorem crossed_nil {ℓ ℓ' : Loc} : crossed (GF := GF) ℓ [] ℓ' = iprop(⌜ℓ' = ℓ⌝) := by rw [crossed]

theorem crossed_tuple {ℓ ℓ' : Loc} {i : Nat} {P : List Proj} :
    crossed (GF := GF) ℓ (.tupleField i :: P) ℓ' =
      iprop(∃ n, ⌜i < n⌝ ∗ Mem.node ℓ n ∗ crossed (Mem.field GF ℓ i) P ℓ') := by rw [crossed]

theorem crossed_deref {ℓ ℓ' : Loc} {P : List Proj} :
    crossed (GF := GF) ℓ (.deref :: P) ℓ' =
      iprop(∃ b ℓ₁ L, Mem.ptr ℓ b ℓ₁ L ∗ Mem.boxTok b ℓ₁ ∗ crossed ℓ₁ P ℓ') := by
  rw [crossed]

end BorrowCheck.BL
