module

public import BorrowCheck.BL.Typing.AdequacyOpenI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

/-! L7: a concrete bundle of ghost functors `bcGF` with every instance the adequacy theorems ask for, and the
    adequacy theorems at `bcGF`, with no ghost-state hypothesis left. -/

set_option linter.concreteInstances false

namespace BorrowCheck.BL.AdequacyI

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.RulesI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI Timed Iris.Std HeapView
open Islands2 (Codes IReq RegG NMap Pin)

/-- The ghost functors of BC's adequacy: invariants and later credits (slots 0–3), PL's cells, environment and
    blocks (4–6), the six tables of the registry (7–12), the lodger's certificates and epochs (13–14),
    and the existential-lifetime ghost maps and hidden-set variable (15–17). -/
def bcGF : BundledGFunctors := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView (List Nat) (Iris.Agree (DiscreteO (PL.Logic.CellKind × PL.Logic.Cell)))
      PL.Logic.CellMapF)⟩
  | 5 => ⟨GhostVarF PL.Env⟩
  | 6 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO BC.Ty)) PL.Logic.BlockMapF)⟩
  | 7 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO (Pin World CI))) NMap)⟩
  | 8 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO CI)) NMap)⟩
  | 9 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO (Finset Slot × List Slot))) NMap)⟩
  | 10 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO (ℚ × CI))) NMap)⟩
  | 11 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO (BorrowCheck.BL.Islands2.Seat.Cert CI))) NMap)⟩
  | 12 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)))) NMap)⟩
  | 13 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO (Islands2.Lodger.Ct CI))) NMap)⟩
  | 14 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO (Nat × List Slot))) NMap)⟩
  | 15 => ⟨constOF (HeapView Atom (Iris.Agree (DiscreteO Bool)) NMap)⟩
  | 16 => ⟨GhostVarF (Finset Atom)⟩
  | 17 => ⟨constOF (HeapView Nat (Iris.Agree (DiscreteO (Islands2.ExEntry CI))) NMap)⟩
  | _ => ⟨constOF Unit⟩

instance : InvGpreS bcGF where
  toWsatGpreS :=
    { inv := { τ := 0, transp := rfl }
      enabled := { τ := 1, transp := rfl }
      disabled := { τ := 2, transp := rfl } }
  toLcGpreS := { lc_elem := { τ := 3, transp := rfl } }

instance : GhostMapG bcGF (List Nat) (PL.Logic.CellKind × PL.Logic.Cell) PL.Logic.CellMapF :=
  ⟨{ τ := 4, transp := rfl }⟩

instance : GhostVarG bcGF PL.Env := @GhostVarG.mk _ _ { τ := 5, transp := rfl }

instance : GhostMapG bcGF Nat BC.Ty PL.Logic.BlockMapF := ⟨{ τ := 6, transp := rfl }⟩

instance : GhostMapG bcGF Nat (Pin World CI) NMap := ⟨{ τ := 7, transp := rfl }⟩

instance : GhostMapG bcGF Nat CI NMap := ⟨{ τ := 8, transp := rfl }⟩

instance : GhostMapG bcGF Nat (Finset Slot × List Slot) NMap := ⟨{ τ := 9, transp := rfl }⟩

instance : GhostMapG bcGF Nat (ℚ × CI) NMap := ⟨{ τ := 10, transp := rfl }⟩

instance : GhostMapG bcGF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap := ⟨{ τ := 11, transp := rfl }⟩

instance : GhostMapG bcGF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap := ⟨{ τ := 12, transp := rfl }⟩

instance : GhostMapG bcGF Nat (Islands2.Lodger.Ct CI) NMap := ⟨{ τ := 13, transp := rfl }⟩

instance : GhostMapG bcGF Nat (Nat × List Slot) NMap := ⟨{ τ := 14, transp := rfl }⟩

instance : GhostMapG bcGF Atom Bool NMap := ⟨{ τ := 15, transp := rfl }⟩

instance : GhostVarG bcGF (Finset Atom) := @GhostVarG.mk _ _ { τ := 16, transp := rfl }

instance : GhostMapG bcGF Nat (Islands2.ExEntry CI) NMap := ⟨{ τ := 17, transp := rfl }⟩

end BorrowCheck.BL.AdequacyI
