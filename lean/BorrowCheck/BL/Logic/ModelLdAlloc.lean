module

public import BorrowCheck.BL.Logic.ModelLdInst

@[expose] public noncomputable section

/-! L3: the lodger's start. The ghost names of the registry (`RegG`) and of the lodger (`RegLG`) allocated empty
    (`regLR_alloc`), the sealed state at a world with the interface's reader (`clLR_start`), and the reader as the
    indexed token of the lodger (`rd_rdIdxLR`, `rd_wrIdxLR`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws Pin RegG NMap)
open Islands2.Lodger (RegLG Liens LienLaws Ct)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C]

/-- The ghost maps of the registry and of the lodger, allocated empty. -/
theorem regLR_alloc [GhostMapG GF Nat (Pin World C) NMap] [GhostMapG GF Nat C NMap]
    [GhostMapG GF Nat (ℚ × C) NMap]
    [GhostMapG GF Nat (Islands2.Seat.Cert C) NMap] [GhostMapG GF Nat (Slot × C × Finset (Islands2.End C)) NMap]
    [GhostMapG GF Nat (Ct C) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap] :
    ⊢@{IProp GF} |==> ∃ (_ : RegG GF World C) (_ : RegLG GF C), InitLR GF C := by
  imod ghost_map_alloc_empty (K := Nat) (V := Pin World C) (H := NMap) with ⟨%γH, HH⟩
  imod ghost_map_alloc_empty (K := Nat) (V := C) (H := NMap) with ⟨%γV, HV⟩
  imod ghost_map_alloc_empty (K := Nat) (V := ℚ × C) (H := NMap) with ⟨%γL, HL⟩
  imod ghost_map_alloc_empty (K := Nat) (V := Islands2.Seat.Cert C) (H := NMap) with ⟨%γZ, -⟩
  imod ghost_map_alloc_empty (K := Nat) (V := Slot × C × Finset (Islands2.End C)) (H := NMap) with ⟨%γF, HF⟩
  imod ghost_map_alloc_empty (K := Nat) (V := Ct C) (H := NMap) with ⟨%γI, HI⟩
  imod ghost_map_alloc_empty (K := Nat) (V := Nat × List Slot) (H := NMap) with ⟨%γE, HE⟩
  imodintro
  iexists { γH := γH, γV := γV, γL := γL, γZ := γZ, γF := γF }
  iexists { γI := γI, γE := γE }
  unfold InitLR
  iframe

variable [Liens World C] [Laws World C] [LienLaws World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

end BorrowCheck.BL.IslandsI
