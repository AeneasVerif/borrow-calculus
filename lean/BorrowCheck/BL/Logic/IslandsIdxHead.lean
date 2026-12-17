module

public import BorrowCheck.BL.Logic.IslandsIdx
public import BorrowCheck.BL.Logic.IslandsFz
public import BorrowCheck.BL.Logic.IslandsHop

@[expose] public noncomputable section

/-! L2: I-18, the head chase in the indexed form (`memos/iface-i18.md`, ADDENDUM 2): `IslandsFzHead` /
    `IslandsFzHeadX` with a capability of an empty stack framed and every certificate at one index `n`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes HeadCodes HeadNormalR)
open Islands2.Seat (SeatCodes)

class IslandsIdxHead (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C] [IslandsIdxTok0 GF C]
    (interp : outParam (C → tProp GF C)) {X₀ : outParam Type} [SeatCodes C X₀]
    [IslandsG GF C interp] [IslandsIdxTok GF C interp] [HeadCodes World C] : Prop where
  fz_chaseN {n : Nat} {K : Cp GF C interp} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (Islands2.End C)} :
    CurCap n K →
    K.tok ∗ aliveD d ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n t d c f) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(K.tok ∗ ∃ (L Zs : List (Slot × C × Finset (Islands2.End C))),
        ⌜L.head? = some (t, c, f)⌝ ∧
        (now (fun w => List.IsChain (FzLinkS (C := C) Zs w) L ∧ ∀ z, L.getLast? = some z → HeadNormalR w z.2.1 z.2.2) ∗
          evFin (GF := GF) Zs ∗ [∗list] z ∈ L, liftI (IslandsIdxTok.FzRN (interp := interp) n z.1 d z.2.1 z.2.2)))

end BorrowCheck.BL.IslandsI
