module

public import BorrowCheck.BL.Sem.ShrZLoc
public import BorrowCheck.BL.Logic.IslandsFin
public import BorrowCheck.BL.Spec.RefPointee

@[expose] public noncomputable section

/-! L4, located: the owner's evidence at a lender's node. `Ro Λ f q R`: `R` resolves the content `q` of an island with
    the footprint `f`, by the registry facts the licences `Λ` grant: the structural rules of `Rs`, a cut at an ended
    claim with its final certificate, a kept show node with its one show end and certificate. `showEv` is such a
    derivation over final certificates and deaths. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

local notation "T" => tProp GF (LCode Loc K B)

abbrev EndC (Loc K B : Type) := Islands2.End (LCode Loc K B)
abbrev FinE (Loc K B : Type) := Slot × LCode Loc K B × Finset (EndC Loc K B)

variable [IslandsTok GF (LCode Loc K B)]

end BorrowCheck.BL.RawI
