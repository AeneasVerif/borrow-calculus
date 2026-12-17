module

public import BorrowCheck.BL.Logic.IslandsIdx

@[expose] public noncomputable section

/-! L2: the law of a dead key end of a current certificate (DEAD-SELF from the registry, case (A) and case 4): in the
    style of I-4 `fz_claimS`, the dead island `t` owner-keyed at an end of the certificate is inert against its promise
    through an unfolding at the log. An edit key is excluded: the registry keeps no fact of a dead edit island. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)
open Islands2.Seat (SeatCodes)

class IslandsIdxDead (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C] [IslandsIdxTok0 GF C]
    (interp : outParam (C → tProp GF C)) {X : outParam Type} [SeatCodes C X] [IslandsG GF C interp]
    [IslandsIdxTok GF C interp] : Prop where
  fz_keyInert {n : Nat} {K : Cp GF C interp} {s t : Slot} {d : Finset Atom} {c k p : C}
      {f : Finset (Islands2.End C)} :
    Islands2.End.key t .own k p ∈ f → EpCap n K →
    K.tok ∗ dead t.atom ∗ aliveD d ∗ liftI (IslandsIdxTok.FzRN (interp := interp) n s d c f) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(K.tok ∗ inertX t k p)

end BorrowCheck.BL.IslandsI
