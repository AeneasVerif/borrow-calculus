module

public import BorrowCheck.BL.Logic.IslandsIdxA

@[expose] public noncomputable section

/-! L2: `normSLA`, the seated normalisation through live lenders with a payload `A u c` (`u` where the segment
    started) carried to every answer; at a live lender the head split hands over `A k k` of the content and takes back
    `A k k'` with the normalised content. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]
  {X : Type} [SeatCodes C X]

/-- A seated `G`-normal answer `same` as `d`, with the payload. -/
def AnsSLA (interp : C → tProp GF C) (A : C → C → tProp GF C) (G : World → C → Prop) (l : ℚ) (u d : C) :
    tProp GF C :=
  iprop(∃ (c' : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
    ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) d c'⌝ ∧
    (evLog Zs Ds ∗ A u c' ∗ now (G · c') ∗ SeatedC l (SeatCodes.seat c') c' (interp c')))

/-- `HeadSplitL` with the payload: a live lender hands over the content's payload and takes it back. -/
def HeadSplitLA (interp : C → tProp GF C) (A : C → C → tProp GF C) (G₀ G : World → C → Prop) (l : ℚ) : Prop :=
  ∀ u c, now (G₀ · c) ∗ A u c ∗ SeatedC l (SeatCodes.seat c) c (interp c) ⊢ iprop(
    (now (G · c) ∗ A u c ∗ SeatedC l (SeatCodes.seat c) c (interp c)) ∨
    ∃ (t : Slot) (k p p' : C) (l' : ℚ), ⌜l < l'⌝ ∧ (alive t.atom ∗ Key t .show k p ∗ liftI (IslandsTok.LvlR t l' p') ∗
      A k k ∗ (∀ (k' : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
        ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) k k'⌝ →
        evLog Zs Ds ∗ A k k' ∗ now (G · k') ∗ Key t .show k' p -∗ AnsSLA interp A G l u c)))

/-- `normSLA`: the seated normalisation through live lenders, with a payload. -/
class IslandsIdxLA (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]
    [IslandsIdxTok0 GF C] (interp : outParam (C → tProp GF C)) {X : outParam Type} [SeatCodes C X]
    [IslandsG GF C interp] [IslandsIdxTok GF C interp] : Prop where
  normSLA (A : C → C → tProp GF C) (G₀ G : World → C → Prop)
      (hN : ∀ (l : ℚ) (u : C), NormSplitSUA interp (A u) G₀ l) (hH : ∀ l, HeadSplitLA interp A G₀ G l)
      (hC : ∀ (l : ℚ) (c : C), SeatedC l (SeatCodes.seat c) c (interp c) ⊢ ⌜SeatCodes.celled c⌝)
      (hS : ∀ L D (c c' : C), IdxCodes.same L D c c' → SeatCodes.seat c' = SeatCodes.seat c)
      {n : Nat} {S : List Slot} {l : ℚ} {u c : C} :
    IslandsIdxTok.WrN (interp := interp) n S ∗ A u c ∗ SeatedC l (SeatCodes.seat c) c (interp c) ⊢
      updOf (IslandsG.U (interp := interp)) iprop(∃ (c' : C) (Zs : List (Slot × C × Finset (Islands2.End C)))
        (Ds : List Atom) (n' : Nat), ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧
        (evLog Zs Ds ∗ now (G · c') ∗ A u c' ∗ SeatedC l (SeatCodes.seat c') c' (interp c') ∗
          IslandsIdxTok.WrN (interp := interp) n' S))

end BorrowCheck.BL.IslandsI
