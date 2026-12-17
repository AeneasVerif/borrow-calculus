module

public import BorrowCheck.BL.Logic.IslandsIdx

@[expose] public noncomputable section

/-! L2: the seated normalisation by unfolding with a payload `A` carried by the split from the content to every
    answer (`normSUA`); the order of the content, read at the world in hand, is such a payload. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]
  {X : Type} [SeatCodes C X]

/-- A seated answer `same` as `d`, with the payload. -/
def AnsSUA (interp A : C → tProp GF C) (l : ℚ) (d : C) : tProp GF C :=
  iprop(∃ c', SameU d c' ∗ A c' ∗ SeatedC l (SeatCodes.seat c') c' (interp c'))

/-- `NormSplitSU` with a payload taken in and given back at every answer. -/
def NormSplitSUA (interp A : C → tProp GF C) (G : World → C → Prop) (l : ℚ) : Prop :=
  ∀ c, A c ∗ SeatedC l (SeatCodes.seat c) c (interp c) ⊢ iprop(∃ d, SameU c d ∗
    ((now (G · d) ∗ A d ∗ SeatedC l (SeatCodes.seat d) d (interp d)) ∨
    ∃ t q, dead t.atom ∗
      ((Claim t q ∗ (∀ (c₀ : C) (f₀ : Finset (Islands2.End C)) (l₀ : ℚ) (p₀ : C), liftI (IslandsTok.FinR t c₀ f₀) ∗
        leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (SeatCodes.seat q) c₀ (interp c₀) -∗
          AnsSUA interp A l d)) ∨
      (∃ p, Key t .show q p ∗ ∀ f,
        (DlSX interp t q q f -∗ ∃ n, Opens (DlSX interp) (AnsSUA interp A l d) n)))))

/-- `normSU` carrying a payload. -/
class IslandsIdxA (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]
    (interp : outParam (C → tProp GF C)) {X : outParam Type} [SeatCodes C X] [IslandsG GF C interp] : Prop where
  normSUA (A : C → tProp GF C) (G : World → C → Prop) {l : ℚ} (hG : NormSplitSUA interp A G l) {c : C} :
    A c ∗ SeatedC l (SeatCodes.seat c) c (interp c) ⊢ updOf (IslandsG.U (interp := interp)) iprop(∃ (c' : C)
      (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
      ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧
        (evLog Zs Ds ∗ now (G · c') ∗ A c' ∗ SeatedC l (SeatCodes.seat c') c' (interp c')))

end BorrowCheck.BL.IslandsI
