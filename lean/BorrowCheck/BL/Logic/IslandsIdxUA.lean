module

public import BorrowCheck.BL.Logic.IslandsIdx

@[expose] public noncomputable section

/-! L2: the unseated normalisation by unfolding with a payload `A` carried by the split from the content to every
    answer (`normUA`); the twin of `normSUA` at a position with no seat (the root of a place). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]

/-- An answer `same` as `d`, with the payload. -/
def AnsUA (interp A : C → tProp GF C) (d : C) : tProp GF C :=
  iprop(∃ c', SameU d c' ∗ A c' ∗ interp c')

/-- `NormSplitU` with a payload taken in and given back at every answer. -/
def NormSplitUA (interp A : C → tProp GF C) (G : World → C → Prop) : Prop :=
  ∀ c, A c ∗ interp c ⊢ iprop(∃ d, SameU c d ∗ ((now (G · d) ∗ A d ∗ interp d) ∨ ∃ t q, dead t.atom ∗
    ((Claim t q ∗ (∀ (c₀ : C) (f₀ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗
        AnsUA interp A d)) ∨
     (∃ p, Key t .show q p ∗ ∀ f,
        (Dl0X interp t q q f -∗ ∃ n, Opens (Dl0X interp) (AnsUA interp A d) n)))))

/-- `normU` carrying a payload. -/
class IslandsIdxUA (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]
    (interp : outParam (C → tProp GF C)) {X : outParam Type} [Islands2.Seat.SeatCodes C X] [IslandsG GF C interp] :
    Prop where
  normUA (A : C → tProp GF C) (G : World → C → Prop) (hG : NormSplitUA interp A G) {c : C} :
    A c ∗ interp c ⊢ updOf (IslandsG.U (interp := interp)) iprop(∃ (c' : C)
      (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
      ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧ (evLog Zs Ds ∗ now (G · c') ∗ A c' ∗ interp c'))

end BorrowCheck.BL.IslandsI
