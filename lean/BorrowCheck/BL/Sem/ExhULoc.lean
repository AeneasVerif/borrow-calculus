module

public import BorrowCheck.BL.Logic.IslandsIdx

@[expose] public noncomputable section

/-! L4: what a dead end yields, in the form `NormSplitU` asks: a claim's plug receives the final certificate of
    what it plugs and the content below the promise after unfolding; a show key answers through pulls delivered
    as `Dl0X`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]
  {t : Slot} {q : C} {A B : tProp GF C}

/-- `Exh` with the certificate at a claim's plug and the deliveries `Dl0X`. -/
def ExhU (interp : C → tProp GF C) (t : Slot) (q : C) (A : tProp GF C) : tProp GF C :=
  iprop((Claim t q ∗ (∀ (c₀ : C) (f₀ : Finset (Islands2.End C)),
      liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗ A)) ∨
    (∃ p, Key t .show q p ∗ ∀ f, (Dl0X interp t q q f -∗ ∃ n, Opens (Dl0X interp) A n)))

theorem exhU_mono {interp : C → tProp GF C} : ExhU interp t q A ∗ (A -∗ B) ⊢ ExhU interp t q B := by
  unfold ExhU
  iintro ⟨(⟨HC, HW⟩ | ⟨%p, HK, HW⟩), HAB⟩
  · ileft; iframe HC
    iintro %c₀ %f₀ H0; iapply HAB; iapply HW; iexact H0
  · iright; iexists p; iframe HK
    iintro %f HA
    ihave ⟨%n, HO⟩ := HW $$ HA
    iexists n
    iapply (opens_wand (Dl := Dl0X interp) (P := A) (Q := B) (F := iprop(A -∗ B))
      (by iintro ⟨HX, HW⟩; iapply HW; iexact HX))
    iframe HO HAB

end BorrowCheck.BL.IslandsI
