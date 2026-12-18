module

public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.DnfIULoc

@[expose] public noncomputable section

/-! L4: the seated deep normalisation of a real code as an unfolding (`own_dnfSU`): `splitWS` of
    `Sem/DnfSeatLoc.lean` with every answer `same` as what it answers for, at the test with the escape. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]
  {X : Type} [SeatCodes C X] {t : Slot} {q : C} {A B : tProp GF C}

/-- `ExhU` seated: a claim's plug receives the final certificate, the level and the seated content. -/
def ExhSU (interp : C → tProp GF C) (t : Slot) (q : C) (A : tProp GF C) : tProp GF C :=
  iprop((Claim t q ∗ (∀ (c₀ : C) (f₀ : Finset (Islands2.End C)) (l₀ : ℚ) (p₀ : C), liftI (IslandsTok.FinR t c₀ f₀) ∗
        leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (SeatCodes.seat q) c₀ (interp c₀) -∗ A)) ∨
    (∃ p, Key t .show q p ∗ ∀ f, (DlSX interp t q q f -∗ ∃ n, Opens (DlSX interp) A n)))

theorem exhSU_mono {interp : C → tProp GF C} : ExhSU interp t q A ∗ (A -∗ B) ⊢ ExhSU interp t q B := by
  unfold ExhSU
  iintro ⟨(⟨HC, HW⟩ | ⟨%p, HK, HW⟩), HAB⟩
  · ileft; iframe HC
    iintro %c₀ %f₀ %l₀ %p₀ H0; iapply HAB; iapply HW; iexact H0
  · iright; iexists p; iframe HK
    iintro %f HA
    ihave ⟨%n, HO⟩ := HW $$ HA
    iexists n
    iapply (opens_wand (Dl := DlSX interp) (P := A) (Q := B) (F := iprop(A -∗ B))
      (by iintro ⟨HX, HW⟩; iapply HW; iexact HX))
    iframe HO HAB

end BorrowCheck.BL.IslandsI

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent

variable {σ τ : Share CAtom K B} {ℓ : Loc} {Zs : List (FinE Loc K B)} {Ds : List Atom}

theorem dlSX_openU {t : Slot} {q c : LCode Loc K B} {f : Finset (EndC Loc K B)} :
    DlSX interpI t q c f ⊢@{T} ∃ (l₀ : ℚ) (p₀ : LCode Loc K B), leU c q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
      SeatedC l₀ (Islands2.Seat.SeatCodes.seat q) c (atFp f (interpI c)) := by
  unfold DlSX; exact .rfl

/-- What a dead end inside a seated place yields back, seated and `same` as `σ`. -/
abbrev AnsRU (l : ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ σ', ⌜σ'.layout = σ.layout ∧ (σ.isNone = false → NoShowNone σ → σ'.isNone = false)⌝ ∧
    (NLe ((σ', ℓ) : LCode Loc K B) (σ, ℓ) ∗ SameU ((σ, ℓ) : LCode Loc K B) (σ', ℓ) ∗ SeatR l σ' ℓ))

variable [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdxW GF (LCode Loc K B) interpI]

end BorrowCheck.BL.RawI
