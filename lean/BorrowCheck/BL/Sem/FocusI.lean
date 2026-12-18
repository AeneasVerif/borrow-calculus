module

public import BorrowCheck.BL.Sem.TypedI

@[expose] public noncomputable section

/-! L4: focus on a field or a pointee with what is crossed exposed (the head of the tuple, the pointer cell),
    taken out and given back at the way back; the way back into a dead loan. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ υ P : Share CAtom K B} {a : CAtom} {ℓ : Loc} {b : B}

theorem ownI_unfold : ownI τ ℓ ⊢@{T} ∃ σ, SatF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ := by unfold ownI; exact .rfl

/-- Into a dead loan, by the order. -/
theorem leF_into_loan : †a.atom ∗ leF (σ, ℓ) (P, ℓ) ⊢@{T} leF (σ, ℓ) (.life .none a P, ℓ) :=
  (sep_mono_left (leF_loan_dead_r (GF := GF) (τ := P) (ℓ := ℓ))).trans <| sep_symm.trans leF_trans

end BorrowCheck.BL.RawI
