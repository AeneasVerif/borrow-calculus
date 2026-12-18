module

public import BorrowCheck.BL.Sem.LdWalkBrLoc
public import BorrowCheck.BL.Sem.ShareRLoc
public import BorrowCheck.BL.Logic.IslandsIdxA
public import BorrowCheck.BL.Sem.NLeCongLoc

@[expose] public noncomputable section

/-! L4, located (`ld6s`): the normal form THROUGH live lenders (`dnfXL`: `dnfX` with a normal same-seat head spine),
    the head split of `normSL` at the real codes (`rawI_headL_split`), and the seated normalisation through live
    lenders (`own_dnfSL_le`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore

section Res

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]
  [IslandsIdxA GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent Classical.propDecidable

theorem seatR_noneL_false {l : ℚ} {L : Layout B} {ℓ : Loc} : SeatR l (.none L : Share CAtom K B) ℓ ⊢@{T} False := by
  unfold SeatR SeatedC
  iintro (⟨%h, -⟩ | ⟨%e, %l', %p', %h, -, -⟩)
  · exact absurd h.2 (by nofun)
  · exact absurd rfl (headL_not_none h.1 L)

/-- A live lender at a seated position: its key and its level, above the seat's. -/
theorem seatR_show_key {l : ℚ} {a : Slot} {X : Share CAtom K B} {ℓ : Loc} :
    SeatR l (.life .show a X) ℓ ⊢@{T} ∃ (pk p' : LCode Loc K B) (l' : ℚ), ⌜l < l'⌝ ∧
      (IslandsI.Key a KMode.show ((X, ℓ) : LCode Loc K B) pk ∗ liftI (IslandsTok.LvlR a l' p')) := by
  refine (seatR_ev (GF := GF) (fun h => by cases h)).trans ?_
  iintro ⟨%e, %l', %p', %⟨hh, -, hl⟩, HE, #Hl⟩
  have he : e.slot = a := by cases hh; rfl
  ihave #Hl := (show liftI (IslandsTok.LvlR e.slot l' p') ⊢@{T} liftI (IslandsTok.LvlR a l' p') by rw [he]) $$ Hl
  ihave HR := (holdsE_elim (P := rawI (GF := GF) (Val := Val) (.life .show a X) ℓ)) $$ HE
  ihave ⟨%pk, HK⟩ := (show rawI (GF := GF) (Val := Val) (.life .show a X) ℓ ⊢@{T}
    ∃ pk, IslandsI.Key a KMode.show ((X, ℓ) : LCode Loc K B) pk by
      rw [RdrSwitch.hX (GF := GF) (Val := Val) (interp := interpI)]) $$ HR
  iexists pk, p', l'
  isplit; ipureintro; exact hl
  isplitl [HK]; iexact HK; iexact Hl

end Res

end BorrowCheck.BL.RawI
