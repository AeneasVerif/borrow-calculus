module

public import BorrowCheck.BL.Logic.ModelLdTLL
public import BorrowCheck.BL.Logic.ModelLdBrkSeat

@[expose] public noncomputable section

/-! L3: I-12 `show_out` (`IslandsIdxW`) over the lodger's registry, at the statement of the field. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws RegG UpdG_mono LvlM regXSeat SeatG0)
open Islands2.Lodger (RegLG Liens LienLaws FzRN)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat)

variable {GF : BundledGFunctors} {C X : Type} [DecidableEq C] [Codes World C] [Laws World C] [RegG GF World C]
  [Islands2.RegXExtra GF World C] [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]
  [RegLG GF C] [Liens World C] [LienLaws World C] {interp : C → tProp GF C}

local instance regXSeatLRW : Islands2.RegX GF World C := regXSeat

theorem sq_wr_out {w : World} {l : ℚ} {x : X} {c : C} {R : IProp GF} :
    (show LP GF C from fun f => iprop(interp c w f ∗ SeatG0 (GF := GF) l x c f ∗ R)) ⊢
      iprop(SQ interp l x c w ∗ Graded.embed R) := fun f =>
  sep_assoc.2.trans <| (sep_mono_right (and_intro (pure_intro rfl) .rfl)).trans
    (Graded.sep_intro_at (P := SQ interp l x c w) (Q := Graded.embed R) (f₁ := f) (f₂ := ∅)
      (Finset.union_empty f).symm (Finset.disjoint_empty_right f))

/-- I-12 `show_out`. -/
theorem idxLRW_show_out {n : Nat} {S : List Slot} {s : Slot} {c p p' : C} {l : ℚ} :
    (iprop(WrNLR n S ∗ alive s.atom ∗ Key s .show c p ∗ liftI (IslandsTok.LvlR s l p')) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(SeatedC l (seat c) c (interp c) ∗ Hole s (.key .show c p) ∗
        WrNLR (GF := GF) (C := C) (n + 1) (s :: S)) := by
  intro w
  refine sep_left_comm.1.trans <| now_sep_elim (ν := fun x => s.atom ∉ x.dead) fun ha => ?_
  refine sep_comm.1.trans (sep_assoc.1.trans ?_)
  refine (sep_mono_right ((liftI_sep (ι := Islands2.End C) (A := LvlM (GF := GF) s l p')
    (B := Islands2.Lodger.WrN (GF := GF) (C := C) n S)).2 w)).trans ?_
  refine (tok_lift_in.trans (tokM_mono sep_assoc.2)).trans ?_
  refine (Islands2.Lodger.show_out_lawLRS (interp := ii interp) (w := w) (p := p') ha).trans (UpdG_mono ?_)
  refine exists_elim fun pin => pure_elim_left fun hk => ?_
  have hout : (show LP GF C from fun f => iprop(interp c w f ∗
      (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s ∗ SeatG0 (GF := GF) l (seat c) c f) ∗
      Islands2.Lodger.WrN (GF := GF) (C := C) (n + 1) (s :: S))) ⊢
      iprop((SQ interp l (seat c) c w ∗ Graded.embed (Islands2.Lodger.WrN (GF := GF) (C := C) (n + 1) (s :: S))) ∗
        Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)) := fun f => by
    refine .trans ?_ (Graded.sep_intro_at
      (P := iprop(SQ interp l (seat c) c w ∗ Graded.embed (Islands2.Lodger.WrN (GF := GF) (C := C) (n + 1) (s :: S))))
      (Q := Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s))
      (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
    iintro ⟨Hi, ⟨HKe, HS⟩, HW⟩
    isplitr [HKe]
    · iapply (Graded.sep_intro_at
        (P := SQ interp l (seat c) c w)
        (Q := Graded.embed (Islands2.Lodger.WrN (GF := GF) (C := C) (n + 1) (s :: S)))
        (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
      isplitl [Hi HS]
      · unfold SQ; iframe
      · rw [Graded.embed_at]
        isplit
        · ipureintro; rfl
        · iexact HW
    · rw [Graded.embed_at]
      isplit
      · ipureintro; rfl
      · iexact HKe
  refine (sep_mono_left hout).trans <| sep_assoc.1.trans <|
    (sep_mono (sep_mono_left seated_out) (holeLR_close (w := w) (π := .key .show c p) hk)).trans ?_
  exact sep_assoc.1.trans (sep_mono_right sep_comm.1)

end BorrowCheck.BL.IslandsI
