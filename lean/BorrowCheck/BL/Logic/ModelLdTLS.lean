module

public import BorrowCheck.BL.Logic.ModelLdTLW
public import BorrowCheck.BL.Logic.ModelLdTLO

@[expose] public noncomputable section

/-! L3: I-13 `show_in` (`IslandsIdxW`) over the lodger's registry. The field's guard sits at the new code's own seat
    `seat c'`; the registry stores the content at the island's seat, so the lift asks the guard at `seat c` (the old
    code's seat), which carries `seat c' = seat c`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws Pin RegG IReq UpdG_mono LvlM regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws evFinL)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat celled)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRS : Islands2.RegX GF World C := regXSeat

theorem evFin_liftL : ∀ {Zs : List (Slot × C × Finset (Islands2.End C))},
    evFin (GF := GF) Zs ⊢@{tProp GF C} liftI (evFinL (GF := GF) (W := World) Zs)
  | [] => by unfold evFin evFinL; exact .rfl
  | z :: Zs => (BigSepL.bigSepL_cons (Φ := fun _ (z : Slot × C × Finset (Islands2.End C)) =>
      (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : tProp GF C))).1.trans <|
      (sep_mono_right evFin_liftL).trans <| liftI_sep.2.trans <| liftI_mono <|
        (BigSepL.bigSepL_cons (Φ := fun _ (z : Slot × C × Finset (Islands2.End C)) =>
          Islands2.FinM (GF := GF) (W := World) z.1 z.2.1 z.2.2)).2

attribute [local instance] idxCodesLR

variable {interp : C → tProp GF C}

theorem show_in_prep {n : Nat} {S : List Slot} {s : Slot} {c c' p p' : C} {l : ℚ}
    {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} :
    (iprop(evLog Zs Ds ∗ Hole s (.key .show c p) ∗
      liftI (IslandsTok.LvlR s l p') ∗ GuardC l (seat c) c' (interp c') ∗ WrNLR n (s :: S)) : tProp GF C) ⊢
      iprop(⌜celled c' ∧ seat c' = seat c⌝ ∧
        (now (fun x => ∀ m ∈ Ds, m ∈ x.dead) ∗ Hole s (.key .show c p) ∗
          (liftI (IslandsTok.LvlR s l p') ∗ GuardC l (seat c) c' (interp c')) ∗
          (liftI (Islands2.Lodger.WrN (GF := GF) (C := C) n (s :: S)) ∗
            liftI (evFinL (GF := GF) (W := World) Zs)))) := by
  have hE := evFin_liftL (GF := GF) (C := C) (Zs := Zs)
  have hD := deaths_now (GF := GF) (C := C) (Ds := Ds)
  unfold evLog GuardC WrNLR
  iintro ⟨⟨HZ, HD⟩, HH, HL, ⟨%hΦ, HG⟩, HW⟩
  isplit
  · ipureintro; exact hΦ
  isplitl [HD]
  · iapply hD; iexact HD
  iframe HH
  isplitl [HL HG]
  · iframe HL; isplit; ipureintro; exact hΦ; iexact HG
  iframe HW
  iapply hE; iexact HZ

/-- I-13 `show_in`, with the guard at the old code's seat `seat c` and `⌜same⌝ ∧` for the field's `⌜same⌝ ∗` (a pure
    conjunct of `∗` may hold ends no resource accounts for). -/
theorem idxLRW_show_in (R : IReq (ii interp)) [Islands2.StoreBindReq GF World C (ii interp)]
    (hU : HeadReq interp) {n : Nat} {S : List Slot} {s : Slot}
    {c c' p p' : C} {l : ℚ} {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} :
    (iprop(⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧ (evLog Zs Ds ∗ Hole s (.key .show c p) ∗
      liftI (IslandsTok.LvlR s l p') ∗ GuardC l (seat c) c' (interp c') ∗ WrNLR n (s :: S))) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(Key s .show c' p ∗ WrNLR (GF := GF) (C := C) n S) := by
  refine pure_elim_left fun hs => show_in_prep.trans (pure_elim_left fun hΦ => ?_)
  intro w
  refine now_sep_elim (ν := fun x => ∀ m ∈ Ds, m ∈ x.dead) fun hD => ?_
  refine (sep_mono_left holeLR_open).trans <| wand_elim <| exists_elim fun pin => pure_elim_left fun hpin => wand_intro ?_
  obtain ⟨hk, hc⟩ : pin.isl.kind = .show ∧ pin.isl.code = c := hpin
  refine sep_assoc.1.trans <| (sep_mono_right (sep_mono_right ((sep_mono (guardC_lvl_at hU)
    ((liftI_sep (A := Islands2.Lodger.WrN (GF := GF) (C := C) n (s :: S))
    (B := evFinL (GF := GF) (W := World) Zs)).2 w)).trans sep_comm.1))).trans ?_
  refine (Islands2.Lodger.show_in_lawLRS (interp := ii interp) (w := w) (n := n) (S := S) (s := s) (pin := pin) (c' := c') (p := p') (l := l)
    (Zs := Zs) (Ds := Ds) hk hD (by rw [hc]; exact hs) (by rw [hc]; exact hΦ)
    (Q := iprop(Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) ∗
      Graded.embed iprop(Islands2.Lodger.WrN (GF := GF) (C := C) n (s :: S) ∗
      evFinL (GF := GF) (W := World) Zs) ∗ GQL interp s l p' (seat c) c' w)) fun f => ?_).trans (UpdG_mono ?_)
  · refine embed_sep_at.1.trans <| (sep_mono_right embed_sep_at.1).trans ?_
    rw [hc]
    unfold GQL
    iintro ⟨HKe, HR, %hφ, HI, HL, HG⟩
    icases (and_intro (R.fits c' w f) .rfl) $$ HI with ⟨%hf, HI⟩
    isplit
    · ipureintro; exact hf
    iframe HI HR HKe HL HG
    ipureintro; exact hφ.2.2
  · intro f
    rw [Graded.tok_at]
    iintro ⟨%hf, ⟨HKe, -⟩, HW, -⟩
    iapply (Graded.sep_intro_at
      (P := (Key (GF := GF) s .show c' p : tProp GF C) w)
      (Q := (WrNLR (GF := GF) (C := C) n S : tProp GF C) w)
      (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
    isplitl [HKe]
    · unfold Key tokT Timed.lift Graded.tok
      isplit
      · ipureintro; exact hf
      · iexact HKe
    · unfold WrNLR liftI Timed.lift Graded.embed
      isplit
      · ipureintro; rfl
      · iexact HW

end BorrowCheck.BL.IslandsI
