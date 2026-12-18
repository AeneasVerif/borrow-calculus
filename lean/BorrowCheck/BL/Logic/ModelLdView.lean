module

public import BorrowCheck.BL.Logic.ModelLdBrkLendS
public import BorrowCheck.BL.Logic.ModelLdTLP

@[expose] public noncomputable section

/-! L3: the lodger's view token is a ROOT certificate of some epoch (`tokModelLR.ViewR`). I-1 without a capability
    (`view_of_lawLR`: the root at the registry's own epoch), (lendShow) with the seats and its root, and the lifted
    `viewOf`, `lendShow`, `view_lvl` at the statements of the fields of `IslandsG`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (fits)

namespace Lodger

section Root

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C]

variable (interp : C → W → LPropI GF C)

/-- I-1 without a capability: a shown key in hand gets a ROOT at the registry's own epoch. -/
theorem view_of_lawLR {w : W} {s : Slot} {c : C} {R0 : IProp GF} :
    (tok (End.show s c) R0 : LPropI GF C) ⊢
      updLR interp w (tok (End.show s c) iprop(R0 ∗
        ∃ (n : Nat) (f : Finset (End C)), FzRoot (GF := GF) n s c f)) :=
  updLR_tok interp fun O he => by
    iintro HR HP
    iapply (regLR_ghost interp fun ls Z J E _ hO hL hI hF _ _ => by
      obtain ⟨i, f, hi, hks, hhs⟩ := hL.show_hsO (hO he)
      iintro HZ HJ HE HP
      imod (ct_issue (GF := GF) (⟨ls.ep, s, {s.atom}, c, f, .root⟩ : Ct C)) $$ HZ with ⟨%Z', %hZ', HZ, %k, Hk⟩
      imodintro
      iexists insert ⟨ls.ep, s, {s.atom}, c, f, .root⟩ ls.I, ls.F, Z', J
      iframe HZ HJ HE HP
      isplitl []
      · ipureintro; exact ⟨theorem_N hL (.issueRoot s i c f hi hks hhs), by rw [hZ', hI], hF⟩
      · iexists ls.ep, f; unfold FzRoot; iexists k; iexact Hk) $$ HR HP

end Root

section Seat

variable {W C X : Type} [IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [DecidableEq X]
  [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [Liens W C] {GF : BundledGFunctors} [RegG GF W C]
  [RegXExtra GF W C] [RegLG GF C] [LienLaws W C]

local instance regXSeatLV : RegX GF W C := regXSeat

variable {interp : C → W → LPropI GF C}

/-- (lendShow) with the seats, at a guarded content. -/
theorem lend_show_lawLRS (R : IReq interp) [StoreBindReq GF W C interp] {w : W} {a : Atom} {c : C} {l : ℚ}
    (ha : ¬ dead w a) {Q : LPropI GF C}
    (hQ : ∀ f, Q f ⊢ iprop(⌜celled c ∧ seat c = seat c ∧ HeadUniq c f⌝ ∧
      (interp c w f ∗ SeatG0 (GF := GF) l (seat c) c f))) :
    Q ⊢ updLR interp w iprop(∃ s : Slot, ⌜s.atom = a⌝ ∧
      (tok (End.show s c) iprop(RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
        LvlM (GF := GF) (W := W) s l c) ∗ View s c)) :=
  lend_show_lawLR ha (G0 := fun f => iprop(⌜celled c ∧ HeadUniq c f⌝ ∗ SeatG0 (GF := GF) l (seat c) c f))
    (G' := fun s => iprop(RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗ LvlM (GF := GF) (W := W) s l c))
    (fun f => by
      iintro H
      icases (hQ f) $$ H with ⟨%hφ, HI, HG⟩
      icases (and_intro (R.fits c w f) .rfl) $$ HI with ⟨%hf, HI⟩
      isplit
      · ipureintro; exact hf
      iframe HI
      iframe HG
      ipureintro; exact ⟨hφ.1, hφ.2.2⟩)
    fun P_O ls f hL hpre hdfP hPO => by
      iintro ⟨HX, ⟨%hU, HG⟩, Hi⟩
      iapply (seat_lendShow_oblP l hL hpre hU.1 hU.2 hdfP hPO
        (StoreBindReq.store_bind (interp := interp) c ls.st.w f))
      iframe

/-- (lendShow) with the seats and the fresh island's ROOT. -/
theorem lend_show_view_lawLRS (R : IReq interp) [StoreBindReq GF W C interp] {w : W} {a : Atom} {c : C} {l : ℚ}
    (ha : ¬ dead w a) {Q : LPropI GF C}
    (hQ : ∀ f, Q f ⊢ iprop(⌜celled c ∧ seat c = seat c ∧ HeadUniq c f⌝ ∧
      (interp c w f ∗ SeatG0 (GF := GF) l (seat c) c f))) :
    Q ⊢ updLR interp w iprop(∃ s : Slot, ⌜s.atom = a⌝ ∧
      tok (End.show s c) iprop((RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
        LvlM (GF := GF) (W := W) s l c) ∗
        ∃ (n : Nat) (f : Finset (End C)), FzRoot (GF := GF) n s c f)) :=
  (lend_show_lawLRS R ha hQ).trans <| (UpdG_mono <| exists_elim fun s => pure_elim_left fun hs =>
    ((sep_mono_right (Graded.embed_mono Affine.affine)).trans sep_emp.1).trans <| (view_of_lawLR interp).trans <| UpdG_mono <|
      (and_intro (pure_intro hs) .rfl).trans (exists_intro (Ψ := fun s : Slot => iprop(⌜s.atom = a⌝ ∧
        tok (End.show s c) iprop((RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
          LvlM (GF := GF) (W := W) s l c) ∗
          ∃ (n : Nat) (f : Finset (End C)), FzRoot (GF := GF) n s c f))) s)).trans UpdG_trans

end Seat

end Lodger

end BorrowCheck.BL.Islands2

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono UpdG_frame_r UpdG_trans LvlM regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws FzRN FzRoot)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat celled)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRV : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

/-- The body of the view token. -/
abbrev ViewB (s : Slot) (q : C) : IProp GF :=
  iprop(∃ (n : Nat) (f : Finset (Islands2.End C)), FzRoot (GF := GF) n s q f)

/-- `viewOf`: I-1 with no capability. -/
theorem umLR_view_of {s : Slot} {c p : C} :
    (Key s .show c p : tProp GF C) ⊢ updOf (UMLR interp) iprop(Key s .show c p ∗ View s c) := fun w =>
  (Islands2.Lodger.view_of_lawLR (ii interp) (w := w)
    (R0 := Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)).trans <| UpdG_mono <| fun f => by
      rw [Graded.tok_at]
      iintro ⟨%hf, HKe, Hv⟩
      iapply (Graded.sep_intro_at
        (P := (Key (GF := GF) s .show c p : tProp GF C) w)
        (Q := (View (GF := GF) s c : tProp GF C) w)
        (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
      isplitl [HKe]
      · unfold Key tokT Timed.lift Graded.tok
        isplit
        · ipureintro; exact hf
        · iexact HKe
      · unfold View liftI Timed.lift Graded.embed
        isplit
        · ipureintro; rfl
        · iexact Hv

/-- `lendShow`: the fresh island's view is its ROOT. -/
theorem umLR_lendShow (R : IReq (ii interp)) [Islands2.StoreBindReq GF World C (ii interp)]
    (hU : HeadReq interp) {a : Atom} {c : C} {l : ℚ} :
    (iprop(alive a ∗ GuardC l (seat c) c (interp c)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(∃ s, ⌜s.atom = a⌝ ∧ (Key s .show c c ∗ View s c ∗
        liftI (IslandsTok.LvlR s l c))) := fun w =>
  now_sep_elim (ν := fun x => a ∉ x.dead) fun ha =>
    (guardC_at hU).trans <| (Islands2.Lodger.lend_show_view_lawLRS R (w := w) (c := c) (l := l) ha
      (Q := GQ interp l (seat c) c w) (fun _ => .rfl)).trans (UpdG_mono (by
    refine exists_elim fun s => .trans ?_ ((exists_intro (Ψ := fun s : Slot => (iprop(⌜s.atom = a⌝ ∧
      (Key (GF := GF) s .show c c ∗ View s c ∗ liftI (IslandsTok.LvlR s l c))) : tProp GF C) w) s).trans
        (Pw.exists_at (Φ := fun s : Slot => iprop(⌜s.atom = a⌝ ∧
          (Key (GF := GF) s .show c c ∗ View s c ∗ liftI (IslandsTok.LvlR s l c))))).2)
    refine and_mono_right fun f => ?_
    rw [Graded.tok_at]
    iintro ⟨%hf, ⟨HKe, Hl⟩, Hv⟩
    iapply (Graded.sep_intro_at
      (P := (Key (GF := GF) s .show c c : tProp GF C) w)
      (Q := (iprop(View (GF := GF) s c ∗ liftI (IslandsTok.LvlR s l c)) : tProp GF C) w)
      (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
    isplitl [HKe]
    · unfold Key tokT Timed.lift Graded.tok
      isplit
      · ipureintro; exact hf
      · iexact HKe
    · iapply (Graded.sep_intro_at
        (P := (View (GF := GF) s c : tProp GF C) w)
        (Q := (liftI (IslandsTok.LvlR (GF := GF) s l c) : tProp GF C) w)
        (f₁ := ∅) (f₂ := ∅) (Finset.empty_union ∅).symm (Finset.disjoint_empty_left ∅))
      isplitl [Hv]
      · unfold View liftI Timed.lift Graded.embed
        isplit
        · ipureintro; rfl
        · iexact Hv
      · unfold liftI Timed.lift Graded.embed
        isplit
        · ipureintro; rfl
        · iapply (show LvlM (GF := GF) (W := World) s l c ⊢ IslandsTok.LvlR (GF := GF) s l c from .rfl) $$ Hl))

end BorrowCheck.BL.IslandsI
