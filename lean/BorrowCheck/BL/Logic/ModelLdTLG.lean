module

public import BorrowCheck.BL.Logic.ModelLdTL

@[expose] public noncomputable section

/-! L3: the laws of `IslandsG` / `IslandsO` over the lodger's registry, each with EXACTLY the statement of its field
    (`U := UMLR`, the tokens `tokModelLR`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Ready ReadyNew Pin RegG IReq UpdG UpdG_mono UpdG_intro UpdG_trans UpdG_frame_r LvlM regXSeat withG)
open Islands2.Lodger (RegLR updLR RegLG LSt LInvV Liens LienLaws)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat celled cellAt)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRG : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

theorem tokM_mono {e : Islands2.End C} {R R' : IProp GF} (h : R ⊢ R') :
    (Graded.tok e R : LP GF C) ⊢ Graded.tok e R' := fun f => by
  rw [Graded.tok_at, Graded.tok_at]; exact and_mono_right h

theorem umLR_own_mark {s : Slot} {c p : C} :
    (iprop(alive s.atom ∗ Key s .edit c p) : tProp GF C) ⊢ updOf (UMLR interp) (KeyO s c p) := fun w =>
  now_sep_elim (ν := fun x => s.atom ∉ x.dead) fun ha =>
    Islands2.Lodger.retag_lawLRS (ii interp) (w := w) (m₀ := .edit) (m := .own) (by decide) ha

theorem umLR_own_unmark {s : Slot} {c p : C} :
    (iprop(alive s.atom ∗ KeyO s c p) : tProp GF C) ⊢ updOf (UMLR interp) (Key s .edit c p) := fun w =>
  now_sep_elim (ν := fun x => s.atom ∉ x.dead) fun _ =>
    Islands2.Lodger.retag_lawLRS (ii interp) (w := w) (m₀ := .own) (m := .edit) (by decide) trivial

theorem umLR_claim_lvl {s : Slot} {p : C} :
    (Claim s p : tProp GF C) ⊢ updOf (UMLR interp) iprop(Claim s p ∗ ∃ (l : ℚ), liftI (IslandsTok.LvlR s l p)) :=
  fun w => (Islands2.Lodger.claim_lvl_lawLR (ii interp) (w := w) (R0 := emp)).trans (UpdG_mono tok_lvl_out)

theorem umLR_key_lvl {s : Slot} {c p : C} :
    (Key s .edit c p : tProp GF C) ⊢
      updOf (UMLR interp) iprop(Key s .edit c p ∗ ∃ (l : ℚ), liftI (IslandsTok.LvlR s l p)) :=
  fun w => (Islands2.Lodger.key_lvl_lawLR (ii interp) (w := w) (m := .edit) (R0 := emp)).trans (UpdG_mono tok_lvl_out)

theorem umLR_show_lvl {s : Slot} {c p : C} :
    (Key s .show c p : tProp GF C) ⊢
      updOf (UMLR interp) iprop(Key s .show c p ∗ ∃ (l : ℚ) (p' : C), liftI (IslandsTok.LvlR s l p')) := fun w =>
  (Islands2.Lodger.show_lvl_lawLR (ii interp) (w := w) (R0 := emp)).trans
    (UpdG_mono (tok_lvl_out.trans (sep_mono_right (ex_pair (s := s) w))))

theorem umLR_take {s : Slot} {c p : C} {l : ℚ} :
    (iprop(alive s.atom ∗ Key s .edit c p ∗ liftI (IslandsTok.LvlR s l p)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(SeatedC l (seat p) c (interp c) ∗ Hole s (.key .edit c p)) := fun w =>
  now_sep_elim (ν := fun x => s.atom ∉ x.dead) fun ha => key_lvl_in.trans <|
    (Islands2.Lodger.take_lawLRS (ii interp) (w := w) (m := .edit) (c := c) (p := p) (l := l) ha).trans <|
      UpdG_mono <| exists_elim fun pin => pure_elim_left fun ⟨hk, hc, hp⟩ =>
        sep_mono seated_out (hole_close (w := w) (π := .key .edit c p) ⟨hk, hc, hp⟩)

theorem umLR_put (R : IReq (ii interp)) (hU : HeadReq interp) {s : Slot} {c p c' : C} {l : ℚ} :
    (iprop(Hole s (.key .edit c p) ∗ liftI (IslandsTok.LvlR s l p) ∗
      GuardC l (seat p) c' (interp c')) : tProp GF C) ⊢ updOf (UMLR interp) (Key s .edit c' p) := fun w =>
  (sep_mono_left hole_open).trans <| wand_elim <| exists_elim fun pin => pure_elim_left fun ⟨hk, _, hp⟩ =>
    wand_intro <| (sep_mono_right (guardC_lvl_at hU)).trans <|
      (Islands2.Lodger.put_lawLRS (ii interp) R (w := w) hk hp (Q := GQL interp s l p (seat p) c' w)
        (fun _ => .rfl)).trans (UpdG_mono (tokM_mono Affine.affine))

theorem umLR_lend (R : IReq (ii interp)) (hU : HeadReq interp) {a : Atom} {c : C} (p : C) {l : ℚ} :
    (iprop(alive a ∗ GuardC l (seat p) c (interp c)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(∃ s, ⌜s.atom = a⌝ ∧ (Key s .edit c p ∗ Claim s p ∗ liftI (IslandsTok.LvlR s l p))) :=
  fun w => now_sep_elim (ν := fun x => a ∉ x.dead) fun ha =>
    (guardC_at hU).trans <| (Islands2.Lodger.lend_lawLRS (ii interp) R (w := w) (c := c) (p := p) (l := l) ha
      (Q := GQ interp l (seat p) c w) (fun _ => .rfl)).trans (UpdG_mono lend_out)

end BorrowCheck.BL.IslandsI
