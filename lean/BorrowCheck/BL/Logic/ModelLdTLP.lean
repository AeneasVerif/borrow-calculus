module

public import BorrowCheck.BL.Logic.ModelLdTLO

@[expose] public noncomputable section

/-! L3: I-1 `fz_rootK` and I-14 `pull` (with the final certificate and `SatF`) over the lodger's registry, at the
    statements of the fields. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono UpdG_frame_r UpdG_trans LvlM FinM regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws CapE FzRN FzRoot)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRP : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

theorem capEx_out {w : World} {α : Type} {R : IProp GF} {A : α → IProp GF} :
    (iprop(∃ a, liftI iprop(R ∗ A a)) : tProp GF C) w ⊢
      iprop(Graded.embed R ∗ (iprop(∃ a, liftI (A a)) : tProp GF C) w) :=
  Pw.exists_at.1.trans <| exists_elim fun a => Graded.embed_sep.1.trans <| sep_mono_right <|
    (exists_intro (Ψ := fun a => (liftI (A a) : tProp GF C) w) a).trans
      (Pw.exists_at (Φ := fun a => (liftI (A a) : tProp GF C))).2

theorem sep_rearr4 {P : Type _} [BI P] {a b c d : P} : iprop((a ∗ (b ∗ c)) ∗ d) ⊢ iprop((b ∗ d) ∗ (a ∗ c)) := by
  iintro ⟨⟨Ha, Hb, Hc⟩, Hd⟩
  isplitl [Hb Hd]
  · isplitl [Hb]
    · iexact Hb
    · iexact Hd
  · isplitl [Ha]
    · iexact Ha
    · iexact Hc

/-- I-1 `fz_rootK`. -/
theorem idxLR_fz_rootK {n : Nat} {K : CpLR C} {s : Slot} {c p : C} (hK : capEpLR K = n) :
    (iprop(capTokLR K ∗ alive s.atom ∗ Key s .show c p) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(capTokLR K ∗ Key s .show c p ∗
        ∃ f : Finset (Islands2.End C), liftI (FzRoot (GF := GF) n s c f)) := by
  subst hK
  intro w
  refine sep_left_comm.1.trans <| now_sep_elim (ν := fun x => s.atom ∉ x.dead) fun _ => ?_
  refine (sep_mono_left (capTok_split K w).1).trans (sep_right_comm.1.trans ?_)
  refine (sep_mono_left (sep_comm.1.trans (tok_lift_in.trans (tokM_mono emp_sep.1)))).trans ?_
  refine (sep_mono_left (Islands2.Lodger.fz_rootK_lawLR (ii interp) (w := w) (capKx_le K))).trans
    (UpdG_frame_r.trans (UpdG_mono ?_))
  refine (sep_mono_left ((tokM_mono (emp_sep.2.trans (sep_mono_right sep_ex_l))).trans (tok_lvl_out (w := w)))).trans ?_
  refine (sep_mono_left (sep_mono_right capEx_out)).trans ?_
  exact sep_rearr4.trans (sep_mono_left (capTok_split K w).2)

end BorrowCheck.BL.IslandsI
