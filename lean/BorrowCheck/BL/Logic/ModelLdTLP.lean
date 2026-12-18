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
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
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
  have hpeel : (iprop(Graded.embed (CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K)) ∗
      (Key s .show c p : tProp GF C) w) : LP GF C) ⊢
      iprop(Graded.tok (Islands2.End.show s c) (CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K)) ∗
        Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)) := fun f => by
    refine embed_sep_at.1.trans ?_
    change iprop(CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K) ∗
      (⌜f = {Islands2.End.show s c}⌝ ∧ Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)) ⊢ _
    iintro ⟨HC, %hf, HKe⟩
    iapply (Graded.sep_intro_at
      (P := Graded.tok (Islands2.End.show s c) (CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K)))
      (Q := Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s))
      (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
    isplitl [HC]
    · unfold Graded.tok; isplit; · ipureintro; exact hf
      iexact HC
    · unfold Graded.embed; isplit; · ipureintro; rfl
      iexact HKe
  refine (sep_mono_left hpeel).trans <| sep_assoc.1.trans <|
    (sep_mono_left (Islands2.Lodger.fz_rootK_lawLR (ii interp) (w := w) (capKx_le K))).trans
      (UpdG_frame_r.trans (UpdG_mono ?_))
  refine (sep_mono_left ((tokM_mono (emp_sep.2.trans (sep_mono_right sep_ex_l))).trans (tok_lvl_out (w := w)))).trans ?_
  refine (sep_mono_left (sep_mono_right capEx_out)).trans ?_
  have hrepack : (iprop((Graded.tok (Islands2.End.show s c) emp ∗
      (Graded.embed (CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K)) ∗
        (iprop(∃ f : Finset (Islands2.End C), liftI (FzRoot (GF := GF) (capEpLR K) s c f)) : tProp GF C) w)) ∗
      (Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) ∗
        capRest (GF := GF) K)) : LP GF C) ⊢
      iprop((Graded.embed (CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K)) ∗ capRest (GF := GF) K) ∗
        (Key s .show c p : tProp GF C) w ∗
        (iprop(∃ f : Finset (Islands2.End C), liftI (FzRoot (GF := GF) (capEpLR K) s c f)) : tProp GF C) w) := by
    iintro ⟨⟨Ht, HC, Hf⟩, HKe, HR⟩
    isplitl [HC HR]
    · iframe
    isplitr [Hf]
    · have hKe' : (Graded.tok (Islands2.End.show s c)
          (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) : LP GF C) ⊢
          (Key s .show c p : tProp GF C) w := .rfl
      iapply hKe'
      iapply (embed_tok (R := Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)
        (e := Islands2.End.show s c))
      iframe HKe Ht
    · iexact Hf
  exact hrepack.trans (sep_mono_left (capTok_split K w).2)

end BorrowCheck.BL.IslandsI
