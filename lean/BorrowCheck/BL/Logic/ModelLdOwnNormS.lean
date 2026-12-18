module

public import BorrowCheck.BL.Logic.ModelLdOwnNormLoop
public import BorrowCheck.BL.Logic.ModelLdOwnLiftS

@[expose] public noncomputable section

/-! `norm` on `RegLR` with the seats (`regXSeat`): every opened island gives its level and its content seated there
    (`GOL`); the hypotheses `hXc` / `hXs` discharged. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)

namespace Lodger

variable {W C X : Type} [IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [DecidableEq X]
  [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [Liens W C]
  {GF : BundledGFunctors} [RegG GF W C] [RegXExtra GF W C] [RegLG GF C] [LienLaws W C]

local instance regXSeatNorm : RegX GF W C := regXSeat

def GOL (t : Slot) (q c₀ : C) (f : Finset (End C)) : IProp GF :=
  iprop(∃ lp : ℚ × C, LvlM (GF := GF) (W := W) t lp.1 lp.2 ∗ SeatG0 (GF := GF) lp.1 (seat q) c₀ f)

theorem gol_take {t : Slot} {q : C} {P_O : Finset (End C)} {ls : LSt W C} {i : Isl C} {P : Port C} {c₀ : C}
    {f : Finset (End C)} (hP : P ≠ .key) (hL : LInvV ls) (hpre : ls.st.TakePre t i P c₀ f)
    (hq : seat q = seat i.prom ∨ seat q = seat i.code)
    (hdis : Disjoint (Port.toks t i P) P_O) (hPO : P_O ⊆ ls.st.O) :
    (RegX.XP (GF := GF) P_O ls.st ∗ RegXExtra.portExtra (GF := GF) (W := W) t P) ⊢
      |==> (RegX.XP P_O (ls.st.take t i P c₀ f) ∗ GOL (GF := GF) (W := W) t q c₀ f) := by
  unfold GOL
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨⟨HX, HE⟩, HEx⟩
  imod (lvl_of_getL hpre.2.1) $$ HX with ⟨HX, %lp, #Hl⟩
  imod (seat_take_oblL (x := seat q) lp.1 hL hpre hq) $$ [HX] with ⟨HX, HS⟩
  · iframe HX; iexact Hl
  have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
  have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.take t i P c₀ f) = RegXExtra.EP P_O (ls.st.take t i P c₀ f) :=
    RegXExtra.ep_views P_O (ls.st.take t i P c₀ f) []
  rw [← h1]
  imod (RegXExtra.ep_take_other hP ⟨hL.inv, hL.base.exactAll⟩ hpre hdis hPO) $$ [HE HEx] with HE
  · iframe
  rw [h2]
  imodintro
  iframe HX HE
  iexists lp
  iframe HS
  iexact Hl

variable (interp : C → W → LPropI GF C)

/-- `norm_lawLRSY` with a show-only continuation, fed the certificate the loop issues itself. -/
theorem norm_lawLRSYK {w : W} (Rel : C → C → IProp GF) (hRt : ∀ a b c, Rel a b ∗ Rel b c ⊢ Rel a c)
    (Q N : C → LPropI GF C) (Pl : C → C → Slot → LPropI GF C)
    (PlF : C → C → Slot → C → Finset (End C) → LPropI GF C)
    (hPl : ∀ c q t c₀ f₀, Pl c q t ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (interp c₀ w f ∗ GOL (GF := GF) (W := W) t q c₀ f ∗
      SatCert w q c₀ ∗ FinM (GF := GF) (W := W) t c₀ f₀))) ⊢ ∃ c', embed (Rel c' c) ∗ Q c')
    (hPlF : ∀ c q t c₁ f₁,
      PlF c q t c₁ f₁ ∗ (fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GOL (GF := GF) (W := W) t q c₁ f ∗ SatCert w q c₁))) ⊢
        ∃ c', embed (Rel c' c) ∗ Q c')
    (PlS : C → C → Slot → LPropI GF C)
    (hPlS : ∀ c q t f₁, PlS c q t ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp q w f ∗ GOL (GF := GF) (W := W) t q q f ∗ SatCert w q q))) ⊢
        ∃ c', embed (Rel c' c) ∗ Q c')
    (hG : ∀ c, Q c ⊢ iprop(∃ d : C, embed (Rel d c) ∗ (N d ∨ ∃ (t : Slot) (q : C), ⌜dead w t.atom⌝ ∧
      ((DeadEndR (RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C))
          (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C)) t q ∗
          (Pl d q t ∨ ∃ (c₁ : C) (f₁ : Finset (End C)),
            embed (FinM (GF := GF) (W := W) t c₁ f₁) ∗ PlF d q t c₁ f₁)) ∨
       (tok (End.show t q) (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) t) ∗ PlS d q t))))) {c : C} :
    Q c ⊢ updLR interp w iprop(∃ c' : C, embed (Rel c' c) ∗ N c') :=
  norm_lawLRK Rel hRt Q N Pl PlF (RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C))
    (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C)) (GOL (GF := GF) (W := W)) hPl hPlF PlS hPlS hG
    (fun _ _ _ _ _ _ _ hL hpre hip hdis hPO => gol_take (by simp) hL hpre (.inl (by rw [hip])) hdis hPO)
    (fun _ _ _ _ _ _ _ hL hpre hic hdis hPO => gol_take (by simp) hL hpre (.inr (by rw [hic])) hdis hPO)

end Lodger

end BorrowCheck.BL.Islands2
