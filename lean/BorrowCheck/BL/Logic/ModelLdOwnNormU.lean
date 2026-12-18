module

public import BorrowCheck.BL.Logic.ModelLdOwnNormS

@[expose] public noncomputable section

/-! `norm` on `RegLR` with the plug of a claim fed the final certificate of the content it plugs. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] {interp : C → W → LPropI GF C}

/-- The certificate of an opened content, moved out of its fibre. -/
theorem finM_fib_out {P : LPropI GF C} {A B : Finset (End C) → IProp GF} {S : IProp GF} {t : Slot} {c₀ : C}
    {f₀ : Finset (End C)} :
    P ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (A f ∗ B f ∗ S ∗ FinM (GF := GF) (W := W) t c₀ f₀))) ⊢
      iprop(embed (FinM (GF := GF) (W := W) t c₀ f₀) ∗ P) ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (A f ∗ B f ∗ S))) := by
  intro g
  refine sep_elim_at fun f₁ f₂ hf hd => ?_
  refine .trans ?_ (sep_intro_at hf hd)
  iintro ⟨HP, %h, HA, HB, HS, HF⟩
  isplitl [HP HF]
  · iapply sep_embed_at; iframe HP; iexact HF
  · isplit
    · ipureintro; exact h
    · iframe

/-- `norm_lawLRK` with the plug of a claim fed the final certificate beside its content. -/
theorem norm_lawLRU {w : W} (Rel : C → C → IProp GF) (hRt : ∀ a b c, Rel a b ∗ Rel b c ⊢ Rel a c)
    (Q N : C → LPropI GF C) (Pl : C → C → Slot → LPropI GF C)
    (PlF : C → C → Slot → C → Finset (End C) → LPropI GF C)
    (Gc Gs : Slot → IProp GF) (G' : Slot → C → C → Finset (End C) → IProp GF)
    (hPl : ∀ c q t c₁ f₁, iprop(embed (FinM (GF := GF) (W := W) t c₁ f₁) ∗ Pl c q t) ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ G' t q c₁ f ∗ SatCert w q c₁))) ⊢ ∃ c', embed (Rel c' c) ∗ Q c')
    (hPlF : ∀ c q t c₁ f₁, PlF c q t c₁ f₁ ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ G' t q c₁ f ∗ SatCert w q c₁))) ⊢ ∃ c', embed (Rel c' c) ∗ Q c')
    (PlS : C → C → Slot → LPropI GF C)
    (hPlS : ∀ c q t f₁, PlS c q t ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp q w f ∗ G' t q q f ∗ SatCert w q q))) ⊢ ∃ c', embed (Rel c' c) ∗ Q c')
    (hG : ∀ c, Q c ⊢ iprop(∃ d : C, embed (Rel d c) ∗ (N d ∨ ∃ (t : Slot) (q : C), ⌜dead w t.atom⌝ ∧
      ((DeadEndR Gc Gs t q ∗ (Pl d q t ∨ ∃ (c₁ : C) (f₁ : Finset (End C)),
        embed (FinM (GF := GF) (W := W) t c₁ f₁) ∗ PlF d q t c₁ f₁)) ∨
       (tok (End.show t q) (Gs t) ∗ PlS d q t)))))
    (hXc : ∀ (t : Slot) (q : C) (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)),
      LInvV ls → ls.st.TakePre t i .claim c₀ f → i.prom = q → Disjoint (Port.toks t i .claim) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ Gc t ⊢ |==> (RegX.XP P_O (ls.st.take t i .claim c₀ f) ∗ G' t q c₀ f))
    (hXs : ∀ (t : Slot) (q : C) (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)),
      LInvV ls → ls.st.TakePre t i .shown c₀ f → i.code = q → Disjoint (Port.toks t i .shown) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ Gs t ⊢ |==> (RegX.XP P_O (ls.st.take t i .shown c₀ f) ∗ G' t q c₀ f)) {c : C} :
    Q c ⊢ updLR interp w iprop(∃ c' : C, embed (Rel c' c) ∗ N c') :=
  norm_lawLRK Rel hRt Q N Pl PlF Gc Gs G' (fun c q t c₀ f₀ => finM_fib_out.trans (hPl c q t c₀ f₀)) hPlF PlS hPlS hG
    hXc hXs

section Seats

variable {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]
  [RegXExtra GF W C]

omit [RegX GF W C] in
/-- `norm_lawLRU` with the seats. -/
theorem norm_lawLRSU (interp : C → W → LPropI GF C) {w : W} (Rel : C → C → IProp GF)
    (hRt : ∀ a b c, Rel a b ∗ Rel b c ⊢ Rel a c)
    (Q N : C → LPropI GF C) (Pl : C → C → Slot → LPropI GF C)
    (PlF : C → C → Slot → C → Finset (End C) → LPropI GF C)
    (hPl : ∀ c q t c₁ f₁, iprop(embed (FinM (GF := GF) (W := W) t c₁ f₁) ∗ Pl c q t) ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GOL (GF := GF) (W := W) t q c₁ f ∗ SatCert w q c₁))) ⊢
        ∃ c', embed (Rel c' c) ∗ Q c')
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
    letI : RegX GF W C := regXSeat
    Q c ⊢ updLR interp w iprop(∃ c' : C, embed (Rel c' c) ∗ N c') :=
  letI : RegX GF W C := regXSeat
  norm_lawLRU Rel hRt Q N Pl PlF (RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C))
    (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C)) (GOL (GF := GF) (W := W)) hPl hPlF PlS hPlS hG
    (fun _ _ _ _ _ _ _ hL hpre hip hdis hPO => gol_take (by simp) hL hpre (.inl (by rw [hip])) hdis hPO)
    (fun _ _ _ _ _ _ _ hL hpre hic hdis hPO => gol_take (by simp) hL hpre (.inr (by rw [hic])) hdis hPO)

end Seats

end Lodger

end BorrowCheck.BL.Islands2
