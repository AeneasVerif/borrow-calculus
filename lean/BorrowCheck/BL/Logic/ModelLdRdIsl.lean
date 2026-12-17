module

public import BorrowCheck.BL.Logic.ModelLdRdOpen
public import BorrowCheck.BL.Logic.ModelLdRdCap

@[expose] public section

/-! I-6 `isl_open` on the registry with reads (I-5, then unread in the closing wand), and I-9 in the interface's
    form: the unfolding at every later world, through the log `Zs` and a finite list `Ds` of deaths, over the code
    laws `LienUnfLaws` (the unfolding is monotone in the world, in the log and the dead set, finitely supported in the
    dead set). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Seat (LiveD)

namespace Lodger

/-- The code laws of I-9's interface form. -/
class LienUnfLaws (W C : Type) [IWorld W] [Codes W C] [Liens W C] : Prop where
  unfSC_world : ∀ {w w' : W} {L : Slot → C → Prop} {D : Atom → Prop} {c R : C}, IWorld.le w w' →
    Liens.unfSC w L D c R → Liens.unfSC w' L D c R
  unfSC_mono : ∀ {w : W} {L L' : Slot → C → Prop} {D D' : Atom → Prop} {c R : C}, (∀ t c, L t c → L' t c) →
    (∀ a, D a → D' a) → Liens.unfSC w L D c R → Liens.unfSC w L' D' c R
  unfSC_fin : ∀ {w : W} {L : Slot → C → Prop} {D : Atom → Prop} {c R : C}, Liens.unfSC w L D c R →
    ∃ Ds : List Atom, (∀ a ∈ Ds, D a) ∧ Liens.unfSC w L (· ∈ Ds) c R

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] {interp : C → W → LPropI GF C}

omit [RegX GF W C] [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] in
/-- One content read, taken out of the reads with the wand that puts it back. -/
theorem readsL_pick {w : W} : ∀ {θ : List (Slot × Pin W C)} {x : Slot × Pin W C}, x ∈ θ →
    readsL interp w θ ⊢ iprop(embed (interp x.2.c w x.2.f) ∗ (embed (interp x.2.c w x.2.f) -∗ readsL interp w θ))
  | [], _, h => by cases h
  | (y, p) :: L, x, h => by
    simp only [readsL]
    rcases List.mem_cons.1 h with rfl | h
    · iintro ⟨Hx, HL⟩
      iframe Hx
      iintro Hx
      iframe
    · iintro ⟨Hy, HL⟩
      icases (readsL_pick h) $$ HL with ⟨Hx, HW⟩
      iframe Hx
      iintro Hx
      iframe Hy
      iapply HW; iexact Hx

variable [RegXRd GF W C]

/-- I-6 ISL-OPEN: the content of a current certificate whose deadline lives, with the wand that closes the read and
    returns `RdN n`. -/
theorem isl_open_lawLR {w : W} {n : Nat} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (End C)}
    (hl : LiveD d w) :
    (embed iprop(WrN (GF := GF) (C := C) n [] ∗ FzRN (GF := GF) n t d c f) : LPropI GF C) ⊢
      updLR interp w iprop(embed (interp c w f) ∗
        (embed (interp c w f) -∗ updLR interp w (embed (WrN (GF := GF) (C := C) n [])))) := by
  refine (fz_open_lawLR (interp := interp) hl).trans (UpdG_mono ?_)
  iintro ⟨%θ, %pin, %hp, HT, Hr⟩
  obtain ⟨hm, rfl, rfl⟩ := hp
  icases (readsL_pick (interp := interp) (w := w) hm) $$ Hr with ⟨Hc, HW⟩
  iframe Hc
  iintro Hc
  iapply (unread_lawLR (interp := interp))
  iframe HT
  iapply HW; iexact Hc

/-- I-9 FZ-CUR in the interface's form: the unfoldings hold at every later world, through the log `Zs` and the
    deaths `Ds` (each dead now). -/
theorem fz_cur_factLR [LienSameUnf W C] [LienUnfLaws W C] {w : W} {kx n m : Nat} {S : List Slot} {r : Slot}
    {q : C} {f : Finset (End C)} (hk : kx ≤ 1) (ha : ¬ dead w r.atom) (hr : r ∉ capStk kx S) :
    (embed iprop(CapE (GF := GF) (C := C) kx n S ∗ FzRoot (GF := GF) m r q f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(CapE (GF := GF) (C := C) kx n S ∗
        ∃ (c : C) (f' : Finset (End C)) (Zs : List (Slot × C × Finset (End C))) (Ds : List Atom) (Q C' : C),
          FzRoot (GF := GF) n r c f' ∗ ([∗list] z ∈ Zs, FinM (GF := GF) (W := W) z.1 z.2.1 z.2.2) ∗
          ⌜(∀ a ∈ Ds, dead w a) ∧
            (∀ w', IWorld.le w w' → Liens.unfSC w' (fun t c => ∃ f, (t, c, f) ∈ Zs) (· ∈ Ds) q Q ∧
              Liens.unfSC w' (fun t c => ∃ f, (t, c, f) ∈ Zs) (· ∈ Ds) c C') ∧ Liens.reqE (W := W) Q C'⌝)) := by
  refine (fz_cur_lawLR interp hk ha hr).trans (UpdG_mono ?_)
  refine embed_mono ?_
  iintro ⟨HK, %c, %f', %Zs, %Q, %C', HR, HL, %h⟩
  obtain ⟨hQ, hC, hreq⟩ := h
  obtain ⟨D₁, hD₁, hQ'⟩ := LienUnfLaws.unfSC_fin hQ
  obtain ⟨D₂, hD₂, hC'⟩ := LienUnfLaws.unfSC_fin hC
  iframe HK
  iexists c, f', Zs, D₁ ++ D₂, Q, C'
  iframe HR HL
  ipureintro
  refine ⟨fun a ha => ?_, fun w' hw => ⟨?_, ?_⟩, hreq⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact hD₁ a ha
    · exact hD₂ a ha
  · exact LienUnfLaws.unfSC_world hw
      (LienUnfLaws.unfSC_mono (fun _ _ h => h) (fun a ha => List.mem_append_left _ ha) hQ')
  · exact LienUnfLaws.unfSC_world hw
      (LienUnfLaws.unfSC_mono (fun _ _ h => h) (fun a ha => List.mem_append_right _ ha) hC')

end Lodger

end BorrowCheck.BL.Islands2
