module

public import BorrowCheck.BL.Logic.ModelLdRdSeat
public import BorrowCheck.BL.Logic.ModelLdRegSeat

@[expose] public noncomputable section

/-! The laws built on `RegL` only, on the registry of record `RegLR`: FIN-SHOW, FIN-CLAIM, `fin_agree`, I-14 `pull` /
    `done`, I-16 `fz_lvl`, and their seat forms. `updLR_step`: one step of `LStep` that moves only the table (the
    route kept), as an update of `RegLR`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)
open Seat (HS)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] (interp : C → W → LPropI GF C)

/-- A step of the table that keeps the route, as an update of `RegLR`. -/
theorem updLR_step {w : W} {Xp Y : LPropI GF C}
    (h : ∀ (o g P_O : Finset (End C)) (ls : LSt W C) (H : NMap (Pin W C)) (V : NMap C)
      (J : NMap (Slot × C × Finset (End C))),
      Disjoint o g → P_O ⊆ o → ls.st.w = w → ls.st.O = o ∪ g → LInvV ls → Agree ls.st H V → ls.F = IssF J →
      ⊢ ghost_map_auth (RegG.γH GF) (DFrac.own 1) H -∗ ghost_map_auth (RegG.γV GF) (DFrac.own 1) V -∗
        ghost_map_auth (RegG.γF GF) (DFrac.own 1) J -∗ contents interp w ls.st -∗ RegX.XP P_O ls.st -∗ Xp g -∗
        |==> ∃ (st' : St W C) (H' : NMap (Pin W C)) (V' : NMap C) (g' : Finset (End C)),
          ⌜LStep ls (ls.withSt st') ∧ st'.w = w ∧ st'.O = o ∪ g' ∧ Disjoint o g' ∧ st'.rt = ls.st.rt ∧
            Agree st' H' V'⌝ ∗
          ghost_map_auth (RegG.γH GF) (DFrac.own 1) H' ∗ ghost_map_auth (RegG.γV GF) (DFrac.own 1) V' ∗
          ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗ contents interp w st' ∗ RegX.XP P_O st' ∗ Y g') :
    Xp ⊢ updLR interp w Y := by
  refine UpdG_of fun o g hd => ?_
  unfold RegLR
  iintro ⟨⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩, HP⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE, hE1⟩ := hh
  have hdoP : Disjoint o P_O := (Finset.disjoint_union_left.1 hdP).1
  have hdgP : Disjoint g P_O := (Finset.disjoint_union_left.1 hdP).2
  have hd' : Disjoint (o ∪ P_O) g := Finset.disjoint_union_left.2 ⟨hd, hdgP.symm⟩
  have hO' : ls.st.O = (o ∪ P_O) ∪ g := by rw [hO]; ext e; simp only [Finset.mem_union]; tauto
  imod (h (o ∪ P_O) g P_O ls H V J hd' Finset.subset_union_right hw hO' hL hA hF) $$ HH HV HJ Hc HX HP with
    ⟨%st', %H', %V', %g', %hh, HH, HV, HJ, Hc, HX, HY⟩
  obtain ⟨hst, hw', hO'', hd'', hrt, hA'⟩ := hh
  have hd_og' : Disjoint o g' := (Finset.disjoint_union_left.1 hd'').1
  have hd_Pg' : Disjoint P_O g' := (Finset.disjoint_union_left.1 hd'').2
  have hG : GateLR (GF := GF) ls ⊢ GateLR (ls.withSt st') := by
    have e : (ls.withSt st').st.rt = ls.st.rt := hrt
    unfold GateLR; rw [e]; exact .rfl
  have hc : contents interp w st' ⊢ contents interp w (ls.withSt st').st := .rfl
  have hx : RegX.XP (GF := GF) P_O st' ⊢ RegX.XP P_O (ls.withSt st').st := .rfl
  icases hG $$ HGR with HGR
  icases hc $$ Hc with Hc
  icases hx $$ HX with HX
  imodintro
  iexists g'
  isplitl []
  · ipureintro; exact hd_og'
  iframe HY
  iexists ls.withSt st', P_O, H', V', Z, J, E
  iframe HH HV HZ HJ HE HGR Hc HX
  ipureintro
  refine ⟨hw', ?_, Finset.disjoint_union_left.2 ⟨hdoP, hd_Pg'.symm⟩, theorem_N hL hst, hA', hI, hF, hE,
    by show get? E 1 = some (ls.ep, st'.rt); rw [hrt]; exact hE1⟩
  show st'.O = o ∪ g' ∪ P_O
  rw [hO'']; ext e; simp only [Finset.mem_union]; tauto

/-- Two final certificates of one island agree, on `RegLR`. -/
theorem fin_agree_lawLR {w : W} {t : Slot} {c c' : C} {f f' : Finset (End C)} :
    (embed iprop(FinM (GF := GF) (W := W) t c f ∗ FinM (GF := GF) (W := W) t c' f') : LPropI GF C) ⊢
      updLR interp w (embed iprop(⌜c' = c ∧ f' = f⌝)) :=
  updLR_embed interp fun _ => regLR_ghost interp fun ls Z J E _ _ hL hI hF _ _ => by
    iintro HZ HJ HE ⟨#H1, #H2⟩
    icases (fin_lookup (x := (t, c, f))) $$ HJ H1 with ⟨%hm, HJ⟩
    icases (fin_lookup (x := (t, c', f'))) $$ HJ H2 with ⟨%hm', HJ⟩
    rw [← hF] at hm hm'
    imodintro
    iexists ls.I, ls.F, Z, J
    iframe HZ HJ HE
    isplitl []
    · ipureintro; exact ⟨hL, hI, hF⟩
    · ipureintro; exact hL.base.log.1 t c f c' f' hm hm'

/-- I-16 on `RegLR`, any index. -/
theorem fz_lvl_lawLR {w : W} {n : Nat} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (End C)} {G : IProp GF}
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C), ls.st.w = w → LInvV ls → (∃ i, ls.st.get t = some i) →
      RegX.XP (GF := GF) P_O ls.st ⊢ |==> (RegX.XP P_O ls.st ∗ G)) :
    (embed (FzRN (GF := GF) n t d c f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(FzRN (GF := GF) n t d c f ∗ G)) := by
  refine UpdG_of fun o g hd => ?_
  unfold RegLR
  rw [embed_at]
  iintro ⟨⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩, %hg, #Hs⟩
  subst hg
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE, hE1⟩ := hh
  icases ct_lookup $$ HZ Hs with ⟨%hm, HZ⟩
  obtain ⟨fl, hm⟩ := hm
  have ht := hL.base.issTab _ (show (⟨n, t, d, c, f, fl⟩ : Ct C) ∈ ls.I by rw [hI]; exact hm)
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 ht
  ihave HX := hX P_O ls hw hL ⟨i, hi⟩ $$ HX
  imod HX with ⟨HX, HGv⟩
  imodintro
  iexists ∅
  isplitl []
  · ipureintro; exact hd
  isplitl [HH HV HZ HJ HE HGR Hc HX]
  · iexists ls, P_O, H, V, Z, J, E
    iframe HH HV HZ HJ HE HGR Hc HX
    ipureintro; exact ⟨hw, hO, hdP, hL, hA, hI, hF, hE, hE1⟩
  · rw [embed_at]
    isplit
    · ipureintro; rfl
    · iframe HGv; iexact Hs

end Lodger

end BorrowCheck.BL.Islands2
