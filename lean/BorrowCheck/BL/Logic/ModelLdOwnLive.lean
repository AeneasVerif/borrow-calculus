module

public import BorrowCheck.BL.Logic.ModelLdBaseGS
public import BorrowCheck.BL.Logic.ModelLdOwnNormS

@[expose] public noncomputable section

/-! `seat_live` on `RegLR` with the seats, at the registry: the core (`um_seat_liveZ` with the lodger state) and its
    claim / show forms. The view form is skipped (`View` is deleted); the `Cl`-level statements are a later stage. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws RegG LvlM regXSeat)
open Islands2.Lodger (RegLR LSt LInvV RegLG Liens LienLaws)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat cellAt)

variable {GF : BundledGFunctors} {C X : Type} [DecidableEq C] [Codes World C] [Laws World C] [RegG GF World C]
  [Islands2.RegXExtra GF World C]
  [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]
  [RegLG GF C] [Liens World C] [LienLaws World C] {interp : C → tProp GF C} [IslandsI.SeatReads GF C X interp]

local instance regXSeatLive : Islands2.RegX GF World C := regXSeat

/-- The persistent half of `quietAbove` at the registry's ends. -/
def QuietB (l : ℚ) (x : X) (O : Finset (Islands2.End C)) : IProp GF :=
  iprop(<pers> ∀ (t : Slot), ⌜Islands2.End.busy t ∈ O⌝ → ∃ (l' : ℚ) (p' : C), ⌜seat p' ≠ x ∨ l' < l⌝ ∧
    LvlM (GF := GF) t l' p')

theorem lvlM_lookupLR {m : Islands2.NMap (ℚ × C)} {s : Slot} {l : ℚ} {p : C} :
    iprop(ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗ LvlM (GF := GF) (W := World) s l p) ⊢
      iprop(⌜get? m s.nat = some (l, p)⌝ ∗ ghost_map_auth (RegG.γL GF) (DFrac.own 1) m) := by
  unfold LvlM
  iintro ⟨Ha, #Hl⟩
  icases (ghost_map_lookup (GF := GF) (V := ℚ × C) (H := Islands2.NMap)) $$ Ha Hl with %hml
  iframe Ha
  ipureintro; exact hml

theorem seat_live_coreLR {w : World} {O : Finset (Islands2.End C)} {A : IProp GF} {l : ℚ} {s : Slot} {x : X}
    {p : C} {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)}
    (hloc : ∀ (ls : LSt World C) (H : Islands2.NMap (Islands2.Pin World C)) (V : Islands2.NMap C)
      (Z : Islands2.NMap (Islands2.Lodger.Ct C)) (E : Islands2.NMap (Nat × List Slot))
      (lvl : Slot → ℚ), ls.st.w = w → O ⊆ ls.st.O → LInvV ls → Islands2.Agree ls.st H V →
      ls.I = Islands2.Lodger.IssI Z → get? E 0 = some (ls.ep, ls.opn) → get? E 1 = some (ls.ep, ls.st.rt) →
      Islands2.Seat.InvSeat2 lvl ls.st →
      iprop(ghost_map_auth (RegG.γV GF) (DFrac.own 1) V ∗ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z ∗
        ghost_map_auth (RegLG.γE GF (C := C)) (DFrac.own 1) E ∗ A) ⊢
        ⌜∃ i, ls.st.get s = some i ∧ i.stage ≠ .gone ∧ seat i.prom = x⌝) :
    iprop(RegLR (ii interp) w O ∗ A ∗ QuietB (GF := GF) l x O ∗ SeatReads.stateR (interp := interp) S ∗
      LvlM (GF := GF) s l p) ⊢ ⌜SeatReads.readsAt (interp := interp) S x⌝ := by
  unfold RegLR QuietB
  iintro ⟨⟨%ls, %P_O, %H, %V, %Z, %J, %E, %h, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩, HA, #HB, HS, #Hl⟩
  obtain ⟨hw, hO, _, hL, hA, hIZ, -, hE0, hE1⟩ := h
  rw [Islands2.regXSeat_XP]
  icases HX with ⟨HX, HEx⟩
  ihave %hnb := Islands2.RegXExtra.ep_nobusy P_O ls.st $$ HEx
  icases regX_open $$ HX with ⟨%m, Ha, %⟨hI, hD⟩, #HL⟩
  icases lvlM_lookupLR $$ [Ha Hl] with ⟨%hml, Ha⟩
  · iframe Ha; iexact Hl
  ihave %hb := busy_lvl (GF := GF) (C := C) (m := m) (O := O) (l := l) (x := x) $$ [Ha]
  · iframe Ha; iexact HB
  ihave %hi := (hloc ls H V Z E _ hw (hO ▸ Finset.subset_union_left) hL hA hIZ hE0 hE1 hI) $$ [HV HZ HE HA]
  · iframe
  obtain ⟨i, hi, hg, hx⟩ := hi
  have hIX : Islands2.InvXR ls.nv.st := ⟨hL.inv, hL.base.exactAll⟩
  have hI0 : Islands2.Seat.InvSeat2 (Islands2.lvlOf m) ls.nv.st := ⟨hI.s1, hI.s2, hI.s3, fun _ _ h => by cases h⟩
  have hl : l ≤ Islands2.lvlOf m s := by rw [Islands2.lvlOf_of hml]
  have hq : ∀ t j, Islands2.End.busy t ∈ ls.nv.st.O → ls.nv.st.get t = some j → seat j.prom = x →
      Islands2.lvlOf m t < l := by
    intro t j hbt hj hjx
    change ls.st.get t = some j at hj
    have hbtO : Islands2.End.busy t ∈ O := by
      have hbt' : Islands2.End.busy t ∈ O ∪ P_O := hO ▸ hbt
      rcases Finset.mem_union.1 hbt' with h1 | h2
      · exact h1
      · exact absurd rfl (hnb _ h2 t)
    obtain ⟨lp, hlp⟩ : ∃ lp, get? m t.nat = some lp := by
      cases h : get? m t.nat with
      | none => exact absurd h (hD.2 _ (by rw [hj]; nofun))
      | some lp => exact ⟨lp, rfl⟩
    obtain ⟨k, hk, hkp⟩ := hD.1 t lp.1 lp.2 hlp
    rw [hj] at hk; cases hk
    rw [Islands2.lvlOf_of hlp]
    exact hb t hbtO lp.1 lp.2 hlp (hkp ▸ hjx)
  obtain ⟨t, j, c, f, hj, hst, hc⟩ := seat_chain hIX hI0 hq s i hi hg hx hl
  subst hw
  have hcn : Islands2.contents (ii interp) ls.st.w ls.st ⊢ Islands2.contents (ii interp) ls.st.w ls.nv.st := .rfl
  icases hcn $$ Hc with Hc
  iapply (contents_cell_read (interp := interp) (S := S) hIX.inv.part hj hst hc)
  iframe

theorem seat_live_claimLR {w : World} {O : Finset (Islands2.End C)} {s : Slot} {p p' : C} {l : ℚ}
    {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} :
    iprop(RegLR (ii interp) w O ∗ ⌜Islands2.End.claim s p ∈ O⌝ ∗ QuietB (GF := GF) l (seat p) O ∗
      SeatReads.stateR (interp := interp) S ∗ LvlM (GF := GF) s l p') ⊢
      ⌜SeatReads.readsAt (interp := interp) S (seat p)⌝ :=
  seat_live_coreLR fun ls _ _ _ _ _ _ hO hL _ _ _ _ _ =>
    (sep_elim_right.trans (sep_elim_right.trans sep_elim_right)).trans <| pure_mono fun he => by
    obtain ⟨i, hi, hp, hg, -⟩ := hL.inv.part.claim_agree s p (.inl (hO he))
    exact ⟨i, hi, hg, by rw [hp]⟩

theorem seat_live_showLR {w : World} {O : Finset (Islands2.End C)} {s : Slot} {c p' : C} {l : ℚ}
    {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} :
    iprop(RegLR (ii interp) w O ∗ ⌜Islands2.End.show s c ∈ O⌝ ∗ QuietB (GF := GF) l (seat c) O ∗
      SeatReads.stateR (interp := interp) S ∗ LvlM (GF := GF) s l p') ⊢
      ⌜SeatReads.readsAt (interp := interp) S (seat c)⌝ :=
  seat_live_coreLR fun ls _ _ _ _ _ _ hO hL _ _ _ _ hI =>
    (sep_elim_right.trans (sep_elim_right.trans sep_elim_right)).trans <| pure_mono fun he => by
    obtain ⟨j, hj, hkd, hke, -⟩ := hL.inv.part.show_agree s c (.inl (hO he))
    have hk : j.kind = .show ∧ j.code = c := by
      unfold Islands2.Isl.keyEnd at hke; split at hke
      · cases hke
      · rename_i h; cases hke; exact ⟨h, rfl⟩
    have hg := hI.s3 s j hj hk.1 hkd
    exact ⟨j, hj, hg, by rw [← (hI.s1 s j hj hg).1, hk.2]⟩

theorem seat_live_fzLR {w : World} {O : Finset (Islands2.End C)} {kx n : Nat} {L : List Slot} {t : Slot}
    {d : Finset Atom} {c p' : C} {f : Finset (Islands2.End C)} {l : ℚ}
    {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} (hk : kx ≤ 1) (hl : Islands2.Seat.LiveD d w) :
    iprop(RegLR (ii interp) w O ∗ (Islands2.Lodger.CapE (GF := GF) (C := C) kx n L ∗
      Islands2.Lodger.FzRN (GF := GF) n t d c f) ∗ QuietB (GF := GF) l (seat c) O ∗
      SeatReads.stateR (interp := interp) S ∗ LvlM (GF := GF) t l p') ⊢
      ⌜SeatReads.readsAt (interp := interp) S (seat c)⌝ :=
  seat_live_coreLR fun ls _ _ Z E _ hw _ hL _ hIZ hE0 hE1 hI => by
    iintro ⟨-, HZ, HE, HK, #Hs⟩
    icases Islands2.Lodger.capE_agree $$ HE HK with ⟨%hn, HE, HK⟩
    icases Islands2.Lodger.ct_lookup $$ HZ Hs with ⟨%hm, HZ⟩
    obtain ⟨fl, hm⟩ := hm
    obtain ⟨rfl, -⟩ := Islands2.Lodger.cap_ep hk hE0 hE1 hn
    obtain ⟨i, hi, hc, -⟩ := hL.cur (z := ⟨ls.ep, t, d, c, f, fl⟩) ⟨by rw [hIZ]; exact hm, rfl, hw ▸ hl⟩
    ipureintro
    have hg : i.stage ≠ .gone := by rcases hc with h | h <;> rw [h] <;> nofun
    exact ⟨i, hi, hg, by rw [← (hI.s1 t i hi hg).1, ← hL.base.exactAll t i c f hi hc]⟩

end BorrowCheck.BL.IslandsI
