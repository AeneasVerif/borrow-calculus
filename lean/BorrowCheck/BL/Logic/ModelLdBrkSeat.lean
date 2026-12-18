module

public import BorrowCheck.BL.Logic.ModelLdBrkIn

@[expose] public noncomputable section

/-! The bracket with the seats as the extra invariant (`regXSeat`): (G-out) and (G-in) keep `InvSeat2` and the level
    map's domain; the hypotheses `hX` of I-12 / I-13 discharged. At (G-in) the new code sits at the old code's seat. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (fits)

namespace Lodger

variable {W C X : Type} [IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [DecidableEq X]
  [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [Liens W C]

theorem InvSeat2.gout {lvl : Slot → ℚ} {st : St W C} (hI : InvSeat2 lvl st) {s : Slot} {i : Isl C} {c : C}
    {f : Finset (End C)} (hi : st.get s = some i) (hst : i.stage = .stored c f) :
    InvSeat2 lvl (st.take s i .key c f) := by
  set i' : Isl C := { i with stage := Port.after c f (Port.key (C := C)), keyed := Port.keyedAfter i.keyed (Port.key (C := C)) }
  have hget : ∀ t, (st.take s i .key c f).get t = if t = s then some i' else st.get t := St.get_upd hi rfl
  have hk : Keeps st (st.take s i .key c f) := keeps_of fun t j hj hgo => by
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj
      exact ⟨i', by rw [hget, ite_eq_left rfl], by simp [i', Port.after], rfl⟩
    · exact ⟨j, by rw [hget, ite_eq_right ht]; exact hj, hgo, rfl⟩
  have hgi : i.stage ≠ .gone := by rw [hst]; nofun
  refine ⟨fun t j hj hgo => ?_, fun t j c' f' hj hs => ?_, s3_upd hI hget fun _ _ => by simp [i', Port.after],
    s4_upd hI hi hget rfl rfl⟩
  · rw [hget] at hj; split at hj
    · cases hj; subst_vars; exact hI.s1 _ i hi hgi
    · exact hI.s1 t j hj hgo
  · rw [hget] at hj; split at hj
    · cases hj; rcases hs with hs | hs <;> simp [i', Port.after] at hs
    · exact (hI.s2 t j c' f' hj hs).keep hk

theorem InvSeat2.gin {lvl : Slot → ℚ} {st : St W C} (hI : InvSeat2 lvl st) {s : Slot} {i : Isl C} {c' : C}
    {f' : Finset (End C)} (hi : st.get s = some i) (hg : Guard lvl st s (seat i.prom) c' f') :
    InvSeat2 lvl (st.put s i .key c' c' f') := by
  set i' : Isl C := { i with code := Port.newCode c' i.code (Port.key (C := C)), stage := .stored c' f' }
  have hget : ∀ t, (st.put s i .key c' c' f').get t = if t = s then some i' else st.get t := St.get_upd hi rfl
  have hk : Keeps st (st.put s i .key c' c' f') := keeps_of fun t j hj hgo => by
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj
      exact ⟨i', by rw [hget, ite_eq_left rfl], by simp [i'], rfl⟩
    · exact ⟨j, by rw [hget, ite_eq_right ht]; exact hj, hgo, rfl⟩
  obtain ⟨hcel, hseat, hsd⟩ := hg
  refine ⟨fun t j hj hgo => ?_, fun t j c₁ f₁ hj hs => ?_, s3_upd hI hget fun _ _ => by simp [i'],
    s4_upd hI hi hget rfl rfl⟩
  · rw [hget] at hj; split at hj
    · cases hj; exact ⟨hseat, hcel⟩
    · exact hI.s1 t j hj hgo
  · rw [hget] at hj; split at hj
    · rename_i ht; subst ht; cases hj; rcases hs with hs | hs <;> cases hs; exact hsd.keep hk
    · exact (hI.s2 t j c₁ f₁ hj hs).keep hk

theorem LvlDom.upd {m : NMap (ℚ × C)} {st st' : St W C} (hD : LvlDom m st) {s : Slot} {i i' : Isl C}
    (hi : st.get s = some i) (hget : ∀ t, st'.get t = if t = s then some i' else st.get t) (hp : i'.prom = i.prom) :
    LvlDom m st' :=
  ⟨fun t l₀ p₀ h => by
      obtain ⟨j, hj, hpj⟩ := hD.1 t l₀ p₀ h
      rw [hget]; split
      · rename_i hts; subst hts; rw [hi] at hj; cases hj; exact ⟨_, rfl, hp.trans hpj⟩
      · exact ⟨j, hj, hpj⟩,
    fun t ht => by
      rw [hget] at ht; split at ht
      · rename_i hts; subst hts; exact hD.2 _ (by rw [hi]; nofun)
      · exact hD.2 t ht⟩

variable {GF : BundledGFunctors} [RegG GF W C] [RegXExtra GF W C]

/-- The obligation of (G-out) at the seats: the content checked out is seated at the island's level. -/
theorem seat_gout_obl (l : ℚ) {ls : LSt W C} {s : Slot} {i : Isl C} {c : C} {f : Finset (End C)} {p : C}
    (hpre : ls.st.GOutPre s i c f) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ∗ LvlM (GF := GF) (W := W) s l p ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat (ls.st.take s i .key c f)) ∗ SeatG0 (GF := GF) l (seat i.code) c f) := by
  rw [regXSeat_X, regXSeat_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD⟩, #HL⟩, #Hl⟩
  have hi := hpre.2.1
  have hst := hpre.2.2.1
  rw [(hI.s1 s i hi (by rw [hst]; nofun)).1]
  unfold LvlM
  icases (ghost_map_lookup (GF := GF) (V := ℚ × C) (H := NMap)) $$ Hm Hl with %hml
  have hs2 := hI.s2 s i c f hi (.inl hst)
  imodintro
  isplitl [Hm]
  · iexists m
    iframe Hm HL
    ipureintro
    exact ⟨InvSeat2.gout hI hi hst, LvlDom.upd hD hi (St.get_upd hi rfl) rfl⟩
  · unfold SeatG0
    rcases hs2 with hc | ⟨⟨e, he, hh⟩, hall⟩
    · ileft; ipureintro; exact hc
    · obtain ⟨hev, hlt, j, hj, -, -⟩ := hall e he hh
      iright
      obtain ⟨lp, hlp⟩ : ∃ lp, get? m e.slot.nat = some lp := by
        cases h : get? m e.slot.nat with
        | none => exact absurd h (hD.2 _ (by rw [hj]; nofun))
        | some lp => exact ⟨lp, rfl⟩
      iexists e, lp.1, lp.2
      isplitr
      · ipureintro
        refine ⟨he, hh, hev, ?_⟩
        rw [lvlOf_of hml, lvlOf_of hlp] at hlt; exact hlt
      · iapply (lvlAll_elim (p := lp.2) (l := lp.1) hlp)
        iexact HL

/-- The obligation of (G-in) at the seats: the island keeps its level; the guard at the old code's seat. -/
theorem seat_gin_obl (l : ℚ) {ls : LSt W C} {s : Slot} {i : Isl C} {c' : C} {f' : Finset (End C)} {p : C}
    (hL : LInvV ls) (hpre : ls.st.GInPre ls.Lg s i c' f') (hΦ : celled c' ∧ seat c' = seat i.code)
    (hU : HeadUniq c' f') :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ∗ (LvlM (GF := GF) (W := W) s l p ∗ SeatG0 (GF := GF) l (seat i.code) c' f') ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat (ls.st.put s i .key c' c' f')) ∗ LvlM (GF := GF) (W := W) s l p) := by
  rw [regXSeat_X, regXSeat_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD⟩, #HL⟩, #Hl, HG⟩
  have hi := hpre.1
  have hop := hpre.2.1
  have hxp : seat i.code = seat i.prom := (hI.s1 s i hi (by rw [hop]; nofun)).1
  rw [hxp] at hΦ ⊢
  unfold LvlM
  icases (ghost_map_lookup (GF := GF) (V := ℚ × C) (H := NMap)) $$ Hm Hl with %hml
  have h0 : InvSeat2 (lvlOf m) ls.st.noViews := ⟨hI.s1, hI.s2, hI.s3, fun _ _ h => by cases h⟩
  have hev : ∀ (e : End C) (l' : ℚ) (p' : C), e ∈ f' → evSeat e = some (seat i.prom) →
      get? m e.slot.nat = some (l', p') → LiveAt ls.st e.slot (seat i.prom) ∧ lvlOf m e.slot = l' :=
    fun e l' p' he hev hm => ⟨h0.liveAt (st := ls.nv.st) ⟨hL.inv, hL.base.exactAll⟩
      (.inl (Finset.mem_erase.1 (hpre.2.2.1 he)).2) hev, lvlOf_of hm⟩
  ihave %hseat : ⌜Seated (lvlOf m) ls.st s (seat i.prom) c' f'⌝ $$ [Hm HG]
  · iapply (seatG0_seated hU (lvlOf_of hml) hev)
    iframe
  imodintro
  isplitr []
  · iexists m
    iframe Hm HL
    ipureintro
    exact ⟨InvSeat2.gin hI hi ⟨hΦ.1, hΦ.2, hseat⟩, LvlDom.upd hD hi (St.get_upd hi rfl) rfl⟩
  · iexact Hl

theorem seat_gout_oblP (l : ℚ) {P_O : Finset (End C)} {ls : LSt W C} {s : Slot} {i : Isl C} {c : C}
    {f : Finset (End C)} {p : C} (hL : LInvV ls) (hpre : ls.st.GOutPre s i c f)
    (hne : i.keyEnd s ∉ P_O) (hPO : P_O ⊆ ls.st.O) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O ls.st) ∗
        (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗ LvlM (GF := GF) (W := W) s l p) ⊢
      |==> ((@RegX.XP GF W C _ _ _ regXSeat P_O (ls.st.take s i .key c f)) ∗
        (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗ SeatG0 (GF := GF) l (seat i.code) c f)) := by
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨⟨HX, HE⟩, HKe, Hl⟩
  imod (seat_gout_obl l hpre) $$ [HX Hl] with ⟨HX, HS⟩
  · iframe
  have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
  have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.take s i .key c f) =
      RegXExtra.EP P_O (ls.st.take s i .key c f) := RegXExtra.ep_views P_O (ls.st.take s i .key c f) []
  rw [← h1]
  have hkO : i.keyEnd s ∈ ls.nv.st.O := hpre.2.2.2.1 (Finset.mem_singleton_self _)
  imod (RegXExtra.ep_gout ⟨hL.inv, hL.base.exactAll⟩ hpre.2.1 hpre.2.2.2.2.1 hpre.2.2.1 hkO hne hPO) $$ [HE HKe] with ⟨HE, HKe⟩
  · iframe
  rw [h2]; imodintro; iframe

theorem seat_gin_oblP (l : ℚ) {P_O : Finset (End C)} {ls : LSt W C} {s : Slot} {i : Isl C} {c' : C}
    {f' : Finset (End C)} {p : C} {P_in : IProp GF} (hL : LInvV ls) (hpre : ls.st.GInPre ls.Lg s i c' f')
    (hΦ : celled c' ∧ seat c' = seat i.code) (hU : HeadUniq c' f') (hdf'P : Disjoint f' P_O) (hPO : P_O ⊆ ls.st.O)
    (hbind : P_in ⊢ RegXExtra.StoreFact (GF := GF) (W := W) c' f' ∗ True) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O ls.st) ∗
        (LvlM (GF := GF) (W := W) s l p ∗ SeatG0 (GF := GF) l (seat i.code) c' f') ∗ P_in ⊢
      |==> ((@RegX.XP GF W C _ _ _ regXSeat P_O (ls.st.put s i .key c' c' f')) ∗
        LvlM (GF := GF) (W := W) s l p ∗ P_in) := by
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨⟨HX, HE⟩, HG, HPin⟩
  imod (seat_gin_obl l hL hpre hΦ hU) $$ [HX HG] with ⟨HX, Hl⟩
  · iframe
  have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
  have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.put s i .key c' c' f') =
      RegXExtra.EP P_O (ls.st.put s i .key c' c' f') := RegXExtra.ep_views P_O (ls.st.put s i .key c' c' f') []
  rw [← h1]
  imod (RegXExtra.ep_gin (f' := f') ⟨hL.inv, hL.base.exactAll⟩ hpre.1 hpre.2.2.2.2.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hdf'P hPO hbind) $$
    [HE HPin] with ⟨HE, HPin⟩
  · iframe
  rw [h2]; imodintro; iframe

variable [RegLG GF C] [LienLaws W C]

local instance regXSeatB : RegX GF W C := regXSeat

variable {interp : C → W → LPropI GF C}

/-- I-12 with the seats: the content comes out seated at the island's level. -/
theorem show_out_lawLRS {w : W} {n : Nat} {S : List Slot} {s : Slot} {c p : C} {l : ℚ} (hal : ¬ dead w s.atom) :
    (tok (End.show s c) iprop((RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
        LvlM (GF := GF) (W := W) s l p) ∗ WrN (GF := GF) (C := C) n S) : LPropI GF C) ⊢
      updLR interp w iprop(∃ (pin : Pin W C), ⌜pin.isl.kind = .show ∧ pin.isl.code = c⌝ ∧
        ((fun f => iprop(interp c w f ∗ (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
          SeatG0 (GF := GF) l (seat c) c f) ∗ WrN (GF := GF) (C := C) (n + 1) (s :: S)) : LPropI GF C) ∗
          Hole s pin)) :=
  show_out_lawLR hal (G' := fun f => iprop(RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
      SeatG0 (GF := GF) l (seat c) c f)) fun _ ls i f hL hpre hc hne hPO => by
    subst hc; exact seat_gout_oblP l hL hpre hne hPO

/-- I-13 with the seats: the guard at the old code's seat (the new code at that seat), the level kept. -/
theorem show_in_lawLRS [StoreBindReq GF W C interp] {w : W} {n : Nat} {S : List Slot} {s : Slot}
    {pin : Pin W C} {c' p : C} {l : ℚ} {Zs : List (Slot × C × Finset (End C))} {Ds : List Atom}
    (hk : pin.isl.kind = .show) (hDs : ∀ a ∈ Ds, dead w a)
    (hsame : Liens.same (W := W) (IslandsI.finOf Zs) (· ∈ Ds) pin.isl.code c')
    (hΦ : celled c' ∧ seat c' = seat pin.isl.code) {Q : LPropI GF C}
    (hQ : ∀ f, Q f ⊢ iprop(⌜fits (W := W) c' f⌝ ∧ (interp c' w f ∗
      (⌜HeadUniq c' f⌝ ∗ RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
        LvlM (GF := GF) (W := W) s l p ∗ SeatG0 (GF := GF) l (seat pin.isl.code) c' f) ∗
      (WrN (GF := GF) (C := C) n (s :: S) ∗ evFinL (GF := GF) (W := W) Zs)))) :
    (iprop(Hole s pin ∗ Q) : LPropI GF C) ⊢
      updLR interp w (tok (End.show s c') iprop((RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
        LvlM (GF := GF) (W := W) s l p) ∗ WrN (GF := GF) (C := C) n S ∗
        evFinL (GF := GF) (W := W) Zs)) :=
  show_in_lawLR hk hDs hsame hQ fun _ ls i f' hL hpre hic hdf'P hPO => by
    rw [← hic] at hΦ ⊢
    iintro ⟨HX, ⟨%hU, HKe, HG⟩, Hi⟩
    imod (seat_gin_oblP l hL hpre hΦ hU hdf'P hPO (StoreBindReq.store_bind (interp := interp) c' ls.st.w f')) $$
      [HX HG Hi] with ⟨HX, Hl, Hi⟩
    · iframe
    imodintro; iframe

end Lodger

end BorrowCheck.BL.Islands2
