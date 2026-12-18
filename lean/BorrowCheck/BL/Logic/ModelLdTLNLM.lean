module

public import BorrowCheck.BL.Logic.ModelLdTLNA
public import BorrowCheck.BL.Logic.IslandsIdxA
public import BorrowCheck.BL.Logic.ModelLdOwnNormU
public import BorrowCheck.BL.Logic.ModelLdBrkSeat

@[expose] public noncomputable section

/-! L3: the lodger's registry with the levels of its level map inside a fixed finite set `M` (`regXSeatM M`): the
    steps of the bracket and of the normalisation keep the table's slots, hence the level map (`xM_lift`); every
    registry has some such `M` (`regLR_M`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Seat SeatCodes
open Islands2.Lodger (WrN evFinL GOL gol_take seat_gout_obl seat_gin_obl seat_gout_oblP seat_gin_oblP show_out_lawLR show_in_lawLR norm_lawLRU fin_agree_lawLR)

variable {GF : BundledGFunctors} {W C X : Type} [Islands.IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X]
  [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [RegG GF W C] [RegXExtra GF W C]

/-- Every level of the map is in `M`. -/
def LvIn (M : Finset ℚ) (m : NMap (ℚ × C)) : Prop := ∀ (s : Slot) (l : ℚ) (p : C), get? m s.nat = some (l, p) → l ∈ M

/-- `regXSeat` with every level of the map in `M`. -/
@[instance_reducible] def regXSeatM (M : Finset ℚ) : RegX GF W C where
  X st := iprop(∃ m : NMap (ℚ × C), ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗
    ⌜InvSeat2 (lvlOf m) st ∧ LvlDom m st ∧ LvIn M m⌝ ∗ LvlAll m)
  XInit _ := ghost_map_auth (RegG.γL GF) (DFrac.own 1) (∅ : NMap (ℚ × C))
  x_init w := by
    iintro H
    imodintro
    iexists ∅
    iframe H
    isplitr
    · ipureintro
      exact ⟨invSeat2_empty _ w, ⟨fun s l p h => (by rw [get?_empty] at h; cases h), fun s h => (by simp [St.get] at h)⟩,
        fun s l p h => by rw [get?_empty] at h; cases h⟩
    · unfold LvlAll
      iintro !> %s %l %p %h
      rw [get?_empty] at h; cases h
  x_step hX hs := by
    iintro ⟨%m, H, %⟨hI, hD, hM⟩, #HL⟩
    imodintro
    iexists m
    iframe H HL
    ipureintro; exact ⟨hI.step hX hs, hD.step hs, hM⟩
  XP P_O st := iprop((∃ m : NMap (ℚ × C), ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗
    ⌜InvSeat2 (lvlOf m) st ∧ LvlDom m st ∧ LvIn M m⌝ ∗ LvlAll m) ∗ RegXExtra.EP P_O st)
  XPInit w := iprop(ghost_map_auth (RegG.γL GF) (DFrac.own 1) (∅ : NMap (ℚ × C)) ∗ RegXExtra.EInit (C := C) w)
  xp_init w := by
    iintro ⟨H, HE⟩
    imod (RegXExtra.ep_init (GF := GF) (W := W) (C := C) w) $$ HE with HE
    imodintro
    iframe HE
    iexists ∅
    iframe H
    isplitr
    · ipureintro
      exact ⟨invSeat2_empty _ w, ⟨fun s l p h => (by rw [get?_empty] at h; cases h), fun s h => (by simp [St.get] at h)⟩,
        fun s l p h => by rw [get?_empty] at h; cases h⟩
    · unfold LvlAll
      iintro !> %s %l %p %h
      rw [get?_empty] at h; cases h
  xp_nobusy P_O st := sep_elim_right.trans (RegXExtra.ep_nobusy P_O st)

theorem regXSeatM_X {M : Finset ℚ} {st : St W C} : (@RegX.X GF W C _ _ _ (regXSeatM M) st) =
    iprop(∃ m : NMap (ℚ × C), ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗
      ⌜InvSeat2 (lvlOf m) st ∧ LvlDom m st ∧ LvIn M m⌝ ∗ LvlAll m) := rfl

theorem regXSeatM_XP {M : Finset ℚ} {P_O : Finset (End C)} {st : St W C} :
    (@RegX.XP GF W C _ _ _ (regXSeatM M) P_O st) =
      iprop((@RegX.X GF W C _ _ _ (regXSeatM M) st) ∗ RegXExtra.EP P_O st) := rfl

theorem lookup_ne_none_mem {α β : Type} [BEq α] [LawfulBEq α] {s : α} :
    ∀ {tab : List (α × β)}, tab.lookup s ≠ none → s ∈ tab.map Prod.fst
  | [], h => absurd rfl h
  | (a, b) :: tab, h => by
    by_cases hs : s = a
    · subst hs; simp
    · have : (s == a) = false := by simpa using hs
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_ne_none_mem h)

/-- The levels of the map of a state, as a finite set. -/
def lvSet (m : NMap (ℚ × C)) (st : St W C) : Finset ℚ := (st.tab.map fun z => lvlOf m z.1).toFinset

theorem lvIn_lvSet {m : NMap (ℚ × C)} {st : St W C} (hD : LvlDom m st) : LvIn (lvSet m st) m := by
  intro s l p h
  obtain ⟨i, hi, -⟩ := hD.1 s l p h
  have hm : s ∈ st.tab.map Prod.fst := lookup_ne_none_mem (s := s) (tab := st.tab) (by
    change st.get s ≠ none; rw [hi]; nofun)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
  unfold lvSet
  rw [List.mem_toFinset, ← lvlOf_of h]
  exact List.mem_map.2 ⟨z, hz, rfl⟩

theorem xSeat_xM {st : St W C} :
    (@RegX.X GF W C _ _ _ regXSeat st) ⊢ ∃ M : Finset ℚ, (@RegX.X GF W C _ _ _ (regXSeatM M) st) := by
  rw [regXSeat_X]
  iintro ⟨%m, Hm, %⟨hI, hD⟩, #HL⟩
  iexists lvSet m st
  rw [regXSeatM_X]
  iexists m
  iframe Hm HL
  ipureintro; exact ⟨hI, hD, lvIn_lvSet hD⟩

theorem xM_xSeat {M : Finset ℚ} {st : St W C} :
    (@RegX.X GF W C _ _ _ (regXSeatM M) st) ⊢ (@RegX.X GF W C _ _ _ regXSeat st) := by
  rw [regXSeat_X, regXSeatM_X]
  iintro ⟨%m, Hm, %⟨hI, hD, -⟩, #HL⟩
  iexists m
  iframe Hm HL
  ipureintro; exact ⟨hI, hD⟩

/-- A map with the slots of `m` agrees with `m` on them: its levels are `m`'s. -/
theorem lvIn_keep {M : Finset ℚ} {m m' : NMap (ℚ × C)} {st st' : St W C} (hD : LvlDom m st) (hM : LvIn M m)
    (hD' : LvlDom m' st') (hdom : ∀ t, st'.get t ≠ none → st.get t ≠ none) :
    ghost_map_auth (RegG.γL GF) (DFrac.own 1) m' ∗ LvlAll (GF := GF) (W := W) m ⊢ ⌜LvIn M m'⌝ := by
  have key : ∀ (s : Slot) (l : ℚ) (p : C), get? m' s.nat = some (l, p) →
      ghost_map_auth (RegG.γL GF) (DFrac.own 1) m' ∗ LvlAll (GF := GF) (W := W) m ⊢ ⌜l ∈ M⌝ := by
    intro s l p h
    obtain ⟨i, hi, -⟩ := hD'.1 s l p h
    have h0 : get? m s.nat ≠ none := hD.2 s (hdom s (by rw [hi]; nofun))
    obtain ⟨⟨l0, p0⟩, hm⟩ := Option.ne_none_iff_exists'.1 h0
    iintro ⟨Hm, #HL⟩
    ihave #Hl := (lvlAll_elim (GF := GF) hm) $$ HL
    unfold LvlM
    icases (ghost_map_lookup (GF := GF) (V := ℚ × C) (H := NMap)) $$ Hm Hl with %hm'
    ipureintro
    rw [h] at hm'; rw [(Prod.mk.inj (Option.some.inj hm')).1]; exact hM s _ _ hm
  by_cases hall : LvIn M m'
  · exact pure_intro hall
  · simp only [LvIn, not_forall] at hall
    obtain ⟨s, l, p, h, hl⟩ := hall
    exact (key s l p h).trans (pure_mono fun h => absurd h hl)

/-- A step that keeps the table's slots keeps the levels in `M`. -/
theorem xM_lift {M : Finset ℚ} {st st' : St W C} {s : Slot} {i i' : Isl C} (hi : st.get s = some i)
    (htab : st'.tab = (st.set s i').tab) {G0 G' : IProp GF}
    (h : (@RegX.X GF W C _ _ _ regXSeat st) ∗ G0 ⊢ |==> ((@RegX.X GF W C _ _ _ regXSeat st') ∗ G')) :
    (@RegX.X GF W C _ _ _ (regXSeatM M) st) ∗ G0 ⊢ |==> ((@RegX.X GF W C _ _ _ (regXSeatM M) st') ∗ G') := by
  have hdom : ∀ t, st'.get t ≠ none → st.get t ≠ none := fun t ht => by
    rw [St.get_upd hi htab] at ht; split at ht
    · rename_i h; subst h; rw [hi]; nofun
    · exact ht
  rw [regXSeatM_X, regXSeatM_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD, hM⟩, #HL⟩, HG⟩
  imod h $$ [Hm HG] with ⟨HX, HG'⟩
  · iframe HG; rw [regXSeat_X]; iexists m; iframe Hm HL; ipureintro; exact ⟨hI, hD⟩
  rw [regXSeat_X]
  icases HX with ⟨%m', Hm', %⟨hI', hD'⟩, #HL'⟩
  icases (and_intro (lvIn_keep (GF := GF) (W := W) hD hM hD' hdom) .rfl) $$ [Hm'] with ⟨%hM', Hm', -⟩
  · iframe Hm'; iexact HL
  imodintro
  iframe HG'
  iexists m'
  iframe Hm' HL'
  ipureintro; exact ⟨hI', hD', hM'⟩

theorem xM_lvl {M : Finset ℚ} {st : St W C} {s : Slot} {l : ℚ} {p : C} :
    (@RegX.X GF W C _ _ _ (regXSeatM M) st) ∗ LvlM (GF := GF) (W := W) s l p ⊢
      (@RegX.X GF W C _ _ _ (regXSeatM M) st) ∗ ⌜l ∈ M⌝ := by
  rw [regXSeatM_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD, hM⟩, #HL⟩, #Hl⟩
  unfold LvlM
  icases (ghost_map_lookup (GF := GF) (V := ℚ × C) (H := NMap)) $$ Hm Hl with %hm
  isplitl
  · iexists m; iframe Hm HL; ipureintro; exact ⟨hI, hD, hM⟩
  · ipureintro; exact hM s l p hm

theorem xSeat_xMP {P_O : Finset (End C)} {st : St W C} :
    (@RegX.XP GF W C _ _ _ regXSeat P_O st) ⊢ ∃ M : Finset ℚ, (@RegX.XP GF W C _ _ _ (regXSeatM M) P_O st) := by
  rw [regXSeat_XP]
  iintro ⟨HX, HE⟩
  icases xSeat_xM $$ HX with ⟨%M, HX⟩
  iexists M
  rw [regXSeatM_XP]
  iframe

theorem xM_xSeatP {M : Finset ℚ} {P_O : Finset (End C)} {st : St W C} :
    (@RegX.XP GF W C _ _ _ (regXSeatM M) P_O st) ⊢ (@RegX.XP GF W C _ _ _ regXSeat P_O st) := by
  rw [regXSeat_XP, regXSeatM_XP]
  exact sep_mono_left xM_xSeat

theorem xM_liftP {M : Finset ℚ} {P_O : Finset (End C)} {st st' : St W C} {s : Slot} {i i' : Isl C}
    (hi : st.get s = some i) (htab : st'.tab = (st.set s i').tab) {G0 G' : IProp GF}
    (h : (@RegX.XP GF W C _ _ _ regXSeat P_O st) ∗ G0 ⊢ |==> ((@RegX.XP GF W C _ _ _ regXSeat P_O st') ∗ G')) :
    (@RegX.XP GF W C _ _ _ (regXSeatM M) P_O st) ∗ G0 ⊢ |==> ((@RegX.XP GF W C _ _ _ (regXSeatM M) P_O st') ∗ G') := by
  have hdom : ∀ t, st'.get t ≠ none → st.get t ≠ none := fun t ht => by
    rw [St.get_upd hi htab] at ht; split at ht
    · rename_i h; subst h; rw [hi]; nofun
    · exact ht
  rw [regXSeatM_XP, regXSeatM_XP, regXSeatM_X, regXSeatM_X]
  iintro ⟨⟨⟨%m, Hm, %⟨hI, hD, hM⟩, #HL⟩, HE⟩, HG⟩
  imod h $$ [Hm HE HG] with ⟨HX, HG'⟩
  · iframe HG; rw [regXSeat_XP, regXSeat_X]; iframe HE; iexists m; iframe Hm HL; ipureintro; exact ⟨hI, hD⟩
  rw [regXSeat_XP, regXSeat_X]
  icases HX with ⟨⟨%m', Hm', %⟨hI', hD'⟩, #HL'⟩, HE'⟩
  icases (and_intro (lvIn_keep (GF := GF) (W := W) hD hM hD' hdom) .rfl) $$ [Hm'] with ⟨%hM', Hm', -⟩
  · iframe Hm'; iexact HL
  imodintro
  iframe HG' HE'
  iexists m'
  iframe Hm' HL'
  ipureintro; exact ⟨hI', hD', hM'⟩

theorem xM_lvlP {M : Finset ℚ} {P_O : Finset (End C)} {st : St W C} {s : Slot} {l : ℚ} {p : C} :
    (@RegX.XP GF W C _ _ _ (regXSeatM M) P_O st) ∗ LvlM (GF := GF) (W := W) s l p ⊢
      (@RegX.XP GF W C _ _ _ (regXSeatM M) P_O st) ∗ ⌜l ∈ M⌝ := by
  rw [regXSeatM_XP]
  iintro ⟨⟨HX, HE⟩, Hl⟩
  icases xM_lvl $$ [HX Hl] with ⟨HX, %hl⟩
  · iframe
  iframe HX HE
  ipureintro; exact hl

namespace Lodger

variable [RegLG GF C] [Liens W C] [LienLaws W C]

theorem regLR_toM {interp : C → W → LPropI GF C} {w : W} {O : Finset (End C)} :
    (letI : RegX GF W C := regXSeat; RegLR interp w O) ⊢
      ∃ M : Finset ℚ, (letI : RegX GF W C := regXSeatM M; RegLR interp w O) := by
  unfold RegLR
  iintro ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %h, HH, HV, HZ, HJ, HE, HG, Hc, HX⟩
  icases xSeat_xMP $$ HX with ⟨%M, HX⟩
  iexists M, ls, P_O, H, V, Z, J, E
  iframe HH HV HZ HJ HE HG Hc HX
  ipureintro; exact h

theorem regLR_ofM {M : Finset ℚ} {interp : C → W → LPropI GF C} {w : W} {O : Finset (End C)} :
    (letI : RegX GF W C := regXSeatM M; RegLR interp w O) ⊢ (letI : RegX GF W C := regXSeat; RegLR interp w O) := by
  unfold RegLR
  iintro ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %h, HH, HV, HZ, HJ, HE, HG, Hc, HX⟩
  icases xM_xSeatP $$ HX with HX
  iexists ls, P_O, H, V, Z, J, E
  iframe HH HV HZ HJ HE HG Hc HX
  ipureintro; exact h

/-- An update proved at every bound `M` is an update of the registry. -/
theorem updLR_ofM {interp : C → W → LPropI GF C} {w : W} {P Q : LPropI GF C}
    (h : ∀ M : Finset ℚ, P ⊢ (letI : RegX GF W C := regXSeatM M; updLR interp w Q)) :
    P ⊢ (letI : RegX GF W C := regXSeat; updLR interp w Q) := Graded.entails_iff.mpr fun f => by
  unfold updLR
  rw [UpdG_at]
  iintro HP %o %hd HR
  icases regLR_toM $$ HR with ⟨%M, HR⟩
  have hM := Graded.entails_iff.mp (h M) f
  unfold updLR at hM
  rw [UpdG_at] at hM
  imod hM $$ HP %o %hd HR with ⟨%f', %hd', HR, HQ⟩
  imodintro
  iexists f'
  iframe HQ
  isplitr
  · ipureintro; exact hd'
  · iapply regLR_ofM; iexact HR

/-- A level held is in `M`. -/
theorem lvl_inM {M : Finset ℚ} {interp : C → W → LPropI GF C} {w : W} {s : Slot} {l : ℚ} {p : C} :
    (Graded.embed (LvlM (GF := GF) (W := W) s l p) : LPropI GF C) ⊢
      (letI : RegX GF W C := regXSeatM M; updLR interp w (Graded.embed iprop(⌜l ∈ M⌝))) := by
  letI : RegX GF W C := regXSeatM M
  refine updLR_embed interp fun O => ?_
  unfold RegLR
  iintro ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %h, HH, HV, HZ, HJ, HE, HG, Hc, HX⟩ #Hl
  icases xM_lvlP $$ [HX] with ⟨HX, %hl⟩
  · iframe HX; iexact Hl
  imodintro
  isplitl
  · iexists ls, P_O, H, V, Z, J, E
    iframe HH HV HZ HJ HE HG Hc HX
    ipureintro; exact h
  · ipureintro; exact hl

omit [RegLG GF C] [LienLaws W C] in
theorem xM_lift0P {M : Finset ℚ} {P_O : Finset (End C)} {st st' : St W C} {s : Slot} {i i' : Isl C}
    (hi : st.get s = some i) (htab : st'.tab = (st.set s i').tab) {G' : IProp GF}
    (h : (@RegX.XP GF W C _ _ _ regXSeat P_O st) ⊢ |==> ((@RegX.XP GF W C _ _ _ regXSeat P_O st') ∗ G')) :
    (@RegX.XP GF W C _ _ _ (regXSeatM M) P_O st) ⊢ |==> ((@RegX.XP GF W C _ _ _ (regXSeatM M) P_O st') ∗ G') :=
  sep_emp.2.trans (xM_liftP (G0 := emp) hi htab (sep_emp.1.trans h))

variable {interp : C → W → LPropI GF C}

/-- I-12 with the seats, levels in `M`. -/
theorem show_out_lawLRSM {M : Finset ℚ} {w : W} {n : Nat} {S : List Slot} {s : Slot} {c p : C} {l : ℚ}
    (hal : ¬ Islands.IWorld.dead w s.atom) :
    (Graded.tok (End.show s c) iprop((RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
        LvlM (GF := GF) (W := W) s l p) ∗ WrN (GF := GF) (C := C) n S) : LPropI GF C) ⊢
      (letI : RegX GF W C := regXSeatM M; updLR interp w iprop(∃ (pin : Pin W C), ⌜pin.isl.kind = .show ∧ pin.isl.code = c⌝ ∧
        ((fun f => iprop(interp c w f ∗ (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
          SeatG0 (GF := GF) l (seat c) c f) ∗ WrN (GF := GF) (C := C) (n + 1) (s :: S)) : LPropI GF C) ∗
          Hole s pin))) :=
  letI : RegX GF W C := regXSeatM M
  show_out_lawLR hal (G' := fun f => iprop(RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
      SeatG0 (GF := GF) l (seat c) c f)) fun P_O ls i f hL hpre hc hne hPO => by
    subst hc
    exact xM_liftP (GF := GF) (st' := ls.st.take s i .key i.code f) (i' := { i with stage := Port.after i.code f (Port.key (C := C)), keyed := Port.keyedAfter i.keyed (Port.key (C := C)) })
      hpre.2.1 rfl (seat_gout_oblP l hL hpre hne hPO)

/-- I-13 with the seats, levels in `M`. -/
theorem show_in_lawLRSM [StoreBindReq GF W C interp] {M : Finset ℚ} {w : W} {n : Nat} {S : List Slot} {s : Slot}
    {pin : Pin W C} {c' p : C} {l : ℚ} {Zs : List (Slot × C × Finset (End C))} {Ds : List Atom}
    (hk : pin.isl.kind = .show) (hDs : ∀ a ∈ Ds, Islands.IWorld.dead w a)
    (hsame : Liens.same (W := W) (IslandsI.finOf Zs) (· ∈ Ds) pin.isl.code c')
    (hΦ : celled c' ∧ seat c' = seat pin.isl.code) {Q : LPropI GF C}
    (hQ : ∀ f, Q f ⊢ iprop(⌜Codes.fits (W := W) c' f⌝ ∧ (interp c' w f ∗
      (⌜HeadUniq c' f⌝ ∗ RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
        LvlM (GF := GF) (W := W) s l p ∗ SeatG0 (GF := GF) l (seat pin.isl.code) c' f) ∗
      (WrN (GF := GF) (C := C) n (s :: S) ∗ evFinL (GF := GF) (W := W) Zs)))) :
    (iprop(Hole s pin ∗ Q) : LPropI GF C) ⊢
      (letI : RegX GF W C := regXSeatM M; updLR interp w (Graded.tok (End.show s c')
        iprop((RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
          LvlM (GF := GF) (W := W) s l p) ∗ WrN (GF := GF) (C := C) n S ∗ evFinL (GF := GF) (W := W) Zs))) :=
  letI : RegX GF W C := regXSeatM M
  show_in_lawLR hk hDs hsame hQ fun P_O ls i f' hL hpre hic hdf'P hPO => by
    rw [← hic] at hΦ ⊢
    refine xM_liftP (GF := GF) (st' := ls.st.put s i .key c' c' f') (i' := { i with code := Port.newCode c' i.code (Port.key (C := C)), stage := .stored c' f' }) hpre.1 rfl ?_
    iintro ⟨HX, ⟨%hU, HKe, HG⟩, Hi⟩
    imod (seat_gin_oblP (GF := GF) l hL hpre hΦ hU hdf'P hPO
      (StoreBindReq.store_bind (interp := interp) c' ls.st.w f')) $$ [HX HG Hi] with ⟨HX, Hl, Hi⟩
    · iframe
    imodintro; iframe

/-- `norm_lawLRSU`, levels in `M`. -/
theorem norm_lawLRSUM (M : Finset ℚ) (interp : C → W → LPropI GF C) {w : W} (Rel : C → C → IProp GF)
    (hRt : ∀ a b c, Rel a b ∗ Rel b c ⊢ Rel a c)
    (Q N : C → LPropI GF C) (Pl : C → C → Slot → LPropI GF C)
    (PlF : C → C → Slot → C → Finset (End C) → LPropI GF C)
    (hPl : ∀ c q t c₁ f₁, iprop(Graded.embed (FinM (GF := GF) (W := W) t c₁ f₁) ∗ Pl c q t) ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GOL (GF := GF) (W := W) t q c₁ f ∗ SatCert w q c₁))) ⊢
        ∃ c', Graded.embed (Rel c' c) ∗ Q c')
    (hPlF : ∀ c q t c₁ f₁,
      PlF c q t c₁ f₁ ∗ (fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GOL (GF := GF) (W := W) t q c₁ f ∗ SatCert w q c₁))) ⊢
        ∃ c', Graded.embed (Rel c' c) ∗ Q c')
    (PlS : C → C → Slot → LPropI GF C)
    (hPlS : ∀ c q t f₁, PlS c q t ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp q w f ∗ GOL (GF := GF) (W := W) t q q f ∗ SatCert w q q))) ⊢
        ∃ c', Graded.embed (Rel c' c) ∗ Q c')
    (hG : ∀ c, Q c ⊢ iprop(∃ d : C, Graded.embed (Rel d c) ∗ (N d ∨ ∃ (t : Slot) (q : C), ⌜Islands.IWorld.dead w t.atom⌝ ∧
      ((DeadEndR (RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C))
          (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C)) t q ∗
          (Pl d q t ∨ ∃ (c₁ : C) (f₁ : Finset (End C)),
            Graded.embed (FinM (GF := GF) (W := W) t c₁ f₁) ∗ PlF d q t c₁ f₁)) ∨
       (Graded.tok (End.show t q) (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) t) ∗ PlS d q t))))) {c : C} :
    Q c ⊢ (letI : RegX GF W C := regXSeatM M; updLR interp w iprop(∃ c' : C, Graded.embed (Rel c' c) ∗ N c')) :=
  letI : RegX GF W C := regXSeatM M
  norm_lawLRU Rel hRt Q N Pl PlF (RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C))
    (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C)) (GOL (GF := GF) (W := W)) hPl hPlF PlS hPlS hG
    (fun t _ P_O ls i c₀ f hL hpre hip hdis hPO => xM_liftP (GF := GF) (st' := ls.st.take t i .claim c₀ f) (i' := { i with stage := Port.after c₀ f Port.claim, keyed := Port.keyedAfter i.keyed (Port.claim (C := C)) }) hpre.2.1 rfl (gol_take (by simp) hL hpre (.inl (by rw [hip])) hdis hPO))
    (fun t _ P_O ls i c₀ f hL hpre hic hdis hPO => xM_liftP (GF := GF) (st' := ls.st.take t i .shown c₀ f) (i' := { i with stage := Port.after c₀ f Port.shown, keyed := Port.keyedAfter i.keyed (Port.shown (C := C)) }) hpre.2.1 rfl (gol_take (by simp) hL hpre (.inr (by rw [hic])) hdis hPO))

/-- `fin_agree_lawLR` is generic in the extra invariant. -/
theorem fin_agree_lawLRM {M : Finset ℚ} {w : W} {t : Slot} {c c' : C} {f f' : Finset (End C)} :
    (Graded.embed iprop(FinM (GF := GF) (W := W) t c f ∗ FinM (GF := GF) (W := W) t c' f') : LPropI GF C) ⊢
      (letI : RegX GF W C := regXSeatM M; updLR interp w (Graded.embed iprop(⌜c' = c ∧ f' = f⌝))) :=
  letI : RegX GF W C := regXSeatM M
  fin_agree_lawLR interp

end Lodger

end BorrowCheck.BL.Islands2
