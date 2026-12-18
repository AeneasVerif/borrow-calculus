module

public import BorrowCheck.BL.Logic.ModelLdOwnWorld

@[expose] public noncomputable section

/-! The seats (`regXSeat`) along the owner's steps of the lodger's model: `InvSeat2` / `LvlDom` kept by `lend`,
    `put .key`, `retag`, `drop`, `dropClaim`, `dropShow`, `kill`, `constrain` (read on the table without views, the
    views restored); the owner's laws on `RegLR` with the seats, their hypotheses `hX` discharged. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le settlesOn)

namespace Lodger

variable {W C X : Type} [IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [DecidableEq X]
  [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [Liens W C] {GF : BundledGFunctors} [RegG GF W C]
  [RegXExtra GF W C]

/-- A step that asks nothing, taken on the table without views; the views kept by `hs4`. -/
theorem seatX_stepU {ls : LSt W C} (hL : LInvV ls) {st' : St W C} {L₀ : Slot → C → Prop}
    (hs : StepUL L₀ ls.nv.st { st' with views := [] })
    (hs4 : ∀ lvl : Slot → ℚ, InvSeat2 lvl ls.st →
      ∀ t q, (t, q) ∈ st'.views → ∃ j, st'.get t = some j ∧ seat q = seat j.prom) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ⊢ |==> (@RegX.X GF W C _ _ _ regXSeat st') := by
  rw [regXSeat_X, regXSeat_X]
  iintro ⟨%m, Hm, %⟨hI, hD⟩, #HL⟩
  have hI0 : InvSeat2 (lvlOf m) ls.nv.st := ⟨hI.s1, hI.s2, hI.s3, fun _ _ h => by cases h⟩
  have hD0 : LvlDom m ls.nv.st := hD
  have h1 := hI0.step ⟨hL.inv, hL.base.exactAll⟩ hs
  have hD1 := hD0.step hs
  imodintro
  iexists m
  iframe Hm HL
  ipureintro
  exact ⟨⟨h1.s1, h1.s2, h1.s3, hs4 _ hI⟩, hD1⟩

/-- A step of the world alone keeps the seats. -/
theorem seatX_world {st : St W C} {v : W} :
    (@RegX.X GF W C _ _ _ regXSeat st) ⊢ |==> (@RegX.X GF W C _ _ _ regXSeat { st with w := v }) := by
  rw [regXSeat_X, regXSeat_X]
  iintro ⟨%m, Hm, %⟨hI, hD⟩, #HL⟩
  imodintro
  iexists m
  iframe Hm HL
  ipureintro
  exact ⟨⟨hI.s1, hI.s2, hI.s3, hI.s4⟩, hD⟩

theorem seat_retag {ls : LSt W C} (hL : LInvV ls) {s : Slot} {i : Isl C} {m : Mode} {L₀ : Slot → C → Prop}
    (hp : ls.st.RetagPreX L₀ s i m) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ⊢ |==> (@RegX.X GF W C _ _ _ regXSeat (ls.st.retag s i m)) :=
  seatX_stepU hL (.retag _ _ _ hp) fun _ hI =>
    s4_upd hI hp.1 (St.get_upd (i' := { i with kind := .key m }) hp.1 rfl) rfl rfl

theorem seat_drop {ls : LSt W C} (hL : LInvV ls) {s : Slot} {i : Isl C} (hp : ls.st.DropPre s i) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ⊢ |==> (@RegX.X GF W C _ _ _ regXSeat (ls.st.drop s i)) :=
  seatX_stepU (L₀ := LTop) hL (.drop _ _ hp) fun _ hI =>
    s4_upd hI hp.1 (St.get_upd (i' := { i with keyed := false }) hp.1 rfl) rfl rfl

theorem seat_dropShow {ls : LSt W C} (hL : LInvV ls) {s : Slot} {i : Isl C} {L₀ : Slot → C → Prop}
    (hp : ls.st.DropShowPreX L₀ s i) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ⊢ |==> (@RegX.X GF W C _ _ _ regXSeat (ls.st.dropShow s i)) :=
  seatX_stepU hL (.dropShow _ _ hp) fun _ hI =>
    s4_upd hI hp.1 (St.get_upd (i' := { i with keyed := false }) hp.1 rfl) rfl rfl

theorem seat_dropClaim {ls : LSt W C} (hL : LInvV ls) {s : Slot} {p : C} (hp : ls.st.DropClaimPre s p) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ⊢ |==> (@RegX.X GF W C _ _ _ regXSeat (ls.st.dropClaim s p)) :=
  seatX_stepU (L₀ := LTop) hL (.dropClaim _ _ hp) fun _ hI => hI.s4

/-- The obligation of `lend` at the seats: the new island gets the level `l` with its promise. -/
theorem seat_lend_oblL (l : ℚ) {ls : LSt W C} {a : Atom} {c p : C} {f : Finset (End C)} (hL : LInvV ls)
    (hpre : ls.st.LendPre a c c f) (hΦ : celled c ∧ seat c = seat p) (hU : HeadUniq c f) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ∗ SeatG0 (GF := GF) l (seat p) c f ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat (ls.st.lend a c c p f)) ∗ LvlM ⟨a, ls.st.next⟩ l p) := by
  have hX0 : InvXR ls.nv.st := ⟨hL.inv, hL.base.exactAll⟩
  have hpre0 : ls.nv.st.LendPre a c c f := hpre
  have hnone : ls.st.get ⟨a, ls.st.next⟩ = none := by
    by_contra h; exact absurd (hX0.inv.part.ids_lt _ h) (lt_irrefl _)
  rw [regXSeat_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD⟩, #HL⟩, HG⟩
  have hI0 : InvSeat2 (lvlOf m) ls.nv.st := ⟨hI.s1, hI.s2, hI.s3, fun _ _ h => by cases h⟩
  ihave HX0 : (@RegX.X GF W C _ _ _ regXSeat ls.nv.st) $$ [Hm]
  · rw [regXSeat_X]; iexists m; iframe Hm HL; ipureintro; exact ⟨hI0, hD⟩
  imod (seat_lend_obl l hX0 hpre0 hΦ hU) $$ [HX0 HG] with ⟨HX1, Hl⟩
  · iframe
  have hl : LvlM (GF := GF) (W := W) (⟨a, ls.nv.st.next⟩ : Slot) l p ⊢ LvlM (GF := GF) (W := W) ⟨a, ls.st.next⟩ l p :=
    .rfl
  icases hl $$ Hl with Hl
  rw [regXSeat_X (st := ls.st.lend a c c p f)]
  rw [regXSeat_X] at *
  icases HX1 with ⟨%m', Hm', %⟨hI', hD'⟩, #HL'⟩
  imodintro
  iframe Hl
  iexists m'
  iframe Hm' HL'
  ipureintro
  refine ⟨⟨hI'.s1, hI'.s2, hI'.s3, fun t q hq => ?_⟩, hD'⟩
  obtain ⟨j, hj, hs⟩ := hI.s4 t q hq
  have ht : t ≠ ⟨a, ls.st.next⟩ := fun e => by rw [e, hnone] at hj; cases hj
  exact ⟨j, by rw [St.get_lend, ite_eq_right ht]; exact hj, hs⟩

/-- The obligation of `put` at an opened edit key at the seats. -/
theorem seat_put_oblL (l : ℚ) {ls : LSt W C} {s : Slot} {i : Isl C} {c₀ c' p : C} {f f' : Finset (End C)} {x : X}
    (hL : LInvV ls) (hk : i.kind = .key .edit) (hpre : ls.st.PutPreX ls.Lg s i .key c₀ f c' c' f')
    (hx : x = seat i.prom ∨ x = seat i.code) (hΦ : celled c' ∧ seat c' = x) (hU : HeadUniq c' f') :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ∗ (LvlM s l p ∗ SeatG0 (GF := GF) l x c' f') ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat (ls.st.put s i .key c' c' f')) ∗ LvlM s l p) := by
  have hX0 : InvXR ls.nv.st := ⟨hL.inv, hL.base.exactAll⟩
  have hpre0 : ls.nv.st.PutPre s i .key c₀ f c' c' f' := by
    obtain ⟨h1, h2, h3, h4, hle, -⟩ := hpre
    refine ⟨h1, h2, h3, h4, hle, ?_⟩
    show match i.kind with
      | .key .edit => True
      | .key .inert => ∀ v, IWorld.le ls.st.w v → Ready v (.key s .edit c' i.prom)
      | .key .own => False
      | .show => False
    rw [hk]; trivial
  rw [regXSeat_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD⟩, #HL⟩, HG⟩
  have hI0 : InvSeat2 (lvlOf m) ls.nv.st := ⟨hI.s1, hI.s2, hI.s3, fun _ _ h => by cases h⟩
  ihave HX0 : (@RegX.X GF W C _ _ _ regXSeat ls.nv.st) $$ [Hm]
  · rw [regXSeat_X]; iexists m; iframe Hm HL; ipureintro; exact ⟨hI0, hD⟩
  imod (seat_put_obl l hX0 hpre0 hx hΦ hU) $$ [HX0 HG] with ⟨HX1, Hl⟩
  · iframe
  rw [regXSeat_X (st := ls.st.put s i .key c' c' f')]
  rw [regXSeat_X] at *
  icases HX1 with ⟨%m', Hm', %⟨hI', hD'⟩, #HL'⟩
  imodintro
  iframe Hl
  iexists m'
  iframe Hm' HL'
  ipureintro
  exact ⟨⟨hI'.s1, hI'.s2, hI'.s3, s4_upd hI hpre.1
    (St.get_upd (i' := { i with code := Port.newCode c' i.code (.key : Port C), stage := .stored c' f' })
      hpre.1 rfl) rfl rfl⟩, hD'⟩

theorem seatX_constrainP {P_O : Finset (End C)} {st : St W C} {a b : Atom}
    (hb : ¬ dead st.w b) (hbh : ¬ IWorld.sealed st.w b) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O st) ⊢
      |==> (@RegX.XP GF W C _ _ _ regXSeat P_O { st with w := IWorld.constrain st.w a b }) := by
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨HX, HE⟩
  imod (seatX_world (v := IWorld.constrain st.w a b)) $$ HX with HX
  imod (RegXExtra.ep_constrain hb hbh) $$ HE with HE
  imodintro; iframe

theorem seat_retagP {P_O : Finset (End C)} {ls : LSt W C} (hL : LInvV ls) {s : Slot} {i : Isl C} {m : Mode}
    {L₀ : Slot → C → Prop} (hm : m = .inert ∨ i.kind = .key .own ∧ m = .edit)
    (hp : ls.st.RetagPreX L₀ s i m) (hne : i.keyEnd s ∉ P_O) (hPO : P_O ⊆ ls.st.O) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O ls.st) ⊢ |==> (@RegX.XP GF W C _ _ _ regXSeat P_O (ls.st.retag s i m)) := by
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨HX, HE⟩
  imod (seat_retag hL hp) $$ HX with HX
  have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
  have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.retag s i m) = RegXExtra.EP P_O (ls.st.retag s i m) :=
    RegXExtra.ep_views P_O (ls.st.retag s i m) []
  rw [← h1]
  imod (RegXExtra.ep_retag_other hm ⟨hL.inv, hL.base.exactAll⟩ hp hne hPO) $$ HE with HE
  rw [h2]; imodintro; iframe

theorem seat_own_markP {P_O : Finset (End C)} {ls : LSt W C} (hL : LInvV ls) {s : Slot} {i : Isl C}
    {L₀ : Slot → C → Prop} {κ : RegXExtra.OpenCap (GF := GF) (W := W) (C := C)}
    (hκ : RegXExtra.OpenOk (GF := GF) (W := W) (C := C) κ s.atom) (hs : ¬ IWorld.sealed ls.st.w s.atom)
    (hk : i.kind = .key .edit) (hp : ls.st.RetagPreX L₀ s i .own) (hne : i.keyEnd s ∉ P_O) (hPO : P_O ⊆ ls.st.O) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O ls.st) ∗
        (RegXExtra.OpenR (GF := GF) (W := W) (C := C) κ ∗ RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s) ⊢
      |==> ((@RegX.XP GF W C _ _ _ regXSeat P_O (ls.st.retag s i .own)) ∗
        (RegXExtra.OpenR (GF := GF) (W := W) (C := C) κ ∗ RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s)) := by
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨⟨HX, HE⟩, HO, HKe⟩
  imod (seat_retag hL hp) $$ HX with HX
  have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
  have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.retag s i .own) = RegXExtra.EP P_O (ls.st.retag s i .own) :=
    RegXExtra.ep_views P_O (ls.st.retag s i .own) []
  rw [← h1]
  imod (RegXExtra.ep_own_mark (st := ls.nv.st) hκ hs ⟨hL.inv, hL.base.exactAll⟩ hk hp hne hPO) $$
    [HE HO HKe] with ⟨HE, HO, HKe⟩
  · iframe
  rw [h2]; imodintro; iframe

theorem seat_dropP {P_O : Finset (End C)} {ls : LSt W C} (hL : LInvV ls) {s : Slot} {i : Isl C}
    (hp : ls.st.DropPre s i) (hne : i.keyEnd s ∉ P_O) (hPO : P_O ⊆ ls.st.O) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O ls.st) ⊢ |==> (@RegX.XP GF W C _ _ _ regXSeat P_O (ls.st.drop s i)) := by
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨HX, HE⟩
  imod (seat_drop hL hp) $$ HX with HX
  have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
  have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.drop s i) = RegXExtra.EP P_O (ls.st.drop s i) :=
    RegXExtra.ep_views P_O (ls.st.drop s i) []
  rw [← h1]
  imod (RegXExtra.ep_drop ⟨hL.inv, hL.base.exactAll⟩ hp hne hPO) $$ HE with HE
  rw [h2]; imodintro; iframe

theorem seat_dropShowP {P_O : Finset (End C)} {ls : LSt W C} (hL : LInvV ls) {s : Slot} {i : Isl C}
    {L₀ : Slot → C → Prop} (hp : ls.st.DropShowPreX L₀ s i) (hne : End.show s i.code ∉ P_O) (hPO : P_O ⊆ ls.st.O) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O ls.st) ⊢ |==> (@RegX.XP GF W C _ _ _ regXSeat P_O (ls.st.dropShow s i)) := by
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨HX, HE⟩
  imod (seat_dropShow hL hp) $$ HX with HX
  have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
  have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.dropShow s i) = RegXExtra.EP P_O (ls.st.dropShow s i) :=
    RegXExtra.ep_views P_O (ls.st.dropShow s i) []
  rw [← h1]
  imod (RegXExtra.ep_dropShow ⟨hL.inv, hL.base.exactAll⟩ hp hne hPO) $$ HE with HE
  rw [h2]; imodintro; iframe

theorem seat_dropClaimP {P_O : Finset (End C)} {ls : LSt W C} (hL : LInvV ls) {s : Slot} {p : C}
    (hp : ls.st.DropClaimPre s p) (hne : End.claim s p ∉ P_O) (hPO : P_O ⊆ ls.st.O) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O ls.st) ⊢ |==> (@RegX.XP GF W C _ _ _ regXSeat P_O (ls.st.dropClaim s p)) := by
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨HX, HE⟩
  imod (seat_dropClaim hL hp) $$ HX with HX
  have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
  have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.dropClaim s p) = RegXExtra.EP P_O (ls.st.dropClaim s p) :=
    RegXExtra.ep_views P_O (ls.st.dropClaim s p) []
  rw [← h1]
  imod (RegXExtra.ep_dropClaim ⟨hL.inv, hL.base.exactAll⟩ hp hne hPO) $$ HE with HE
  rw [h2]; imodintro; iframe

variable [RegLG GF C] [LienLaws W C]

local instance regXSeatOwnS : RegX GF W C := regXSeat

variable (interp : C → W → LPropI GF C)

theorem take_lawLRS {w : W} {s : Slot} {m : Mode} {c p : C} {l : ℚ} (hal : ¬ dead w s.atom)
    (hs : ¬ IWorld.sealed w s.atom) {κ : RegXExtra.OpenCap (GF := GF) (W := W) (C := C)}
    (hκ : RegXExtra.OpenOk (GF := GF) (W := W) (C := C) κ s.atom) :
    (tok (End.key s m c p) iprop(RegXExtra.OpenR (GF := GF) (W := W) (C := C) κ ∗
      RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗ LvlM (GF := GF) (W := W) s l p) : LPropI GF C) ⊢
      updLR interp w iprop(∃ (pin : Pin W C),
        ⌜pin.isl.kind = .key m ∧ pin.isl.code = c ∧ pin.isl.prom = p⌝ ∧
          ((fun f => iprop(interp c w f ∗ (RegXExtra.OpenR (GF := GF) (W := W) (C := C) κ ∗
            RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
            SeatG0 (GF := GF) l (seat p) c f)) : LPropI GF C) ∗ Hole s pin)) :=
  take_lawLR interp hal fun P_O ls i f hw hL hpre hip hne hPO => by
    subst hip
    rw [regXSeat_XP, regXSeat_XP]
    iintro ⟨⟨HX, HE⟩, HO, HKe, Hl⟩
    imod (seat_take_oblL l hL hpre (.inl rfl)) $$ [HX Hl] with ⟨HX, HS⟩
    · iframe
    have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
    have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.take s i .key c f) =
        RegXExtra.EP P_O (ls.st.take s i .key c f) := RegXExtra.ep_views P_O (ls.st.take s i .key c f) []
    rw [← h1]
    imod (RegXExtra.ep_take_key hκ (hw ▸ hs) ⟨hL.inv, hL.base.exactAll⟩ hpre hne hPO) $$ [HE HO HKe] with ⟨HE, HO, HKe⟩
    · iframe
    rw [h2]; imodintro; iframe

theorem put_lawLRS (R : IReq interp) [StoreBindReq GF W C interp] {w : W} {s : Slot} {p c' : C}
    {pin : Pin W C} {l : ℚ} (hk : pin.isl.kind = .key .edit) (hp : pin.isl.prom = p) {Q : LPropI GF C}
    (hQ : ∀ f, Q f ⊢ iprop(⌜celled c' ∧ seat c' = seat p ∧ HeadUniq c' f⌝ ∧
      (interp c' w f ∗ (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
        LvlM (GF := GF) (W := W) s l p ∗ SeatG0 (GF := GF) l (seat p) c' f)))) :
    (iprop(Hole s pin ∗ Q) : LPropI GF C) ⊢
      updLR interp w (tok (End.key s .edit c' p) iprop(RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
        LvlM (GF := GF) (W := W) s l p)) :=
  put_lawLR interp R hk hp hQ fun P_O ls i c₀ f f' hL hip hik hpre hΦ hdfP hPO => by
    rw [regXSeat_XP, regXSeat_XP]
    iintro ⟨⟨HX, HE⟩, ⟨HKe, HG⟩, Hi⟩
    imod (seat_put_oblL l hL hik hpre (.inl (by rw [hip])) ⟨hΦ.1, hΦ.2.1⟩ hΦ.2.2) $$ [HX HG] with ⟨HX, Hl⟩
    · iframe
    have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
    have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.put s i .key c' c' f') =
        RegXExtra.EP P_O (ls.st.put s i .key c' c' f') := RegXExtra.ep_views P_O (ls.st.put s i .key c' c' f') []
    rw [← h1]
    imod (RegXExtra.ep_put_key ⟨hL.inv, hL.base.exactAll⟩ hik hpre hdfP hPO
      (StoreBindReq.store_bind (interp := interp) c' ls.st.w f')) $$ [HE Hi] with ⟨HE, Hi⟩
    · iframe
    rw [h2]; imodintro; iframe

theorem lend_lawLRS (R : IReq interp) [StoreBindReq GF W C interp] {w : W} {a : Atom} {c p : C} {l : ℚ}
    (ha : ¬ dead w a) (hsh : ¬ IWorld.sealed w a)
    {κ : RegXExtra.OpenCap (GF := GF) (W := W) (C := C)}
    (hκ : RegXExtra.OpenOk (GF := GF) (W := W) (C := C) κ a) {Q : LPropI GF C}
    (hQ : ∀ f, Q f ⊢ iprop(⌜celled c ∧ seat c = seat p ∧ HeadUniq c f⌝ ∧
      (interp c w f ∗ (RegXExtra.OpenR (GF := GF) (W := W) (C := C) κ ∗ SeatG0 (GF := GF) l (seat p) c f)))) :
    Q ⊢ updLR interp w iprop(∃ s : Slot, ⌜s.atom = a⌝ ∧
      (tok (End.key s .edit c p) iprop(RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
          RegXExtra.OpenR (GF := GF) (W := W) (C := C) κ ∗ LvlM (GF := GF) (W := W) s l p) ∗
        tok (End.claim s p) (RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C) s))) :=
  lend_lawLR interp R ha hQ fun P_O ls f hw hL hpre hΦ hdfP hPO => by
    rw [regXSeat_XP, regXSeat_XP]
    iintro ⟨⟨HX, HE⟩, ⟨HO, HS⟩, Hi⟩
    imod (seat_lend_oblL l hL hpre ⟨hΦ.1, hΦ.2.1⟩ hΦ.2.2) $$ [HX HS] with ⟨HX, Hl⟩
    · iframe
    have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
    have h2 : RegXExtra.EP (GF := GF) P_O (ls.nv.st.lend a c c p f) =
        RegXExtra.EP P_O (ls.st.lend a c c p f) := RegXExtra.ep_views P_O (ls.st.lend a c c p f) []
    rw [← h1]
    imod (RegXExtra.ep_lend (st := ls.nv.st) hκ (hw ▸ hsh) ⟨hL.inv, hL.base.exactAll⟩ hpre hdfP hPO
      (StoreBindReq.store_bind (interp := interp) c ls.st.w f)) $$ [HE HO Hi] with ⟨HE, HO, HKe, HCe, Hi⟩
    · iframe
    have hke : RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) ⟨a, ls.nv.st.next⟩ ⊢
        RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) ⟨a, ls.st.next⟩ := .rfl
    have hce : RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C) ⟨a, ls.nv.st.next⟩ ⊢
        RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C) ⟨a, ls.st.next⟩ := .rfl
    icases hke $$ HKe with HKe
    icases hce $$ HCe with HCe
    rw [h2]; imodintro; iframe

theorem retag_own_mark_lawLRS {w : W} {s : Slot} {c p : C} (ha : ¬ dead w s.atom)
    (hs : ¬ IWorld.sealed w s.atom) {κ : RegXExtra.OpenCap (GF := GF) (W := W) (C := C)}
    (hκ : RegXExtra.OpenOk (GF := GF) (W := W) (C := C) κ s.atom) :
    (tok (End.key s .edit c p) iprop(RegXExtra.OpenR (GF := GF) (W := W) (C := C) κ ∗
        RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s) : LPropI GF C) ⊢
      updLR interp w (tok (End.key s .own c p) iprop(RegXExtra.OpenR (GF := GF) (W := W) (C := C) κ ∗
        RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s)) :=
  retag_lawLR interp (by decide) ha fun _ _ _ hw hL hk0 hp hne hPO =>
    seat_own_markP hL hκ (hw ▸ hs) hk0 (hp.toX LTop) hne hPO

theorem retag_lawLRS {w : W} {s : Slot} {m₀ m : Mode} {c p : C} {R0 : IProp GF} (hne : m₀ ≠ m)
    (hpre : match Kind.key m₀, m with
      | .key .edit, .inert => ∀ v, IWorld.le w v → Ready v (.key s .edit c p)
      | .key .inert, .edit => True
      | .key .edit, .own => ¬ dead w s.atom
      | .key .own, .edit => True
      | _, _ => False)
    (hm : m = .inert ∨ m₀ = .own ∧ m = .edit) :
    (tok (End.key s m₀ c p) R0 : LPropI GF C) ⊢ updLR interp w (tok (End.key s m c p) R0) :=
  retag_lawLR interp hne hpre fun _ _ _ _ hL hk0 hp hne' hPO => by
    iintro ⟨HX, HR0⟩
    imod (seat_retagP hL (hm.imp id fun ⟨h1, h2⟩ => ⟨by rw [hk0, h1], h2⟩) (hp.toX LTop) hne' hPO) $$ HX with HX
    imodintro; iframe

theorem drop_claim_lawLRS {w : W} {s : Slot} {p : C} :
    (tok (End.claim s p) (RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C) s) : LPropI GF C) ⊢
      updLR interp w emp :=
  Entails.trans (Q := tok (End.claim s p) emp) (fun _ => and_mono_right Affine.affine)
    (drop_claim_lawLR interp fun _ _ hL hp hne hPO => seat_dropClaimP hL hp hne hPO)

variable {interp}

theorem regLR_constrainS (R : IReq interp) {w : W} {O : Finset (End C)} {a b : Atom}
    (hb : ¬ dead w b) (hbh : ¬ IWorld.sealed w b) :
    RegLR interp w O ⊢ |==> RegLR interp (IWorld.constrain w a b) O :=
  regLR_constrain R hb fun _ _ hw _ _ => seatX_constrainP (hw ▸ hb) (hw ▸ hbh)

end Lodger

end BorrowCheck.BL.Islands2
