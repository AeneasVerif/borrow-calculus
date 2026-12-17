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
    (hpre : ls.st.LendPre a c c p f) (hΦ : celled c ∧ seat c = seat p) (hU : HeadUniq c f) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ∗ SeatG0 (GF := GF) l (seat p) c f ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat (ls.st.lend a c c p f)) ∗ LvlM ⟨a, ls.st.next⟩ l p) := by
  have hX0 : InvXR ls.nv.st := ⟨hL.inv, hL.base.exactAll⟩
  have hpre0 : ls.nv.st.LendPre a c c p f := hpre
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
  exact ⟨j, by rw [St.get_lend, if_neg ht]; exact hj, hs⟩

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

variable [RegLG GF C] [LienLaws W C]

local instance regXSeatOwnS : RegX GF W C := regXSeat

variable (interp : C → W → LPropI GF C)

theorem take_lawLRS {w : W} {s : Slot} {m : Mode} {c p : C} {l : ℚ} (hal : ¬ dead w s.atom) :
    (tok (End.key s m c p) (LvlM (GF := GF) (W := W) s l p) : LPropI GF C) ⊢ updLR interp w iprop(∃ (pin : Pin W C),
      ⌜pin.isl.kind = .key m ∧ pin.isl.code = c ∧ pin.isl.prom = p⌝ ∧
        ((fun f => iprop(interp c w f ∗ SeatG0 (GF := GF) l (seat p) c f) : LPropI GF C) ∗ Hole s pin)) :=
  take_lawLR interp hal fun _ _ _ hL hpre hip => by subst hip; exact seat_take_oblL l hL hpre (.inl rfl)

theorem put_lawLRS (R : IReq interp) {w : W} {s : Slot} {p c' : C} {pin : Pin W C} {l : ℚ}
    (hk : pin.isl.kind = .key .edit) (hp : pin.isl.prom = p) {Q : LPropI GF C}
    (hQ : ∀ f, Q f ⊢ iprop(⌜celled c' ∧ seat c' = seat p ∧ HeadUniq c' f⌝ ∧
      (interp c' w f ∗ (LvlM (GF := GF) (W := W) s l p ∗ SeatG0 (GF := GF) l (seat p) c' f)))) :
    (iprop(Hole s pin ∗ Q) : LPropI GF C) ⊢ updLR interp w (tok (End.key s .edit c' p) (LvlM (GF := GF) (W := W) s l p)) :=
  put_lawLR interp R hk hp hQ fun _ _ _ _ _ hL hip hik hpre hΦ =>
    seat_put_oblL l hL hik hpre (.inl (by rw [hip])) ⟨hΦ.1, hΦ.2.1⟩ hΦ.2.2

theorem lend_lawLRS (R : IReq interp) {w : W} {a : Atom} {c p : C} {l : ℚ} (ha : ¬ dead w a) {Q : LPropI GF C}
    (hQ : ∀ f, Q f ⊢ iprop(⌜celled c ∧ seat c = seat p ∧ HeadUniq c f⌝ ∧
      (interp c w f ∗ SeatG0 (GF := GF) l (seat p) c f))) :
    Q ⊢ updLR interp w iprop(∃ s : Slot, ⌜s.atom = a⌝ ∧
      (tok (End.key s .edit c p) (LvlM (GF := GF) (W := W) s l p) ∗ tok (End.claim s p) emp)) :=
  lend_lawLR interp R ha hQ fun _ _ hL hpre hΦ => seat_lend_oblL l hL hpre ⟨hΦ.1, hΦ.2.1⟩ hΦ.2.2

theorem retag_lawLRS {w : W} {s : Slot} {m₀ m : Mode} {c p : C} (hne : m₀ ≠ m)
    (hpre : match Kind.key m₀, m with
      | .key .edit, .inert => ∀ v, IWorld.le w v → Ready v (.key s .edit c p)
      | .key .inert, .edit => True
      | .key .edit, .own => ¬ dead w s.atom
      | .key .own, .edit => True
      | _, _ => False) :
    (tok (End.key s m₀ c p) emp : LPropI GF C) ⊢ updLR interp w (tok (End.key s m c p) emp) :=
  retag_lawLR interp hne hpre fun _ _ hL hp => seat_retag hL (hp.toX LTop)

theorem drop_claim_lawLRS {w : W} {s : Slot} {p : C} :
    (tok (End.claim s p) emp : LPropI GF C) ⊢ updLR interp w emp :=
  drop_claim_lawLR interp fun _ hL hp => seat_dropClaim hL hp

variable {interp}

theorem regLR_constrainS (R : IReq interp) {w : W} {O : Finset (End C)} {a b : Atom} (hb : ¬ dead w b) :
    RegLR interp w O ⊢ |==> RegLR interp (IWorld.constrain w a b) O :=
  regLR_constrain R hb fun _ _ _ _ => seatX_world

end Lodger

end BorrowCheck.BL.Islands2
