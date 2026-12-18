module

public import BorrowCheck.BL.Logic.ModelLdOwnLive
public import BorrowCheck.BL.Logic.ModelLdOwnInit
public import BorrowCheck.BL.Logic.ModelLdOwnLvl
public import BorrowCheck.BL.Logic.ModelLdRdIsl
public import BorrowCheck.BL.Logic.ModelLdRdSeat

@[expose] public noncomputable section

/-! L3: the lodger's registry `RegLR` (with the seats `regXSeat`) lifted to time-indexed propositions: the tokens
    (`tokModelLR`; the view token is a ROOT certificate of some epoch), the update `UMLR`, the sealed state `ClLR` and
    its laws. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Ready ReadyNew Pin RegG IReq UpdG UpdG_mono UpdG_intro UpdG_trans UpdG_frame_r LvlM regXSeat)
open Islands2.Lodger (RegLR updLR RegLG LSt LInvV Liens LienLaws)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]

variable [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [Islands2.Seat.SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (Islands2.Seat.SeatCodes.cellAt (C := C) x c)]

instance tokModelLR : IslandsTok GF C where
  KeyR s _ _ _ := Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s
  ClaimR s _ := Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C) s
  HoleR s π := iprop(∃ pin, ⌜PinOK π pin⌝ ∗ ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk false) pin ∗
    Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)
  ViewR s q := iprop(∃ (n : Nat) (f : Finset (Islands2.End C)), Islands2.Lodger.FzRoot (GF := GF) n s q f)
  LvlR s l p := ghost_map_elem (RegG.γL GF) DFrac.discard s.nat (l, p)
  FzR t d c f := iprop(∃ n : Nat, Islands2.Lodger.FzRN (GF := GF) n t d c f)
  FinR t c f := Islands2.FinM (GF := GF) (W := World) t c f

theorem holeLR_close {w : World} {s : Slot} {π : HPort C} {pin : Pin World C} (h : PinOK π pin) :
    iprop(Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) ∗
      Islands2.Hole s pin) ⊢ (Hole s π : tProp GF C) w := fun f =>
  embed_sep_at.1.trans <| by
    change iprop(Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s ∗
      (⌜f = {Islands2.End.busy s}⌝ ∧ ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk false) pin)) ⊢
      iprop(⌜f = {Islands2.End.busy s}⌝ ∧ ∃ pin, ⌜PinOK π pin⌝ ∗
        ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk false) pin ∗
        Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)
    iintro ⟨HKe, %hf, Hp⟩
    isplit
    · ipureintro; exact hf
    iexists pin
    isplitl []
    · ipureintro; exact h
    iframe Hp HKe

theorem holeLR_open {w : World} {s : Slot} {π : HPort C} :
    (Hole s π : tProp GF C) w ⊢
      (iprop(∃ pin, ⌜PinOK π pin⌝ ∧
        (Islands2.Hole s pin ∗
          Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s))) : LP GF C) := fun f => by
  refine .trans ?_ (Graded.exists_at (Φ := fun pin => iprop(⌜PinOK π pin⌝ ∧
    (Islands2.Hole (GF := GF) s pin ∗
      Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s))))).2
  change iprop(⌜f = {Islands2.End.busy s}⌝ ∧ ∃ pin, ⌜PinOK π pin⌝ ∗
    ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk false) pin ∗
    Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) ⊢ _
  iintro ⟨%hf, %pin, %hpin, Hp, HKe⟩
  iexists pin
  rw [Graded.and_at, Graded.pure_at]
  isplit
  · ipureintro; exact hpin
  iapply (Graded.sep_intro_at
    (P := Islands2.Hole (GF := GF) s pin)
    (Q := Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s))
    (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
  isplitl [Hp]
  · unfold Islands2.Hole Graded.tok
    isplit
    · ipureintro; exact hf
    · iexact Hp
  · unfold Graded.embed
    isplit
    · ipureintro; rfl
    · iexact HKe

local instance regXSeatLR : Islands2.RegX GF World C := regXSeat

variable (interp : C → tProp GF C)

/-- The update over the lodger's registry, at a fixed world. -/
def UMLR (w : World) (P : LP GF C) : LP GF C := updLR (ii interp) w P

/-- The sealed state over the lodger's registry. -/
def ClLR (w : World) (P : tProp GF C) : IProp GF :=
  iprop(⌜Supp w⌝ ∗ ∃ O, RegLR (ii interp) w O ∗ P w O)

variable {interp}

theorem clLR_mono {w : World} {P Q : tProp GF C} (h : P ⊢ Q) : ClLR interp w P ⊢ ClLR interp w Q :=
  sep_mono_right (exists_mono fun O => sep_mono_right (h w O))

theorem clLR_existsP {w : World} {Φ : tProp GF C → Prop} :
    ClLR interp w iprop(∃ Q, ⌜Φ Q⌝ ∧ Q) ⊢ ∃ Q, ⌜Φ Q⌝ ∧ ClLR interp w Q := by
  unfold ClLR
  iintro ⟨%hs, %O, HR, HP⟩
  icases (Timed.exists_at₂ (Φ := fun Q : tProp GF C => iprop(⌜Φ Q⌝ ∧ Q))).1 $$ HP with ⟨%Q, HP⟩
  have h : (iprop(⌜Φ Q⌝ ∧ Q) : tProp GF C) w O ⊢ iprop(⌜Φ Q⌝ ∧ Q w O) := .rfl
  icases h $$ HP with ⟨%hQ, HP⟩
  iexists Q
  iapply (and_intro (pure_intro hQ) .rfl :
    iprop(⌜Supp w⌝ ∗ ∃ O, RegLR (ii interp) w O ∗ Q w O) ⊢ _)
  isplitl []
  · ipureintro; exact hs
  · iexists O; iframe

theorem clLR_run {w : World} {P : tProp GF C} : ClLR interp w (updOf (UMLR interp) P) ⊢ |==> ClLR interp w P := by
  unfold ClLR
  iintro ⟨%hs, %O, HR, HU⟩
  have h : RegLR (ii interp) w O = RegLR (ii interp) w (∅ ∪ O) := by rw [Finset.empty_union]
  rw [h]
  have hU : (updOf (UMLR interp) P : tProp GF C) w O ⊢ UpdG (RegLR (ii interp) w) (P w) O := .rfl
  icases hU $$ HU with HU
  rw [Islands2.UpdG_at]
  imod HU $$ %∅ %(Finset.disjoint_empty_left O) HR with ⟨%f', -, HR, HP⟩
  imodintro
  isplitl []
  · ipureintro; exact hs
  iexists (∅ ∪ f')
  iframe HR
  rw [Finset.empty_union]
  iexact HP

theorem clLR_get {w : World} {P : tProp GF C} : ClLR interp w P ⊢ ClLR interp w iprop(now (· = w) ∗ P) :=
  sep_mono_right (exists_mono fun _ => sep_mono_right (emp_sep.2.trans ((sep_mono_left
    (and_intro (pure_intro ⟨rfl, rfl⟩) .rfl)).trans (Graded.sep_intro_at (P := (now (· = w) : tProp GF C) w)
      (Q := P w) Graded.split_empty.1 Graded.split_empty.2))))

theorem clLR_embed {w : World} {R : IProp GF} {P : tProp GF C} :
    ClLR interp w iprop(liftI R ∗ P) ⊣⊢ iprop(R ∗ ClLR interp w P) := by
  unfold ClLR
  have h1 : ∀ O, (iprop(liftI R ∗ P) : tProp GF C) w O ⊣⊢ iprop(R ∗ P w O) := fun O => embed_sep_at
  constructor
  · iintro ⟨%hs, %O, HR, HX⟩
    icases (h1 O).1 $$ HX with ⟨Hr, HP⟩
    iframe Hr
    isplitl []
    · ipureintro; exact hs
    · iexists O; iframe
  · iintro ⟨Hr, %hs, %O, HR, HP⟩
    isplitl []
    · ipureintro; exact hs
    · iexists O
      iframe HR
      iapply (h1 O).2
      iframe

theorem clLR_tick_constrain (R : IReq (ii interp)) {w : World} {P : tProp GF C} (a b : Atom)
    (hb : b ∉ w.dead) (hbh : b ∉ w.hid) :
    ClLR interp w (tick (IWorld.constrain · a b) P) ⊢ |==> ClLR interp (IWorld.constrain w a b) P := by
  unfold ClLR
  rw [show (tick (IWorld.constrain · a b) P : tProp GF C) w = P (IWorld.constrain w a b) from rfl]
  iintro ⟨%hs, %O, HR, HP⟩
  imod (Islands2.Lodger.regLR_constrainS R hb hbh) $$ HR with HR
  imodintro
  isplitl []
  · ipureintro; exact supp_constrain a b hb hs
  · iexists O; iframe

theorem clLR_fresh {w : World} {P : tProp GF C} (Y : Finset Atom) :
    ClLR interp w P ⊢ |==> ∃ a, ⌜a ∉ Y ∧ w.Fresh a⌝ ∗
      ClLR interp w (only (fun _ e => ¬ e.supp (W := World) a) P) := by
  unfold ClLR
  iintro ⟨%hs, %O, HR, HP⟩
  obtain ⟨a, ha, hf⟩ := supp_fresh hs (Y ∪ (O.toList.flatMap fun e => (endS e).toList).toFinset)
  have hP : P w O ⊢ (only (fun _ e => ¬ e.supp (W := World) a) P : tProp GF C) w O :=
    and_intro (pure_intro fun e he hsp =>
      ha (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_flatMap.2
        ⟨e, Finset.mem_toList.2 he, Finset.mem_toList.2 (endS_spec hsp)⟩)))) .rfl
  imodintro
  iexists a
  isplitl []
  · ipureintro; exact ⟨fun h => ha (Finset.mem_union_left _ h), hf⟩
  isplitl []
  · ipureintro; exact hs
  iexists O
  iframe HR
  iapply hP
  iexact HP

theorem clLR_bound {w : World} {P : tProp GF C} :
    ClLR interp w P ⊢ ∃ L : Nat, ClLR interp w (only (fun _ e => ∀ a, e.supp (W := World) a → a < L) P) := by
  unfold ClLR
  iintro ⟨%hs, %O, HR, HP⟩
  have hP : P w O ⊢ (only (fun _ e => ∀ a, e.supp (W := World) a → a <
      (O.toList.flatMap fun e => (endS e).toList).foldr (· + ·) 0 + 1) P : tProp GF C) w O :=
    and_intro (pure_intro fun e he a hsp => lt_sum_succ
      (List.mem_flatMap.2 ⟨e, Finset.mem_toList.2 he, Finset.mem_toList.2 (endS_spec hsp)⟩)) .rfl
  iexists (O.toList.flatMap fun e => (endS e).toList).foldr (· + ·) 0 + 1
  isplitl []
  · ipureintro; exact hs
  iexists O
  iframe HR
  iapply hP
  iexact HP

/-- The ghost state an empty lodger registry with seats is made from. -/
def InitLR (GF : BundledGFunctors) (C : Type) [RegG GF World C] [RegLG GF C] : IProp GF :=
  iprop(ghost_map_auth (RegG.γH GF) (DFrac.own 1) (∅ : Islands2.NMap (Pin World C)) ∗
    ghost_map_auth (RegG.γV GF) (DFrac.own 1) (∅ : Islands2.NMap C) ∗
    ghost_map_auth (RegLG.γI GF) (DFrac.own 1) (∅ : Islands2.NMap (Islands2.Lodger.Ct C)) ∗
    ghost_map_auth (RegG.γF GF) (DFrac.own 1) (∅ : Islands2.NMap (Slot × C × Finset (Islands2.End C))) ∗
    ghost_map_auth (RegLG.γE GF (C := C)) (DFrac.own 1) (∅ : Islands2.NMap (Nat × List Slot)) ∗
    ghost_map_auth (RegG.γL GF) (DFrac.own 1) (∅ : Islands2.NMap (ℚ × C)))

end BorrowCheck.BL.IslandsI
