module

public import BorrowCheck.BL.Logic.ModelLdView
public import BorrowCheck.BL.Logic.ModelLdTLS
public import BorrowCheck.BL.Logic.ModelLdTLW
public import BorrowCheck.BL.Logic.ModelLdTLL
public import BorrowCheck.BL.Logic.ModelLdTLN
public import BorrowCheck.BL.Logic.ModelLdTLI
public import BorrowCheck.BL.Logic.ModelLdTLF
public import BorrowCheck.BL.Logic.ModelLdTLX
public import BorrowCheck.BL.Logic.IslandsIdx
public import BorrowCheck.BL.Logic.ModelLdTLNU

@[expose] public noncomputable section

/-! L3: the instances of the registry interface over the lodger's registry `RegLR`. Every field is a law of the
    lodger's model. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono UpdG_intro UpdG_trans UpdG_frame_r LvlM FinM regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws FzRN FzRoot)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

variable {interp : C → tProp GF C} [SeatReads GF C X interp] [Islands2.StoreBindReq GF World C (ii interp)]

/-- `IslandsG` over the lodger's registry. -/
@[instance_reducible] def islandsModelLR (R : IReq (ii interp)) (hU : HeadReq interp) :
    IslandsG GF C interp where
  U := UMLR interp
  Cl := ClLR interp
  Tk := Nat × List (Slot × Pin World C)
  Ticket := TicketMLR
  upd_intro := fun _ => UpdG_intro
  upd_mono h := fun w => UpdG_mono (h w)
  upd_trans := fun _ => UpdG_trans
  upd_frame_r := fun _ => UpdG_frame_r
  lvl_persistent s l p := inferInstanceAs (Persistent (LvlM (GF := GF) (W := World) s l p))
  fin_persistent t c f := inferInstanceAs (Persistent (FinM (GF := GF) (W := World) t c f))
  lvl_agree := Islands2.lvlM_agree
  OpenCap := Islands2.RegXExtra.OpenCap (GF := GF) (W := World) (C := C)
  OpenR := Islands2.RegXExtra.OpenR (GF := GF) (W := World) (C := C)
  OpenOk := Islands2.RegXExtra.OpenOk (GF := GF) (W := World) (C := C)
  lend p := umLR_lend R hU p
  take := umLR_take
  put := umLR_put R hU
  lendShow := umLR_lendShow R hU
  claim_lvl := umLR_claim_lvl
  key_lvl := umLR_key_lvl
  show_lvl := umLR_show_lvl
  normY G hG := umLR_normY G hG
  normSY G := umLR_normSY G
  dropX := umLR_dropX
  drop_claim := umLR_drop_claimX
  drop_showX := umLR_drop_showX
  interp_readyX A Zs c := umLR_interp_readyX R A Zs c
  cl_mono h := clLR_mono h
  cl_existsP := clLR_existsP
  run := clLR_run
  get := clLR_get
  cl_embed := clLR_embed
  KillCap := Islands2.RegXExtra.KillCap (GF := GF) (W := World) (C := C)
  KillR := Islands2.RegXExtra.KillR (GF := GF) (W := World) (C := C)
  KillOk := Islands2.RegXExtra.KillOk (GF := GF) (W := World) (C := C)
  tick_killX A Zs := clLR_tick_killX R A Zs
  tick_constrain a b hb hbh := clLR_tick_constrain R a b hb hbh
  fresh Y := clLR_fresh Y
  cl_bound := clLR_bound

variable (R : IReq (ii interp)) (hU : HeadReq interp)

theorem islandsOModelLR :
    letI := islandsModelLR R hU
    IslandsO GF C interp :=
  letI := islandsModelLR R hU
  { own_mark := umLR_own_mark, own_unmark := umLR_own_unmark, own_inertX := umLR_own_inertX }

theorem islandsFinModelLR :
    letI := islandsModelLR R hU
    IslandsFin GF C interp :=
  letI := islandsModelLR R hU
  { fin_agree := finLR_agree }

theorem islandsSeatLiveModelLR :
    letI := islandsModelLR R hU
    IslandsSeatLive GF C interp :=
  letI := islandsModelLR R hU
  ⟨seatLR_live_claim, seatLR_live_show⟩

@[instance_reducible] def islandsIdxTok0LR : IslandsIdxTok0 GF C :=
  { WrN := WrNLR, RdI := RdILR, FzRN := FzRN (GF := GF), FzRoot := FzRoot (GF := GF),
    fzN_persistent := fun _ _ _ _ _ => inferInstance, root_persistent := fun _ _ _ _ => inferInstance,
    rdI_nobusy := fun _ => only_liftI,
    rdI_wr := fun _ => .rfl, wr_rdI := fun _ => .rfl,
    rdI_stable := fun _ => stable_liftI, rdI_avoid := fun _ => only_liftI }

@[instance_reducible] def islandsIdxTokLR :
    letI := islandsModelLR R hU
    letI := islandsIdxTok0LR (GF := GF) (C := C)
    IslandsIdxTok GF C interp :=
  letI := islandsModelLR R hU
  letI := islandsIdxTok0LR (GF := GF) (C := C)
  { tkEp := fun θ => θ.1 }

attribute [local instance] idxCodesLR

set_option maxHeartbeats 800000 in
theorem islandsIdxModelLR [Islands2.Lodger.LienSameUnf World C] [Islands2.Lodger.LienUnfLaws World C] :
    letI := islandsModelLR R hU
    letI := islandsIdxTok0LR (GF := GF) (C := C)
    letI := islandsIdxTokLR R hU
    IslandsIdx GF C interp := by
  let := islandsModelLR R hU
  let := islandsIdxTok0LR (GF := GF) (C := C)
  let := islandsIdxTokLR R hU
  exact
  { fz_show := by
      intro n K s t d c k f he hK
      cases K with
      | wr a S => exact idxLR_fz_show (K := .wr a S) he hK
      | rdI a => exact idxLR_fz_show (K := .rdI a) he hK
      | tk θ => exact idxLR_fz_show (K := .tk θ) he hK
    fz_key := by
      intro n K s t d c k p f m he hK
      cases K with
      | wr a S => exact idxLR_fz_key (K := .wr a S) he hK
      | rdI a => exact idxLR_fz_key (K := .rdI a) he hK
      | tk θ => exact idxLR_fz_key (K := .tk θ) he hK
    fz_claimS := by
      intro n K s t d c p f he hK
      cases K with
      | wr a S => exact idxLR_fz_claimS (K := .wr a S) he hK
      | rdI a => exact idxLR_fz_claimS (K := .rdI a) he hK
      | tk θ => exact idxLR_fz_claimS (K := .tk θ) he hK
    isl_open := idxLR_isl_open
    fz_cur := by
      intro n m K r q f hK hr
      cases K with
      | wr a S => exact idxLR_fz_cur (K := .wr a S) hK hr
      | rdI a => exact idxLR_fz_cur (K := .rdI a) hK hr
      | tk θ => exact idxLR_fz_cur (K := .tk θ) hK hr
    fin_fz := by
      intro n K t d c f hK
      cases K with
      | wr a S => exact idxLR_fin_fz (K := .wr a S) hK
      | rdI a => exact idxLR_fin_fz (K := .rdI a) hK
      | tk θ => exact idxLR_fin_fz (K := .tk θ) hK
    root_cert := idxLR_root_cert
    fz_lvl := idxLR_fz_lvl
    seat_live_fz := by
      intro n K w t d c p' f l P S hK
      cases K with
      | wr a S => exact idxLR_seat_live_fz (K := .wr a S) hK
      | rdI a => exact idxLR_seat_live_fz (K := .rdI a) hK
      | tk θ => exact idxLR_seat_live_fz (K := .tk θ) hK }

theorem idxLRW_fz_root0 {s : Slot} {c p : C} :
    (Key s .show c p : tProp GF C) ⊢ updOf (UMLR interp) iprop(Key s .show c p ∗
      ∃ (n : Nat) (f : Finset (Islands2.End C)), liftI (FzRoot (GF := GF) n s c f)) := by
  have h : (View s c : tProp GF C) ⊢ iprop(∃ (n : Nat) (f : Finset (Islands2.End C)), liftI (FzRoot (GF := GF) n s c f)) :=
    (liftI_exists (Φ := fun n : Nat => iprop(∃ f : Finset (Islands2.End C), FzRoot (GF := GF) n s c f))).1.trans <|
      exists_mono fun n => (liftI_exists (Φ := fun f : Finset (Islands2.End C) => FzRoot (GF := GF) n s c f)).1
  exact fun w => (umLR_view_of (interp := interp) w).trans (UpdG_mono ((sep_mono_right h) w))

theorem islandsIdxWModelLR :
    letI := islandsModelLR R hU
    letI := islandsIdxTok0LR (GF := GF) (C := C)
    letI := islandsIdxTokLR R hU
    IslandsIdxW GF C interp := by
  let := islandsModelLR R hU
  let := islandsIdxTok0LR (GF := GF) (C := C)
  let := islandsIdxTokLR R hU
  exact
  { fz_rootK := by
      intro n K s c p hK
      cases K with
      | wr a S => exact idxLR_fz_rootK (K := .wr a S) hK
      | rdI a => exact idxLR_fz_rootK (K := .rdI a) hK
      | tk θ => exact idxLR_fz_rootK (K := .tk θ) hK
    fz_root0 := idxLRW_fz_root0
    show_out := idxLRW_show_out
    show_in := fun hs => (and_intro (pure_intro hs) .rfl).trans (idxLRW_show_in R hU) }

end BorrowCheck.BL.IslandsI
