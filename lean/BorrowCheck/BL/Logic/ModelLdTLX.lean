module

public import BorrowCheck.BL.Logic.ModelLdTLG
public import BorrowCheck.BL.Logic.ModelLdOwnX

@[expose] public noncomputable section

/-! L3: the X-forms of the lodger's registry at the statements of their fields: `dropX`, `drop_showX`,
    `drop_claim`, `interp_readyX`, `tick_killX` of `IslandsG` and `own_inertX` of `IslandsO`. The log in hand is read
    inside the registry's log (`fin_lookup_listL`); no field goes through `Laws.unf_eq`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws IReq UpdG UpdG_mono UpdG_trans UpdG_frame_r RegG regXSeat)
open Islands2.Lodger (RegLR updLR RegLG LSt LInvV Liens LienLaws evFinL)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRX : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

theorem liftI_bigSepLR {α : Type} {Φ : α → IProp GF} : ∀ {Zs : List α},
    liftI iprop([∗list] z ∈ Zs, Φ z) ⊣⊢@{tProp GF C} [∗list] z ∈ Zs, liftI (Φ z)
  | [] => ⟨.rfl, .rfl⟩
  | z :: Zs => by
    have ih := liftI_bigSepLR (Φ := Φ) (Zs := Zs)
    exact ⟨(liftI_mono (BigSepL.bigSepL_cons (Φ := fun _ z => Φ z)).1).trans <| liftI_sep.1.trans <|
        (sep_mono_right ih.1).trans (BigSepL.bigSepL_cons (Φ := fun _ z => (liftI (Φ z) : tProp GF C))).2,
      (BigSepL.bigSepL_cons (Φ := fun _ z => (liftI (Φ z) : tProp GF C))).1.trans <| (sep_mono_right ih.2).trans <|
        liftI_sep.2.trans (liftI_mono (BigSepL.bigSepL_cons (Φ := fun _ z => Φ z)).2)⟩

theorem evFin_evFinL {Zs : List (Slot × C × Finset (Islands2.End C))} :
    evFin (GF := GF) Zs ⊣⊢@{tProp GF C} liftI (evFinL (GF := GF) (W := World) Zs) := by
  unfold evFin evFinL
  exact ⟨liftI_bigSepLR.2, liftI_bigSepLR.1⟩

theorem deaths_of_now : ∀ {Ds : List Atom},
    now (fun w => ∀ m ∈ Ds, m ∈ w.dead) ⊢@{tProp GF C} [∗list] m ∈ Ds, dead m
  | [] => (now_mono fun _ _ => trivial).trans now_emp.1
  | m :: Ds => now_dup.trans <| (sep_mono
      (now_mono (μ := fun w => m ∈ w.dead) fun _ h => h m List.mem_cons_self)
      ((now_mono (μ := fun w => ∀ m' ∈ Ds, m' ∈ w.dead) fun _ h m' hm' => h m' (List.mem_cons_of_mem _ hm')).trans
        deaths_of_now)).trans (BigSepL.bigSepL_cons (Φ := fun _ (m : Atom) => (dead m : tProp GF C))).2

theorem log_openLR {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} {φ : World → Prop}
    {e : Islands2.End C} {R0 : IProp GF} :
    (iprop(evLog Zs Ds ∗ fact φ) ∗ tokT e R0 : tProp GF C) ⊢
      now (fun w => ∀ m ∈ Ds, m ∈ w.dead) ∗ fact φ ∗ (liftI (evFinL (GF := GF) (W := World) Zs) ∗ tokT e R0) := by
  unfold evLog
  iintro ⟨⟨⟨HZ, HD⟩, HF⟩, HK⟩
  ihave HZ := (evFin_evFinL (GF := GF) (C := C) (Zs := Zs)).1 $$ HZ
  ihave HD := (deaths_now (GF := GF) (C := C) (Ds := Ds)) $$ HD
  iframe HD HF HZ HK

theorem inertX_of {s : Slot} {c p R : C} {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom}
    (hu : Codes.unf (W := World) (finOf Zs) (· ∈ Ds) c R) :
    (iprop(liftI (evFinL (GF := GF) (W := World) Zs) ∗ now (fun w => ∀ m ∈ Ds, m ∈ w.dead) ∗
      fact fun w => Codes.settles w R ∧ (IWorld.dead w s.atom → Codes.le w R p)) : tProp GF C) ⊢ inertX s c p := by
  unfold inertX evLog
  exact exists3_intro' R Zs Ds (and_intro (pure_intro hu)
    (sep_assoc.2.trans (sep_mono_left (sep_mono evFin_evFinL.2 deaths_of_now))))

theorem umLR_dropX {s : Slot} {c p : C} :
    (iprop(inertX s c p ∗ Key s .edit c p) : tProp GF C) ⊢ updOf (UMLR interp) emp := by
  unfold inertX
  refine sep_exists_right.1.trans (exists_elim fun R => sep_exists_right.1.trans (exists_elim fun Zs =>
    sep_exists_right.1.trans (exists_elim fun Ds => ?_)))
  refine persistent_and_sep_assoc.2.trans (pure_elim_left fun hR => log_openLR.trans fun w => ?_)
  refine now_sep_elim (ν := fun w => ∀ m ∈ Ds, m ∈ w.dead) fun hD => fact_sep_elim fun hF => ?_
  exact (embed_tok_in.trans (tokM_mono sep_elim_left)).trans
    (Islands2.Lodger.drop_lawLRXS (ii interp) (w := w) (fun v hv => ⟨R, hR, hF v hv⟩) hD)

theorem umLR_drop_showX {s : Slot} {c p : C} :
    (iprop(fundedOnX c ∗ Key s .show c p) : tProp GF C) ⊢ updOf (UMLR interp) emp := by
  unfold fundedOnX
  refine sep_exists_right.1.trans (exists_elim fun R => sep_exists_right.1.trans (exists_elim fun Zs =>
    sep_exists_right.1.trans (exists_elim fun Ds => ?_)))
  refine persistent_and_sep_assoc.2.trans (pure_elim_left fun hR => log_openLR.trans fun w => ?_)
  refine now_sep_elim (ν := fun w => ∀ m ∈ Ds, m ∈ w.dead) fun hD => fact_sep_elim fun hF => ?_
  exact (embed_tok_in.trans (tokM_mono sep_elim_left)).trans
    (Islands2.Lodger.drop_show_lawLRXS (ii interp) (w := w) (fun v hv => ⟨R, hR, hF v hv⟩) hD)

theorem umLR_drop_claimX {s : Slot} {p : C} :
    (Claim s p : tProp GF C) ⊢ updOf (UMLR interp) emp := fun w =>
  Islands2.Lodger.drop_claim_lawLRS (ii interp) (w := w)

theorem umLR_interp_readyX (R : IReq (ii interp)) (A : Finset Atom) (Zs : List (Slot × C × Finset (Islands2.End C)))
    (c : C) : (iprop(settledOnX A Zs c ∗ interp c) : tProp GF C) ⊢ readyX A Zs (interp c) :=
  um_interp_readyX R A Zs c

theorem clLR_tick_killX (R : IReq (ii interp)) {w : World} {P : tProp GF C} (A : Finset Atom)
    (Zs : List (Slot × C × Finset (Islands2.End C)))
    {κ : Islands2.RegXExtra.KillCap (GF := GF) (W := World) (C := C)}
    (hκ : Islands2.RegXExtra.KillOk (GF := GF) (W := World) (C := C) κ w A) :
    ClLR interp w iprop(liftI (Islands2.RegXExtra.KillR (GF := GF) (W := World) (C := C) κ) ∗
      evFin Zs ∗ readyX A Zs (tick (killT A) P)) ⊢
      |==> ClLR interp (killT A w) iprop(liftI (Islands2.RegXExtra.KillR (GF := GF) (W := World) (C := C) κ) ∗ P) := by
  refine clLR_embed.1.trans ?_
  refine (sep_mono_right ((clLR_mono (sep_mono_left evFin_evFinL.1)).trans clLR_embed.1)).trans ?_
  refine .trans ?_ (BIUpdate.mono clLR_embed.2)
  unfold ClLR
  rw [show killT A w = IWorld.kill w A.toList from rfl]
  iintro ⟨HK, HZs, %hs, %O, HR, HP⟩
  have h2 : (readyX A Zs (tick (killT A) P) : tProp GF C) w O ⊢
      iprop(⌜∀ e ∈ O, readyFX A Zs w e⌝ ∧ P (IWorld.kill w A.toList) O) := .rfl
  icases h2 $$ HP with ⟨%hK, HP⟩
  imod (Islands2.Lodger.regLR_killXS (Zs := Zs) R hκ hK) $$ [HR HZs HK] with ⟨HR, HK⟩
  · iframe
  imodintro
  iframe HK
  isplitl []
  · ipureintro; exact supp_kill A hs
  · iexists O; iframe

theorem inertX_of_reg {w : World} {s : Slot} {c p : C} :
    (iprop(∃ a : C × List (Slot × C × Finset (Islands2.End C)) × List Atom,
      liftI iprop(⌜Codes.unf (W := World) (finOf a.2.1) (· ∈ a.2.2) c a.1 ∧ (∀ m ∈ a.2.2, IWorld.dead w m) ∧
        ∀ v, IWorld.le w v → Codes.settles v a.1 ∧ Codes.le v a.1 p⌝ ∧ evFinL (GF := GF) (W := World) a.2.1)) :
      tProp GF C) w ⊢ (inertX s c p : tProp GF C) w :=
  (Pw.exists_at (Φ := fun a : C × List (Slot × C × Finset (Islands2.End C)) × List Atom =>
    (liftI iprop(⌜Codes.unf (W := World) (finOf a.2.1) (· ∈ a.2.2) c a.1 ∧ (∀ m ∈ a.2.2, IWorld.dead w m) ∧
        ∀ v, IWorld.le w v → Codes.settles v a.1 ∧ Codes.le v a.1 p⌝ ∧ evFinL (GF := GF) (W := World) a.2.1) :
      tProp GF C))).1.trans <| exists_elim fun a =>
    (Graded.embed_and.1.trans (and_mono_left Graded.embed_pure)).trans <| pure_elim_left fun ⟨hu, hD, hS⟩ =>
      (sep_emp.2.trans (sep_mono_right (sep_emp.2.trans (sep_mono (now_intro_at (w := w) hD)
        (fact_intro_at (w := w) (φ := fun v => Codes.settles v a.1 ∧ (IWorld.dead v s.atom → Codes.le v a.1 p))
          fun v hv => ⟨(hS v hv).1, fun _ => (hS v hv).2⟩))))).trans ((inertX_of hu) w)

theorem umLR_own_inertX {s : Slot} {c p : C} :
    (iprop(dead s.atom ∗ KeyO s c p) : tProp GF C) ⊢ updOf (UMLR interp) iprop(inertX s c p ∗ Key s .edit c p) :=
  fun w => now_sep_elim (ν := fun x => s.atom ∈ x.dead) fun hd =>
    (Islands2.Lodger.own_dead_lawLRXS (ii interp) (w := w) hd).trans <| (UpdG_mono <| tok_lvl_out.trans <|
      (sep_mono_right inertX_of_reg).trans <| (sep_mono_left
        (Islands2.Lodger.retag_lawLRS (ii interp) (w := w) (m₀ := .own) (m := .edit) (by decide) trivial
          (.inr ⟨rfl, rfl⟩))).trans <|
          UpdG_frame_r.trans (UpdG_mono sep_comm.1)).trans UpdG_trans

end BorrowCheck.BL.IslandsI
