module

public import BorrowCheck.BL.Logic.ModelLdTLC
public import BorrowCheck.BL.Logic.ModelLdBrk

@[expose] public noncomputable section

/-! L3: I-5 `fz_open`, I-6 `isl_open`, I-9 `fz_cur`, I-1 `fz_rootK` and I-14 `pull` (the `SatF` form) over the
    lodger's registry, at the statements of the fields (the codes of `IdxCodes` are the lodger's: `idxCodesLR`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono UpdG_frame_r UpdG_trans LvlM FinM regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws CapE FzRN FzRoot)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRO : Islands2.RegX GF World C := regXSeat

/-- The codes the indexed laws name, in the lodger's model: its `same`, its unfolding without read nodes, its `reqE`. -/
@[instance_reducible] def idxCodesLR : IdxCodes C := ⟨Liens.same (W := World), Liens.unfSC, Liens.reqE (W := World)⟩

variable {interp : C → tProp GF C}

/-- I-6 `isl_open`. -/
theorem idxLR_isl_open {n : Nat} {t : Slot} {u : Finset Atom} {c : C} {f : Finset (Islands2.End C)} :
    (iprop(RdILR n ∗ aliveD u ∗ FzNLR (GF := GF) n t u c f) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(stripAt f (interp c) ∗
        (stripAt f (interp c) -∗ updOf (UMLR interp) (RdILR (GF := GF) (C := C) n))) := by
  refine fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => ∀ b ∈ u, b ∉ x.dead) fun hu => ?_
  refine (sep_mono_right Pw.exists_at.1).trans (sep_exists_left.1.trans (exists_elim fun d => ?_))
  refine sep_assoc.2.trans (sep_comm.1.trans ?_)
  refine fact_sep_elim (φ := fun x => (∀ b ∈ u, b ∉ x.dead) → ∀ b ∈ d, b ∉ x.dead) fun hc => ?_
  exact Graded.embed_sep.2.trans (Islands2.Lodger.isl_open_lawLR (interp := ii interp) (hc w le_rfl hu))

theorem now_fact_of {w : World} {φ : World → Prop} (h : ∀ v, w ≤ v → φ v) :
    now (· = w) ⊢@{tProp GF C} fact φ :=
  (now_mono (ν := (· = w)) (μ := fun x => ∀ v, x ≤ v → φ v) fun _ e => e ▸ h).trans <|
    (fact_of_stable fun _ _ hv h v hv' => h v (le_trans hv hv')).trans (fact_mono fun x h => h x le_rfl)

section Cur

attribute [local instance] idxCodesLR

theorem fz_cur_out {w : World} {n : Nat} {r : Slot} {q c Q C' : C} {f' : Finset (Islands2.End C)}
    {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} (hDs : ∀ a ∈ Ds, a ∈ w.dead)
    (hU : ∀ v, w ≤ v → IdxCodes.unfSC v (finOf Zs) (· ∈ Ds) q Q ∧ IdxCodes.unfSC v (finOf Zs) (· ∈ Ds) c C')
    (hreq : IdxCodes.reqE Q C') :
    (iprop(now (· = w) ∗ liftI (FzRoot (GF := GF) n r c f') ∗ evFin Zs) : tProp GF C) ⊢
      iprop(∃ (c : C) (f' : Finset (Islands2.End C)) (Zs : List (Slot × C × Finset (Islands2.End C)))
        (Ds : List Atom) (Q C' : C), ⌜IdxCodes.reqE Q C'⌝ ∧ (liftI (FzRoot (GF := GF) n r c f') ∗ evLog Zs Ds ∗
        fact (fun w => IdxCodes.unfSC w (finOf Zs) (· ∈ Ds) q Q ∧ IdxCodes.unfSC w (finOf Zs) (· ∈ Ds) c C'))) := by
  have hD := now_eq_deaths (GF := GF) (C := C) hDs
  have hF := now_fact_of (GF := GF) (C := C) hU
  iintro ⟨#Hw, HR, HZ⟩
  iexists c, f', Zs, Ds, Q, C'
  isplit
  · ipureintro; exact hreq
  iframe HR
  isplitl [HZ]
  · unfold evLog
    iframe HZ
    iapply hD; iexact Hw
  · iapply hF; iexact Hw

variable [Islands2.Lodger.LienSameUnf World C] [Islands2.Lodger.LienUnfLaws World C]

/-- I-9 `fz_cur`. -/
theorem idxLR_fz_cur {n m : Nat} {K : CpLR C} {r : Slot} {q : C} {f : Finset (Islands2.End C)}
    (hK : capEpLR K = n) (hr : r ∉ capStkLR K) :
    (iprop(capTokLR K ∗ alive r.atom ∗ liftI (FzRoot (GF := GF) m r q f)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(capTokLR K ∗ ∃ (c : C) (f' : Finset (Islands2.End C))
        (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom) (Q C' : C),
        ⌜IdxCodes.reqE Q C'⌝ ∧ (liftI (FzRoot (GF := GF) n r c f') ∗ evLog Zs Ds ∗
        fact (fun w => IdxCodes.unfSC w (finOf Zs) (· ∈ Ds) q Q ∧ IdxCodes.unfSC w (finOf Zs) (· ∈ Ds) c C'))) := by
  subst hK
  refine fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => r.atom ∉ x.dead) fun ha =>
    (capLR_step (Islands2.Lodger.fz_cur_factLR (interp := ii interp) (capKx_le K) ha
      (by rw [capStk_eq]; exact hr))).trans (UpdG_mono (sep_mono_right ?_))
  refine Graded.embed_exists.1.trans <| exists_elim fun c => Graded.embed_exists.1.trans <| exists_elim fun f' =>
    Graded.embed_exists.1.trans <| exists_elim fun Zs => Graded.embed_exists.1.trans <| exists_elim fun Ds =>
    Graded.embed_exists.1.trans <| exists_elim fun Q => Graded.embed_exists.1.trans <| exists_elim fun C' => ?_
  refine (Graded.embed_mono (sep_assoc.2.trans sep_comm.1)).trans <| embed_pure_sep.trans <|
    pure_elim_left fun ⟨hDs, hU, hreq⟩ => ?_
  refine Graded.embed_sep.1.trans <| (sep_mono_right (Pw.entails_iff.mp liftI_bigSepLF w)).trans <|
    emp_sep.2.trans <| (sep_mono_left (now_intro_at (ν := (· = w)) rfl)).trans ?_
  exact Pw.entails_iff.mp (fz_cur_out (GF := GF) (n := capEpLR K) (r := r) (q := q) hDs hU hreq) w

end Cur

end BorrowCheck.BL.IslandsI
