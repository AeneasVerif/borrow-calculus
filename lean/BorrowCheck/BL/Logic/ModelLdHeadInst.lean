module

public import BorrowCheck.BL.Logic.ModelLdHead
public import BorrowCheck.BL.Logic.ModelLdInst
public import BorrowCheck.BL.Logic.IslandsIdxHead

@[expose] public noncomputable section

/-! L3: I-18 lifted to timed propositions over the lodger's registry, at the reader's head (`atHead`, the seats'
    `headSucc_wf`) and at the structural head (`headE`, `headSuccE_wf`); the instances of `IslandsIdxHead` and
    `IslandsIdxHeadX` beside `islandsIdxModelLR`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld)
open Islands2 (Codes Laws RegG IReq UpdG_mono FinM regXSeat HeadCodes HeadNormalR SeatHeadCodes)
open Islands2.Lodger (RegLG Liens LienLaws FzRN SuccA LinkA NormA fz_chase_lawLR)
open Islands2.Seat (SeatCodes InvSeat2)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLdHI : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

theorem liftI_bigSepLN {n : Nat} {L : List (Slot × C × Finset (Islands2.End C))} {d : Finset Atom} :
    liftI ([∗list] z ∈ L, FzRN (GF := GF) n z.1 d z.2.1 z.2.2) ⊢@{tProp GF C}
      [∗list] z ∈ L, liftI (FzRN (GF := GF) n z.1 d z.2.1 z.2.2) := by
  induction L with
  | nil => exact .rfl
  | cons z L ih => exact liftI_sep.1.trans (sep_mono_right ih)

variable (GF) in
/-- What the chase at the head `A` gives, for one chain. -/
def ChaseResN (A : World → C → Islands2.End C → Prop) (n : Nat) (t : Slot) (d : Finset Atom) (c : C)
    (f : Finset (Islands2.End C)) (L Zs : List (Slot × C × Finset (Islands2.End C))) : tProp GF C :=
  iprop(⌜L.head? = some (t, c, f)⌝ ∧
    (now (fun w => List.IsChain (LinkA (A w) (finOf Zs) w) L ∧ ∀ z, L.getLast? = some z → NormA (A w) w z.2.1 z.2.2) ∗
      evFin (GF := GF) Zs ∗ [∗list] z ∈ L, liftI (FzRN (GF := GF) n z.1 d z.2.1 z.2.2)))

set_option maxHeartbeats 800000 in
/-- I-18 at a head `A` whose successors the seats make well founded. -/
theorem idxLR_fz_chase (A : World → C → Islands2.End C → Prop)
    (hA : ∀ (lvl : Slot → ℚ) (st : Islands2.St World C), InvSeat2 lvl st → WellFounded (SuccA (A st.w) st))
    {n : Nat} {K : CpLR C} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (Islands2.End C)} (hK : capEpLR K = n) :
    (iprop(capTokLR K ∗ aliveD d ∗ liftI (FzRN (GF := GF) n t d c f)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(capTokLR K ∗ ∃ (L Zs : List (Slot × C × Finset (Islands2.End C))),
        ChaseResN GF A n t d c f L Zs) := by
  subst hK
  refine fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => ∀ b ∈ d, b ∉ x.dead) fun hd =>
    (capLR_step (fz_chase_lawLR (ii interp) A hA (capKx_le K) hd)).trans (UpdG_mono (sep_mono_right ?_))
  refine Graded.embed_exists.1.trans <| exists_elim fun L => Graded.embed_exists.1.trans <| exists_elim fun Zs =>
    (Graded.embed_and.1.trans (and_mono_left Graded.embed_pure)).trans <| pure_elim_left fun ⟨hh, hch, hl⟩ =>
      ex2_at (Φ := ChaseResN GF A (capEpLR K) t d c f) L Zs ?_
  unfold ChaseResN
  exact and_intro (pure_intro hh) (emp_sep.2.trans (sep_mono
    (now_intro_at (ν := fun w => List.IsChain (LinkA (A w) (finOf Zs) w) L ∧
      ∀ z, L.getLast? = some z → NormA (A w) w z.2.1 z.2.2) ⟨hch, hl⟩)
    (Graded.embed_sep.1.trans (sep_mono (Pw.entails_iff.mp liftI_bigSepLF w)
      (Pw.entails_iff.mp liftI_bigSepLN w)))))

theorem succA_atHead_wf [HeadCodes World C] [SeatHeadCodes World C] (lvl : Slot → ℚ) (st : Islands2.St World C)
    (hI : InvSeat2 lvl st) : WellFounded (SuccA (HeadCodes.atHead st.w) st) :=
  Islands2.headSucc_wf hI

variable [SeatReads GF C X interp] [Islands2.StoreBindReq GF World C (ii interp)] (R : IReq (ii interp)) (hU : HeadReq interp)

theorem islandsIdxHeadModelLR [HeadCodes World C] [SeatHeadCodes World C] :
    letI := islandsModelLR R hU
    letI := islandsIdxTok0LR (GF := GF) (C := C)
    letI := islandsIdxTokLR R hU
    IslandsIdxHead GF C interp := by
  let := islandsModelLR R hU
  let := islandsIdxTok0LR (GF := GF) (C := C)
  let := islandsIdxTokLR R hU
  refine ⟨fun {n K t d c f} hK => ?_⟩
  cases K with
  | wr a S => exact idxLR_fz_chase (K := .wr a S) (fun w => HeadCodes.atHead w) succA_atHead_wf hK.1
  | rdI a => exact idxLR_fz_chase (K := .rdI a) (fun w => HeadCodes.atHead w) succA_atHead_wf hK.1
  | tk θ => exact idxLR_fz_chase (K := .tk θ) (fun w => HeadCodes.atHead w) succA_atHead_wf hK.1

end BorrowCheck.BL.IslandsI
