module

public import BorrowCheck.BL.Logic.ModelLdInst
public import BorrowCheck.BL.Logic.ModelLdOwnX
public import BorrowCheck.BL.Logic.IslandsIdxDead

@[expose] public noncomputable section

/-! L3: `fz_keyInert` of `IslandsIdxDead` over the lodger's registry: an own key end of a current certificate on a
    dead atom agrees with the table (`key_agree`), whose `ownDead` gives the unfolding through the whole log. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le settles)
open Seat (LiveD)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] (interp : C → W → LPropI GF C)

theorem fz_keyOwn_lawLR {w : W} {kx n : Nat} {S : List Slot} {s t : Slot} {d : Finset Atom} {c k p : C}
    {f : Finset (End C)} (hk : kx ≤ 1) (he : End.key t .own k p ∈ f) (hdd : dead w t.atom) (hl : LiveD d w) :
    (embed iprop(CapE (GF := GF) (C := C) kx n S ∗ FzRN (GF := GF) n s d c f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(CapE (GF := GF) (C := C) kx n S ∗
        ∃ a : C × List (Slot × C × Finset (End C)) × List Atom,
          ⌜Codes.unf (W := W) (IslandsI.finOf a.2.1) (· ∈ a.2.2) k a.1 ∧ (∀ m ∈ a.2.2, dead w m) ∧
            ∀ v, IWorld.le w v → settles v a.1 ∧ le v a.1 p⌝ ∧ evFinL (GF := GF) (W := W) a.2.1)) :=
  updLR_embed interp fun _ => regLR_ghostC interp hk fun ls Z J hw _ hL hI hF hep _ => by
    subst hw hep
    iintro HZ HJ #Hs
    icases ct_lookup $$ HZ Hs with ⟨%hm, HZ⟩
    obtain ⟨fl, hm⟩ := hm
    have hz : ls.Cur ⟨ls.ep, s, d, c, f, fl⟩ := ⟨by rw [hI]; exact hm, rfl, hl⟩
    obtain ⟨i, hi, hkd, hke, -⟩ := hL.base.inv.part.key_agree t .own k p (hL.inFp hz he)
    have hk' : i.kind = .key .own ∧ i.code = k ∧ i.prom = p := by
      unfold Isl.keyEnd at hke
      rcases hkk : i.kind with (_ | _ | _) | _ <;> rw [hkk] at hke <;> simp_all
    obtain ⟨hk0, rfl, rfl⟩ := hk'
    obtain ⟨R, hR, hset⟩ := hL.base.inv.part.ownDead t i hi hk0 hkd hdd
    obtain ⟨Ds, hDs, hR'⟩ := Laws.unf_fin hR
    imod (fin_all (GF := GF) (W := W) (J := J)) $$ HJ with ⟨%J2, %Zs, %hJ2, HJ, HL⟩
    obtain ⟨hJ2, hZs⟩ := hJ2
    have hmono : ∀ t c', ls.Lg t c' → IslandsI.finOf Zs t c' := fun t c' ⟨f, hf⟩ => ⟨f, (hZs _).2 (hF ▸ hf)⟩
    imodintro
    iexists ls.I, ls.F, Z, J2
    iframe HZ HJ
    isplitl []
    · ipureintro; exact ⟨hL, hI, by rw [hJ2, hF]⟩
    · iexists (R, Zs, Ds)
      isplit
      · ipureintro; exact ⟨Laws.unf_mono hmono (fun _ h => h) hR', hDs, hset⟩
      · unfold evFinL; iexact HL

end Lodger

end BorrowCheck.BL.Islands2

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws RegG IReq UpdG_mono regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws FzRN)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRDead : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

theorem idxLR_fz_keyInert {n : Nat} {K : CpLR C} {s t : Slot} {d : Finset Atom} {c k p : C}
    {f : Finset (Islands2.End C)} (he : Islands2.End.key t .own k p ∈ f) (hK : capEpLR K = n) :
    (iprop(capTokLR K ∗ dead t.atom ∗ aliveD d ∗ liftI (FzRN (GF := GF) n s d c f)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(capTokLR K ∗ inertX t k p) := by
  subst hK
  exact fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => t.atom ∈ x.dead) fun hdd =>
    sep_left_comm.1.trans <| now_sep_elim (ν := fun x => ∀ b ∈ d, b ∉ x.dead) fun hd =>
      (capLR_step (Islands2.Lodger.fz_keyOwn_lawLR (ii interp) (capKx_le K) he hdd hd)).trans
        (UpdG_mono (sep_mono_right ((Pw.entails_iff.mp liftI_exists.1 w).trans inertX_of_reg)))

variable [SeatReads GF C X interp] [Islands2.StoreBindReq GF World C (ii interp)] (R : IReq (ii interp)) (hU : HeadReq interp)

theorem islandsIdxDeadModelLR :
    letI := islandsModelLR R hU
    letI := islandsIdxTok0LR (GF := GF) (C := C)
    letI := islandsIdxTokLR R hU
    IslandsIdxDead GF C interp := by
  let := islandsModelLR R hU
  let := islandsIdxTok0LR (GF := GF) (C := C)
  let := islandsIdxTokLR R hU
  exact ⟨by
    intro n K s t d c k p f he hK
    cases K with
    | wr a S => exact idxLR_fz_keyInert (K := .wr a S) he hK
    | rdI a => exact idxLR_fz_keyInert (K := .rdI a) he hK
    | tk θ => exact idxLR_fz_keyInert (K := .tk θ) he hK⟩

end BorrowCheck.BL.IslandsI
