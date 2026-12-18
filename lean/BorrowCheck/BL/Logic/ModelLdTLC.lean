module

public import BorrowCheck.BL.Logic.ModelLdTLN
public import BorrowCheck.BL.Logic.ModelLdFromFz
public import BorrowCheck.BL.Logic.IslandsIdx

@[expose] public noncomputable section

/-! L3: the capabilities of the indexed laws over the lodger's registry: `capTokLR K` splits into the lodger's
    capability fragment `CapE (capKx K) (capEpLR K) (capSE K)` and the holes of a ticket; the laws of `ModelLdRdCap`
    lifted at the statements of the fields of `IslandsIdx` (I-2, I-3, I-4, I-7, `fz_fin_agree`, I-10). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono UpdG_frame_r LvlM FinM regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws CapE FzRN FzRoot)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]

/-- The capabilities of the lodger's model: the ticket is an epoch and a route. -/
abbrev CpLR (C : Type) [DecidableEq C] [Codes World C] := Cap (Nat × List (Slot × Pin World C))

def WrNLR (n : Nat) (S : List Slot) : tProp GF C := liftI (Islands2.Lodger.WrN (GF := GF) (C := C) n S)

def RdILR (n : Nat) : tProp GF C := liftI (Islands2.Lodger.RdI (GF := GF) (C := C) n)

def capTokLR : CpLR C → tProp GF C
  | .wr n S => WrNLR n S
  | .rdI n => RdILR n
  | .tk θ => TicketMLR θ

def capKx : CpLR C → Nat
  | .tk _ => 1
  | _ => 0

def capEpLR : CpLR C → Nat
  | .wr n _ => n
  | .rdI n => n
  | .tk θ => θ.1

def capStkLR : CpLR C → List Slot
  | .wr _ S => S
  | _ => []

def capSE : CpLR C → List Slot
  | .wr _ S => S
  | .rdI _ => []
  | .tk θ => θ.2.map (·.1)

def capRest : CpLR C → LP GF C
  | .tk θ => Islands2.holes (GF := GF) θ.2
  | _ => emp

theorem capKx_le (K : CpLR C) : capKx K ≤ 1 := by cases K <;> simp [capKx]

theorem capStk_eq (K : CpLR C) : Islands2.Lodger.capStk (capKx K) (capSE K) = capStkLR K := by
  cases K <;> rfl

theorem capTok_split (K : CpLR C) (w : World) :
    (capTokLR (GF := GF) K : tProp GF C) w ⊣⊢
      iprop(Graded.embed (CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K)) ∗ capRest (GF := GF) K) := by
  cases K with
  | wr n S => exact sep_emp.symm
  | rdI n => exact sep_emp.symm
  | tk θ => exact sep_comm

variable [Liens World C] [Laws World C] [Islands2.Lodger.LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRC : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

/-- A law of the registry under the capability fragment is a law under the capability. -/
theorem capLR_step {K : CpLR C} {A B : IProp GF} {w : World}
    (h : (Graded.embed iprop(CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K) ∗ A) : LP GF C) ⊢
      Islands2.Lodger.updLR (ii interp) w
        (Graded.embed iprop(CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K) ∗ B))) :
    (iprop(capTokLR K ∗ liftI A) : tProp GF C) w ⊢
      UMLR interp w ((iprop(capTokLR K ∗ liftI B) : tProp GF C) w) := by
  refine (sep_mono_left (capTok_split K w).1).trans ?_
  refine sep_right_comm.1.trans ?_
  refine (sep_mono_left (Graded.embed_sep.2.trans h)).trans ?_
  refine UpdG_frame_r.trans (UpdG_mono ?_)
  refine (sep_mono_left Graded.embed_sep.1).trans ?_
  refine sep_right_comm.1.trans ?_
  exact sep_mono_left (capTok_split K w).2

/-- I-2 `fz_show`. -/
theorem idxLR_fz_show {n : Nat} {K : CpLR C} {s t : Slot} {d : Finset Atom} {c k : C} {f : Finset (Islands2.End C)}
    (he : Islands2.End.show t k ∈ f) (hK : capEpLR K = n) :
    (iprop(capTokLR K ∗ aliveD d ∗ liftI (FzRN (GF := GF) n s d c f)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(capTokLR K ∗ ∃ ft : Finset (Islands2.End C), liftI (FzRN (GF := GF) n t d k ft)) := by
  subst hK
  exact fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => ∀ b ∈ d, b ∉ x.dead) fun hd =>
    (capLR_step (Islands2.Lodger.fz_show_lawLR (ii interp) (capKx_le K) he hd)).trans
      (UpdG_mono (sep_mono_right out_ex))

/-- I-3 `fz_key`. -/
theorem idxLR_fz_key {n : Nat} {K : CpLR C} {s t : Slot} {d : Finset Atom} {c k p : C}
    {f : Finset (Islands2.End C)} {m : Islands2.Mode} (he : Islands2.End.key t m k p ∈ f) (hK : capEpLR K = n) :
    (iprop(capTokLR K ∗ alive t.atom ∗ aliveD d ∗ liftI (FzRN (GF := GF) n s d c f)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(capTokLR K ∗
        ∃ ft : Finset (Islands2.End C), liftI (FzRN (GF := GF) n t (insert t.atom d) k ft)) := by
  subst hK
  exact fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => t.atom ∉ x.dead) fun ha =>
    sep_left_comm.1.trans <| now_sep_elim (ν := fun x => ∀ b ∈ d, b ∉ x.dead) fun hd =>
      (capLR_step (Islands2.Lodger.fz_key_lawLR (ii interp) (capKx_le K) he (fun b hb => by
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact ha
        · exact hd b hb))).trans
      (UpdG_mono (sep_mono_right out_ex))

/-- I-4 `fz_claimS`. -/
theorem idxLR_fz_claimS {n : Nat} {K : CpLR C} {s t : Slot} {d : Finset Atom} {c p : C}
    {f : Finset (Islands2.End C)} (he : Islands2.End.claim t p ∈ f) (hK : capEpLR K = n) :
    (iprop(capTokLR K ∗ dead t.atom ∗ aliveD d ∗ liftI (FzRN (GF := GF) n s d c f)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(capTokLR K ∗ ∃ (ct : C) (ft : Finset (Islands2.End C)),
        SatF ct p ∗ liftI (IslandsTok.FinR t ct ft) ∗ liftI (FzRN (GF := GF) n t d ct ft)) := by
  subst hK
  refine fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => t.atom ∈ x.dead) fun hdd =>
    sep_left_comm.1.trans <| now_sep_elim (ν := fun x => ∀ b ∈ d, b ∉ x.dead) fun hd =>
      (capLR_step (Islands2.Lodger.fz_claim_lawLR (ii interp) (capKx_le K) he hdd hd)).trans
        (UpdG_mono (sep_mono_right ?_))
  refine Graded.embed_exists.1.trans <| exists_elim fun ct => Graded.embed_exists.1.trans <| exists_elim fun ft =>
    Graded.embed_exists.1.trans <| exists_elim fun R => Graded.embed_exists.1.trans <| exists_elim fun Zs =>
    Graded.embed_exists.1.trans <| exists_elim fun Ds =>
      embed_pure_sep.trans <| pure_elim_left fun ⟨hR, hle, hDs⟩ =>
        ex2_at (Φ := fun ct ft => iprop(SatF ct p ∗ liftI (IslandsTok.FinR t ct ft) ∗
          liftI (FzRN (GF := GF) (capEpLR K) t d ct ft))) ct ft <|
          Graded.embed_sep.1.trans <| sep_mono
            ((Pw.entails_iff.mp liftI_bigSepLF w).trans <| emp_sep.2.trans <|
              (sep_mono_left (now_intro_at (ν := (· = w)) rfl)).trans
                (Pw.entails_iff.mp (satF_of_at (GF := GF) (C := C) hR hle hDs) w))
            Graded.embed_sep.1

/-- The certificate of a deadline covered by `u` (`FzN` of the interface). -/
def FzNLR (n : Nat) (t : Slot) (u : Finset Atom) (c : C) (f : Finset (Islands2.End C)) : tProp GF C :=
  iprop(∃ d : Finset Atom, liftI (FzRN (GF := GF) n t d c f) ∗ coversF u d)

/-- I-10 `fin_fz`. -/
theorem idxLR_fin_fz {n : Nat} {K : CpLR C} {t : Slot} {d : Finset Atom} {c : C} {f : Finset (Islands2.End C)}
    (hK : capEpLR K = n) :
    (iprop(capTokLR K ∗ dead t.atom ∗ aliveD d ∗ liftI (FzRN (GF := GF) n t d c f)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(capTokLR K ∗ liftI (IslandsTok.FinR t c f)) := by
  subst hK
  exact fun w => sep_left_comm.1.trans <| now_sep_elim (ν := fun x => t.atom ∈ x.dead) fun hdd =>
    sep_left_comm.1.trans <| now_sep_elim (ν := fun x => ∀ b ∈ d, b ∉ x.dead) fun hd =>
      capLR_step (Islands2.Lodger.fin_fz_lawLR (ii interp) (capKx_le K) hdd hd)

end BorrowCheck.BL.IslandsI
