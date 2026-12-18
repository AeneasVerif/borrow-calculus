module

public import BorrowCheck.BL.Logic.ModelLdTLP
public import BorrowCheck.BL.Logic.ModelLdOwnLive

@[expose] public noncomputable section

/-! L3: the seat-liveness laws over the lodger's registry, through the sealed state `ClLR` and `quietAbove`:
    `seat_live_claim` / `seat_live_show` (`IslandsSeatLive`; `seat_live_view` vacuous, `View` is `False`) and I-17
    `seat_live_fz` (`IslandsIdx`, under a capability). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws RegG LvlM regXSeat)
open Islands2.Lodger (RegLR RegLG Liens LienLaws CapE FzRN)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat)

variable {GF : BundledGFunctors} {C X : Type} [DecidableEq C] [Codes World C] [Laws World C] [RegG GF World C]
  [Islands2.RegXExtra GF World C] [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]
  [RegLG GF C] [Liens World C] [LienLaws World C] {interp : C → tProp GF C} [IslandsI.SeatReads GF C X interp]

local instance regXSeatLRL : Islands2.RegX GF World C := regXSeat

/-- The sealed state reduces a seat-liveness law to the registry's, at the ends it holds. -/
theorem clLR_live {w : World} {P : tProp GF C} {l : ℚ} {x : X} {s : Slot} {p' : C}
    {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} {A : Finset (Islands2.End C) → IProp GF}
    (hA : ∀ O, P w O ⊢ A O)
    (hcore : ∀ O, iprop(RegLR (ii interp) w O ∗ A O ∗ QuietB (GF := GF) l x O ∗
      SeatReads.stateR (interp := interp) S ∗ LvlM (GF := GF) s l p') ⊢
      ⌜SeatReads.readsAt (interp := interp) S x⌝) :
    iprop(ClLR interp w (quietAbove l x P) ∗ SeatReads.stateR (interp := interp) S ∗
      IslandsTok.LvlR (GF := GF) (C := C) s l p') ⊢ ⌜SeatReads.readsAt (interp := interp) S x⌝ := by
  unfold ClLR
  iintro ⟨⟨%hs, %O, HR, HQ⟩, HS, HL⟩
  have hq : (quietAbove l x P : tProp GF C) w O ⊢ iprop(P w O ∗ QuietB (GF := GF) l x O) := .rfl
  icases hq $$ HQ with ⟨HP, HQ⟩
  ihave HA := hA O $$ HP
  have hl : IslandsTok.LvlR (GF := GF) (C := C) s l p' ⊢ LvlM (GF := GF) s l p' := .rfl
  ihave HL := hl $$ HL
  iapply hcore O
  iframe

theorem seatLR_live_claim {w : World} {s : Slot} {p p' : C} {l : ℚ} {P : tProp GF C}
    {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} :
    ClLR interp w (quietAbove l (seat p) iprop(Claim s p ∗ P)) ∗ SeatReads.stateR (interp := interp) S ∗
      IslandsTok.LvlR (GF := GF) (C := C) s l p' ⊢
      |==> (⌜SeatReads.readsAt (interp := interp) S (seat p)⌝ ∗
        ClLR interp w (quietAbove l (seat p) iprop(Claim s p ∗ P)) ∗ SeatReads.stateR (interp := interp) S) :=
  live_out (clLR_live (A := fun O => iprop(⌜Islands2.End.claim s p ∈ O⌝)) (fun _ => tokT_mem)
    fun _ => seat_live_claimLR)

theorem seatLR_live_show {w : World} {s : Slot} {c p p' : C} {l : ℚ} {P : tProp GF C}
    {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} :
    ClLR interp w (quietAbove l (seat c) iprop(Key s .show c p ∗ P)) ∗ SeatReads.stateR (interp := interp) S ∗
      IslandsTok.LvlR (GF := GF) (C := C) s l p' ⊢
      |==> (⌜SeatReads.readsAt (interp := interp) S (seat c)⌝ ∗
        ClLR interp w (quietAbove l (seat c) iprop(Key s .show c p ∗ P)) ∗ SeatReads.stateR (interp := interp) S) :=
  live_out (clLR_live (A := fun O => iprop(⌜Islands2.End.show s c ∈ O⌝)) (fun _ => tokT_mem (e := .show s c))
    fun _ => seat_live_showLR)

theorem fzcap_at {w : World} {K : CpLR C} {n : Nat} {t : Slot} {d : Finset Atom} {c : C}
    {f : Finset (Islands2.End C)} {g : Finset (Islands2.End C)} :
    (iprop(capTokLR K ∗ liftI (FzRN (GF := GF) n t d c f) ∗ aliveD d) : tProp GF C) w g ⊢
      iprop(⌜∀ b ∈ d, b ∉ w.dead⌝ ∧
        (CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K) ∗ FzRN (GF := GF) n t d c f)) := by
  have E : (iprop(capTokLR K ∗ liftI (FzRN (GF := GF) n t d c f) ∗ aliveD d) : tProp GF C) w ⊢
      (iprop(⌜∀ b ∈ d, b ∉ w.dead⌝ ∧ (Graded.embed iprop(CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K) ∗
        FzRN (GF := GF) n t d c f) ∗ True)) : LP GF C) :=
    (sep_mono_right sep_comm.1).trans <| sep_left_comm.1.trans <|
      now_sep_elim (ν := fun x => ∀ b ∈ d, b ∉ x.dead) fun hd => and_intro (pure_intro hd) <|
        (sep_mono_left (capTok_split K w).1).trans <| sep_right_comm.1.trans <|
          sep_mono Graded.embed_sep.2 true_intro
  exact (Graded.entails_iff.mp E g).trans <| and_mono_right <|
    Graded.sep_elim_at fun _ _ _ _ => sep_elim_left.trans and_elim_r

/-- I-17 `seat_live_fz`. -/
theorem idxLR_seat_live_fz {n : Nat} {K : CpLR C} {w : World} {t : Slot} {d : Finset Atom} {c p' : C}
    {f : Finset (Islands2.End C)} {l : ℚ} {P : tProp GF C} {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)}
    (hK : capEpLR K = n) :
    ClLR interp w (quietAbove l (seat c)
        iprop((capTokLR K ∗ liftI (FzRN (GF := GF) n t d c f) ∗ aliveD d) ∗ P)) ∗
      SeatReads.stateR (interp := interp) S ∗ IslandsTok.LvlR (GF := GF) (C := C) t l p' ⊢
      |==> (⌜SeatReads.readsAt (interp := interp) S (seat c)⌝ ∗
        ClLR interp w (quietAbove l (seat c)
          iprop((capTokLR K ∗ liftI (FzRN (GF := GF) n t d c f) ∗ aliveD d) ∗ P)) ∗
        SeatReads.stateR (interp := interp) S) := by
  subst hK
  refine live_out (clLR_live (A := fun _ => iprop(⌜∀ b ∈ d, b ∉ w.dead⌝ ∧
      (CapE (GF := GF) (C := C) (capKx K) (capEpLR K) (capSE K) ∗ FzRN (GF := GF) (capEpLR K) t d c f)))
    (fun _ => Graded.sep_elim_at fun _ _ _ _ => sep_elim_left.trans fzcap_at) fun O => ?_)
  iintro ⟨HR, ⟨%hl, HA⟩, HQ, HS, HL⟩
  iapply (seat_live_fzLR (interp := interp) (O := O) (capKx_le K) hl)
  iframe

end BorrowCheck.BL.IslandsI
