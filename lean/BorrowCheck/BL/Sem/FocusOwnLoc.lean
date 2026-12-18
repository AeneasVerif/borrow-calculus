module

public import BorrowCheck.BL.Sem.FocusReadLoc

@[expose] public noncomputable section

/-! L4, located: the read at a place owned at a level, beside a way back quiet at a guard below it. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI] [IslandsSeatLive GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

theorem ownG_read {w : World} {S : Mem.St GF} {φ : Loc → Prop} {g : Option ℚ} {l : ℚ} {τ : Share CAtom K B}
    {ℓ : Loc} {W R : T} (hx : ¬ φ ℓ) (hg : ∀ l₀, g = some l₀ → l₀ ≤ l) (hR : NoBusy R) :
    ClI w iprop(ownG l τ ℓ ∗ quietBy φ g W ∗ R) ∗ Mem.state S ⊢
      |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClI w iprop(ownG l τ ℓ ∗ W ∗ R) ∗ Mem.state S) := by
  have h1 : iprop(ownG l τ ℓ ∗ quietBy φ g W ∗ R) ⊢@{T} ∃ σ : Share CAtom K B,
      ⌜Islands2.Seat.SeatCodes.celled ((σ, ℓ) : LCode Loc K B) ∧ Islands2.Seat.SeatCodes.seat ((σ, ℓ) : LCode Loc K B) = ℓ⌝ ∧
      iprop(SeatR l σ ℓ ∗ quietBy φ g W ∗ (SatF (σ, ℓ) (τ, ℓ) ∗ R)) := by
    unfold ownG GuardR GuardC
    iintro ⟨⟨%σ, Hle, %hc, HS⟩, HW, HR⟩
    iexists σ
    isplit
    · ipureintro; exact hc
    iframe HS HW HR
    iexact Hle
  iintro ⟨Hc, HS⟩
  ihave Hc := IslandsG.cl_mono (interp := interpI) h1 $$ Hc
  ihave ⟨%σ, Hc⟩ := IslandsI.cl_exists (interp := interpI) $$ Hc
  ihave ⟨%hc, Hc⟩ := cl_pure_outI $$ Hc
  imod (focus_read (σ := σ) (R := iprop(SatF (σ, ℓ) (τ, ℓ) ∗ R)) hx hg (noBusy_sep noBusy_affine hR)) $$ [Hc HS]
    with ⟨%hr, Hc, HS⟩
  · iframe
  imodintro
  iframe HS
  isplit
  · ipureintro; exact hr
  iapply (IslandsG.cl_mono (interp := interpI) ?_) $$ Hc
  unfold ownG GuardR GuardC
  iintro ⟨HS, HW, Hle, HR⟩
  iframe HW HR
  iexists σ
  iframe Hle
  isplit
  · ipureintro; exact hc
  iexact HS

end BorrowCheck.BL.RawI
