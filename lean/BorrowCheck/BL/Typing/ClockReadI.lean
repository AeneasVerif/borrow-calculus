module

public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Sem.FocusOwnLoc
public import BorrowCheck.BL.Sem.CellLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L5: the read at a focus owned at a level, through the clock. -/

namespace BorrowCheck.BL.Clock

variable [Adts]

open Iris Iris.BI Timed RawI IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI] [IslandsSeatLive GF (LCode Loc K B) interpI]
  {ι : Interp CAtom} {F : Iface} {Γ : BC.LftCtx}

local notation "T" => tProp GF (LCode Loc K B)

theorem rdI_noBusy : NoBusy (RdI (GF := GF) (Loc := Loc) (K := K) (B := B)) := by
  unfold RdI; exact noBusy_exists fun n => IslandsIdxTok0.rdI_nobusy n

theorem clG_ownG_read {S : Mem.St GF} {φ : Loc → Prop} {g : Option ℚ} {l : ℚ} {τ : Share CAtom K B} {ℓ : Loc}
    {W R : T} (hx : ¬ φ ℓ) (hg : ∀ l₀, g = some l₀ → l₀ ≤ l) (hR : NoBusy R) :
    ClG (interpR := interpI) ι F Γ iprop(ownG l τ ℓ ∗ quietBy φ g W ∗ R) ∗ Mem.state S ⊢
      |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClG (interpR := interpI) ι F Γ iprop(ownG l τ ℓ ∗ W ∗ R) ∗ Mem.state S) := by
  have h1 : iprop(RdI ∗ ownG l τ ℓ ∗ quietBy φ g W ∗ R) ⊢@{T} iprop(ownG l τ ℓ ∗ quietBy φ g W ∗ (RdI ∗ R)) := by
    iintro ⟨HR, HO, HW, HQ⟩; iframe
  have h2 : iprop(ownG l τ ℓ ∗ W ∗ (RdI ∗ R)) ⊢@{T} iprop(RdI ∗ ownG l τ ℓ ∗ W ∗ R) := by
    iintro ⟨HO, HW, HR, HQ⟩; iframe
  unfold ClG ClGo
  iintro ⟨⟨%w, %hi, %hv, Hc⟩, HS⟩
  ihave Hc := IslandsG.cl_mono (interp := interpI) h1 $$ Hc
  imod (ownG_read (w := w) (W := W) (R := iprop(RdI ∗ R)) hx hg (noBusy_sep rdI_noBusy hR)) $$ [Hc HS]
    with ⟨%hr, Hc, HS⟩
  · iframe
  imodintro
  iframe HS
  isplit
  · ipureintro; exact hr
  iexists w, hi
  isplit
  · ipureintro; exact hv
  iapply (IslandsG.cl_mono (interp := interpI) h2); iexact Hc

end BorrowCheck.BL.Clock
