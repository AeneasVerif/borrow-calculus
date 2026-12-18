module

public import BorrowCheck.BL.Sem.SeenI
public import BorrowCheck.BL.Sem.ShrReadsRLoc

@[expose] public noncomputable section

/-! L4, located: the reader's API law with a world — the place of a live shared reference is read. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
 
  [IslandsFin GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

/-- The place of a live shared reference is read, the frame holding no busy end. -/
theorem shr_readsI [IslandsIdx GF (LCode Loc K B) interpI] {w : World} {S : Mem.St GF} {U : Share CAtom K B}
    {a : Atom} {ℓ : Loc} {R : T} (hR : NoBusy R) :
    ClI w iprop(RdI ∗ (alive a ∗ shrI U a ℓ) ∗ R) ∗ Mem.state S ⊢
      |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClI w iprop(RdI ∗ (alive a ∗ shrI U a ℓ) ∗ R) ∗ Mem.state S) := by
  rw [ResCore.RdrSwitch.hR (GF := GF) (Val := Val) (interp := interpI)]; exact ResCore.shr_readsR hR

end BorrowCheck.BL.RawI
