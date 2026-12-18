module

public import BorrowCheck.BL.Sem.RawI

@[expose] public noncomputable section

/-! L4, located: COLLECT. The owner's evidence `Ro` turns the exact content of an island, held at its certified
    footprint, into a protocol of certified pulls (`Opens`) whose answer is the resolution. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent

/-! ## Footprints -/

theorem atFp_only {f : Finset (EndC Loc K B)} {P : T} : atFp f P ⊢@{T} only (fun _ i => i ∈ f) P := fun _ _ =>
  pure_elim_left fun hg => by subst hg; exact and_intro (pure_intro fun _ h => h) .rfl

theorem onlyE_elim {φ : World → EndC Loc K B → Prop} {P : T} : only φ P ⊢@{T} P := only_elim

/-! ## COLLECT -/

end BorrowCheck.BL.RawI
