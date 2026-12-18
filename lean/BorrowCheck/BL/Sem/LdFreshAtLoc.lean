module

public import BorrowCheck.BL.Sem.LdWalkPLoc
public import BorrowCheck.BL.Sem.LdFreshLinkLoc
public import BorrowCheck.BL.Sem.SeenIRLoc
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Sem.HeadCodesLoc
public import BorrowCheck.BL.Logic.IslandsIdxHead

@[expose] public noncomputable section

set_option linter.concreteInstances false

/-! L4, located: the resource walk at BC's place (`ld5c`, (1) assembled). From BC's place derivation at
    `noDerefShr` and its write, at the world in hand: the owner's raw form moves to a walked code below the written
    type at every later world, and the base content is shared at BC's atom. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

variable [Adts]

open Iris Iris.BI Timed IslandsI
open ResCore
open BorrowCheck.BC FromBC

variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val BC.Shape]
  [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)] [IslandsExTok GF] [LeafI GF BCK]
  [IslandsG GF (LCode Loc BCK BC.Shape) interpI] [IslandsO GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsFin GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsIdxTok GF (LCode Loc BCK BC.Shape) interpI] [IslandsIdx GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsIdxW GF (LCode Loc BCK BC.Shape) interpI] [IslandsIdxHead GF (LCode Loc BCK BC.Shape) interpI] [RdrSwitch GF Loc Val BCK BC.Shape interpI]

local notation "T" => tProp GF (LCode Loc BCK BC.Shape)

theorem lerF_of_leF {w : World} {ρ τ : Share CAtom BCK BC.Shape} {ℓ : Loc} (h : LeF LeHf w ρ τ) :
    now (· = w) ⊢@{T} lerF ((ρ, ℓ) : LCode Loc BCK BC.Shape) (τ, ℓ) :=
  (now_mono (ν := fun v => v = w) (μ := fun v => ∃ u, u ≤ v ∧ LeF LeHf u ρ τ)
    fun v e => ⟨w, by rw [e], h⟩).trans
    ((fact_of_stable fun _ _ hv ⟨u, hu, h⟩ => ⟨u, hu.trans hv, h⟩).trans
      (fact_mono fun _ ⟨_, hu, h⟩ => ⟨rfl, leF_leR (leF_mono h hu)⟩))

omit [IslandsIdxHead GF (LCode Loc BCK BC.Shape) interpI] in
/-- The share of the base content is a share of the place's type. -/
theorem shrI_of_leF {w : World} {ρ τ : Share CAtom BCK BC.Shape} {a : Atom} {ℓ : Loc} (h : LeF LeHf w ρ τ) :
    now (· = w) ∗ shrI ρ a ℓ ⊢@{T} shrI τ a ℓ :=
  (sep_mono_left (lerF_of_leF h)).trans <| by
    unfold shrI shrZ
    exact sep_or_left.1.trans (or_elim (sep_elim_right.trans or_intro_l) (ResCore.shrD_leR.trans or_intro_r))

end BorrowCheck.BL.RawI
