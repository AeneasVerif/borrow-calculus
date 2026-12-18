module

public import BorrowCheck.BL.Typing.ClockPtrI
public import BorrowCheck.BL.Sem.SeenI
public import BorrowCheck.BL.Sem.CopyRdLoc

@[expose] public noncomputable section

/-! L5: the liveness of the copy routes of a share whose reference leaves are named by live lifetimes of the clock
    or by code atoms of the type arguments. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.Clock

variable [Adts]

open Iris Iris.BI BorrowCheck.BC BorrowCheck.BL.Timed BorrowCheck.BL.IslandsI FromBC RawI

universe uC

variable {GF : BundledGFunctors.{uC, uC, uC}} {ι : Interp CAtom} {F : Iface} {Γ : LftCtx}
  {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc K B)]
  {interpR : LCode Loc K B → tProp GF (LCode Loc K B)}
  [IslandsG GF (LCode Loc K B) interpR] [IslandsEx GF (LCode Loc K B) interpR] {P : tProp GF (LCode Loc K B)}

theorem copyLiveN_none {σc : Share CAtom K B} (h : ∀ b, ¬ σc.CopyRd b) :
    emp ⊢@{tProp GF (LCode Loc K B)} copyLiveN (GF := GF) (Loc := Loc) σc := by
  unfold copyLiveN; exact now_intro fun _ b hb => (h b hb).elim

theorem clG_copyLiveOf {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {s : Subst} (hA : AgreeI D Δ ι s F)
    {σc : Share CAtom K B}
    (h : ∀ b, σc.CopyRd b → RdQ Γ ι Δ b) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG (interpR := interpR) ι F Γ iprop(copyLiveN (GF := GF) (Loc := Loc) σc ∗ P) := by
  refine (clGo_now_view (interp := interpR) (φ := fun v : World => ∀ b, σc.CopyRd b → b.atom ∉ v.dead)
    fun w _ _ _ _ _ hv b hb => ?_).trans (clGo_mono sep_left_comm.1)
  rcases h b hb with ⟨α, hα, rfl⟩ | ⟨a, ha, hr⟩
  · exact hv.alive_name hα
  · exact fun hd => by
      have := hA.copyRd a ha b hr w hv.frameOf
      rw [World.dead_iff.2 hd] at this
      cases this

end BorrowCheck.BL.Clock
