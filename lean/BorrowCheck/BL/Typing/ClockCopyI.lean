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
  [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] {interpR : LCode Loc K B → tProp GF (LCode Loc K B)}
  [IslandsG GF (LCode Loc K B) interpR] {P : tProp GF (LCode Loc K B)}

theorem copyLiveN_none {σc : Share CAtom K B} (h : ∀ b, ¬ σc.CopyRd b) :
    emp ⊢@{tProp GF (LCode Loc K B)} copyLiveN (GF := GF) (Loc := Loc) σc := by
  unfold copyLiveN; exact now_intro fun _ b hb => (h b hb).elim

theorem clG_copyLiveOf {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {s : Subst} (hA : AgreeI D Δ ι s F)
    {σc : Share CAtom K B}
    (h : ∀ b, σc.CopyRd b → RdQ Γ ι Δ b) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG (interpR := interpR) ι F Γ iprop(copyLiveN (GF := GF) (Loc := Loc) σc ∗ P) := by
  unfold ClG ClGo
  iintro ⟨%w, %hi, %hv, Hc⟩
  iexists w, hi
  isplitr
  · ipureintro; exact hv
  have hw : ∀ b, σc.CopyRd b → b.atom ∉ w.dead := fun b hb => by
    rcases h b hb with ⟨α, hα, rfl⟩ | ⟨a, ha, hr⟩
    · exact hv.alive_name hα
    · exact fun hd => by
        have := hA.copyRd a ha b hr w (view_frame hv)
        rw [World.dead_iff.2 hd] at this
        cases this
  ihave Hc := (cl_now (interp := interpR) (P := iprop(RdI ∗ P))
    (ν := fun v : World => ∀ b, σc.CopyRd b → b.atom ∉ v.dead) hw) $$ Hc
  iapply (IslandsG.cl_mono (show iprop(now (fun v : World => ∀ b, σc.CopyRd b → b.atom ∉ v.dead) ∗ (RdI ∗ P)) ⊢@{tProp GF (LCode Loc K B)}
    iprop(RdI ∗ (copyLiveN (GF := GF) (Loc := Loc) σc ∗ P)) from sep_left_comm.1))
  iexact Hc

end BorrowCheck.BL.Clock
