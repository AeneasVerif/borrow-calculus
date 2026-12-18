module

public import BorrowCheck.BL.Sem.CopyRdLoc
public import BorrowCheck.BL.Typing.ClockCopyI
public import BorrowCheck.BL.Typing.InvFormed

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: BC's `Copy` for the reader's value law — the copy routes are alive on the clock. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.Timed
open Iris Iris.BI

/-- The copy routes of BC's copy are alive on the clock. -/
theorem clG_copyLive {GF : BundledGFunctors} {Loc : Type} [LocGeom Loc] [DecidableEq Loc]
    [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)] [IslandsExTok GF]
    [IslandsTokBind GF (LCode Loc BCK BC.Shape)]
    {interpR : LCode Loc BCK BC.Shape → tProp GF (LCode Loc BCK BC.Shape)}
    [IslandsG GF (LCode Loc BCK BC.Shape) interpR] [IslandsEx GF (LCode Loc BCK BC.Shape) interpR]
    {P : tProp GF (LCode Loc BCK BC.Shape)} {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Ty} [AdtsDecls D]
    {ι : Interp CAtom} {s : Subst} {F : Iface} {Γ : LftCtx} (hD : D.WellFormed)
    (hA : AgreeI D Δ ι s F)
    (h : Copy D Δ τ τ') (hval : τ.ValidLifetimes Γ) (hf : τ.Formed D) :
    ClG (interpR := interpR) ι F Γ P ⊢
      ClG (interpR := interpR) ι F Γ iprop(copyLiveN (GF := GF) (Loc := Loc) (shareIn ι τ') ∗ P) :=
  clG_copyLiveOf hA (copyRd_of_copy hD h hval (Inv.copy_formed h hf))

end BorrowCheck.BL.RulesI
