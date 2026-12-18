module

public import BorrowCheck.BL.Typing.RuleMatchOwnRefI
public import BorrowCheck.BL.Sem.MatchOwnMidLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: `OwnRefMiddle` from `matchOwn_mid`; the token and `ownOR → ownO` from the switch; what is left is named:
    DEAD-SELF (`hAL`), the walk in hand (`hHB`). -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.ResCore
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
variable [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI]
  [IslandsFin GF CI interpI]

theorem lives_deadAll {ι : Interp CAtom} {Γ : LftCtx} :
    Lives (GF := GF) (C := CI) ι Γ ⊢@{tProp GF CI}
    DeadAll (GF := GF) (Loc := PLoc) (fun m => ∃ α, LftDead Γ α ∧ m = ι.lft α) := by
  unfold Lives DeadAll
  iintro ⟨-, #H1⟩
  imodintro
  iintro %m %hm
  obtain ⟨α, hα, rfl⟩ := hm
  iapply H1; ipureintro; exact hα

theorem lives_aliveAll {ι : Interp CAtom} {Γ : LftCtx} :
    Lives (GF := GF) (C := CI) ι Γ ⊢@{tProp GF CI}
    AliveAll (GF := GF) (Loc := PLoc) (fun m => ∃ α, LftLiveOpt Γ α ∧ m = ι.lft α) := by
  unfold Lives AliveAll
  iintro ⟨#H2, -⟩
  imodintro
  iintro %m %hm
  obtain ⟨α, hα, rfl⟩ := hm
  cases α with
  | none => exact hα.elim
  | some β =>
    iapply (Timed.openable_alive (a := (ι.lft (some β)).atom) : _ ⊢@{tProp GF CI} _)
    iapply H2; ipureintro; exact hα

theorem lives_openableAll {ι : Interp CAtom} {Γ : LftCtx} :
    Lives (GF := GF) (C := CI) ι Γ ⊢@{tProp GF CI}
    ResCore.OpenableAll (GF := GF) (Loc := PLoc) (fun m => ∃ α, LftLiveOpt Γ α ∧ m = ι.lft α) := by
  unfold Lives ResCore.OpenableAll
  iintro ⟨#H2, -⟩
  imodintro
  iintro %m %hm
  obtain ⟨α, hα, rfl⟩ := hm
  cases α with
  | none => exact hα.elim
  | some β => iapply H2; ipureintro; exact hα

end BorrowCheck.BL.RulesI
