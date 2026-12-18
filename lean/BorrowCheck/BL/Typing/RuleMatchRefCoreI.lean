module

public import BorrowCheck.BL.Typing.RuleMatchRefStmtI
public import BorrowCheck.BL.Typing.RuleMatchRefAgreeI
public import BorrowCheck.BL.Typing.RuleMatchOwnMidI
public import BorrowCheck.BL.Sem.MatchRefRootLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: `MatchRefCoreI` derived over `CI`: the token from the switch, the lifetimes' facts at one world, the root of
    case 4 (`matchRef_root`), BC's write mapped to the narrowed reference (`narrowAt_write`, `loanPathP_write`), the
    tag's agreement (`matchRef_tag_agree`). What is left is named in `MatchRefResid`. -/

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

theorem shareIn_shrBorrowF {ι : Interp CAtom} {α : Lifetime} {τ : Ty} :
    shareIn ι (.shrBorrow (some (LftVar.free α)) τ) = .ptr (.shrBorrow (ι.shapeOf τ))
      (.life (.read (shareIn ι τ)) (ι.lft (some α)) (.none (ι.layoutOf τ))) := by
  rw [shareIn_shrBorrow]; rfl

end BorrowCheck.BL.RulesI
