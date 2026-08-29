module

public import Lean
public import Mathlib.Tactic.Core

public meta section

namespace BorrowCheck.Tactics

open Lean Lean.Elab Lean.Meta Tactic

/-- Remove generated well-founded recursion assumptions containing `invImage`.
Simplifying these assumptions can trigger very expensive reductions. -/
def removeInvImageAssumptions : TacticM Unit := do
  withMainContext do
    let lctx ← getLCtx
    let fvarIds ← lctx.foldlM (init := #[]) fun fvarIds decl => do
      if ← isProp decl.type then
        let containsInvImage := decl.type.find? fun
          | .const name _ => name == ``invImage || name == ``InvImage
          | _ => false
        if containsInvImage.isSome then
          pure (fvarIds.push decl.fvarId)
        else
          pure fvarIds
      else
        pure fvarIds
    setGoals [← (← getMainGoal).tryClearMany fvarIds]

elab "remove_invImage_assumptions" : tactic =>
  removeInvImageAssumptions

end BorrowCheck.Tactics

end
