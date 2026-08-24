import BorrowCheck.BC.Proofs.Transitivity.Scratch.HseBlockCell
import BorrowCheck.BC.Proofs.Transitivity.Scratch.RouteHeadMoves
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole16
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole6And10

/-!
  Scratch.LaneShrHTProbe — ⭐ **laneShr's `hT` dependency-closure audit.**

  ⛔ TEMPORARY, unregistered, no declarations of its own beyond the probe.

  Method per `reports/report-laneInv-contraction.md` ENTRY 24: transitive closure
  over `ConstantInfo.type ++ ConstantInfo.value?`, asking whether
  `Coverage.ForgetBackTotalOn` is **reachable in the proof-dependency closure**
  of laneShr's headline results — *not* whether the string appears.

  ⚠⚠ **This matters more for laneShr than for most lanes**: item 1's landing put
  `Gen.PairMovesBlk`, `GenChain.headMoves` and `loanCancel_of_headMoves`
  **inside `Scratch/GlobalCoverage.lean` — the very file that defines
  `Coverage.ForgetBackTotalOn`.**  ⇒ ⭐ a text grep does not merely flag laneShr
  through an import; it flags it in the **same file**.  Text containment and
  proof dependence could hardly disagree more sharply.
-/

open Lean Elab Command

namespace BorrowCheck.BC
namespace LaneShrHTProbe

/-- Transitive proof-dependency closure, and the `ForgetBackTotal*` hits in it. -/
def closureHits (env : Environment) (roots : List Name) : Nat × List Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List Name := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      let mut cs : Array Name := ci.type.getUsedConstants
      if let some v := ci.value? then cs := cs ++ v.getUsedConstants
      for c in cs do
        if !seen.contains c then todo := c :: todo
  let all := seen.toList
  let hits := all.filter fun n =>
    (n.toString.splitOn "ForgetBackTotal").length > 1
  (all.length, hits)

/-- ⭐ **THE POSITIVE CONTROL** — the carrier the supervisor named.
    A zero with no positive control is not a measurement. -/
def controlRoots : List Name :=
  [`BorrowCheck.BC.Hole16.cov_composeForgetGate_of_endsInGate]

/-- laneShr's headline results, **post-landing**: the landed row and its
    obligations, item 1's routing, and the two decided results. -/
def laneShrRoots : List Name :=
  [ -- the landed contravariant row (Step/BlockCancel.lean)
    `BorrowCheck.BC.Gen.contractShrBlkContra?,
    `BorrowCheck.BC.Gen.contractShrBlkContra?_eq_none_of_noShrBorrow,
    `BorrowCheck.BC.Gen.contractShrBlkContra?_eq_none_of_base,
    `BorrowCheck.BC.Gen.pairContractBlk?,
    `BorrowCheck.BC.Gen.pairContractBlk?_eq_none_of_noShrBorrow,
    `BorrowCheck.BC.Gen.pairContractBlk?_eq_none_of_noShrBorrow_base,
    -- item 1, the routing — ⚠ these three LIVE IN GlobalCoverage.lean
    `BorrowCheck.BC.Gen.PairMovesBlk,
    `BorrowCheck.BC.Gen.PairMovesBlk_of_PairMoves,
    `BorrowCheck.BC.GenChain.headMoves,
    `BorrowCheck.BC.GlobalCoverage.loanCancel_of_headMoves,
    -- the firing proofs
    `BorrowCheck.BC.GatedContraContract.contractShrBlkContra?_isSome_gate,
    `BorrowCheck.BC.GatedContraContract.contractShrBlkContra?_isSome_W,
    `BorrowCheck.BC.RouteHeadMoves.loanCancelBlk_of_headMovesBlk,
    `BorrowCheck.BC.RouteHeadMoves.viewFires_of_headMovesBlk,
    `BorrowCheck.BC.RouteHeadMoves.qElim_false_block_elim,
    -- item 2's verdict
    `BorrowCheck.BC.HseBlockCell.hseCell_false,
    `BorrowCheck.BC.HseBlockCell.widening_strict_blockL,
    -- the canary I restated
    `BorrowCheck.BC.Hole6And10.hole10_false_blk ]

run_cmd do
  let env ← getEnv
  let (nc, hc) := closureHits env controlRoots
  logInfo s!"[POSITIVE CONTROL] Hole16.cov_composeForgetGate_of_endsInGate: reached={nc} hits={hc}"
  let (nl, hl) := closureHits env laneShrRoots
  logInfo s!"[laneShr, 18 roots] reached={nl} hits={hl}"
  for r in laneShrRoots do
    let (n, h) := closureHits env [r]
    logInfo s!"  {r}: reached={n} hits={h.length}"

end LaneShrHTProbe
end BorrowCheck.BC
