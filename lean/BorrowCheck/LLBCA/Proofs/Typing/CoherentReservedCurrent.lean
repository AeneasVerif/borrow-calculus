module

public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection

@[expose] public section

namespace BorrowCheck.BC

def Value.sourceDepth : Value → Option Nat
  | .mutLoan none c | .shrLoan _ c => c.sourceDepth
  | .resLoan _ _ _ none f => f.sourceDepth
  | .resLoan (some _) _ c (some _) _ => c.sourceDepth.map Nat.succ
  | .box _ | .tuple _ | .mutBorrow (some _) _ _ | .shrBorrow (some _) _
  | .adt .. | .cons .. | .resBorrow _ _ (some _) _ => some 0
  | _ => none

def Value.reservedCurrent : Value → Option Value
  | .mutLoan _ c | .shrLoan _ c => c.reservedCurrent
  | .resLoan _ _ _ none f => f.reservedCurrent
  | .resLoan _ _ c (some _) _ => some c
  | _ => none



end BorrowCheck.BC

end
