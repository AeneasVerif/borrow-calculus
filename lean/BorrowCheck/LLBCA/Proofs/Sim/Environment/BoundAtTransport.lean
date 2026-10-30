/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.BoundAtTransport — relocation of the bounds of the
  bounded shared views (Lean-only proof device).

  `Value.BoundAtLoan Ω U l` (the shared loan `l` lies logically below a shared loan of `Ω` whose
  lifetime is a bound of `U`) only mentions the shared loans of `Ω` and its jump targets: it is
  kept by every environment change whose shared loans and jump targets are those of the previous
  environment (`Env.SharedLoansIn`), exactly as the saturation of the hidden constraints.
  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenSaturated
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeUpToSatB
public import BorrowCheck.LLBCA.Proofs.Typing.BoundAtBasic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The positional bounds are kept by an environment change keeping the shared loans and the
    jump targets. -/
theorem Value.BoundAtLoan.of_sharedLoansIn {Ω Ω' : Env} {U : List (Option Lifetime)} {v : Value}
    (hin : Env.SharedLoansIn Ω Ω') (h : Value.BoundAtLoan Ω U v) : Value.BoundAtLoan Ω' U v :=
  h.relocate hin.1 hin.2

end BorrowCheck.LLBCA

end
