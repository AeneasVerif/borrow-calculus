module

public import BorrowCheck.LLBC.Layout
public import BorrowCheck.LLBC.Path

@[expose] public section

namespace BorrowCheck.LLBC

@[rules "LLBC reorganization rules", "Reorg",
  typst "llbcReorg" [true, true, true] false]
inductive Reorg (D : BC.DeclCtx) : Env → Env → Prop where
  | refl : ∀ {Ω Ω' : Env}, Ω' = Ω → Reorg D Ω Ω'
  | trans : ∀ {Ω Ω₁ Ω' : Env},
      Reorg D Ω Ω₁ → Reorg D Ω₁ Ω' → Reorg D Ω Ω'
  | shrBorrow : ∀ {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
      {P : Projs} {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P τ) →
      EnvWrite Ω π (.bot (.shrBorrow erasedLifetime τ)) Ω' →
      Reorg D Ω Ω'
  /-- Ending an SL does not require the absence of shared borrows. -/
  | shrLoan : ∀ {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {v : Value},
      EnvRead Ω π (.shrLoan ℓ v) → EnvWrite Ω π v Ω' →
      Reorg D Ω Ω'
  | shrLoanFresh : ∀ {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {v : Value},
      EnvRead Ω π v → Ω.FreshLoan ℓ →
      EnvWrite Ω π (.shrLoan ℓ v) Ω' →
      Reorg D Ω Ω'
  | mutBorrow : ∀ {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {ℓ : LoanId}
      {v : Value} {τ_l τ_b : BC.Value},
      EnvRead Ω π_b (.mutBorrow ℓ v) →
      EnvRead Ω π_l (.mutLoan ℓ τ_l) →
      π_b.Disjoint π_l →
      (Value.mutBorrow ℓ v).HasLayout D τ_b →
      EnvWrite Ω π_b (.bot τ_b) Ω₁ →
      EnvWrite Ω₁ π_l v Ω' →
      Reorg D Ω Ω'
  | mutBorrowCyclic : ∀ {Ω Ω' : Env} {π_b : Path} {Pi_l : PathElems}
      {ℓ : LoanId} {v v' : Value} {τ_l τ_b : BC.Value},
      EnvRead Ω π_b (.mutBorrow ℓ v) →
      Read v Pi_l (.mutLoan ℓ τ_l) →
      Write v Pi_l (.cyclicMutLoan ℓ τ_l) v' →
      (Value.mutBorrow ℓ v).HasLayout D τ_b →
      EnvWrite Ω π_b (.cyclicMutBorrow ℓ τ_b v') Ω' →
      Reorg D Ω Ω'
  | cyclicMutBorrowEnd : ∀ {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {ℓ : LoanId}
      {v : Value} {τ_b τ_l : BC.Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ τ_b v) →
      EnvRead Ω π_l (.cyclicMutLoan ℓ τ_l) →
      π_b.Disjoint π_l →
      EnvWrite Ω π_b (.bot τ_b) Ω₁ →
      EnvWrite Ω₁ π_l v Ω' →
      Reorg D Ω Ω'
  | resBorrow : ∀ {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {ℓ : LoanId}
      {v : Value} {τ_l τ_b : BC.Value},
      EnvRead Ω π_l (.resLoan ℓ v τ_l) →
      EnvRead Ω π_b (.resBorrow ℓ τ_b) →
      π_l.Disjoint π_b →
      EnvWrite Ω π_l (.mutLoan ℓ τ_l) Ω₁ →
      EnvWrite Ω₁ π_b (.mutBorrow ℓ v) Ω' →
      Reorg D Ω Ω'
  | resBorrowCyclic : ∀ {Ω Ω' : Env} {π_l : Path} {Pi_b : PathElems}
      {ℓ : LoanId} {v_c v'_c : Value} {τ_l τ_b : BC.Value},
      EnvRead Ω π_l (.resLoan ℓ v_c τ_l) →
      Read v_c Pi_b (.resBorrow ℓ τ_b) →
      Write v_c Pi_b (.cyclicResBorrow ℓ τ_b) v'_c →
      EnvWrite Ω π_l (.cyclicResLoan ℓ τ_l v'_c) Ω' →
      Reorg D Ω Ω'
  | cyclicResBorrowBreakCycle : ∀ {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {ℓ : LoanId}
      {v_c : Value} {τ_l τ_b : BC.Value},
      EnvRead Ω π_l (.cyclicResLoan ℓ τ_l v_c) →
      EnvRead Ω π_b (.cyclicResBorrow ℓ τ_b) →
      π_l.Disjoint π_b →
      EnvWrite Ω π_l (.mutLoan ℓ τ_l) Ω₁ →
      EnvWrite Ω₁ π_b (.mutBorrow ℓ v_c) Ω' →
      Reorg D Ω Ω'
  | cyclicResBorrowEnd : ∀ {Ω Ω' : Env} {π_l : Path} {Pi_b : PathElems}
      {ℓ : LoanId} {v_c v'_c : Value} {τ_l τ_b τ_bot : BC.Value},
      EnvRead Ω π_l (.cyclicResLoan ℓ τ_l v_c) →
      Read v_c Pi_b (.cyclicResBorrow ℓ τ_b) →
      (Value.cyclicResBorrow ℓ τ_b).HasLayout D τ_bot →
      Write v_c Pi_b (.bot τ_bot) v'_c →
      EnvWrite Ω π_l v'_c Ω' →
      Reorg D Ω Ω'

attribute [docRule "Refl"] Reorg.refl
attribute [docRule "Trans"] Reorg.trans
attribute [docRule "SharedBorrow"] Reorg.shrBorrow
attribute [docRule "SharedLoan"] Reorg.shrLoan
attribute [docRule "SharedLoan-Fresh"] Reorg.shrLoanFresh
attribute [docRule "MutableBorrow"] Reorg.mutBorrow
attribute [docRule "MutableBorrow-Cyclic"] Reorg.mutBorrowCyclic
attribute [docRule "CyclicMutableBorrow-End"] Reorg.cyclicMutBorrowEnd
attribute [docRule "ReservedBorrow"] Reorg.resBorrow
attribute [docRule "ReservedBorrow-Cyclic"] Reorg.resBorrowCyclic
attribute [docRule "CyclicReservedBorrow-BreakCycle"] Reorg.cyclicResBorrowBreakCycle
attribute [docRule "CyclicReservedBorrow-End"] Reorg.cyclicResBorrowEnd

end BorrowCheck.LLBC

end
