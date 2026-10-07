module

public import BorrowCheck.PL.Proofs.Simulation.Layout
public import BorrowCheck.LLBC.Path
public import BorrowCheck.BC.DeclWellFormed

@[expose] public section

namespace BorrowCheck.PL.Sim

/-- `consistent_decls(𝒟)`: every type declaration of `𝒟` is consistent in the
    BC sense. Part of `SimInv` (see `Statement.lean`). -/
def ConsistentDecls (D : BC.DeclCtx) : Prop :=
  ∀ T T_d, D.types T = some T_d → T_d.Consistent

/-! # LLBC environment invariant

See `doc/Proofs/PL_sim.typ`, section *LLBC environment invariant*. Every
occurrence is a physical read `⊢ Ω[ρ] = v` (`LLBC.EnvRead`), which includes
anonymous bindings and outer frames. -/

/-! ## Root recognizers -/

/-- `loan(v) = ℓ`: `v` is a mutable, cyclic mutable, shared, reserved or cyclic
    reserved loan with identifier `ℓ`. -/
def loan : LLBC.Value → Option LLBC.LoanId
  | .mutLoan ℓ _ => some ℓ
  | .cyclicMutLoan ℓ _ => some ℓ
  | .shrLoan ℓ _ => some ℓ
  | .resLoan ℓ _ _ => some ℓ
  | .cyclicResLoan ℓ _ _ => some ℓ
  | _ => none

/-- `exclusive(v) = ℓ`: `v` is a mutable, cyclic mutable, reserved or cyclic
    reserved borrow with identifier `ℓ`. -/
def exclusive : LLBC.Value → Option LLBC.LoanId
  | .mutBorrow ℓ _ => some ℓ
  | .cyclicMutBorrow ℓ _ _ => some ℓ
  | .resBorrow ℓ _ => some ℓ
  | .cyclicResBorrow ℓ _ => some ℓ
  | _ => none

/-- `current(v) = (ℓ, w)`: `v` holds the current value `w` of the exclusive
    borrow `ℓ`. -/
def current : LLBC.Value → Option (LLBC.LoanId × LLBC.Value)
  | .mutBorrow ℓ w => some (ℓ, w)
  | .cyclicMutBorrow ℓ _ w => some (ℓ, w)
  | .resLoan ℓ w _ => some (ℓ, w)
  | .cyclicResLoan ℓ _ w => some (ℓ, w)
  | _ => none

/-- `exclusive_loan(v) = ℓ`: `v` is a mutable, cyclic mutable, reserved or
    cyclic reserved loan with identifier `ℓ`. -/
def exclusiveLoan : LLBC.Value → Option LLBC.LoanId
  | .mutLoan ℓ _ => some ℓ
  | .cyclicMutLoan ℓ _ => some ℓ
  | .resLoan ℓ _ _ => some ℓ
  | .cyclicResLoan ℓ _ _ => some ℓ
  | _ => none

/-- `linked_𝒟(v_l, v_b)`: the matching exclusive endpoints and their layout
    conditions, one rule per row of the reference table. -/
inductive Linked (D : BC.DeclCtx) (v_l v_b : LLBC.Value) : Prop where
  | mutLoan : ∀ {ℓ : LLBC.LoanId} {τ_l : BC.Value} {v : LLBC.Value},
      v_l = .mutLoan ℓ τ_l → v_b = .mutBorrow ℓ v →
      v.Compatible D τ_l →
      Linked D v_l v_b
  | cyclicMutLoan : ∀ {ℓ : LLBC.LoanId} {τ_l τ_b : BC.Value} {v : LLBC.Value},
      v_l = .cyclicMutLoan ℓ τ_l → v_b = .cyclicMutBorrow ℓ τ_b v →
      v.Compatible D τ_l →
      Linked D v_l v_b
  | resLoan : ∀ {ℓ : LLBC.LoanId} {τ_l τ_b : BC.Value} {v : LLBC.Value},
      v_l = .resLoan ℓ v τ_l → v_b = .resBorrow ℓ τ_b →
      BC.Compat D τ_l τ_b → v.Compatible D τ_b →
      Linked D v_l v_b
  | cyclicResLoan : ∀ {ℓ : LLBC.LoanId} {τ_l τ_b : BC.Value} {v : LLBC.Value},
      v_l = .cyclicResLoan ℓ τ_l v → v_b = .cyclicResBorrow ℓ τ_b →
      BC.Compat D τ_l τ_b → v.Compatible D τ_b →
      Linked D v_l v_b

/-! ## Zero-indirection acyclicity -/

/-- `d(q)`: the number of indirections crossed by one LLBC path element.
    Dereferences and cycle entries count one; fields and loan entries count
    zero. -/
def derefCount : LLBC.PathElem → Nat
  | .deref => 1
  | .cycle => 1
  | .field _ => 0
  | .loan => 0

/-- `d(Π) = Σ_{q ∈ Π} d(q)`. -/
def pathDerefCount (Pi : LLBC.PathElems) : Nat :=
  (Pi.map derefCount).sum

/-- Counted loan dependencies `Ω ⊢ ℓ →^k ℓ'`. -/
inductive BorrowDep (Ω : LLBC.Env) : LLBC.LoanId → LLBC.LoanId → Nat → Prop where
  /-- BorrowDep-Borrow -/
  | borrow : ∀ {ℓ ℓ' : LLBC.LoanId} {k : Nat} {ρ : LLBC.Path} {Pi : LLBC.PathElems}
      {v_b v w : LLBC.Value},
      LLBC.EnvRead Ω ρ v_b → current v_b = some (ℓ, v) →
      LLBC.Read v Pi w → exclusive w = some ℓ' →
      k = 1 + pathDerefCount Pi →
      BorrowDep Ω ℓ ℓ' k
  /-- BorrowDep-Loan -/
  | loan : ∀ {ℓ ℓ' : LLBC.LoanId} {k : Nat} {ρ : LLBC.Path} {Pi : LLBC.PathElems}
      {v_b v w : LLBC.Value},
      LLBC.EnvRead Ω ρ v_b → current v_b = some (ℓ, v) →
      LLBC.Read v Pi w → exclusiveLoan w = some ℓ' →
      k = pathDerefCount Pi →
      BorrowDep Ω ℓ ℓ' k
  /-- BorrowDep-Trans -/
  | trans : ∀ {ℓ ℓ'' ℓ' : LLBC.LoanId} {n k m : Nat},
      BorrowDep Ω ℓ ℓ'' k → BorrowDep Ω ℓ'' ℓ' m →
      n = k + m →
      BorrowDep Ω ℓ ℓ' n

/-! ## The invariant -/

/-- `env_inv_𝒟(Ω)`: the conjunction of the eight clauses of the reference, in
    order. -/
structure EnvInv (D : BC.DeclCtx) (Ω : LLBC.Env) : Prop where
  layoutWf : ∀ (b : LLBC.Binder) (v : LLBC.Value), (b, v) ∈ Ω.bindings → LayoutWf D v
  loanUnique : ∀ (ρ ρ' : LLBC.Path) (v v' : LLBC.Value) (ℓ : LLBC.LoanId),
    LLBC.EnvRead Ω ρ v → LLBC.EnvRead Ω ρ' v' →
    loan v = some ℓ → loan v' = some ℓ → ρ = ρ'
  exclusiveUnique : ∀ (ρ ρ' : LLBC.Path) (v v' : LLBC.Value) (ℓ : LLBC.LoanId),
    LLBC.EnvRead Ω ρ v → LLBC.EnvRead Ω ρ' v' →
    exclusive v = some ℓ → exclusive v' = some ℓ → ρ = ρ'
  exclusiveLoanLinked : ∀ (ρ : LLBC.Path) (v_l : LLBC.Value) (ℓ : LLBC.LoanId),
    LLBC.EnvRead Ω ρ v_l → exclusiveLoan v_l = some ℓ →
    ∃ (ρ' : LLBC.Path) (v_b : LLBC.Value), LLBC.EnvRead Ω ρ' v_b ∧ Linked D v_l v_b
  exclusiveLinked : ∀ (ρ : LLBC.Path) (v_b : LLBC.Value) (ℓ : LLBC.LoanId),
    LLBC.EnvRead Ω ρ v_b → exclusive v_b = some ℓ →
    ∃ (ρ' : LLBC.Path) (v_l : LLBC.Value), LLBC.EnvRead Ω ρ' v_l ∧ Linked D v_l v_b
  shrBorrowLoan : ∀ (ρ_b ρ_l : LLBC.Path) (ℓ : LLBC.LoanId) (τ : BC.Value)
    (v_l : LLBC.Value),
    LLBC.EnvRead Ω ρ_b (.shrBorrow ℓ τ) → LLBC.EnvRead Ω ρ_l v_l → loan v_l = some ℓ →
    ∃ v, v_l = .shrLoan ℓ v ∧ v.Compatible D τ
  boxUnique : ∀ (ρ ρ' : LLBC.Path) (id_box : LLBC.BoxId) (v w : LLBC.Value),
    LLBC.EnvRead Ω ρ (.box id_box v) → LLBC.EnvRead Ω ρ' (.box id_box w) → ρ = ρ'
  acyclic : ∀ (ℓ : LLBC.LoanId) (k : Nat), BorrowDep Ω ℓ ℓ k → 0 < k

end BorrowCheck.PL.Sim

end
