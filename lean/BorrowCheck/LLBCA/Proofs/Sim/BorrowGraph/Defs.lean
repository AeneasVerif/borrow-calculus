module

public import BorrowCheck.LLBCA.Path

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The counting function on LLBC^α paths

`derefCount Π` is the number of *pointer indirections* a read along `Π` crosses.

`.deref` is consumed by `Read-DerefBox` and `Read-Deref-MutableBorrow`, and
`.cycle` by `Read-CyclicMutableBorrow`, which enters the retained value of a
cyclic mutable borrow. A cyclic mutable borrow is a dead mutable borrow that
still holds its value, so entering it crosses exactly one indirection, just as
dereferencing the live borrow it came from did; `ReorgEnd-MutableBorrow-Cyclic`
turns the one into the other in place, so the two must weigh the same.

`.loan`, `.bot`, `.var` and `.field` cross no indirection: they enter a loan
wrapper, a retained bottom, a type-variable wrapper, or a field, all of which
live at the same address as their parent. This includes the current values
retained by RL and CRL; the corresponding RB/CRB endpoint is a pointer. -/
def PathElem.derefCount : PathElem → Nat
  | .deref => 1
  | .cycle => 1
  | .loan => 0
  | .bot => 0
  | .var => 0
  | .field _ => 0
  | .ifThenElse => 0

/-- `derefCount` of a projection sequence: see `PathElem.derefCount`. -/
def PathElems.derefCount (Pi : PathElems) : Nat :=
  (Pi.map PathElem.derefCount).sum

/-! ### Recognisers for the two ends of a dependency edge -/

/-- The identifier and *retained value* of the mutable borrow a value is, if it
    is one. Ordinary and cyclic mutable borrows are both accepted: a cyclic
    mutable borrow is a dead mutable borrow that still holds its value, and both
    are the source of a borrow dependency.

    The identifier component agrees with `Value.mutBorrowId`
    (`Value.toMutOrCyclicBorrow_mutBorrowId`); this refinement additionally
    returns the pointee, which the dependency rules read along. -/
def Value.toMutOrCyclicBorrow : Value → Option (LoanId × Value)
  | .mutBorrow ℓ _ _ _ _ v_c => some (ℓ, v_c)
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ v_c => some (ℓ, v_c)
  | .pinnedMutBorrow ℓ _ _ _ _ _ v_c => some (ℓ, v_c)
  | _ => none

/-- The current value for an exclusive-borrow identifier can reside at its
    borrow, or at its pending/cyclic reserved loan. -/
def Value.toBorrowCurrent : Value → Option (LoanId × Value)
  | .resLoan _ ℓ _ _ _ v_c _ _ _ _ _ => some (ℓ, v_c)
  | .cyclicResLoan _ ℓ _ _ _ _ _ v_c => some (ℓ, v_c)
  | v => v.toMutOrCyclicBorrow

/-- The identifier of the mutable loan a value is, if it is one. Shared loans
    are deliberately excluded — they are not the far end of a mutable-borrow
    dependency — which is exactly where this differs from `Value.loanId`
    (`Value.toMutOrCyclicLoan_loanId`). -/
def Value.toMutOrCyclicLoan : Value → Option LoanId
  | .mutLoan _ ℓ _ _ _ _ => some ℓ
  | .cyclicMutLoan _ ℓ _ _ _ _ => some ℓ
  | .resLoan _ ℓ _ _ _ _ _ _ _ _ _ => some ℓ
  | .cyclicResLoan _ ℓ _ _ _ _ _ _ => some ℓ
  | _ => none

/-! ### The counted borrow-dependency judgement -/

/-- One *direct* borrow-dependency edge, counted.

    `DirectBorrowDep Ω ℓ ℓ' n` says that the pointee of the mutable (or cyclic
    mutable) borrow `ℓ'` sits `n` pointer indirections below the pointee of `ℓ`,
    by a single environment read.

    Written in the repository's parameters-plus-equality-premises style; the
    transitive closure below must index its target and count, exactly as the
    pre-`4c4a1d5` `Relation.TransGen` formulation did. -/
inductive DirectBorrowDep (Ω : Env) (source target : LoanId) (n : Nat) : Prop where
  /-- BorrowDep-Borrow: the borrow `ℓ'` itself lies below the pointee of `ℓ`;
      reaching *its* pointee costs one more indirection, hence the `1 +`. -/
  | borrow : ∀ {π : Path} {P : PathElems} {v_b v v' : Value},
      EnvRead Ω π v_b →
      v_b.toBorrowCurrent = some (source, v) →
      Read v P v' →
      v'.mutBorrowId = some target →
      n = 1 + PathElems.derefCount P →
      DirectBorrowDep Ω source target n
  /-- BorrowDep-Loan: the loan `ℓ'` lies below the pointee of `ℓ`. A mutable
      loan occupies the very slot the borrowed value returns to, so it *is* the
      pointee of `ℓ'` and there is no `1 +` here. -/
  | loan : ∀ {π : Path} {P : PathElems} {v_b v v_l : Value},
      EnvRead Ω π v_b →
      v_b.toBorrowCurrent = some (source, v) →
      Read v P v_l →
      v_l.toMutOrCyclicLoan = some target →
      n = PathElems.derefCount P →
      DirectBorrowDep Ω source target n

/-- Counted transitive borrow dependency. -/
inductive BorrowDep (Ω : Env) : LoanId → LoanId → Nat → Prop where
  | single : ∀ {ℓ ℓ' : LoanId} {n : Nat},
      DirectBorrowDep Ω ℓ ℓ' n →
      BorrowDep Ω ℓ ℓ' n
  /-- BorrowDep-Trans -/
  | trans : ∀ {ℓ ℓ'' ℓ' : LoanId} {n n₀ m : Nat},
      n = n₀ + m →
      BorrowDep Ω ℓ ℓ'' n₀ →
      BorrowDep Ω ℓ'' ℓ' m →
      BorrowDep Ω ℓ ℓ' n

/-! ### The invariant -/

/-- `Env.BorrowDepAcyclic Ω`: **every cycle of the borrow-dependency graph goes
    through at least one dereference**.

    Forbidding cycles outright would be falsified by the cyclic mutable pairs
    that `ReorgEnd-MutableBorrow-Cyclic` creates. The name records what the
    predicate says: it is acyclicity *of the zero-distance sub-graph* of
    `BorrowDep`, not of `BorrowDep` itself.

    There is no `ℓ ∈ Ω.loanSet` guard: such a guard would only serve to make the
    statement provable for identifiers absent from `Ω`, and
    `BorrowDep.source_mem` supplies that membership wherever it is wanted. -/
def Env.BorrowDepAcyclic (Ω : Env) : Prop :=
  ∀ {ℓ : LoanId} {n : Nat}, BorrowDep Ω ℓ ℓ n → 0 < n

end BorrowCheck.LLBCA

end
