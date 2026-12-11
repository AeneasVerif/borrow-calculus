module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame

/-!
# ActHIDE's node: the head facts of a shared loan whose visibility flag is cleared (round m356B)

The cascade kind ActHIDE (`Env.ActHideStep_m356B`) writes `SL(false, ℓ, γ, w)` in place of
`SL(true, ℓ, γ, w)`; every child, spine and head reader of the P3 / landing kits ignores the flag.
Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### ActHIDE's node (round m356B): a shared loan whose visibility flag is cleared -/

/-- A folded spine through the hidden loan is one through the visible loan. -/
theorem Value.foldedSpineAlong_shrHide_m356B {ℓ : LoanId} {γ : Option Lifetime} {w : Value}
    {Y : PathElems} (h : (Value.shrLoan false ℓ γ w).FoldedSpineAlong Y) :
    (Value.shrLoan true ℓ γ w).FoldedSpineAlong Y := by
  cases Y with
  | nil => trivial
  | cons e Y =>
      cases e with
      | loan => exact h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h

/-- The converse of `Value.foldedSpineAlong_shrHide_m356B`. -/
theorem Value.foldedSpineAlong_shrUnhide_m356B {ℓ : LoanId} {γ : Option Lifetime} {w : Value}
    {Y : PathElems} (h : (Value.shrLoan true ℓ γ w).FoldedSpineAlong Y) :
    (Value.shrLoan false ℓ γ w).FoldedSpineAlong Y := by
  cases Y with
  | nil => trivial
  | cons e Y =>
      cases e with
      | loan => exact h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h

/-- A box/borrow path through a shared loan is empty. -/
theorem Value.boxBorrowAlong_shrLoan_m356B {vis : Bool} {ℓ : LoanId} {γ : Option Lifetime}
    {w : Value} {Y : PathElems} (h : (Value.shrLoan vis ℓ γ w).BoxBorrowAlong Y) : Y = [] := by
  cases Y with
  | nil => rfl
  | cons e Y => simp [Value.BoxBorrowAlong] at h

/-- The walk to a `⊥` does not read a shared loan's visibility flag. -/
theorem Value.walkHeadEq_shrHide_m356B {ℓ : LoanId} {γ : Option Lifetime} {w : Value} :
    Value.WalkHeadEqTuD (.shrLoan true ℓ γ w) (.shrLoan false ℓ γ w) :=
  Value.WalkHeadEqTuD.of_not_tuD
    (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    (fun _ he => Value.foldedSpineAlong_shrUnhide_m356B he)
    (fun _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
    (fun _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (fun h => h) (fun h => h)

/-- The converse of `Value.walkHeadEq_shrHide_m356B`. -/
theorem Value.walkHeadEq_shrUnhide_m356B {ℓ : LoanId} {γ : Option Lifetime} {w : Value} :
    Value.WalkHeadEqTuD (.shrLoan false ℓ γ w) (.shrLoan true ℓ γ w) :=
  Value.WalkHeadEqTuD.of_not_tuD
    (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    (fun _ he => Value.foldedSpineAlong_shrHide_m356B he)
    (fun _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
    (fun _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (fun h => h) (fun h => h)

/-- Shared loans are no anchor nodes. -/
theorem Value.anchorHeadEq_shrLoan_m356B {vis : Bool} {ℓ : LoanId} {γ : Option Lifetime}
    {w x : Value} : Value.AnchorHeadEqTuD (.shrLoan vis ℓ γ w) x :=
  Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)

end BorrowCheck.LLBCA

end
