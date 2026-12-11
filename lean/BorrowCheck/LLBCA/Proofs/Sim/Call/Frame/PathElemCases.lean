module

public import BorrowCheck.LLBCA.Path

@[expose] public section

/-! # Small proof-layer helpers (round 23)

* `PathElem.forall_tu`: case analysis on a path element, constructor by constructor; replaces the
  wildcard `cases e with | _ => tac` over live cases (`reports/bc3-review-r19-22.md` #2).
* `Option.Rel.some_right_tu`: the left side of an `Option.Rel` with a `some` right side
  (`reports/bc3-review-r19-22.md` #7: `RefinementPinned`'s private
  `Option.Rel.exists_of_some_right` is the same lemma and can use this one). -/

namespace BorrowCheck.LLBCA

/-- A property of every path element, from one proof per constructor. -/
theorem PathElem.forall_tu {P : PathElem → Prop} (hderef : P .deref) (hloan : P .loan)
    (hbot : P .bot) (hvar : P .var) (hcycle : P .cycle) (hfield : ∀ i, P (.field i))
    (hite : P .ifThenElse) : ∀ e, P e
  | .deref => hderef
  | .loan => hloan
  | .bot => hbot
  | .var => hvar
  | .cycle => hcycle
  | .field i => hfield i
  | .ifThenElse => hite

theorem Option.Rel.some_right_tu {α β : Type} {R : α → β → Prop} {a : Option α} {y : β}
    (h : Option.Rel R a (some y)) : ∃ x, a = some x ∧ R x y := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

end BorrowCheck.LLBCA

end
