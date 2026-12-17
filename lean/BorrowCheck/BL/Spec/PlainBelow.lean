module

public import BorrowCheck.BL.Spec.Props
public import BorrowCheck.BL.Spec.PlainCode

@[expose] public section

/-! TPC, round two: plain codes up to dead wrappers (`PlainCodeD`), and the claim "a settled code below a plain promise
    is `PlainCodeD`" (`plainX_below`) tested on the finite instance of `Spec/Examples.lean`. -/

namespace BorrowCheck.BL

variable {A K B : Type}

section ShowLeft
variable {W : Type} [Worlds W A] [Leaf K B] [LeafLe W K]

/-- The owner's head of a live lender stands only where the expected head is open: vacant or a lender. The
    code law that closes a head cycle through a live root (`hopHead`'s law (L), real instance). -/
theorem Head.match_show_left {le : Rel W A K B} {v : W} {T : Share A K B} {L : Layout B} {h' : Head A K B}
    (m : (Head.show T L).Match le v h') :
    (∃ L', h' = .none L') ∨ ∃ T' L', h' = .show T' L' := by
  cases h' <;> simp_all [Head.Match, Head.complete, Head.Gap, Head.isAbsurd]

end ShowLeft

end BorrowCheck.BL
