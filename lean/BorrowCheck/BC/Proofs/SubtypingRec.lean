/-
  BorrowCheck.BC.Proofs.SubtypingRec — restricted recursors for the BC
  subtyping block.

  `SharedSubtype`, `SharedSubtypeV`, `Subtype`, `SubtypeV` and `Forgettable` are
  one mutual block. Most proofs are about one half of the block only; these
  recursors give them the shape of the recursor of that half:

  * `SharedSubtype.recShared` — motives for `SharedSubtype` and `SharedSubtypeV`
    only (shared subtyping never refers to the regular judgement);
  * `Subtype.recSub` / `Forgettable.recSub` — motives for `Subtype`, `SubtypeV`
    and `Forgettable`; the shared-subtyping premise of `Subtype-SharedBorrow`
    gets no induction hypothesis, and the forgettability cases are named with an
    `f` prefix (`fBox`, `fFnPtr`, …).
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.Tactics.RestrictRec

@[expose] public section

namespace BorrowCheck.BC

derive_restricted_rec SharedSubtype.recShared from SharedSubtype.rec keeping [1, 2]
derive_restricted_rec Subtype.recSub from Subtype.rec keeping [3, 4, 5] fprefixing [5]
derive_restricted_rec Forgettable.recSub from Forgettable.rec keeping [3, 4, 5] fprefixing [5]

attribute [elab_as_elim] SharedSubtype.recShared Subtype.recSub Forgettable.recSub

end BorrowCheck.BC

end
