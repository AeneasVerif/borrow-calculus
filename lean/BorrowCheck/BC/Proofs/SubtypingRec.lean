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

  They are derived from the recursors with the former rules of the block
  (`BC/Proofs/SubtypingLegacy.lean`).
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.SubtypingLegacy
public import BorrowCheck.Tactics.RestrictRec

@[expose] public section

namespace BorrowCheck.BC

derive_restricted_rec SubtypeM.recAll from SubtypeM.recOld keeping [1, 2, 3] fprefixing [3]
  folding [SharedSubtype]
derive_restricted_rec Forgettable.recAll from Forgettable.recOld keeping [1, 2, 3] fprefixing [3]
  folding [SharedSubtype]
derive_restricted_rec SharedSubtype.recShared from SubtypeM.recOld keeping [1, 2]
  specializing SubtypeMode.shared folding [SharedSubtype, SharedSubtypeV]
derive_restricted_rec Subtype.recSub from SubtypeM.recOld keeping [1, 2, 3] fprefixing [3]
  specializing SubtypeMode.regular folding [Subtype, SubtypeV, SharedSubtype]
derive_restricted_rec Forgettable.recSub from Forgettable.recOld keeping [1, 2, 3] fprefixing [3]
  specializing SubtypeMode.regular folding [Subtype, SubtypeV, SharedSubtype]

derive_split_rec SubtypeBlock.rec from SubtypeM.recOld
  splitting SubtypeMode [SubtypeMode.shared "s", SubtypeMode.regular "", SubtypeMode.fnptr "fn"]
  fprefixing [3]
  folding [Subtype, SubtypeV, SharedSubtype, SharedSubtypeV]
derive_split_rec SubtypeBlock.recF from Forgettable.recOld
  splitting SubtypeMode [SubtypeMode.shared "s", SubtypeMode.regular "", SubtypeMode.fnptr "fn"]
  fprefixing [3]
  folding [Subtype, SubtypeV, SharedSubtype, SharedSubtypeV]

attribute [elab_as_elim] SubtypeM.recAll Forgettable.recAll SharedSubtype.recShared
  Subtype.recSub Forgettable.recSub

end BorrowCheck.BC

end
