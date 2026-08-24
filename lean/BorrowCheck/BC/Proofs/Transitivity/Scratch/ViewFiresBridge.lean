import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Coverage

/-!
# §BRIDGE — `Coverage.Gen.ViewFires → Gen.HasElemView` (the keystone narrow→block lemma)

⭐ Owner: `laneWire`.  `Coverage.Gen.ViewFires` (`Coverage.lean:65`) uses the NARROW readers
(`asBox?`, `asMutLoan?`, …); `Gen.HasElemView` (`GlobalCoverage.lean:572`) uses the BLOCK
readers (`asBoxB?`, `asMutLoanB?`, …).  The `viewFires15_base_{co,contra}variant`
classification lemmas produce `ViewFires15`, but the `HevQuantN` holes want `HasElemView`.
This bridge closes that gap — each narrow shape view implies its block variant (via the
shipped `…_isSome_of_…` chains), and the eight positional/gate/adt views map by identity.
⛔ Nothing here touches `Step/Loans.lean`.
-/

namespace BorrowCheck.BC
namespace ViewFiresBridge

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- ⭐ Every narrow view implies the block view of the same shape. -/
theorem hasElemView_of_viewFires (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : Coverage.Gen.ViewFires g hnr) : Gen.HasElemView g hnr := by
  unfold Coverage.Gen.ViewFires at h
  unfold Gen.HasElemView
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl (Gen.asBoxB?_isSome_of_asBoxF? g hnr (Gen.asBoxF?_isSome_of_asBox? g hnr h))
  · exact Or.inr (Or.inl (Gen.asTupleB?_isSome_of_asTupleF? g hnr (Gen.asTupleF?_isSome_of_asTuple? g hnr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Gen.asMutLoanB?_isSome_of_F g (Gen.asMutLoanF?_isSome_of_blk g (Gen.asMutLoanBlk?_isSome_of_asMutLoan? g h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Gen.asShrLoanB?_isSome_of_F g (Gen.asShrLoanF?_isSome_of_blk g (Gen.asShrLoanBlk?_isSome_of_asShrLoan? g h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Gen.asMutBorrowB?_isSome_of_asMutBorrow? g h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Gen.asShrBorrowB?_isSome_of_F g (Gen.asShrBorrowF?_isSome_of_blk g (Gen.asShrBorrowBlk?_isSome_of_asShrBorrow? g h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h)))))))))))))
  · exact Or.inr (Or.inr (Or.inl (h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))))))))))

/-- ⭐ And the fifteen-fold form: `asMutLoanRightFirst?` maps to disjunct 15. -/
theorem hasElemView_of_viewFires15 (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : Coverage.Gen.ViewFires15 g hnr) : Gen.HasElemView g hnr := by
  unfold Coverage.Gen.ViewFires15 at h
  rcases h with h | h
  · exact hasElemView_of_viewFires g hnr h
  · unfold Gen.HasElemView
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))))))))

/-- ⭐⭐ …hence `HasElemViewQ` (the shape the `HevQuantN` holes actually need). -/
theorem hasElemViewQ_of_viewFires15 (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : Coverage.Gen.ViewFires15 g hnr) : Gen.HasElemViewQ g hnr :=
  Or.inl (hasElemView_of_viewFires15 g hnr h)

end ViewFiresBridge
end BorrowCheck.BC
