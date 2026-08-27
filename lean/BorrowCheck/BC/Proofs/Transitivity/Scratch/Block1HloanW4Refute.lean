import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW3Refute
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanRepaired

/-! # `LoanPrefixScanW4` is false: the interior loan CANCELLATION family

`GateFreeLoanDichotomyW4` widened the gate-free loan residual with the two
interior-loan-block escapes, and `LoanPrefixScanW4` is the residual scan those
escapes left open: once every terminal reader declines, a positioned mutable- or
shared-loan interior split is claimed to exist.

That claim is false.  Its two escapes both require the split's **suffix** to be
a uniform structural loan chain (`asMutLoan?` / `asShrLoan?`).  A chain whose
last element is a dead-loan **elimination** has no such suffix, and a symbolic
block placed between the introduction and the elimination breaks the adjacency
that `Gen.pairStep?` needs, because `Gen.pairStep?` and `Gen.pairContract?` are
both `base`/`base`-keyed and return `none` the moment either side is a `subst`.

The witness is the already-reachable interior family with its final mutable-loan
*comparison* replaced by `Subtype-MutableLoan-Dead-Left`.  The elimination is
free at `α = none`: `LftDead.empty` holds in every context.
-/

namespace BorrowCheck.BC
namespace Block1HloanClose

/-- The dead-loan elimination that replaces the interior family's final
comparison.  `ReachLoan = mutLoan none ReachAtom`, and `LftDead.empty` gives the
side condition unconditionally; the rule's own premise is the very introduction
derivation the head element uses. -/
def ReachDeadDeriv : SubtypeT ReachD ReachΔ ReachΓ ReachLoan ReachLoan :=
  .mutLoanDeadLeft (α := none) (τ := ReachAtom) (τ' := ReachLoan) rfl rfl
    .empty ReachIntroDeriv

noncomputable def ReachDeadElem :
    Gen ReachD ReachΔ ReachΓ .covariant ReachLoan ReachLoan :=
  .base (.covariant ReachDeadDeriv)

/-- `[mutLoanSame, subst@mutLoan, mutLoanDeadLeft]` — the same reachable
prefix as `ReachInteriorChain`, closed by an elimination instead of a
comparison. -/
noncomputable def ReachCancelChain :
    GenChain ReachD ReachΔ ReachΓ .covariant ReachAtom ReachLoan :=
  .cons ReachHeadElem
    (.cons ReachConcreteBlock (.single ReachDeadElem))

/-! ## Reachability — the `ReachInteriorChain` normalisation, verbatim -/

theorem ReachDeadElem_npromo : ReachDeadElem.npromoAt = 0 := rfl

theorem ReachDeadElem_declSize : ReachDeadElem.declSize = 0 := rfl

theorem ReachCancel_mle_parent :
    MLe ReachCancelChain.measure ReachParent.measure := by
  rw [ReachParent_measure_eq_simple]
  have hdecl := ReachConcreteBlock_decl
  simp only [MLe, ReachCancelChain, ReachSimpleParent, GenChain.measure,
    GenChain.npromoAt, GenChain.decl, GenChain.mass]
  rw [ReachConcreteBlock_npromo, ReachBornBlock_decl, ReachDeadElem_npromo,
    ReachDeadElem_declSize]
  refine ⟨by omega, Or.inl ?_⟩
  omega

theorem ReachDeadElem_handOut : ReachDeadElem.handOut? = none := rfl

theorem ReachDeadElem_isRefl : ReachDeadElem.isRefl? = none := rfl

theorem ReachDeadElem_pushFlip : ReachDeadElem.pushFlip? = none := rfl

theorem ReachCancel_normal : ReachCancelChain.Normal :=
  ⟨ReachHeadElem_handOut, ReachConcreteBlock_handOut, ReachDeadElem_handOut⟩

theorem ReachCancel_noRefl : ReachCancelChain.NoRefl :=
  ⟨ReachHeadElem_noRefl, ReachConcreteBlock_noRefl, ReachDeadElem_isRefl⟩

theorem ReachCancel_flipFree : ReachCancelChain.FlipFree :=
  ⟨ReachHeadElem_noFlip, ReachConcreteBlock_noFlip, ReachDeadElem_pushFlip⟩

theorem ReachDead_nodes : ReachDeadElem.nodes = [] := by
  simp [ReachDeadElem, Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel,
    ReachDeadDeriv, ReachIntroDeriv, SubtypeT.skel, DerivSkel.nodes,
    SubTag.isUnfold]

theorem ReachCancel_nodes : ReachCancelChain.nodes = [] := by
  simp [ReachCancelChain, GenChain.nodes, ReachHeadElem_nodes,
    ReachConcreteBlock_nodes, ReachDead_nodes]

theorem ReachCancel_roots_covered :
    ∀ s ∈ ReachCancelChain.roots, Roots.Covers ReachParent.roots s := by
  intro s hs
  apply Roots.Covers.of_npromo_zero
  have hle := Roots.npromo_le_of_mem hs
  rw [GenChain.npromo_roots, ReachCancel_nodes] at hle
  simp only [List.length_nil] at hle
  omega

theorem ReachCancel_nodes_subperm :
    ReachCancelChain.nodes.Subperm ReachParent.nodes := by
  rw [ReachCancel_nodes]
  simp

theorem ReachCancel_allUses (S : GenKinds)
    (h : ReachParent.AllUses S) : ReachCancelChain.AllUses S := by
  have hp := (ReachParent_allUses_iff S).mp h
  have hsubst :=
    subst_permission_of_isBlock_uses ReachBornBlock ReachBornBlock_isBlock
      S hp.2
  exact ⟨hp.1, ReachConcreteBlock_uses S hsubst, trivial⟩

noncomputable def ReachCancelNormalised : Normalised ReachParent :=
  ⟨ReachCancelChain, ReachCancel_mle_parent, ReachCancel_normal,
    ReachCancel_noRefl, ReachCancel_roots_covered,
    ReachCancel_nodes_subperm, ReachCancel_flipFree,
    ReachCancel_allUses⟩

theorem ReachCancel_reachable : ReachCancelChain.Reachable :=
  GenChain.Reachable.normalise ReachParent ReachParent_reachable
    ReachCancelNormalised

/-! ## The five domain premises -/

theorem ReachDeadElem_forgetGate : ReachDeadElem.asForgetGate? = none := rfl

theorem ReachCancel_gateFree : ¬ ReachCancelChain.AnyGate := by
  intro h
  rcases h with hhead | hblock | hlast
  case inl =>
    rw [ReachHeadElem_forgetGate] at hhead
    exact Bool.noConfusion hhead
  case inr.inl =>
    rw [ReachConcreteBlock_forgetGate] at hblock
    exact Bool.noConfusion hblock
  case inr.inr =>
    change ReachDeadElem.asForgetGate?.isSome = true at hlast
    rw [ReachDeadElem_forgetGate] at hlast
    exact Bool.noConfusion hlast

theorem ReachCancel_headIntro : ReachCancelChain.HeadIsLoanIntroP :=
  Or.inl (Or.inl
    (Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase
      ReachHeadElem ReachHeadElem_intro))

/-! ## All four terminal outcomes decline -/

theorem ReachBlockDead_pairStep_none :
    ReachConcreteBlock.pairStep? ReachDeadElem = none :=
  Coverage.pairStep_none_of_blockL _ _ ReachConcreteBlock_isBlock

theorem ReachBlockDead_pairContract_none :
    ReachConcreteBlock.pairContract? ReachDeadElem = none :=
  Coverage.pairContract_none_of_blockL _ _ ReachConcreteBlock_isBlock

theorem ReachBlockDead_pairContractBlk_none :
    ReachConcreteBlock.pairContractBlk? ReachDeadElem = none :=
  Gen.pairContractBlk?_eq_none_of_noShrBorrow _ _
    ReachBlockDead_pairContract_none rfl ReachConcreteBlock_noShrBorrow rfl
      ReachConcreteBlock_noMutBorrow

theorem ReachCancel_not_contractible :
    ¬ ReachCancelChain.HasContractiblePair := by
  intro h
  rcases h with hstep | hblk | htailStep | htailBlk
  case inl =>
    exact ReachPrefix_not_contractible (Or.inl hstep)
  case inr.inl =>
    exact ReachPrefix_not_contractible (Or.inr hblk)
  case inr.inr.inl =>
    rw [ReachBlockDead_pairStep_none] at htailStep
    exact Bool.noConfusion htailStep
  case inr.inr.inr =>
    rw [ReachBlockDead_pairContractBlk_none] at htailBlk
    exact Bool.noConfusion htailBlk

theorem ReachDead_not_intro :
    ¬ (Gen.IsIntro ReachDeadElem ∨
      ReachDeadElem.asMutLoanRightLast?.isSome = true) := by
  rintro (h | h)
  case inl =>
    rcases h with hmut | hshr
    case inl => exact Bool.noConfusion hmut
    case inr => exact Bool.noConfusion hshr
  case inr =>
    exact Bool.noConfusion h

theorem ReachDead_noMutLoanRight :
    ReachDeadElem.asMutLoanRightLast? = none := rfl

theorem ReachCancel_not_lastIntro :
    ¬ ReachCancelChain.LastElemIsIntroP :=
  ReachDead_not_intro

theorem ReachCancel_not_endRead :
    ¬ ReachCancelChain.endReadFires := by
  change ¬ (Gen.IsMutLoanSameBase ReachConcreteBlock ∧
    Gen.IsBlock ReachDeadElem)
  intro h
  exact not_isMutLoanSameBase_of_isBlock ReachConcreteBlock
    ReachConcreteBlock_isBlock h.1

theorem ReachCancel_asMutLoanRight_none :
    ReachCancelChain.asMutLoanRight? = none := by
  simp only [ReachCancelChain, GenChain.asMutLoanRight?]
  rw [ReachDead_noMutLoanRight, ReachConcreteBlock_noMutLoanRight,
    ReachHeadElem_noMutLoanRight]

/-! ## Both interior escapes decline

Every nonempty suffix of the witness ends in the dead-loan elimination, whose
`asMutLoanB?` and `asShrLoanB?` are both `none`; so no suffix is a uniform
structural loan chain, and neither interior split can exist. -/

theorem ReachDead_asMutLoanB_none : ReachDeadElem.asMutLoanB? = none := rfl

theorem ReachDead_asShrLoanB_none : ReachDeadElem.asShrLoanB? = none := rfl

theorem ReachDeadSuffix_asMutLoan_none :
    (GenChain.single ReachDeadElem).asMutLoan? = none := by
  simp only [GenChain.asMutLoan?, ReachDead_asMutLoanB_none]

theorem asMutLoan?_cons_eq_none_of_tail {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : t.asMutLoan? = none) :
    (GenChain.cons g t).asMutLoan? = none := by
  cases hg : g.asMutLoanB? with
  | none => simp only [GenChain.asMutLoan?, hg, h]
  | some w => simp only [GenChain.asMutLoan?, hg, h]

theorem asShrLoan?_cons_eq_none_of_tail {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : t.asShrLoan? = none) :
    (GenChain.cons g t).asShrLoan? = none := by
  cases hg : g.asShrLoanB? with
  | none => simp only [GenChain.asShrLoan?, hg, h]
  | some w => simp only [GenChain.asShrLoan?, hg, h]

theorem ReachBlockDeadSuffix_asMutLoan_none :
    (GenChain.cons ReachConcreteBlock
      (GenChain.single ReachDeadElem)).asMutLoan? = none :=
  asMutLoan?_cons_eq_none_of_tail _ _ ReachDeadSuffix_asMutLoan_none

theorem ReachDeadSuffix_asShrLoan_none :
    (GenChain.single ReachDeadElem).asShrLoan? = none := by
  simp only [GenChain.asShrLoan?, ReachDead_asShrLoanB_none]

theorem ReachBlockDeadSuffix_asShrLoan_none :
    (GenChain.cons ReachConcreteBlock
      (GenChain.single ReachDeadElem)).asShrLoan? = none :=
  asShrLoan?_cons_eq_none_of_tail _ _ ReachDeadSuffix_asShrLoan_none

theorem ReachCancel_no_mutLoanSameInteriorData :
    ¬ Nonempty ReachCancelChain.MutLoanSameInteriorData := by
  rintro ⟨d⟩
  rcases d with ⟨split, right_read⟩
  rcases split with ⟨mid, left, right, whole, left_read⟩
  have hlen := congrArg chainLength whole
  rw [chainLength_append] at hlen
  have htarget : chainLength ReachCancelChain = 3 := rfl
  rw [htarget] at hlen
  cases left with
  | single g =>
      cases right with
      | single h =>
          change 1 + 1 = 3 at hlen
          omega
      | cons h t =>
          have ht : chainLength t = 1 := by
            change 1 + (1 + chainLength t) = 3 at hlen
            omega
          cases t with
          | single k =>
              have hwhole := whole
              change GenChain.cons g
                (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ReachHeadElem
                    (GenChain.cons ReachConcreteBlock
                      (GenChain.single ReachDeadElem)) at hwhole
              cases hwhole
              change (GenChain.cons ReachConcreteBlock
                (GenChain.single ReachDeadElem)).asMutLoan?.isSome =
                  true at right_read
              rw [ReachBlockDeadSuffix_asMutLoan_none] at right_read
              exact Bool.noConfusion right_read
          | cons k t' =>
              change 1 + chainLength t' = 1 at ht
              have htpos := chainLength_pos t'
              omega
  | cons g t =>
      cases t with
      | single h =>
          have hwhole := whole
          cases right with
          | single k =>
              change GenChain.cons g
                (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ReachHeadElem
                    (GenChain.cons ReachConcreteBlock
                      (GenChain.single ReachDeadElem)) at hwhole
              cases hwhole
              change (GenChain.single ReachDeadElem).asMutLoan?.isSome =
                true at right_read
              rw [ReachDeadSuffix_asMutLoan_none] at right_read
              exact Bool.noConfusion right_read
          | cons k t' =>
              change (1 + 1) + (1 + chainLength t') = 3 at hlen
              have htpos := chainLength_pos t'
              omega
      | cons h t' =>
          change (1 + (1 + chainLength t')) + chainLength right = 3 at hlen
          have htpos := chainLength_pos t'
          have hrpos := chainLength_pos right
          omega

theorem ReachCancel_no_shrLoanRightInteriorData :
    ¬ Nonempty ReachCancelChain.ShrLoanRightInteriorData := by
  rintro ⟨d⟩
  rcases d with ⟨split, right_read⟩
  rcases split with ⟨mid, left, right, whole, left_read⟩
  have hlen := congrArg chainLength whole
  rw [chainLength_append] at hlen
  have htarget : chainLength ReachCancelChain = 3 := rfl
  rw [htarget] at hlen
  cases left with
  | single g =>
      cases right with
      | single h =>
          change 1 + 1 = 3 at hlen
          omega
      | cons h t =>
          have ht : chainLength t = 1 := by
            change 1 + (1 + chainLength t) = 3 at hlen
            omega
          cases t with
          | single k =>
              have hwhole := whole
              change GenChain.cons g
                (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ReachHeadElem
                    (GenChain.cons ReachConcreteBlock
                      (GenChain.single ReachDeadElem)) at hwhole
              cases hwhole
              change (GenChain.cons ReachConcreteBlock
                (GenChain.single ReachDeadElem)).asShrLoan?.isSome =
                  true at right_read
              rw [ReachBlockDeadSuffix_asShrLoan_none] at right_read
              exact Bool.noConfusion right_read
          | cons k t' =>
              change 1 + chainLength t' = 1 at ht
              have htpos := chainLength_pos t'
              omega
  | cons g t =>
      cases t with
      | single h =>
          have hwhole := whole
          cases right with
          | single k =>
              change GenChain.cons g
                (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ReachHeadElem
                    (GenChain.cons ReachConcreteBlock
                      (GenChain.single ReachDeadElem)) at hwhole
              cases hwhole
              change (GenChain.single ReachDeadElem).asShrLoan?.isSome =
                true at right_read
              rw [ReachDeadSuffix_asShrLoan_none] at right_read
              exact Bool.noConfusion right_read
          | cons k t' =>
              change (1 + 1) + (1 + chainLength t') = 3 at hlen
              have htpos := chainLength_pos t'
              omega
      | cons h t' =>
          change (1 + (1 + chainLength t')) + chainLength right = 3 at hlen
          have htpos := chainLength_pos t'
          have hrpos := chainLength_pos right
          omega

/-! ## The refutation -/

theorem ReachCancel_refutes_LoanPrefixScanW4 :
    ReachCancelChain.Reachable ∧ ReachCancelChain.Normal ∧
      ¬ ReachCancelChain.AnyGate ∧ ReachCancelChain.NoRefl ∧
      ReachCancelChain.HeadIsLoanIntroP ∧
      ¬ ReachCancelChain.HasContractiblePair ∧
      ¬ ReachCancelChain.LastElemIsIntroP ∧
      ¬ ReachCancelChain.endReadFires ∧
      ReachCancelChain.asMutLoanRight?.isSome ≠ true ∧
      ¬ (Nonempty ReachCancelChain.MutLoanSameInteriorData ∨
        Nonempty ReachCancelChain.ShrLoanRightInteriorData) := by
  refine ⟨ReachCancel_reachable, ReachCancel_normal, ReachCancel_gateFree,
    ReachCancel_noRefl, ReachCancel_headIntro, ReachCancel_not_contractible,
    ReachCancel_not_lastIntro, ReachCancel_not_endRead, ?_, ?_⟩
  · rw [ReachCancel_asMutLoanRight_none]
    exact Bool.noConfusion
  · rintro (hmut | hshr)
    case inl => exact ReachCancel_no_mutLoanSameInteriorData hmut
    case inr => exact ReachCancel_no_shrLoanRightInteriorData hshr

theorem not_LoanPrefixScanW4 :
    ¬ Block1HloanRepaired.LoanPrefixScanW4 := by
  intro H
  obtain ⟨hr, hn, hg, hnr, hhead, hpair, hlast, hend, hright, hno⟩ :=
    ReachCancel_refutes_LoanPrefixScanW4
  exact hno (H ReachCancelChain hr hn hg hnr hhead hpair hlast hend hright)

/-- The same witness refutes the consumer proposition directly: `W4`'s six
disjuncts are exactly the four terminal outcomes plus the two interior
escapes. -/
theorem not_GateFreeLoanDichotomyW4 :
    ¬ Block1HloanRepaired.GateFreeLoanDichotomyW4 := by
  intro H
  obtain ⟨hr, hn, hg, hnr, hhead, hpair, hlast, hend, hright, hno⟩ :=
    ReachCancel_refutes_LoanPrefixScanW4
  rcases H ReachCancelChain hr hn hg hnr hhead with
    h | h | h | h | h | h
  case inl => exact hpair h
  case inr.inl => exact hlast h
  case inr.inr.inl => exact hend h
  case inr.inr.inr.inl => exact hright h
  case inr.inr.inr.inr.inl => exact hno (Or.inl h)
  case inr.inr.inr.inr.inr => exact hno (Or.inr h)

end Block1HloanClose
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1HloanClose.ReachCancel_reachable
#print axioms BorrowCheck.BC.Block1HloanClose.ReachCancel_not_contractible
#print axioms BorrowCheck.BC.Block1HloanClose.ReachCancel_no_mutLoanSameInteriorData
#print axioms BorrowCheck.BC.Block1HloanClose.ReachCancel_no_shrLoanRightInteriorData
#print axioms BorrowCheck.BC.Block1HloanClose.ReachCancel_refutes_LoanPrefixScanW4
#print axioms BorrowCheck.BC.Block1HloanClose.not_LoanPrefixScanW4
#print axioms BorrowCheck.BC.Block1HloanClose.not_GateFreeLoanDichotomyW4
end Audit
