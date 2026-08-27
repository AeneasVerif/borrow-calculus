import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW5

/-! # W6 — is `LoanPrefixScanW5` false on a `mutLoanRight` head?

`Block1HloanClose.ReachCancelChain` refuted `LoanPrefixScanW4` with

```text
[ mutLoanSame , subst@mutLoan , mutLoanDeadLeft ]
```

and `Block1HloanW5` serves it with the interior loan-cancellation escape, whose
prefix reader is `GenChain.asMutLoanSame?`.  ⚠ `HeadIsLoanIntroP` admits a
**second** head shape — `g.asMutLoanRightLast?.isSome = true`, i.e.
`Subtype-MutableLoan-Right` — and at `covariant` the prefix reader
`SubtypeVT.descMutLoanSame?` matches `mutLoanSame` **only**.  So the same family
with a `mutLoanRight` head fires neither W5 interior reader.

This module settles it: the family is reachable, satisfies every premise, and
escapes all five `W5Escape` disjuncts.  ⛔ **`LoanPrefixScanW5` is false.**

⭐ The reachability route is `ReachCancelChain`'s, unchanged — which is only
possible because `SubtypeT.npromo` charges **no** `+1` for `mutLoanRight`
(`SubtypeTMeasure.lean:167`: `h.npromo + hf.npromo`; the `+1`s are on the ADT
unfoldings).  Had the promotion been charged, `MLe`'s first component would have
blocked this parent and the family would have been unreachable by this route.
-/

namespace BorrowCheck.BC
namespace Block1HloanClose

/-- `ReachAtom` is a tuple of literals, hence forgettable at any `inside`. -/
def ReachAtomForget : ForgettableT ReachD ReachΔ ReachΓ true ReachAtom :=
  .tuple (τs := [ReachLeaf, ReachLeaf, ReachLeaf]) rfl
    (fun i hi => .lit (τ_lit := .bool) (by
      -- ⚠ the case split lives in the `Prop` equality, not in the `Type`-valued
      -- `ForgettableT`: `Or.casesOn` cannot eliminate into `Type`.
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
        simp only [List.length_cons, List.length_nil] at hi
        omega
      rcases hi' with rfl | rfl | rfl
      case inl => rfl
      case inr.inl => rfl
      case inr.inr => rfl))

/-- The head, as `Subtype-MutableLoan-Right` instead of `-Same`.  The killed-context
premise is reflexivity and the forgettability premise is the tuple above, so the
derivation charges no promotion and no ADT node. -/
def ReachRightDeriv : SubtypeT ReachD ReachΔ ReachΓ ReachAtom ReachLoan :=
  .mutLoanRight (α := none) (τ := ReachAtom) (τ' := ReachAtom) rfl rfl
    (.refl rfl) ReachAtomForget

noncomputable def ReachRightElem :
    Gen ReachD ReachΔ ReachΓ .covariant ReachAtom ReachLoan :=
  .base (.covariant ReachRightDeriv)

/-- `[mutLoanRight, subst@mutLoan, mutLoanDeadLeft]`. -/
noncomputable def ReachRightCancelChain :
    GenChain ReachD ReachΔ ReachΓ .covariant ReachAtom ReachLoan :=
  .cons ReachRightElem
    (.cons ReachConcreteBlock (.single ReachDeadElem))

/-! ## §1 — reachability, by `ReachCancelChain`'s route -/

theorem ReachRightElem_npromo : ReachRightElem.npromoAt = 0 := by
  simp [ReachRightElem, Gen.npromoAt, SubtypeVT.npromo, SubtypeT.npromo,
    ReachRightDeriv, ReachAtomForget, ForgettableT.npromo, sumUpTo]

theorem ReachRightElem_declSize : ReachRightElem.declSize = 0 := rfl

theorem ReachRightElem_mass_wf : True := trivial

theorem ReachRightCancel_mle_parent :
    MLe ReachRightCancelChain.measure ReachParent.measure := by
  rw [ReachParent_measure_eq_simple]
  have hdecl := ReachConcreteBlock_decl
  simp only [MLe, ReachRightCancelChain, ReachSimpleParent, GenChain.measure,
    GenChain.npromoAt, GenChain.decl, GenChain.mass]
  rw [ReachConcreteBlock_npromo, ReachBornBlock_decl, ReachRightElem_npromo,
    ReachRightElem_declSize, ReachDeadElem_npromo, ReachDeadElem_declSize]
  refine ⟨by omega, Or.inl ?_⟩
  omega

theorem ReachRightElem_handOut : ReachRightElem.handOut? = none := rfl

theorem ReachRightElem_isRefl : ReachRightElem.isRefl? = none := rfl

theorem ReachRightElem_pushFlip : ReachRightElem.pushFlip? = none := rfl

theorem ReachRightCancel_normal : ReachRightCancelChain.Normal :=
  ⟨ReachRightElem_handOut, ReachConcreteBlock_handOut, ReachDeadElem_handOut⟩

theorem ReachRightCancel_noRefl : ReachRightCancelChain.NoRefl :=
  ⟨ReachRightElem_isRefl, ReachConcreteBlock_noRefl, ReachDeadElem_isRefl⟩

theorem ReachRightCancel_flipFree : ReachRightCancelChain.FlipFree :=
  ⟨ReachRightElem_pushFlip, ReachConcreteBlock_noFlip, ReachDeadElem_pushFlip⟩

theorem ReachRightElem_nodes : ReachRightElem.nodes = [] := by
  simp [ReachRightElem, Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel,
    ReachRightDeriv, ReachAtomForget, SubtypeT.skel, ForgettableT.skel,
    DerivSkel.nodes, SubTag.isUnfold, listUpTo]

theorem ReachRightCancel_nodes : ReachRightCancelChain.nodes = [] := by
  simp [ReachRightCancelChain, GenChain.nodes, ReachRightElem_nodes,
    ReachConcreteBlock_nodes, ReachDead_nodes]

theorem ReachRightCancel_roots_covered :
    ∀ s ∈ ReachRightCancelChain.roots, Roots.Covers ReachParent.roots s := by
  intro s hs
  apply Roots.Covers.of_npromo_zero
  have hle := Roots.npromo_le_of_mem hs
  rw [GenChain.npromo_roots, ReachRightCancel_nodes] at hle
  simp only [List.length_nil] at hle
  omega

theorem ReachRightCancel_nodes_subperm :
    ReachRightCancelChain.nodes.Subperm ReachParent.nodes := by
  rw [ReachRightCancel_nodes]
  simp

theorem ReachRightCancel_allUses (S : GenKinds)
    (h : ReachParent.AllUses S) : ReachRightCancelChain.AllUses S := by
  have hp := (ReachParent_allUses_iff S).mp h
  have hsubst :=
    subst_permission_of_isBlock_uses ReachBornBlock ReachBornBlock_isBlock
      S hp.2
  exact ⟨trivial, ReachConcreteBlock_uses S hsubst, trivial⟩

noncomputable def ReachRightCancelNormalised : Normalised ReachParent :=
  ⟨ReachRightCancelChain, ReachRightCancel_mle_parent, ReachRightCancel_normal,
    ReachRightCancel_noRefl, ReachRightCancel_roots_covered,
    ReachRightCancel_nodes_subperm, ReachRightCancel_flipFree,
    ReachRightCancel_allUses⟩

theorem ReachRightCancel_reachable : ReachRightCancelChain.Reachable :=
  GenChain.Reachable.normalise ReachParent ReachParent_reachable
    ReachRightCancelNormalised

/-! ## §2 — the domain premises -/

theorem ReachRightElem_forgetGate : ReachRightElem.asForgetGate? = none := rfl

theorem ReachRightCancel_gateFree : ¬ ReachRightCancelChain.AnyGate := by
  intro h
  rcases h with hhead | hblock | hlast
  case inl =>
    rw [ReachRightElem_forgetGate] at hhead
    exact Bool.noConfusion hhead
  case inr.inl =>
    rw [ReachConcreteBlock_forgetGate] at hblock
    exact Bool.noConfusion hblock
  case inr.inr =>
    change ReachDeadElem.asForgetGate?.isSome = true at hlast
    rw [ReachDeadElem_forgetGate] at hlast
    exact Bool.noConfusion hlast

/-- ⭐ The head is a loan introduction via the **second** disjunct of
`HeadIsLoanIntroP` — the one `asMutLoanSame?` cannot read. -/
theorem ReachRightElem_mutLoanRightLast :
    ReachRightElem.asMutLoanRightLast?.isSome = true := rfl

theorem ReachRightCancel_headIntro : ReachRightCancelChain.HeadIsLoanIntroP :=
  Or.inr ReachRightElem_mutLoanRightLast

/-! ## §3 — all five `W5Escape` disjuncts, and the two old ones, decline -/

theorem ReachRightBlock_pairStep_none :
    ReachRightElem.pairStep? ReachConcreteBlock = none :=
  Coverage.pairStep_none_of_blockR _ _ ReachConcreteBlock_isBlock

theorem ReachRightBlock_pairContract_none :
    ReachRightElem.pairContract? ReachConcreteBlock = none :=
  Coverage.pairContract_none_of_blockR _ _ ReachConcreteBlock_isBlock

theorem ReachRightBlock_pairContractBlk_none :
    ReachRightElem.pairContractBlk? ReachConcreteBlock = none :=
  Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _
    ReachRightBlock_pairContract_none ReachConcreteBlock_noShrBorrow
    ReachConcreteBlock_noMutBorrow

theorem ReachRightCancel_not_contractible :
    ¬ ReachRightCancelChain.HasContractiblePair := by
  intro h
  rcases h with hstep | hblk | htailStep | htailBlk
  case inl =>
    rw [ReachRightBlock_pairStep_none] at hstep
    exact Bool.noConfusion hstep
  case inr.inl =>
    rw [ReachRightBlock_pairContractBlk_none] at hblk
    exact Bool.noConfusion hblk
  case inr.inr.inl =>
    rw [ReachBlockDead_pairStep_none] at htailStep
    exact Bool.noConfusion htailStep
  case inr.inr.inr =>
    rw [ReachBlockDead_pairContractBlk_none] at htailBlk
    exact Bool.noConfusion htailBlk

theorem ReachRightCancel_not_lastIntro :
    ¬ ReachRightCancelChain.LastElemIsIntroP :=
  ReachDead_not_intro

theorem ReachRightCancel_not_endRead :
    ¬ ReachRightCancelChain.endReadFires := by
  change ¬ (Gen.IsMutLoanSameBase ReachConcreteBlock ∧
    Gen.IsBlock ReachDeadElem)
  intro h
  exact not_isMutLoanSameBase_of_isBlock ReachConcreteBlock
    ReachConcreteBlock_isBlock h.1

/-- ⭐ The shifted-head route of `asMutLoanRight?` needs the whole suffix to be a
uniform structural mutable loan (`t.asMutLoan?`).  The dead-loan elimination is
not one, so the head's own `mutLoanRight` cannot be shifted across the block. -/
theorem ReachRightCancel_asMutLoanRight_none :
    ReachRightCancelChain.asMutLoanRight? = none := by
  cases hg : ReachRightElem.asMutLoanRightLast? with
  | none =>
      simp only [ReachRightCancelChain, GenChain.asMutLoanRight?,
        ReachDead_noMutLoanRight, ReachConcreteBlock_noMutLoanRight,
        ReachBlockDeadSuffix_asMutLoan_none, hg]
  | some wg =>
      simp only [ReachRightCancelChain, GenChain.asMutLoanRight?,
        ReachDead_noMutLoanRight, ReachConcreteBlock_noMutLoanRight,
        ReachBlockDeadSuffix_asMutLoan_none, hg]

/-! ### The prefix reader declines — this is what W5's escapes need -/

theorem mutAsMutLoanSameLast_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asMutLoanSameLast? = none) :
    (Gen.castParts hx hy g).1.asMutLoanSameLast? = none := by
  subst hx
  subst hy
  exact h

theorem mutAsShrLoanRightLast_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asShrLoanRightLast? = none) :
    (Gen.castParts hx hy g).1.asShrLoanRightLast? = none := by
  subst hx
  subst hy
  exact h

theorem ReachConcreteBlock_noMutLoanSame :
    ReachConcreteBlock.asMutLoanSameLast? = none := by
  unfold ReachConcreteBlock
  have hraw : ReachConcreteBlockRaw.asMutLoanSameLast? = none := rfl
  exact mutAsMutLoanSameLast_eq_none_of_castParts _ _ _ hraw

theorem ReachConcreteBlock_noShrLoanRight :
    ReachConcreteBlock.asShrLoanRightLast? = none := by
  unfold ReachConcreteBlock
  have hraw : ReachConcreteBlockRaw.asShrLoanRightLast? = none := rfl
  exact mutAsShrLoanRightLast_eq_none_of_castParts _ _ _ hraw

theorem ReachRightElem_noMutLoanSame :
    ReachRightElem.asMutLoanSameLast? = none := rfl

theorem ReachRightElem_noShrLoanRight :
    ReachRightElem.asShrLoanRightLast? = none := rfl

theorem ReachRightPrefix_noMutLoanSame :
    (GenChain.cons ReachRightElem
      (GenChain.single ReachConcreteBlock)).asMutLoanSame? = none :=
  GenChain.asMutLoanSame?_cons_single_eq_none _ _
    ReachConcreteBlock_noMutLoanSame
    (GenChain.endReadArm?_eq_none_of_head _ _ ReachRightElem_noMutLoanSame)

theorem ReachRightSingle_noMutLoanSame :
    (GenChain.single ReachRightElem).asMutLoanSame? = none := by
  simp only [GenChain.asMutLoanSame?, ReachRightElem_noMutLoanSame]

theorem ReachRightSingle_noShrLoanRight :
    (GenChain.single ReachRightElem).asShrLoanRight? = none := by
  simp only [GenChain.asShrLoanRight?, ReachRightElem_noShrLoanRight]

theorem ReachRightPrefix_noShrLoanRight :
    (GenChain.cons ReachRightElem
      (GenChain.single ReachConcreteBlock)).asShrLoanRight? = none :=
  GenChain.asShrLoanRight?_cons_single_eq_none _ _
    ReachConcreteBlock_noShrLoanRight
    (GenChain.shrEndReadArm?_eq_none_of_head _ _ ReachRightElem_noShrLoanRight)

/-- The split enumeration: on a three-element chain the prefix is either
`[head]` or `[head, block]`, and **neither** fires `asMutLoanSame?`. -/
theorem ReachRightCancel_no_mutSplit
    (s : ReachRightCancelChain.MutLoanSameInteriorSplit) : False := by
  rcases s with ⟨mid, left, right, whole, left_read⟩
  have hlen := congrArg chainLength whole
  rw [chainLength_append] at hlen
  have htarget : chainLength ReachRightCancelChain = 3 := rfl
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
              change GenChain.cons g (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ReachRightElem
                    (GenChain.cons ReachConcreteBlock
                      (GenChain.single ReachDeadElem)) at hwhole
              cases hwhole
              rw [ReachRightSingle_noMutLoanSame] at left_read
              exact Bool.noConfusion left_read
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
              change GenChain.cons g (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ReachRightElem
                    (GenChain.cons ReachConcreteBlock
                      (GenChain.single ReachDeadElem)) at hwhole
              cases hwhole
              rw [ReachRightPrefix_noMutLoanSame] at left_read
              exact Bool.noConfusion left_read
          | cons k t' =>
              change (1 + 1) + (1 + chainLength t') = 3 at hlen
              have htpos := chainLength_pos t'
              omega
      | cons h t' =>
          change (1 + (1 + chainLength t')) + chainLength right = 3 at hlen
          have htpos := chainLength_pos t'
          have hrpos := chainLength_pos right
          omega

theorem ReachRightCancel_no_shrSplit
    (s : ReachRightCancelChain.ShrLoanRightInteriorSplit) : False := by
  rcases s with ⟨mid, left, right, whole, left_read⟩
  have hlen := congrArg chainLength whole
  rw [chainLength_append] at hlen
  have htarget : chainLength ReachRightCancelChain = 3 := rfl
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
              change GenChain.cons g (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ReachRightElem
                    (GenChain.cons ReachConcreteBlock
                      (GenChain.single ReachDeadElem)) at hwhole
              cases hwhole
              rw [ReachRightSingle_noShrLoanRight] at left_read
              exact Bool.noConfusion left_read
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
              change GenChain.cons g (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ReachRightElem
                    (GenChain.cons ReachConcreteBlock
                      (GenChain.single ReachDeadElem)) at hwhole
              cases hwhole
              rw [ReachRightPrefix_noShrLoanRight] at left_read
              exact Bool.noConfusion left_read
          | cons k t' =>
              change (1 + 1) + (1 + chainLength t') = 3 at hlen
              have htpos := chainLength_pos t'
              omega
      | cons h t' =>
          change (1 + (1 + chainLength t')) + chainLength right = 3 at hlen
          have htpos := chainLength_pos t'
          have hrpos := chainLength_pos right
          omega

theorem ReachRightCancel_no_escape :
    ¬ Block1HloanW5.W5Escape ReachRightCancelChain := by
  intro h
  rcases h with hend | hright | hmut | hshr | hcancel
  case inl => exact ReachRightCancel_not_endRead hend
  case inr.inl =>
    rw [ReachRightCancel_asMutLoanRight_none] at hright
    exact Bool.noConfusion hright
  case inr.inr.inl =>
    exact ReachRightCancel_no_mutSplit (Classical.choice hmut).split
  case inr.inr.inr.inl =>
    exact ReachRightCancel_no_shrSplit (Classical.choice hshr).split
  case inr.inr.inr.inr =>
    cases Classical.choice hcancel with
    | mutable d => exact ReachRightCancel_no_mutSplit d.split
    | shared d => exact ReachRightCancel_no_shrSplit d.split

/-! ## §4 — the verdict -/

theorem ReachRightCancel_refutes_LoanPrefixScanW5 :
    ReachRightCancelChain.Reachable ∧ ReachRightCancelChain.Normal ∧
      ¬ ReachRightCancelChain.AnyGate ∧ ReachRightCancelChain.NoRefl ∧
      ReachRightCancelChain.HeadIsLoanIntroP ∧
      ¬ ReachRightCancelChain.HasContractiblePair ∧
      ¬ ReachRightCancelChain.LastElemIsIntroP ∧
      ¬ ReachRightCancelChain.endReadFires ∧
      ReachRightCancelChain.asMutLoanRight?.isSome ≠ true ∧
      ¬ (Nonempty ReachRightCancelChain.MutLoanSameInteriorData ∨
        Nonempty ReachRightCancelChain.ShrLoanRightInteriorData ∨
        Nonempty ReachRightCancelChain.LoanCancelInteriorDataW5) := by
  refine ⟨ReachRightCancel_reachable, ReachRightCancel_normal,
    ReachRightCancel_gateFree, ReachRightCancel_noRefl,
    ReachRightCancel_headIntro, ReachRightCancel_not_contractible,
    ReachRightCancel_not_lastIntro, ReachRightCancel_not_endRead, ?_, ?_⟩
  · rw [ReachRightCancel_asMutLoanRight_none]
    exact Bool.noConfusion
  · rintro (hmut | hshr | hcancel)
    case inl => exact ReachRightCancel_no_mutSplit (Classical.choice hmut).split
    case inr.inl =>
      exact ReachRightCancel_no_shrSplit (Classical.choice hshr).split
    case inr.inr =>
      cases Classical.choice hcancel with
      | mutable d => exact ReachRightCancel_no_mutSplit d.split
      | shared d => exact ReachRightCancel_no_shrSplit d.split

/-- ⛔ **`LoanPrefixScanW5` is FALSE.** -/
theorem not_LoanPrefixScanW5 : ¬ Block1HloanW5.LoanPrefixScanW5 := by
  intro H
  obtain ⟨hr, hn, hg, hnr, hhead, hpair, hlast, hend, hright, hno⟩ :=
    ReachRightCancel_refutes_LoanPrefixScanW5
  exact hno (H ReachRightCancelChain hr hn hg hnr hhead hpair hlast hend hright)

/-- ⛔ …and so is the dichotomy it reduces to. -/
theorem not_GateFreeLoanDichotomyW5 :
    ¬ Block1HloanW5.GateFreeLoanDichotomyW5 := by
  intro H
  obtain ⟨hr, hn, hg, hnr, hhead, hpair, hlast, hend, hright, hno⟩ :=
    ReachRightCancel_refutes_LoanPrefixScanW5
  rcases H ReachRightCancelChain hr hn hg hnr hhead with
    h | h | h | h | h | h | h
  case inl => exact hpair h
  case inr.inl => exact hlast h
  case inr.inr.inl => exact hend h
  case inr.inr.inr.inl => exact hright h
  case inr.inr.inr.inr.inl => exact hno (Or.inl h)
  case inr.inr.inr.inr.inr.inl => exact hno (Or.inr (Or.inl h))
  case inr.inr.inr.inr.inr.inr => exact hno (Or.inr (Or.inr h))

/-- ⛔ …and the escape-parametrised form at `W5Escape` — which is the honest
statement of what has to be widened. -/
theorem not_gateFreeLoanDichotomyE_W5Escape :
    ¬ Block1HloanW5.GateFreeLoanDichotomyE (D := ReachD) (Δ := ReachΔ)
        (Γ := ReachΓ) Block1HloanW5.W5Escape := by
  intro H
  rcases H ReachRightCancelChain ReachRightCancel_reachable
    ReachRightCancel_normal ReachRightCancel_gateFree ReachRightCancel_noRefl
    ReachRightCancel_headIntro with h | h | h
  case inl => exact ReachRightCancel_not_contractible h
  case inr.inl => exact ReachRightCancel_not_lastIntro h
  case inr.inr => exact ReachRightCancel_no_escape h

end Block1HloanClose
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1HloanClose.ReachRightCancel_reachable
#print axioms BorrowCheck.BC.Block1HloanClose.ReachRightCancel_not_contractible
#print axioms BorrowCheck.BC.Block1HloanClose.ReachRightCancel_asMutLoanRight_none
#print axioms BorrowCheck.BC.Block1HloanClose.ReachRightCancel_no_mutSplit
#print axioms BorrowCheck.BC.Block1HloanClose.ReachRightCancel_no_shrSplit
#print axioms BorrowCheck.BC.Block1HloanClose.ReachRightCancel_no_escape
#print axioms BorrowCheck.BC.Block1HloanClose.ReachRightCancel_refutes_LoanPrefixScanW5
#print axioms BorrowCheck.BC.Block1HloanClose.not_LoanPrefixScanW5
#print axioms BorrowCheck.BC.Block1HloanClose.not_GateFreeLoanDichotomyW5
#print axioms BorrowCheck.BC.Block1HloanClose.not_gateFreeLoanDichotomyE_W5Escape
end Audit
