import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdNoSubst
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipLeg
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusGB
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvLoanFamily
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Route2Reach
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole8
import BorrowCheck.BC.Proofs.Transitivity.Scratch.EndReadReduce

/-! # The multi-element no-subst lift

The singleton trichotomy lifts over a chain once its singleton-view decline
premises are available at every position.  The exceptional branch is
positioned explicitly; it does not imply that either uniform block arm fires.
-/

namespace BorrowCheck.BC
namespace Block1NoSubstLift

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- The two exceptional outcomes of
`Block1ThirdNoSubst.single_noSubst_or_blkView`. -/
def _root_.BorrowCheck.BC.Gen.NoSubstException {a b : Value}
    (g : Gen D Δ Γ p a b) : Prop :=
  (Gen.asMutBorrowBlk? g).isSome = true ∨
    (match g with | Gen.flip _ => True | Gen.both _ _ => True | _ => False)

/-- A positioned exceptional element: the left disjunct is the head, while the
right disjunct recursively records a position in the tail. -/
def _root_.BorrowCheck.BC.GenChain.HasNoSubstException :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.NoSubstException
  | _, _, .cons g t => g.NoSubstException ∨ t.HasNoSubstException

/-- Exactly the six singleton chain-view declines consumed by the landed
singleton trichotomy. -/
def _root_.BorrowCheck.BC.Gen.SingletonStructuralDeclines {a b : Value}
    (g : Gen D Δ Γ p a b) (hnr : (GenChain.single g).NoRefl) : Prop :=
  GenChain.asBox? (GenChain.single g) hnr = none ∧
    GenChain.asTuple? (GenChain.single g) hnr = none ∧
    GenChain.asAdtHeader? (GenChain.single g) = none ∧
    GenChain.asMutLoan? (GenChain.single g) = none ∧
    GenChain.asShrLoan? (GenChain.single g) = none ∧
    GenChain.asShrBorrow? (GenChain.single g) = none

/-- The singleton decline premises at every chain position. -/
def _root_.BorrowCheck.BC.GenChain.AllSingletonStructuralDeclines :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.NoRefl → Prop
  | _, _, .single g, hnr => g.SingletonStructuralDeclines hnr
  | _, _, .cons g t, hnr =>
      g.SingletonStructuralDeclines hnr.1 ∧
        t.AllSingletonStructuralDeclines hnr.2

#print axioms BorrowCheck.BC.Block1ThirdNoSubst.single_noSubst_or_blkView

/-- The singleton result repackaged without a proof-dependent match. -/
theorem single_noSubst_or_exception
    {a b : Value} (g : Gen D Δ Γ p a b)
    (hn : (GenChain.single g).Normal)
    (hnr : (GenChain.single g).NoRefl)
    (hff : (GenChain.single g).FlipFree)
    (hd : g.SingletonStructuralDeclines hnr) :
    g.Uses GenKinds.noSubst ∨ g.NoSubstException := by
  have h := Block1ThirdNoSubst.single_noSubst_or_blkView g hn hnr hff
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  rcases h with h | h
  case inl =>
    exact Or.inl h
  case inr =>
    cases g with
    | base _ => exact Or.inr (by simpa [Gen.NoSubstException] using h)
    | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        exact Or.inr (by simpa [Gen.NoSubstException] using h)
    | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        exact Or.inr (by simpa [Gen.NoSubstException] using h)
    | flip _ => exact Or.inr (by simp [Gen.NoSubstException])
    | both _ _ => exact Or.inr (by simp [Gen.NoSubstException])

#print axioms BorrowCheck.BC.Block1NoSubstLift.single_noSubst_or_exception

/-- **The chain-level lift.** Every element is `noSubst`, or an exceptional
element occurs at a concrete head/tail position. -/
theorem chain_allNoSubst_or_witness :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      (hn : c.Normal) → (hnr : c.NoRefl) → (hff : c.FlipFree) →
      c.AllSingletonStructuralDeclines hnr →
      c.AllUses GenKinds.noSubst ∨ c.HasNoSubstException
  | _, _, .single g, hn, hnr, hff, hd => by
      rcases single_noSubst_or_exception g hn hnr hff hd with h | h
      case inl =>
        exact Or.inl h
      case inr =>
        exact Or.inr h
  | _, _, .cons g t, hn, hnr, hff, hd => by
      rcases single_noSubst_or_exception g hn.1 hnr.1 hff.1 hd.1 with hg | hg
      case inr =>
        exact Or.inr (Or.inl hg)
      case inl =>
        rcases chain_allNoSubst_or_witness t hn.2 hnr.2 hff.2 hd.2 with ht | ht
        case inl =>
          exact Or.inl ⟨hg, ht⟩
        case inr =>
          exact Or.inr (Or.inr ht)

#print axioms BorrowCheck.BC.Block1ThirdNoSubst.allCovBase_of_noSubst

/-- The `HallCov` form of the lift: the all-noSubst branch is converted to
`AllCovBase`; only the positioned exception branch remains. -/
theorem chain_allCovBase_or_witness
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hr : c.Reachable) (hn : c.Normal) (hnr : c.NoRefl) (hff : c.FlipFree)
    (hd : c.AllSingletonStructuralDeclines hnr) :
    c.AllCovBase ∨ c.HasNoSubstException := by
  rcases chain_allNoSubst_or_witness c hn hnr hff hd with hns | hex
  · exact Or.inl
      (Block1ThirdNoSubst.allCovBase_of_noSubst c hr hnr hff hns)
  · exact Or.inr hex

#print axioms BorrowCheck.BC.allElemBlkFlip_leg
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlusGB_of_coveredPlusG

/-- Uniform flip-aware block chains take the already-landed arm-21 route into
`coveredPlusGB`. -/
theorem coveredPlusGB_of_allElemBlkFlip
    (s : AdmittedState D Δ) (h : s.w.1.AllElemBlkFlip) :
    Block1CoveredPlus.coveredPlusGB s :=
  Block1CoveredPlus.coveredPlusGB_of_coveredPlusG s
    (allElemBlkFlip_leg s h)

/-- The positional obstruction exposed by the lift: a loan-introduction head
followed by a one-element symbolic block.  The block is in the tail, so neither
uniform block arm follows merely from its existence. -/
def _root_.BorrowCheck.BC.GenChain.TailBlockAfterLoanIntro :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single _ => False
  | _, _, .cons g t => Gen.IsMutLoanSameBase g ∧ t.IsSingleBlock

#print axioms BorrowCheck.BC.Coverage.mutLoanSameBase_elemProfile

/-- A mutable-loan-same introduction is not a direct or flipped mutable-borrow
block. -/
theorem isBlkFlip_false_of_isMutLoanSameBase
    {a b : Value} (hD : D.WellFormed) (g : Gen D Δ Γ p a b)
    (h : Gen.IsMutLoanSameBase g) : g.isBlkFlip = false := by
  cases g with
  | base hbase =>
      have hp := Coverage.mutLoanSameBase_elemProfile hD 0 (Gen.base hbase) h
      simp only [Gen.isBlkFlip, Gen.asMutBorrowBlk?, hp.2.2.2.2.1,
        Option.map_none, Option.isSome_none]
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

/-- A one-element symbolic block cannot satisfy `noSubst`. -/
theorem not_allUses_noSubst_of_isSingleBlock :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      c.IsSingleBlock → ¬ c.AllUses GenKinds.noSubst
  | _, _, .single g, hb => by
      cases g with
      | base _ => exact absurd hb id
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact id
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
      | flip _ => exact absurd hb id
      | both _ _ => exact absurd hb id
  | _, _, .cons _ _, hb => by
      exact absurd hb id

/-- The positioned obstruction is genuinely mixed: it is neither all-noSubst
nor uniformly block-shaped. -/
theorem tailBlockAfterLoanIntro_is_mixed
    {a b : Value} (hD : D.WellFormed)
    (c : GenChain D Δ Γ .covariant a b)
    (h : c.TailBlockAfterLoanIntro) :
    ¬ c.AllUses GenKinds.noSubst ∧ ¬ c.AllElemBlkFlip := by
  cases c with
  | single _ => exact absurd h id
  | cons g t =>
      refine ⟨?_, ?_⟩
      · intro hall
        exact not_allUses_noSubst_of_isSingleBlock t h.2 hall.2
      · intro hall
        have hfalse := isBlkFlip_false_of_isMutLoanSameBase hD g h.1
        have htrue : g.isBlkFlip = true := hall.1
        rw [hfalse] at htrue
        exact Bool.noConfusion htrue

#print axioms BorrowCheck.BC.Coverage.isMutLoanSameBase_inv_cov
#print axioms BorrowCheck.BC.Coverage.pairStep_none_of_blockR
#print axioms BorrowCheck.BC.Coverage.pairContract_none_of_blockR
#print axioms BorrowCheck.BC.Gen.asShrBorrowF?_eq_none_of_src_ne
#print axioms BorrowCheck.BC.Gen.pairContractBlk?_eq_none_of_noShrBorrow_base

/-- **The pair does not contract.** A mutable-loan-same `base` followed by any
single symbolic block makes both `pairStep?` and the block-aware
`pairContractBlk?` return `none`.  This is the reusable negative fact consumed
by any `HasContractiblePair` descent. -/
theorem not_hasContractiblePair_of_tailBlockAfterLoanIntro
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : c.TailBlockAfterLoanIntro) :
    ¬ c.HasContractiblePair := by
  cases c with
  | single _ => exact absurd h id
  | cons g t =>
      cases t with
      | cons _ _ => exact absurd h.2 id
      | single blk =>
          obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
            Coverage.isMutLoanSameBase_inv_cov h.1
          subst hg
          have hblock : Gen.IsBlock blk := h.2
          have hstep :
              (Gen.base (.covariant (SubtypeT.mutLoanSame hv hv' hin))).pairStep? blk =
                none :=
            Coverage.pairStep_none_of_blockR _ blk hblock
          have hpair :
              (Gen.base (.covariant (SubtypeT.mutLoanSame hv hv' hin))).pairContract? blk =
                none :=
            Coverage.pairContract_none_of_blockR _ blk hblock
          have hshr : blk.asShrBorrowF? = none :=
            Gen.asShrBorrowF?_eq_none_of_src_ne blk (by
              intro β σ heq
              rw [hv'] at heq
              exact Value.noConfusion heq)
          have hmut : blk.asMutBorrowBlkFF? = none := by
            cases hq : blk.asMutBorrowBlkFF? with
            | none => rfl
            | some v =>
                exact Value.noConfusion
                  (v.2.2.2.2.2.2.1.down.symm.trans hv')
          have hcontract :
              (Gen.base (.covariant (SubtypeT.mutLoanSame hv hv' hin))).pairContractBlk? blk =
                none :=
            Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ blk hpair hshr hmut
          intro hc
          rcases hc with hc | hc
          · rw [hstep] at hc
            exact absurd hc (by simp)
          · rw [hcontract] at hc
            exact absurd hc (by simp)

/-- The exact post-contraction residue: the loan-introduction head, a singleton
block tail, and the assertion that the tail is not a mutable-loan block. -/
def _root_.BorrowCheck.BC.GenChain.TailSingleNotMutLoanBlock :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single _ => False
  | _, _, .cons g t =>
      Gen.IsMutLoanSameBase g ∧ t.IsSingleBlock ∧ t.SingleNotMutLoanBlock

#print axioms BorrowCheck.BC.Route2Reach.isMutLoanBlock_of_isBlock_normal
#print axioms BorrowCheck.BC.Hole8.asMutLoanBlk?_isSome_of_isMutLoanBlock

/-- **The residue is absent from every normalised chain.**  Adjacency pins the
block source to a mutable loan; `Normal` excludes the only head-changing
substitution (`var`), so the block must be a mutable-loan block, contradicting
`SingleNotMutLoanBlock`. -/
theorem not_tailSingleNotMutLoanBlock_of_normal
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hn : c.Normal) : ¬ c.TailSingleNotMutLoanBlock := by
  cases c with
  | single _ => exact id
  | cons g t =>
      cases t with
      | cons _ _ =>
          intro h
          exact h.2.1
      | single blk =>
          intro h
          obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
            Coverage.isMutLoanSameBase_inv_cov h.1
          have hsrc : ∃ (β : Option Lifetime) (σ : Value),
              _ = Value.mutLoan β σ :=
            ⟨α, τ', hv'⟩
          have hmlb : Gen.IsMutLoanBlock blk :=
            Route2Reach.isMutLoanBlock_of_isBlock_normal blk h.2.1 hn.2 hsrc
          have hfire := Hole8.asMutLoanBlk?_isSome_of_isMutLoanBlock blk hmlb
          rw [h.2.2] at hfire
          exact absurd hfire (by simp)

#print axioms BorrowCheck.BC.EndReadReduce.endReadView_of_normal

/-- The actual normal residue needs no new arm: its positioned intro/block shape
is exactly the extended arm-9 end read. -/
theorem asMutLoanSame_isSome_of_tailBlockAfterLoanIntro_normal
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : c.TailBlockAfterLoanIntro) (hn : c.Normal) :
    (c.asMutLoanSame?).isSome = true := by
  apply EndReadReduce.endReadView_of_normal c
  · cases c with
    | single _ => exact absurd h id
    | cons g t =>
        cases t with
        | single blk => exact h
        | cons _ _ => exact absurd h.2 id
  · exact hn

/-- A symbolic block is not one of the three forget-gate rules.  Stated at
general variance so dependent elimination can inspect `Gen.flip`. -/
theorem asForgetGate_eq_none_of_isBlock
    {a b : Value} (g : Gen D Δ Γ p a b) (h : Gen.IsBlock g) :
    g.asForgetGate? = none := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | base _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

#print axioms BorrowCheck.BC.Block1NoSubstLift.asForgetGate_eq_none_of_isBlock

/-- The serving-gate widening does not claim this shape: its last element is a
symbolic block, and a block is never an `asForgetGate?` rule. -/
theorem not_endsInGate_of_tailBlockAfterLoanIntro
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : c.TailBlockAfterLoanIntro) : ¬ c.EndsInGate := by
  cases c with
  | single _ => exact absurd h id
  | cons _ t =>
      cases t with
      | cons _ _ => exact absurd h.2 id
      | single blk =>
          intro hend
          have hblock : Gen.IsBlock blk := h.2
          have hnone := asForgetGate_eq_none_of_isBlock blk hblock
          change blk.asForgetGate?.isSome = true at hend
          rw [hnone] at hend
          exact absurd hend (by simp)

/-- A reachable chain with the exact positioned shape is already a complete
machine-checked witness of the positional obstruction. -/
theorem tailBlockAfterLoanIntro_of_reachable_shape
    {a m b : Value} (g : Gen D Δ Γ .covariant a m)
    (t : GenChain D Δ Γ .covariant m b)
    (hr : (GenChain.cons g t).Reachable)
    (hg : Gen.IsMutLoanSameBase g) (ht : t.IsSingleBlock) :
    (GenChain.cons g t).Reachable ∧
      (GenChain.cons g t).TailBlockAfterLoanIntro :=
  ⟨hr, hg, ht⟩

#print axioms BorrowCheck.BC.Coverage.fallthrough_reachable_fresh_stamped

/-- **Concrete reachable family.** Every field chain produced by the stamped
`consAdt`/`adt` entry of `fallthrough_reachable_fresh_stamped` reaches the
positioned obstruction: a mutable-loan introduction at the head and a symbolic
block at the tail. -/
theorem stamped_field_reaches_tailBlockAfterLoanIntro
    {T : String} {n : Nat}
    {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' υs τf : List Value}
    {a b c₂ : Value} (hD : D.WellFormed) (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hms : ∀ k (hk : k < υs.length),
      Gen.IsMutLoanSameBase (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (p := .covariant) (.covariant (hf k hk))))
    (hw' : c₂ = .adt T αs'' τs'')
    (hlenα : αs'.length = αs''.length)
    (hα : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ : τs'.length = τs''.length)
    (hτ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j]
        (τs''[j]'(by omega)))
    (hbk : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ∀ w ∈ (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant ((SubtypeT.consAdt st hv hv' hadt hn hft hlenυ
            hf).stampAt 0)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant)
          (.covariant ((SubtypeT.adt hv' hw' hlenα hα hlenτ hτ).stampAt
            (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ
              hf).npromo))))).asAdtField? hD n,
      ∀ k hk hk',
        (w.fs k hk hk').Reachable ∧
          (w.fs k hk hk').TailBlockAfterLoanIntro := by
  intro w hw k hk hk'
  rcases Coverage.fallthrough_reachable_fresh_stamped hD st hv hv' hadt hn hft
      hlenυ hf hms hw' hlenα hα hlenτ hτ hbk w hw k hk hk' with
    ⟨hr, _, mid, gh, tl, heq, hhead, htail⟩
  refine ⟨hr, ?_⟩
  rw [heq]
  exact ⟨hhead, htail⟩

end Block1NoSubstLift
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Gen.NoSubstException
#print axioms BorrowCheck.BC.GenChain.HasNoSubstException
#print axioms BorrowCheck.BC.Gen.SingletonStructuralDeclines
#print axioms BorrowCheck.BC.GenChain.AllSingletonStructuralDeclines
#print axioms BorrowCheck.BC.Block1NoSubstLift.single_noSubst_or_exception
#print axioms BorrowCheck.BC.Block1NoSubstLift.chain_allNoSubst_or_witness
#print axioms BorrowCheck.BC.Block1NoSubstLift.chain_allCovBase_or_witness
#print axioms BorrowCheck.BC.Block1NoSubstLift.coveredPlusGB_of_allElemBlkFlip
#print axioms BorrowCheck.BC.GenChain.TailBlockAfterLoanIntro
#print axioms BorrowCheck.BC.Block1NoSubstLift.isBlkFlip_false_of_isMutLoanSameBase
#print axioms BorrowCheck.BC.Block1NoSubstLift.not_allUses_noSubst_of_isSingleBlock
#print axioms BorrowCheck.BC.Block1NoSubstLift.tailBlockAfterLoanIntro_is_mixed
#print axioms BorrowCheck.BC.Block1NoSubstLift.not_hasContractiblePair_of_tailBlockAfterLoanIntro
#print axioms BorrowCheck.BC.GenChain.TailSingleNotMutLoanBlock
#print axioms BorrowCheck.BC.Block1NoSubstLift.not_tailSingleNotMutLoanBlock_of_normal
#print axioms BorrowCheck.BC.Block1NoSubstLift.asMutLoanSame_isSome_of_tailBlockAfterLoanIntro_normal
#print axioms BorrowCheck.BC.Block1NoSubstLift.asForgetGate_eq_none_of_isBlock
#print axioms BorrowCheck.BC.Block1NoSubstLift.not_endsInGate_of_tailBlockAfterLoanIntro
#print axioms BorrowCheck.BC.Block1NoSubstLift.tailBlockAfterLoanIntro_of_reachable_shape
#print axioms BorrowCheck.BC.Block1NoSubstLift.stamped_field_reaches_tailBlockAfterLoanIntro
end Audit
