import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusGBL
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HgfClose
import BorrowCheck.BC.Proofs.Transitivity.Scratch.EndReadReduce
import BorrowCheck.BC.Proofs.Transitivity.Scratch.LoanEndReadFacts
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW3Refute

/-! # Repaired gate-free loan coverage interface -/

namespace BorrowCheck.BC
namespace Block1HloanRepaired

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
open Block1HloanClose

/-- The repaired structural residual adds the served interior-loan view and
states the reachability/normality premises available at its only call site. -/
def GateFreeLoanDichotomyW3 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → ¬ c.AnyGate → c.NoRefl →
    c.HeadIsLoanIntroP →
    c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ c.endReadFires ∨
      c.asMutLoanRight?.isSome = true ∨
      Nonempty c.MutLoanSameInteriorData

def GateFreeLoanDichotomyW4 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → ¬ c.AnyGate → c.NoRefl →
    c.HeadIsLoanIntroP →
    c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ c.endReadFires ∨
      c.asMutLoanRight?.isSome = true ∨
      Nonempty c.MutLoanSameInteriorData ∨
      Nonempty c.ShrLoanRightInteriorData

/-- The one remaining structural scan: once every existing terminal outcome
declines, a positioned mutable- or shared-loan interior split exists. -/
def LoanPrefixScanW4 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → ¬ c.AnyGate → c.NoRefl →
    c.HeadIsLoanIntroP →
    ¬ c.HasContractiblePair →
    ¬ c.LastElemIsIntroP →
    ¬ c.endReadFires →
    c.asMutLoanRight?.isSome ≠ true →
    Nonempty c.MutLoanSameInteriorData ∨
      Nonempty c.ShrLoanRightInteriorData

theorem GateFreeLoanDichotomyW4_of_scan
    (Hscan : LoanPrefixScanW4) : GateFreeLoanDichotomyW4 := by
  intro D Δ Γ a b c hr hn hg hnr hhead
  by_cases hpair : c.HasContractiblePair
  case pos =>
    exact Or.inl hpair
  case neg =>
    by_cases hlast : c.LastElemIsIntroP
    case pos =>
      exact Or.inr (Or.inl hlast)
    case neg =>
      by_cases hend : c.endReadFires
      case pos =>
        exact Or.inr (Or.inr (Or.inl hend))
      case neg =>
        by_cases hright : c.asMutLoanRight?.isSome = true
        case pos =>
          exact Or.inr (Or.inr (Or.inr (Or.inl hright)))
        case neg =>
          rcases Hscan c hr hn hg hnr hhead hpair hlast hend hright with
            hmut | hshr
          case inl =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmut))))
          case inr =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hshr))))

theorem ReachInterior_new_escape :
    Nonempty Block1HloanClose.ReachInteriorChain.MutLoanSameInteriorData :=
  ⟨Block1InteriorLoanArm.ReachInteriorData⟩

theorem ReachInterior_repaired_conclusion :
    Block1HloanClose.ReachInteriorChain.HasContractiblePair ∨
      Block1HloanClose.ReachInteriorChain.LastElemIsIntroP ∨
      Block1HloanClose.ReachInteriorChain.endReadFires ∨
      Block1HloanClose.ReachInteriorChain.asMutLoanRight?.isSome = true ∨
      Nonempty
        Block1HloanClose.ReachInteriorChain.MutLoanSameInteriorData :=
  Or.inr (Or.inr (Or.inr (Or.inr ReachInterior_new_escape)))

theorem ReachInterior_W4_conclusion :
    ReachInteriorChain.HasContractiblePair ∨
      ReachInteriorChain.LastElemIsIntroP ∨
      ReachInteriorChain.endReadFires ∨
      ReachInteriorChain.asMutLoanRight?.isSome = true ∨
      Nonempty ReachInteriorChain.MutLoanSameInteriorData ∨
      Nonempty ReachInteriorChain.ShrLoanRightInteriorData :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ReachInterior_new_escape))))

theorem ShrReachConcreteBlock_shrView :
    Block1HloanClose.ShrReachConcreteBlock.asShrLoanBlk?.isSome = true := by
  unfold ShrReachConcreteBlock
  have hraw :
      Block1HloanClose.ShrReachConcreteBlockRaw.asShrLoanBlk?.isSome =
        true := rfl
  have hcast :
      ∀ {x x' y y' : Value} (hx : x = x') (hy : y = y')
        (g : Gen Block1HloanClose.ShrReachD
          Block1HloanClose.ShrReachΔ Block1HloanClose.ShrReachΓ
          .covariant x y),
        g.asShrLoanBlk?.isSome = true →
          (Gen.castParts hx hy g).1.asShrLoanBlk?.isSome = true := by
    intro x x' y y' hx hy g h
    subst hx
    subst hy
    exact h
  exact hcast Block1HloanClose.ShrReachσConcrete_subst
    Block1HloanClose.ShrReachσConcrete_subst
    Block1HloanClose.ShrReachConcreteBlockRaw hraw

noncomputable def ShrReachInteriorSplit :
    Block1HloanClose.ShrReachInteriorChain.ShrLoanRightInteriorSplit where
  mid := Block1HloanClose.ShrReachLoan
  left := .cons Block1HloanClose.ShrReachHeadElem
    (.single Block1HloanClose.ShrReachConcreteBlock)
  right := .single
    (.base (.covariant Block1HloanClose.ShrReachCmpDeriv))
  whole := rfl
  left_read := by
    have hhead :=
      Block1HloanClose.asShrLoanRightLast_isSome_of_isShrLoanRightBase
        Block1HloanClose.ShrReachHeadElem
        Block1HloanClose.ShrReachHeadElem_intro
    exact GenChain.asShrLoanRight?_cons_single_isSome_of_arm _ _
      (GenChain.shrEndReadArm?_isSome _ _ hhead
        ShrReachConcreteBlock_shrView)

noncomputable def ShrReachInteriorData :
    Block1HloanClose.ShrReachInteriorChain.ShrLoanRightInteriorData where
  split := ShrReachInteriorSplit
  right_read := rfl

theorem ShrReachInterior_new_escape :
    Nonempty
      Block1HloanClose.ShrReachInteriorChain.ShrLoanRightInteriorData :=
  ⟨ShrReachInteriorData⟩

theorem ShrReachInterior_repaired_conclusion :
    Block1HloanClose.ShrReachInteriorChain.HasContractiblePair ∨
      Block1HloanClose.ShrReachInteriorChain.LastElemIsIntroP ∨
      Block1HloanClose.ShrReachInteriorChain.endReadFires ∨
      Block1HloanClose.ShrReachInteriorChain.asMutLoanRight?.isSome = true ∨
      Nonempty
        Block1HloanClose.ShrReachInteriorChain.MutLoanSameInteriorData ∨
      Nonempty
        Block1HloanClose.ShrReachInteriorChain.ShrLoanRightInteriorData :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ShrReachInterior_new_escape))))

theorem not_GateFreeLoanDichotomyW3 :
    ¬ GateFreeLoanDichotomyW3 := by
  intro H
  have h := H ShrReachInteriorChain ShrReachInterior_reachable
    ShrReachInterior_normal ShrReachInterior_gateFree ShrReachInterior_noRefl
    ShrReachInterior_headIntro
  rcases h with hpair | hlast | hend | hright | hinterior
  case inl =>
    exact ShrReachInterior_not_contractible hpair
  case inr.inl =>
    exact ShrReachInterior_not_lastIntro hlast
  case inr.inr.inl =>
    exact ShrReachInterior_not_endRead hend
  case inr.inr.inr.inl =>
    rw [ShrReachInterior_asMutLoanRight_none] at hright
    exact Bool.noConfusion hright
  case inr.inr.inr.inr =>
    exact ShrReachInterior_no_mutLoanSameInteriorData hinterior

theorem introViews_of_lastElemIsIntroP :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
      c.LastElemIsIntroP →
      c.asMutLoanSame?.isSome = true ∨
        c.asShrLoanRight?.isSome = true ∨
        c.asMutLoanRight?.isSome = true
  | _, _, .single g, h => by
      rcases h with h | h
      case inl =>
        rcases h with hmut | hshr
        case inl =>
          exact Or.inl (HoleWalk.asMutLoanSame?_single g hmut)
        case inr =>
          exact Or.inr (Or.inl (HoleWalk.asShrLoanRight?_single g hshr))
      case inr =>
        exact Or.inr (Or.inr (HoleWalk.asMutLoanRight?_single g h))
  | _, _, .cons g t, h => by
      rcases introViews_of_lastElemIsIntroP t h with hmut | hshr | hright
      case inl =>
        exact Or.inl (GenChain.asMutLoanSame?_isSome_cons g t hmut)
      case inr.inl =>
        exact Or.inr (Or.inl
          (GenChain.asShrLoanRight?_isSome_cons g t hshr))
      case inr.inr =>
        exact Or.inr (Or.inr
          (GenChain.asMutLoanRight?_isSome_cons g t hright))

theorem coveredPlusGBL_of_cancel
    (s : AdmittedState D Δ)
    (h : s.w.1.asLoanCancelBlk?.isSome = true) :
    Block1CoveredPlus.coveredPlusGBL s :=
  Block1CoveredPlus.coveredPlusGBL_of_covered s
    (H4RLoanView.covered_of_loanChainViewFires s
      (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem coveredPlusGBL_of_mutLoanSame
    (s : AdmittedState D Δ)
    (h : s.w.1.asMutLoanSame?.isSome = true) :
    Block1CoveredPlus.coveredPlusGBL s :=
  Block1CoveredPlus.coveredPlusGBL_of_covered s
    (H4RLoanView.covered_of_loanChainViewFires s (Or.inl h))

theorem coveredPlusGBL_of_shrLoanRight
    (s : AdmittedState D Δ)
    (h : s.w.1.asShrLoanRight?.isSome = true) :
    Block1CoveredPlus.coveredPlusGBL s :=
  Block1CoveredPlus.coveredPlusGBL_of_covered s
    (H4RLoanView.covered_of_loanChainViewFires s (Or.inr (Or.inl h)))

theorem interiorLoanDirect_of_data
    (s : AdmittedState D Δ) (hp : s.p = .covariant)
    (hd : Nonempty ((hp ▸ s.w.1).MutLoanSameInteriorData)) :
    s.InteriorLoanDirect := by
  rcases s with ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  dsimp at hp
  subst p
  exact ⟨{
    Γ := Γ
    a := a
    b := b
    hD := hD
    hwa := hwa
    hwb := hwb
    c := c
    hr := hr
    hf := hf
    w := w
    hw := hw
    recur := rec
    state_eq := rfl
    direct := Classical.choice hd }⟩

theorem interiorShrLoanDirect_of_data
    (s : AdmittedState D Δ) (hp : s.p = .covariant)
    (hd : Nonempty ((hp ▸ s.w.1).ShrLoanRightInteriorData)) :
    s.InteriorShrLoanDirect := by
  rcases s with ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  dsimp at hp
  subst p
  exact ⟨{
    Γ := Γ
    a := a
    b := b
    hD := hD
    hwa := hwa
    hwb := hwb
    c := c
    hr := hr
    hf := hf
    w := w
    hw := hw
    recur := rec
    state_eq := rfl
    direct := Classical.choice hd }⟩

/-- The repaired residual is fully served by the widened cover. The only
recursive-output consumer that remains is arm 13's existing demand core. -/
theorem coveredPlusGBL_of_dichotomyW3
    (Hloan : GateFreeLoanDichotomyW3)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (s : AdmittedState D Δ) (hp : s.p = .covariant)
    (hgate : ¬ s.w.1.AnyGate)
    (hhead : s.w.1.HeadIsLoanIntroP) :
    Block1CoveredPlus.coveredPlusGBL s := by
  rcases s with ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  dsimp at hp
  subst p
  let s' : AdmittedState D Δ := {
    Γ := Γ
    p := .covariant
    a := a
    b := b
    hD := hD
    hwa := hwa
    hwb := hwb
    c := c
    hr := hr
    hf := hf
    w := w
    hw := hw
    recur := rec }
  change Block1CoveredPlus.coveredPlusGBL s'
  have hrw : w.1.Reachable := .normalise c hr w
  have h := Hloan w.1 hrw
    w.2.2.1 hgate w.2.2.2.1 hhead
  rcases h with hpair | hlast | hend | hright | hinterior
  case inl =>
    exact coveredPlusGBL_of_cancel s'
      (GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair w.1 hpair)
  case inr.inl =>
    rcases introViews_of_lastElemIsIntroP w.1 hlast with
      hmut | hshr | hmlr
    case inl =>
      exact coveredPlusGBL_of_mutLoanSame s' hmut
    case inr.inl =>
      exact coveredPlusGBL_of_shrLoanRight s' hshr
    case inr.inr =>
      by_cases hcancel : w.1.asLoanCancelBlk?.isSome = true
      case pos =>
        exact coveredPlusGBL_of_cancel s' hcancel
      case neg =>
        have hstr : Block1LoanClassify.StrandedMutLoanRight s' :=
          ⟨rfl, hmlr, Bool.eq_false_iff.mpr (by
            intro ht
            exact hcancel ht)⟩
        exact Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s'
          (Block1HgfClose.coveredPlusGB_of_stranded_of_demandCore
            Hcore s' hstr)
  case inr.inr.inl =>
    exact coveredPlusGBL_of_mutLoanSame s'
      (EndReadReduce.endReadView_of_normal w.1 hend w.2.2.1)
  case inr.inr.inr.inl =>
    by_cases hcancel : w.1.asLoanCancelBlk?.isSome = true
    case pos =>
      exact coveredPlusGBL_of_cancel s' hcancel
    case neg =>
      have hstr : Block1LoanClassify.StrandedMutLoanRight s' :=
        ⟨rfl, hright, Bool.eq_false_iff.mpr (by
          intro ht
          exact hcancel ht)⟩
      exact Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s'
        (Block1HgfClose.coveredPlusGB_of_stranded_of_demandCore
          Hcore s' hstr)
  case inr.inr.inr.inr =>
    exact Block1CoveredPlus.coveredPlusGBL_of_interiorLoan s'
      (interiorLoanDirect_of_data s' rfl hinterior)

theorem coveredPlusGBL_of_dichotomyW4
    (Hloan : GateFreeLoanDichotomyW4)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (s : AdmittedState D Δ) (hp : s.p = .covariant)
    (hgate : ¬ s.w.1.AnyGate)
    (hhead : s.w.1.HeadIsLoanIntroP) :
    Block1CoveredPlus.coveredPlusGBL s := by
  rcases s with ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  dsimp at hp
  subst p
  let s' : AdmittedState D Δ := {
    Γ := Γ
    p := .covariant
    a := a
    b := b
    hD := hD
    hwa := hwa
    hwb := hwb
    c := c
    hr := hr
    hf := hf
    w := w
    hw := hw
    recur := rec }
  change Block1CoveredPlus.coveredPlusGBL s'
  have hrw : w.1.Reachable := .normalise c hr w
  have h := Hloan w.1 hrw
    w.2.2.1 hgate w.2.2.2.1 hhead
  rcases h with hpair | hlast | hend | hright | hinterior | hshrInterior
  case inl =>
    exact coveredPlusGBL_of_cancel s'
      (GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair w.1 hpair)
  case inr.inl =>
    rcases introViews_of_lastElemIsIntroP w.1 hlast with
      hmut | hshr | hmlr
    case inl =>
      exact coveredPlusGBL_of_mutLoanSame s' hmut
    case inr.inl =>
      exact coveredPlusGBL_of_shrLoanRight s' hshr
    case inr.inr =>
      by_cases hcancel : w.1.asLoanCancelBlk?.isSome = true
      case pos =>
        exact coveredPlusGBL_of_cancel s' hcancel
      case neg =>
        have hstr : Block1LoanClassify.StrandedMutLoanRight s' :=
          ⟨rfl, hmlr, Bool.eq_false_iff.mpr (by
            intro ht
            exact hcancel ht)⟩
        exact Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s'
          (Block1HgfClose.coveredPlusGB_of_stranded_of_demandCore
            Hcore s' hstr)
  case inr.inr.inl =>
    exact coveredPlusGBL_of_mutLoanSame s'
      (EndReadReduce.endReadView_of_normal w.1 hend w.2.2.1)
  case inr.inr.inr.inl =>
    by_cases hcancel : w.1.asLoanCancelBlk?.isSome = true
    case pos =>
      exact coveredPlusGBL_of_cancel s' hcancel
    case neg =>
      have hstr : Block1LoanClassify.StrandedMutLoanRight s' :=
        ⟨rfl, hright, Bool.eq_false_iff.mpr (by
          intro ht
          exact hcancel ht)⟩
      exact Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s'
        (Block1HgfClose.coveredPlusGB_of_stranded_of_demandCore
          Hcore s' hstr)
  case inr.inr.inr.inr.inl =>
    exact Block1CoveredPlus.coveredPlusGBL_of_interiorLoan s'
      (interiorLoanDirect_of_data s' rfl hinterior)
  case inr.inr.inr.inr.inr =>
    exact Block1CoveredPlus.coveredPlusGBL_of_interiorShrLoan s'
      (interiorShrLoanDirect_of_data s' rfl hshrInterior)

end Block1HloanRepaired
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1HloanRepaired.GateFreeLoanDichotomyW3
#print axioms BorrowCheck.BC.Block1HloanRepaired.ReachInterior_new_escape
#print axioms BorrowCheck.BC.Block1HloanRepaired.ReachInterior_repaired_conclusion
#print axioms BorrowCheck.BC.Block1HloanRepaired.ReachInterior_W4_conclusion
#print axioms BorrowCheck.BC.Block1HloanRepaired.introViews_of_lastElemIsIntroP
#print axioms BorrowCheck.BC.Block1HloanRepaired.interiorLoanDirect_of_data
#print axioms BorrowCheck.BC.Block1HloanRepaired.coveredPlusGBL_of_dichotomyW3
#print axioms BorrowCheck.BC.Block1HloanRepaired.GateFreeLoanDichotomyW4
#print axioms BorrowCheck.BC.Block1HloanRepaired.LoanPrefixScanW4
#print axioms BorrowCheck.BC.Block1HloanRepaired.GateFreeLoanDichotomyW4_of_scan
#print axioms BorrowCheck.BC.Block1HloanRepaired.ShrReachInterior_repaired_conclusion
#print axioms BorrowCheck.BC.Block1HloanRepaired.interiorShrLoanDirect_of_data
#print axioms BorrowCheck.BC.Block1HloanRepaired.coveredPlusGBL_of_dichotomyW4
#print axioms BorrowCheck.BC.Block1HloanRepaired.not_GateFreeLoanDichotomyW3
#print axioms BorrowCheck.BC.Block1HloanClose.ReachInterior_refutes_GateFreeLoanDichotomyW2
#print axioms BorrowCheck.BC.Block1HloanClose.ShrReachInterior_refutes_GateFreeLoanDichotomyW2
end Audit
