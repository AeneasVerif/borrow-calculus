import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW4Refute
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1InteriorLoanCancelArm

/-! # The W5 gate-free loan residual

`LoanPrefixScanW4` is false (`Block1HloanClose.not_LoanPrefixScanW4`): a loan
introduction and a dead-loan elimination separated by a symbolic block satisfy
every premise and neither W4 escape.  The repair adds the escape the new
`Block1InteriorLoanCancelArm.composeInteriorLoanCancel` arm serves, and this
module proves that the widened residual is fully consumed by the cover.

All three known refuters now enter served disjuncts:

| family | escape |
|---|---|
| `[mutLoanSame, subst@mutLoan, mutLoan]` | `MutLoanSameInteriorData` |
| `[shrLoanRight, subst@shrLoan, shrLoan]` | `ShrLoanRightInteriorData` |
| `[mutLoanSame, subst@mutLoan, mutLoanDeadLeft]` | `LoanCancelInteriorDataW5` |
-/

namespace BorrowCheck.BC
namespace Block1HloanW5

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
open Block1HloanClose

/-! ## §1 — the refuting family enters the new escape -/

theorem ReachDeadSuffix_runDeadLeft :
    (GenChain.single ReachDeadElem).asMutLoanRunDeadLeft?.isSome = true := rfl

noncomputable def ReachCancelSplit :
    ReachCancelChain.MutLoanSameInteriorSplit where
  mid := ReachLoan
  left := .cons ReachHeadElem (.single ReachConcreteBlock)
  right := .single ReachDeadElem
  whole := rfl
  left_read := by
    have hhead :=
      Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase
        ReachHeadElem ReachHeadElem_intro
    exact GenChain.asMutLoanSame?_cons_single_isSome_of_arm _ _
      (GenChain.endReadArm?_isSome _ _ hhead
        Block1InteriorLoanArm.ReachConcreteBlock_loanView)

noncomputable def ReachCancelData :
    ReachCancelChain.MutLoanCancelInteriorData where
  split := ReachCancelSplit
  right_read := ReachDeadSuffix_runDeadLeft

theorem ReachCancel_new_escape :
    Nonempty ReachCancelChain.LoanCancelInteriorDataW5 :=
  ⟨.mutable ReachCancelData⟩

/-! ## §2 — the widened residual -/

/-- The W4 residual plus the interior loan-cancellation escape. -/
def GateFreeLoanDichotomyW5 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → ¬ c.AnyGate → c.NoRefl →
    c.HeadIsLoanIntroP →
    c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ c.endReadFires ∨
      c.asMutLoanRight?.isSome = true ∨
      Nonempty c.MutLoanSameInteriorData ∨
      Nonempty c.ShrLoanRightInteriorData ∨
      Nonempty c.LoanCancelInteriorDataW5

/-- The remaining structural scan, with the cancellation escape added. -/
def LoanPrefixScanW5 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → ¬ c.AnyGate → c.NoRefl →
    c.HeadIsLoanIntroP →
    ¬ c.HasContractiblePair →
    ¬ c.LastElemIsIntroP →
    ¬ c.endReadFires →
    c.asMutLoanRight?.isSome ≠ true →
    Nonempty c.MutLoanSameInteriorData ∨
      Nonempty c.ShrLoanRightInteriorData ∨
      Nonempty c.LoanCancelInteriorDataW5

theorem GateFreeLoanDichotomyW5_of_scan
    (Hscan : LoanPrefixScanW5) : GateFreeLoanDichotomyW5 := by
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
            hmut | hshr | hcancel
          case inl =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmut))))
          case inr.inl =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hshr)))))
          case inr.inr =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcancel)))))

/-- W4 injects into W5: the widening is additive. -/
theorem gateFreeLoanDichotomyW5_of_W4
    (H : Block1HloanRepaired.GateFreeLoanDichotomyW4) :
    GateFreeLoanDichotomyW5 := by
  intro D Δ Γ a b c hr hn hg hnr hhead
  rcases H c hr hn hg hnr hhead with h | h | h | h | h | h
  case inl => exact Or.inl h
  case inr.inl => exact Or.inr (Or.inl h)
  case inr.inr.inl => exact Or.inr (Or.inr (Or.inl h))
  case inr.inr.inr.inl => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  case inr.inr.inr.inr.inl =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  case inr.inr.inr.inr.inr =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-! ## §3 — the new escape is served -/

theorem interiorLoanCancelDirect_of_data
    (s : AdmittedState D Δ) (hp : s.p = .covariant)
    (hd : Nonempty ((hp ▸ s.w.1).LoanCancelInteriorDataW5)) :
    s.InteriorLoanCancelDirect := by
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
    direct := (Classical.choice hd).toFull }⟩

/-- The W5 residual is fully consumed by the widened cover.  The only
recursive-output consumer that remains is arm 13's existing demand core. -/
theorem coveredPlusGBL_of_dichotomyW5
    (Hloan : GateFreeLoanDichotomyW5)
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
  have h := Hloan w.1 hrw w.2.2.1 hgate w.2.2.2.1 hhead
  rcases h with hpair | hlast | hend | hright | hinterior | hshrInterior |
    hcancel
  case inl =>
    exact Block1HloanRepaired.coveredPlusGBL_of_cancel s'
      (GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair w.1 hpair)
  case inr.inl =>
    rcases Block1HloanRepaired.introViews_of_lastElemIsIntroP w.1 hlast with
      hmut | hshr | hmlr
    case inl =>
      exact Block1HloanRepaired.coveredPlusGBL_of_mutLoanSame s' hmut
    case inr.inl =>
      exact Block1HloanRepaired.coveredPlusGBL_of_shrLoanRight s' hshr
    case inr.inr =>
      by_cases hcancelBlk : w.1.asLoanCancelBlk?.isSome = true
      case pos =>
        exact Block1HloanRepaired.coveredPlusGBL_of_cancel s' hcancelBlk
      case neg =>
        have hstr : Block1LoanClassify.StrandedMutLoanRight s' :=
          ⟨rfl, hmlr, Bool.eq_false_iff.mpr (by
            intro ht
            exact hcancelBlk ht)⟩
        exact Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s'
          (Block1HgfClose.coveredPlusGB_of_stranded_of_demandCore
            Hcore s' hstr)
  case inr.inr.inl =>
    exact Block1HloanRepaired.coveredPlusGBL_of_mutLoanSame s'
      (EndReadReduce.endReadView_of_normal w.1 hend w.2.2.1)
  case inr.inr.inr.inl =>
    by_cases hcancelBlk : w.1.asLoanCancelBlk?.isSome = true
    case pos =>
      exact Block1HloanRepaired.coveredPlusGBL_of_cancel s' hcancelBlk
    case neg =>
      have hstr : Block1LoanClassify.StrandedMutLoanRight s' :=
        ⟨rfl, hright, Bool.eq_false_iff.mpr (by
          intro ht
          exact hcancelBlk ht)⟩
      exact Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s'
        (Block1HgfClose.coveredPlusGB_of_stranded_of_demandCore
          Hcore s' hstr)
  case inr.inr.inr.inr.inl =>
    exact Block1CoveredPlus.coveredPlusGBL_of_interiorLoan s'
      (Block1HloanRepaired.interiorLoanDirect_of_data s' rfl hinterior)
  case inr.inr.inr.inr.inr.inl =>
    exact Block1CoveredPlus.coveredPlusGBL_of_interiorShrLoan s'
      (Block1HloanRepaired.interiorShrLoanDirect_of_data s' rfl hshrInterior)
  case inr.inr.inr.inr.inr.inr =>
    exact Block1CoveredPlus.coveredPlusGBL_of_interiorLoanCancel s'
      (interiorLoanCancelDirect_of_data s' rfl hcancel)

/-! ## §5 — ⭐ THE ESCAPE-PREDICATE FORM (laneScanW's design, adapted)

⛔ **Why this section exists.**  This leg's residual has now been re-stated four
times — `W2 → W3 → W4 → W5` — and each widening *retroactively vacuated* the
consumption theorem stated on its predecessor:
`Block1HloanRepaired.coveredPlusGBL_of_dichotomyW3` takes `GateFreeLoanDichotomyW3`
(refuted by `not_GateFreeLoanDichotomyW3`), and `…_of_dichotomyW4` takes
`GateFreeLoanDichotomyW4` (refuted by `Block1HloanClose.not_GateFreeLoanDichotomyW4`).
Both are **vacuous**: they discharge a false hypothesis, so they prove nothing.

⭐ laneScanW's fix, ported here: carry the extra outcomes as an **abstract escape
predicate** `E`, required only to be closed under `cons`.  The consumption
theorem is then stated once, at abstract `E`, and a future `W6` widening
instantiates `E` differently **without** re-vacuating anything already landed.

⚠ The premise set here is this lane's (`Reachable`, `Normal` included), not
laneScanW's; their `GateFreeLoanDichotomyE` drops both and is correspondingly
harder to satisfy. -/

/-- An escape predicate is usable if a tail escape is a whole-chain escape. -/
def LoanEscapeCons
    (E : ∀ {a b : Value}, GenChain D Δ Γ .covariant a b → Prop) : Prop :=
  ∀ {a m b : Value} (g : Gen D Δ Γ .covariant a m)
    (t : GenChain D Δ Γ .covariant m b), E t → E (GenChain.cons g t)

/-- The loan residual with an escape parameter.  `E := fun _ => False` recovers
the original two-way dichotomy, which is refuted — so `E` is never trivial. -/
def GateFreeLoanDichotomyE
    (E : ∀ {a b : Value}, GenChain D Δ Γ .covariant a b → Prop) : Prop :=
  ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → ¬ c.AnyGate → c.NoRefl → c.HeadIsLoanIntroP →
    c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ E c

/-- This lane's current instantiation: the five served escapes of `W5`. -/
def W5Escape {a b : Value} (c : GenChain D Δ Γ .covariant a b) : Prop :=
  c.endReadFires ∨ c.asMutLoanRight?.isSome = true ∨
    Nonempty c.MutLoanSameInteriorData ∨
    Nonempty c.ShrLoanRightInteriorData ∨
    Nonempty c.LoanCancelInteriorDataW5

/-- Prefixing an element keeps a mutable interior split. -/
noncomputable def mutSplit_cons {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) {t : GenChain D Δ Γ .covariant m b}
    (s : t.MutLoanSameInteriorSplit) :
    (GenChain.cons g t).MutLoanSameInteriorSplit where
  mid := s.mid
  left := .cons g s.left
  right := s.right
  whole := by
    show GenChain.cons g (s.left.append s.right) = GenChain.cons g t
    rw [s.whole]
  left_read := GenChain.asMutLoanSame?_isSome_cons g s.left s.left_read

/-- Prefixing an element keeps a shared interior split. -/
noncomputable def shrSplit_cons {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) {t : GenChain D Δ Γ .covariant m b}
    (s : t.ShrLoanRightInteriorSplit) :
    (GenChain.cons g t).ShrLoanRightInteriorSplit where
  mid := s.mid
  left := .cons g s.left
  right := s.right
  whole := by
    show GenChain.cons g (s.left.append s.right) = GenChain.cons g t
    rw [s.whole]
  left_read := GenChain.asShrLoanRight?_isSome_cons g s.left s.left_read

/-- ⭐ **`W5Escape` is closed under `cons`.**  Every escape reads a *suffix*
property, so prefixing is free: the two end reads lift by their own `cons`
lemmas, and the three interior certificates lift by prefixing `g` to the split's
left chain — the right read and the suffix are untouched. -/
theorem w5Escape_cons : LoanEscapeCons (D := D) (Δ := Δ) (Γ := Γ) W5Escape := by
  intro a m b g t h
  rcases h with hend | hright | hmut | hshr | hcancel
  case inl =>
    exact Or.inl (GenChain.endReadFires_cons g t hend)
  case inr.inl =>
    exact Or.inr (Or.inl (GenChain.asMutLoanRight?_isSome_cons g t hright))
  case inr.inr.inl =>
    rcases hmut with ⟨d⟩
    exact Or.inr (Or.inr (Or.inl ⟨{
      split := mutSplit_cons g d.split
      right_read := d.right_read }⟩))
  case inr.inr.inr.inl =>
    rcases hshr with ⟨d⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨{
      split := shrSplit_cons g d.split
      right_read := d.right_read }⟩)))
  case inr.inr.inr.inr =>
    rcases hcancel with ⟨d⟩
    cases d with
    | mutable d =>
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨.mutable {
          split := mutSplit_cons g d.split
          right_read := d.right_read }⟩)))
    | shared d =>
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨.shared {
          split := shrSplit_cons g d.split
          right_read := d.right_read }⟩)))

/-- W5 and the escape form at `W5Escape` are the **same proposition**. -/
theorem gateFreeLoanDichotomyE_of_W5 (H : GateFreeLoanDichotomyW5) :
    GateFreeLoanDichotomyE (D := D) (Δ := Δ) (Γ := Γ) W5Escape := by
  intro a b c hr hn hg hnr hhead
  rcases H c hr hn hg hnr hhead with h | h | h | h | h | h | h
  case inl => exact Or.inl h
  case inr.inl => exact Or.inr (Or.inl h)
  case inr.inr.inl => exact Or.inr (Or.inr (Or.inl h))
  case inr.inr.inr.inl => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  case inr.inr.inr.inr.inl =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  case inr.inr.inr.inr.inr.inl =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  case inr.inr.inr.inr.inr.inr =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem gateFreeLoanDichotomyW5_of_E
    (H : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx},
      GateFreeLoanDichotomyE (D := D) (Δ := Δ) (Γ := Γ) W5Escape) :
    GateFreeLoanDichotomyW5 := by
  intro D Δ Γ a b c hr hn hg hnr hhead
  rcases H c hr hn hg hnr hhead with h | h | hesc
  case inl => exact Or.inl h
  case inr.inl => exact Or.inr (Or.inl h)
  case inr.inr =>
    rcases hesc with h | h | h | h | h
    case inl => exact Or.inr (Or.inr (Or.inl h))
    case inr.inl => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    case inr.inr.inl =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    case inr.inr.inr.inl =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    case inr.inr.inr.inr =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- ⭐ **The non-vacuous consumption theorem.**  Stated at abstract `E`; a future
widening re-instantiates `E` and this statement survives unchanged. -/
theorem coveredPlusGBL_of_dichotomyE
    (Hloan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx},
      GateFreeLoanDichotomyE (D := D) (Δ := Δ) (Γ := Γ) W5Escape)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (s : AdmittedState D Δ) (hp : s.p = .covariant)
    (hgate : ¬ s.w.1.AnyGate)
    (hhead : s.w.1.HeadIsLoanIntroP) :
    Block1CoveredPlus.coveredPlusGBL s :=
  coveredPlusGBL_of_dichotomyW5 (gateFreeLoanDichotomyW5_of_E Hloan) Hcore s hp
    hgate hhead

/-- ⛔ **The vacuity self-check.**  `E := fun _ => False` is exactly the
refuted two-way dichotomy, so the escape form at the empty escape is false.
This is the standing guard that `W5Escape` is doing real work. -/
theorem not_gateFreeLoanDichotomyE_false :
    ¬ GateFreeLoanDichotomyE (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
        (fun _ => False) := by
  intro H
  rcases H ReachCancelChain ReachCancel_reachable ReachCancel_normal
    ReachCancel_gateFree ReachCancel_noRefl ReachCancel_headIntro with
    h | h | h
  case inl => exact ReachCancel_not_contractible h
  case inr.inl => exact ReachCancel_not_lastIntro h
  case inr.inr => exact h

/-! ## §6 — every known refuter enters a served disjunct -/

theorem ReachInterior_W5_conclusion :
    ReachInteriorChain.HasContractiblePair ∨
      ReachInteriorChain.LastElemIsIntroP ∨
      ReachInteriorChain.endReadFires ∨
      ReachInteriorChain.asMutLoanRight?.isSome = true ∨
      Nonempty ReachInteriorChain.MutLoanSameInteriorData ∨
      Nonempty ReachInteriorChain.ShrLoanRightInteriorData ∨
      Nonempty ReachInteriorChain.LoanCancelInteriorDataW5 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    Block1HloanRepaired.ReachInterior_new_escape))))

theorem ShrReachInterior_W5_conclusion :
    ShrReachInteriorChain.HasContractiblePair ∨
      ShrReachInteriorChain.LastElemIsIntroP ∨
      ShrReachInteriorChain.endReadFires ∨
      ShrReachInteriorChain.asMutLoanRight?.isSome = true ∨
      Nonempty ShrReachInteriorChain.MutLoanSameInteriorData ∨
      Nonempty ShrReachInteriorChain.ShrLoanRightInteriorData ∨
      Nonempty ShrReachInteriorChain.LoanCancelInteriorDataW5 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    Block1HloanRepaired.ShrReachInterior_new_escape)))))

theorem ReachCancel_W5_conclusion :
    ReachCancelChain.HasContractiblePair ∨
      ReachCancelChain.LastElemIsIntroP ∨
      ReachCancelChain.endReadFires ∨
      ReachCancelChain.asMutLoanRight?.isSome = true ∨
      Nonempty ReachCancelChain.MutLoanSameInteriorData ∨
      Nonempty ReachCancelChain.ShrLoanRightInteriorData ∨
      Nonempty ReachCancelChain.LoanCancelInteriorDataW5 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ReachCancel_new_escape)))))

end Block1HloanW5
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1HloanClose.not_LoanPrefixScanW4
#print axioms BorrowCheck.BC.Block1HloanClose.not_GateFreeLoanDichotomyW4
#print axioms BorrowCheck.BC.Block1HloanW5.ReachCancelData
#print axioms BorrowCheck.BC.Block1HloanW5.ReachCancel_new_escape
#print axioms BorrowCheck.BC.Block1HloanW5.GateFreeLoanDichotomyW5
#print axioms BorrowCheck.BC.Block1HloanW5.LoanPrefixScanW5
#print axioms BorrowCheck.BC.Block1HloanW5.GateFreeLoanDichotomyW5_of_scan
#print axioms BorrowCheck.BC.Block1HloanW5.gateFreeLoanDichotomyW5_of_W4
#print axioms BorrowCheck.BC.Block1HloanW5.interiorLoanCancelDirect_of_data
#print axioms BorrowCheck.BC.Block1HloanW5.coveredPlusGBL_of_dichotomyW5
#print axioms BorrowCheck.BC.Block1HloanW5.LoanEscapeCons
#print axioms BorrowCheck.BC.Block1HloanW5.GateFreeLoanDichotomyE
#print axioms BorrowCheck.BC.Block1HloanW5.W5Escape
#print axioms BorrowCheck.BC.Block1HloanW5.w5Escape_cons
#print axioms BorrowCheck.BC.Block1HloanW5.gateFreeLoanDichotomyE_of_W5
#print axioms BorrowCheck.BC.Block1HloanW5.gateFreeLoanDichotomyW5_of_E
#print axioms BorrowCheck.BC.Block1HloanW5.coveredPlusGBL_of_dichotomyE
#print axioms BorrowCheck.BC.Block1HloanW5.not_gateFreeLoanDichotomyE_false
#print axioms BorrowCheck.BC.Block1HloanW5.ReachInterior_W5_conclusion
#print axioms BorrowCheck.BC.Block1HloanW5.ShrReachInterior_W5_conclusion
#print axioms BorrowCheck.BC.Block1HloanW5.ReachCancel_W5_conclusion
end Audit
