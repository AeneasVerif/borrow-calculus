import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW6Refute
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanRunDead
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW5Scoreboard

/-! # W6 — the `mutLoanRight`-headed repair, landed

`Block1HloanClose.not_LoanPrefixScanW5` refutes W5 on the **reachable** witness

```text
ReachRightCancelChain = [ mutLoanRight , subst@mutLoan , mutLoanDeadLeft ]
```

which is the W4 refuter with the head changed from `mutLoanSame` to
`mutLoanRight`.  The repair is `GenChain.MutLoanRightCancelInteriorData`
(`InteriorSplit.lean`), the third constructor of
`GenChain.LoanCancelInteriorData`.

⭐ **It is splice-free and needs no `GCForgetRec`.**  `asMutLoanRight?`'s content
child lives at `Γ.kill α` and `Ctx.Le.kill_self` only weakens the wrong way;
the transport that is actually needed is
`Ctx.Le.kill_dead : LftDead Γ α → Ctx.Le (Γ.kill α) Γ`.  The deadness is not an
extra assumption about the world — the family's terminal elimination carries it
and `LftDead.leDead` walks it back along the loan run (`Block1LoanCancelClosure`
proves exactly that, so nothing here is left as an axiom about lifetimes).

⛔ **Why `W5Escape` was not simply widened in place.**  `W5Escape`,
`LoanPrefixScanW5` and `GateFreeLoanDichotomyW5` are the propositions the three
named W6 refutations speak about.  Growing the datatype *they mention* would
have turned each refutation into a claim about a different, wider proposition —
a false one, since `mutRight` is precisely what serves the W6 witness.  So the
W5 statements were pinned to the frozen `GenChain.LoanCancelInteriorDataW5`
snapshot and this module states the widening as a **new** escape `W6Escape`.
The escape-parametrised consumption theorem `coveredPlusGBL_of_dichotomyE` is
restated here at `W6Escape` and nothing landed at `W5Escape` was disturbed.
-/

namespace BorrowCheck.BC

/-! ## §0 — two generic readers on the loan run

Needed both for the witness below and for the closure theorem downstream. -/

/-- A run reader fires on `cons` whenever the head is a structural loan and the
tail's run reader fires. -/
theorem GenChain.asMutLoanRunDeadLeft?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hB : g.asMutLoanB?.isSome = true)
    (ht : t.asMutLoanRunDeadLeft?.isSome = true) :
    (GenChain.cons g t).asMutLoanRunDeadLeft?.isSome = true := by
  cases hd : g.asMutLoanDeadLeftFirst? with
  | some w =>
      simp only [GenChain.asMutLoanRunDeadLeft?, hd, Option.isSome_some]
  | none =>
      cases hb : g.asMutLoanB? with
      | none =>
          rw [hb] at hB
          exact Bool.noConfusion hB
      | some w =>
          cases hr : t.asMutLoanRunDeadLeft? with
          | none =>
              rw [hr] at ht
              exact Bool.noConfusion ht
          | some v =>
              simp only [GenChain.asMutLoanRunDeadLeft?, hd, hb, hr,
                Option.isSome_some]

/-- Shared-loan mirror. -/
theorem GenChain.asShrLoanRunDeadLeft?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hB : g.asShrLoanB?.isSome = true)
    (ht : t.asShrLoanRunDeadLeft?.isSome = true) :
    (GenChain.cons g t).asShrLoanRunDeadLeft?.isSome = true := by
  cases hd : g.asShrLoanDeadLeftFirst? with
  | some w =>
      simp only [GenChain.asShrLoanRunDeadLeft?, hd, Option.isSome_some]
  | none =>
      cases hb : g.asShrLoanB? with
      | none =>
          rw [hb] at hB
          exact Bool.noConfusion hB
      | some w =>
          cases hr : t.asShrLoanRunDeadLeft? with
          | none =>
              rw [hr] at ht
              exact Bool.noConfusion ht
          | some v =>
              simp only [GenChain.asShrLoanRunDeadLeft?, hd, hb, hr,
                Option.isSome_some]

namespace Block1HloanW6

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
open Block1HloanClose
open Block1HloanW5 (LoanEscapeCons GateFreeLoanDichotomyE W5Escape
  mutSplit_cons shrSplit_cons)

/-! ## §1 — the widened escape -/

/-- ⭐ **The W6 escape.**  Identical to `W5Escape` except that its last disjunct
names the **live** loan-cancellation sum, which now carries the `mutRight`
arm. -/
def W6Escape {a b : Value} (c : GenChain D Δ Γ .covariant a b) : Prop :=
  c.endReadFires ∨ c.asMutLoanRight?.isSome = true ∨
    Nonempty c.MutLoanSameInteriorData ∨
    Nonempty c.ShrLoanRightInteriorData ∨
    Nonempty c.LoanCancelInteriorData

/-- The widening is **additive**: every W5 escape is a W6 escape. -/
theorem w6Escape_of_w5Escape {a b : Value}
    {c : GenChain D Δ Γ .covariant a b} (h : W5Escape c) : W6Escape c := by
  rcases h with hend | hright | hmut | hshr | hcancel
  case inl => exact Or.inl hend
  case inr.inl => exact Or.inr (Or.inl hright)
  case inr.inr.inl => exact Or.inr (Or.inr (Or.inl hmut))
  case inr.inr.inr.inl => exact Or.inr (Or.inr (Or.inr (Or.inl hshr)))
  case inr.inr.inr.inr =>
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨(Classical.choice hcancel).toFull⟩)))

/-- Prefixing an element keeps a `mutLoanRight` interior split. -/
noncomputable def mutRightSplit_cons {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) {t : GenChain D Δ Γ .covariant m b}
    (s : t.MutLoanRightInteriorSplit) :
    (GenChain.cons g t).MutLoanRightInteriorSplit where
  mid := s.mid
  left := .cons g s.left
  right := s.right
  whole := by
    show GenChain.cons g (s.left.append s.right) = GenChain.cons g t
    rw [s.whole]
  left_read := GenChain.asMutLoanRight?_isSome_cons g s.left s.left_read

/-- ⭐ **`W6Escape` is closed under `cons`.**  The new arm lifts like the other
two interior certificates — the split's left chain grows, the right read and the
deadness are untouched.

⚠ The deadness field survives prefixing **because it is a statement about `Γ`
and the loan's own lifetime**, not about the chain: that is what makes the
`mutRight` arm behave like the others under `cons`. -/
theorem w6Escape_cons : LoanEscapeCons (D := D) (Δ := Δ) (Γ := Γ) W6Escape := by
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
    | mutRight d =>
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨.mutRight {
          split := mutRightSplit_cons g d.split
          right_read := d.right_read
          dead := d.dead }⟩)))

/-! ## §2 — the residual and its consumption -/

/-- The W5 residual with its last disjunct widened to the live sum. -/
def GateFreeLoanDichotomyW6 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → ¬ c.AnyGate → c.NoRefl →
    c.HeadIsLoanIntroP →
    c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ W6Escape c

/-- The corresponding structural scan. -/
def LoanPrefixScanW6 : Prop :=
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
      Nonempty c.LoanCancelInteriorData

theorem gateFreeLoanDichotomyW6_of_scan (Hscan : LoanPrefixScanW6) :
    GateFreeLoanDichotomyW6 := by
  intro D Δ Γ a b c hr hn hg hnr hhead
  by_cases hpair : c.HasContractiblePair
  case pos => exact Or.inl hpair
  case neg =>
    by_cases hlast : c.LastElemIsIntroP
    case pos => exact Or.inr (Or.inl hlast)
    case neg =>
      by_cases hend : c.endReadFires
      case pos => exact Or.inr (Or.inr (Or.inl hend))
      case neg =>
        by_cases hright : c.asMutLoanRight?.isSome = true
        case pos => exact Or.inr (Or.inr (Or.inr (Or.inl hright)))
        case neg =>
          rcases Hscan c hr hn hg hnr hhead hpair hlast hend hright with
            hmut | hshr | hcancel
          case inl =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmut))))
          case inr.inl =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hshr)))))
          case inr.inr =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcancel)))))

/-- W6 and the escape form at `W6Escape` are the **same proposition**. -/
theorem gateFreeLoanDichotomyE_of_W6 (H : GateFreeLoanDichotomyW6) :
    GateFreeLoanDichotomyE (D := D) (Δ := Δ) (Γ := Γ) W6Escape := by
  intro a b c hr hn hg hnr hhead
  exact H c hr hn hg hnr hhead

theorem gateFreeLoanDichotomyW6_of_E
    (H : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx},
      GateFreeLoanDichotomyE (D := D) (Δ := Δ) (Γ := Γ) W6Escape) :
    GateFreeLoanDichotomyW6 := by
  intro D Δ Γ a b c hr hn hg hnr hhead
  exact H c hr hn hg hnr hhead

/-- The arm consumes the live sum. -/
theorem interiorLoanCancelDirect_of_dataFull
    (s : AdmittedState D Δ) (hp : s.p = .covariant)
    (hd : Nonempty ((hp ▸ s.w.1).LoanCancelInteriorData)) :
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
    direct := Classical.choice hd }⟩

/-- ⭐ **The non-vacuous consumption theorem at `W6Escape`.**  This is
`Block1HloanW5.coveredPlusGBL_of_dichotomyE` with `E := W6Escape`; the proof is
the W5 one with the `mutRight` arm routed through the same
`composeInteriorLoanCancel` cascade slot, because the arm is **head-agnostic**:
the child carries the parent's endpoints whichever head produced it. -/
theorem coveredPlusGBL_of_dichotomyW6
    (Hloan : GateFreeLoanDichotomyW6)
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
  rcases h with hpair | hlast | hesc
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
  case inr.inr =>
    rcases hesc with hend | hright | hinterior | hshrInterior | hcancel
    case inl =>
      exact Block1HloanRepaired.coveredPlusGBL_of_mutLoanSame s'
        (EndReadReduce.endReadView_of_normal w.1 hend w.2.2.1)
    case inr.inl =>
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
    case inr.inr.inl =>
      exact Block1CoveredPlus.coveredPlusGBL_of_interiorLoan s'
        (Block1HloanRepaired.interiorLoanDirect_of_data s' rfl hinterior)
    case inr.inr.inr.inl =>
      exact Block1CoveredPlus.coveredPlusGBL_of_interiorShrLoan s'
        (Block1HloanRepaired.interiorShrLoanDirect_of_data s' rfl hshrInterior)
    case inr.inr.inr.inr =>
      exact Block1CoveredPlus.coveredPlusGBL_of_interiorLoanCancel s'
        (interiorLoanCancelDirect_of_dataFull s' rfl hcancel)

/-- The escape-parametrised consumption theorem, at `W6Escape`. -/
theorem coveredPlusGBL_of_dichotomyEW6
    (Hloan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx},
      GateFreeLoanDichotomyE (D := D) (Δ := Δ) (Γ := Γ) W6Escape)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (s : AdmittedState D Δ) (hp : s.p = .covariant)
    (hgate : ¬ s.w.1.AnyGate)
    (hhead : s.w.1.HeadIsLoanIntroP) :
    Block1CoveredPlus.coveredPlusGBL s :=
  coveredPlusGBL_of_dichotomyW6 (gateFreeLoanDichotomyW6_of_E Hloan) Hcore s hp
    hgate hhead

/-! ## §3 — ⭐ the W6 refuter now enters a served disjunct -/

/-- The head alone reads as `Subtype-MutableLoan-Right`. -/
theorem ReachRightSingle_mutLoanRight :
    (GenChain.single ReachRightElem).asMutLoanRight?.isSome = true := rfl

/-- The suffix `[subst@mutLoan, mutLoanDeadLeft]` is a loan run closed by the
dead-loan elimination.  ⚠ This is the read W5's escapes could not perform on a
`mutLoanRight` head, because they had to put the block in the **prefix**. -/
theorem ReachRightSuffix_runDeadLeft :
    (GenChain.cons ReachConcreteBlock
      (GenChain.single ReachDeadElem)).asMutLoanRunDeadLeft?.isSome = true :=
  GenChain.asMutLoanRunDeadLeft?_isSome_cons _ _
    (Gen.asMutLoanB?_isSome_of_F _
      (Gen.asMutLoanF?_isSome_of_blk _
        Block1InteriorLoanArm.ReachConcreteBlock_loanView))
    Block1HloanW5.ReachDeadSuffix_runDeadLeft

noncomputable def ReachRightCancelSplit :
    ReachRightCancelChain.MutLoanRightInteriorSplit where
  mid := ReachLoan
  left := .single ReachRightElem
  right := .cons ReachConcreteBlock (.single ReachDeadElem)
  whole := rfl
  left_read := ReachRightSingle_mutLoanRight

/-- ⭐ **The certificate — with NO side condition supplied by hand.**  The
deadness comes from `Block1LoanRunDead`: the run's terminal elimination carries
it and `LftDead.leDead` walks it back.  ⚠ This matters for the closure theorem:
had the deadness been an assumption, the `mutRight` escape would only have
covered the witnesses one could hand-check. -/
noncomputable def ReachRightCancelData :
    ReachRightCancelChain.MutLoanRightCancelInteriorData :=
  Block1LoanRunDead.mutLoanRightCancelInteriorData_of_split
    ReachRightCancelSplit ReachRightSuffix_runDeadLeft

/-- ⛔⭐ **The W6 refuter is served.**  `Block1HloanClose.not_LoanPrefixScanW5`
still holds — `W5Escape` is frozen — and this shows the widening is exactly
what that refutation demanded. -/
theorem ReachRightCancel_W6_escape :
    W6Escape ReachRightCancelChain :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨.mutRight ReachRightCancelData⟩)))

/-- ⭐ **The widening is strict**, machine-checked: the W6 refuter escapes
`W6Escape` and provably does **not** escape `W5Escape`.  This is the standing
guard that the `mutRight` arm does real work. -/
theorem w6Escape_strictly_wider :
    W6Escape ReachRightCancelChain ∧ ¬ W5Escape ReachRightCancelChain :=
  ⟨ReachRightCancel_W6_escape, ReachRightCancel_no_escape⟩

/-! ## §4 — the scoreboard, re-pointed at W6 -/

/-- The `Hgf` leg, from the W6 residual. -/
theorem Hgf_of_W6
    (Hclass : Block1HloanW5Scoreboard.GateFreeHeadLoanIntroClass)
    (Hloan : GateFreeLoanDichotomyW6)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (hbv : Block1Empty.blockView s) (hgR : ¬ s.GateBlockR) :
    Block1CoveredPlus.coveredPlusGBL s := by
  rcases Hclass s hbv hgR with hcov | ⟨hp, hgate, hhead⟩
  case inl => exact hcov
  case inr =>
    exact coveredPlusGBL_of_dichotomyW6 Hloan Hcore s hp hgate hhead

/-- ⭐ **The end-to-end assembly at the W6 escape.**  Identical in shape to
`Block1HloanW5Scoreboard.Subtype.transScoreboardOfEscape`; only the escape
predicate moved, which is exactly what the escape-parametrised form was designed
to make cheap. -/
theorem Subtype.transScoreboardOfEscapeW6
    (Hgate : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (Hclass : Block1HloanW5Scoreboard.GateFreeHeadLoanIntroClass)
    (Hloan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx},
      GateFreeLoanDichotomyE (D := D) (Δ := Δ) (Γ := Γ) W6Escape)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (Hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → s.p = .invariant →
      Block1Third.GateInvMirrorFires s)
    (HsplitW : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s))
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) :
    Subtype D Δ Γ a c :=
  Block1ThirdSplitWL.Subtype.transOfThirdSplitWL
    (fun s => Hgate s)
    (fun s hbv hgR =>
      Hgf_of_W6 Hclass (gateFreeLoanDichotomyW6_of_E Hloan) Hcore s hbv hgR)
    (fun s => Hinv s) (fun s => HsplitW s)
    hD hwa h₀ h₁

end Block1HloanW6
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.asMutLoanRunDeadLeft?_isSome_cons
#print axioms BorrowCheck.BC.GenChain.asShrLoanRunDeadLeft?_isSome_cons
#print axioms BorrowCheck.BC.Block1HloanW6.W6Escape
#print axioms BorrowCheck.BC.Block1HloanW6.w6Escape_of_w5Escape
#print axioms BorrowCheck.BC.Block1HloanW6.mutRightSplit_cons
#print axioms BorrowCheck.BC.Block1HloanW6.w6Escape_cons
#print axioms BorrowCheck.BC.Block1HloanW6.gateFreeLoanDichotomyW6_of_scan
#print axioms BorrowCheck.BC.Block1HloanW6.gateFreeLoanDichotomyE_of_W6
#print axioms BorrowCheck.BC.Block1HloanW6.gateFreeLoanDichotomyW6_of_E
#print axioms BorrowCheck.BC.Block1HloanW6.coveredPlusGBL_of_dichotomyW6
#print axioms BorrowCheck.BC.Block1HloanW6.coveredPlusGBL_of_dichotomyEW6
#print axioms BorrowCheck.BC.Block1HloanW6.ReachRightSuffix_runDeadLeft
#print axioms BorrowCheck.BC.Block1HloanW6.ReachRightCancelData
#print axioms BorrowCheck.BC.Block1HloanW6.ReachRightCancel_W6_escape
#print axioms BorrowCheck.BC.Block1HloanW6.w6Escape_strictly_wider
#print axioms BorrowCheck.BC.Block1HloanW6.Hgf_of_W6
#print axioms BorrowCheck.BC.Block1HloanW6.Subtype.transScoreboardOfEscapeW6
-- ⚠ the three W6 refutations must still hold: `W5Escape` is frozen.
#print axioms BorrowCheck.BC.Block1HloanClose.not_LoanPrefixScanW5
#print axioms BorrowCheck.BC.Block1HloanClose.not_GateFreeLoanDichotomyW5
#print axioms BorrowCheck.BC.Block1HloanClose.not_gateFreeLoanDichotomyE_W5Escape
end Audit
