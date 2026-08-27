import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1NoSubstLift
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HgfClose

/-! # The gate-free loan dichotomy needs an end-read escape

The original two-way `GateFreeLoanDichotomy` is false on the reachable,
normal intro/block family.  The block does not contract and is not a last loan
introduction; it is served by the extended `endReadFires` arm instead.
-/

namespace BorrowCheck.BC
namespace Block1HloanClose

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- Local copy of the exact head predicate in laneBoth's Hloan interface. -/
def _root_.BorrowCheck.BC.GenChain.HeadIsLoanIntroP :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsIntro g ∨ g.asMutLoanRightLast?.isSome = true
  | _, _, .cons g _ => Gen.IsIntro g ∨ g.asMutLoanRightLast?.isSome = true

/-- Local copy of the exact last predicate in laneBoth's Hloan interface. -/
def _root_.BorrowCheck.BC.GenChain.LastElemIsIntroP :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsIntro g ∨ g.asMutLoanRightLast?.isSome = true
  | _, _, .cons _ t => GenChain.LastElemIsIntroP t

/-- A symbolic block is neither a loan introduction nor mutLoanRight. -/
theorem not_intro_or_mutLoanRight_of_isBlock
    {a b : Value} (g : Gen D Δ Γ p a b) (h : Gen.IsBlock g) :
    ¬ (Gen.IsIntro g ∨ g.asMutLoanRightLast?.isSome = true) := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp [Gen.IsIntro, Gen.asMutLoanSameLast?, Gen.asShrLoanRightLast?,
        Gen.asMutLoanRightLast?]
  | base _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

/-- A symbolic block is not a reflexivity element. -/
theorem isRefl_eq_none_of_isBlock
    {a b : Value} (g : Gen D Δ Γ p a b) (h : Gen.IsBlock g) :
    g.isRefl? = none := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | base _ => exact absurd h id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

#print axioms BorrowCheck.BC.Coverage.isMutLoanSameBase_inv_cov
#print axioms BorrowCheck.BC.Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase
#print axioms BorrowCheck.BC.Block1NoSubstLift.not_hasContractiblePair_of_tailBlockAfterLoanIntro

/-- The positioned intro/block shape satisfies every premise of the old Hloan
interface but refutes its two-way conclusion. -/
theorem tailBlockAfterLoanIntro_refutes_Hloan_conclusion
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : c.TailBlockAfterLoanIntro) :
    ¬ c.AnyGate ∧ c.NoRefl ∧ c.HeadIsLoanIntroP ∧
      ¬ (c.HasContractiblePair ∨ c.LastElemIsIntroP) := by
  cases c with
  | single _ => exact absurd h id
  | cons g t =>
      cases t with
      | cons _ _ => exact absurd h.2 id
      | single blk =>
          obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
            Coverage.isMutLoanSameBase_inv_cov h.1
          subst g
          have hblock : Gen.IsBlock blk := h.2
          have hgateBlk :=
            Block1NoSubstLift.asForgetGate_eq_none_of_isBlock blk hblock
          have hlast := not_intro_or_mutLoanRight_of_isBlock blk hblock
          have hhead :
              (Gen.base (.covariant (SubtypeT.mutLoanSame hv hv' hin))).IsIntro :=
            Or.inl
              (Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase _
                h.1)
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hgate
            rcases hgate with hgate | hgate
            · have hnone :
                  (Gen.base (.covariant (SubtypeT.mutLoanSame hv hv' hin))).asForgetGate? =
                    none := rfl
              rw [hnone] at hgate
              exact absurd hgate (by simp)
            · change blk.asForgetGate?.isSome = true at hgate
              rw [hgateBlk] at hgate
              exact absurd hgate (by simp)
          · exact ⟨rfl, isRefl_eq_none_of_isBlock blk hblock⟩
          · show
              (Gen.base (.covariant (SubtypeT.mutLoanSame hv hv' hin))).IsIntro ∨
                (Gen.base
                  (.covariant (SubtypeT.mutLoanSame hv hv' hin))).asMutLoanRightLast?.isSome =
                  true
            exact Or.inl hhead
          · intro hc
            rcases hc with hc | hc
            · exact
                Block1NoSubstLift.not_hasContractiblePair_of_tailBlockAfterLoanIntro
                  (GenChain.cons
                    (Gen.base (.covariant (SubtypeT.mutLoanSame hv hv' hin)))
                    (GenChain.single blk)) h hc
            · exact hlast hc

/-- Reachability is orthogonal and composes directly with the pointwise
counterexample; `stamped_field_reaches_tailBlockAfterLoanIntro` supplies both
premises on the concrete ADT-field family. -/
theorem reachable_tailBlockAfterLoanIntro_refutes_Hloan
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hr : c.Reachable) (h : c.TailBlockAfterLoanIntro) :
    c.Reachable ∧ ¬ c.AnyGate ∧ c.NoRefl ∧ c.HeadIsLoanIntroP ∧
      ¬ (c.HasContractiblePair ∨ c.LastElemIsIntroP) := by
  have hc := tailBlockAfterLoanIntro_refutes_Hloan_conclusion c h
  exact ⟨hr, hc⟩

/-- The corrected chain-level residual: add the already-landed end-read escape
to the false two-way dichotomy. -/
def GateFreeLoanDichotomyW : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    ¬ c.AnyGate → c.NoRefl → c.HeadIsLoanIntroP →
    c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ c.endReadFires

/-- The counterexample to the old dichotomy is admitted by the widened escape. -/
theorem tailBlockAfterLoanIntro_endReadFires
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : c.TailBlockAfterLoanIntro) : c.endReadFires := by
  cases c with
  | single _ => exact absurd h id
  | cons g t =>
      cases t with
      | single blk => exact h
      | cons _ _ => exact absurd h.2 id

/-! ## The next missing escape: mutLoanRight followed by a loan comparison -/

abbrev LoanAtom : Value := .lit .bool
abbrev LoanValue : Value := .mutLoan none LoanAtom

def mlrDeriv : SubtypeT D Δ Γ LoanAtom LoanValue :=
  .mutLoanRight rfl rfl (.refl rfl) (.lit rfl)

def mutLoanCmpDeriv : SubtypeT D Δ Γ LoanValue LoanValue :=
  .mutLoan rfl rfl (LftLe.refl rfl) (.refl rfl)

def mlrCmpChain : GenChain D Δ Γ .covariant LoanAtom LoanValue :=
  .cons (.base (.covariant mlrDeriv))
    (.single (.base (.covariant mutLoanCmpDeriv)))

theorem mlrCmpChain_reachable : (mlrCmpChain (D := D) (Δ := Δ) (Γ := Γ)).Reachable :=
  .entry (.covariant mlrDeriv) (.covariant mutLoanCmpDeriv)

theorem mlrCmpChain_asMutLoanRight_isSome :
    (GenChain.asMutLoanRight? (mlrCmpChain (D := D) (Δ := Δ) (Γ := Γ))).isSome =
      true := by
  rfl

/-- The concrete refuter itself is entirely shallow: the comparison tail walk
returns `none`, the head rule supplies its own forgettability, and no
`forgetStepOr?` call — hence no splice — is demanded. -/
theorem mlrCmpChain_demand_is_shallow (gc : FrozenGC D Δ) :
    let c := mlrCmpChain (D := D) (Δ := Δ) (Γ := Γ)
    c.MutLoanRightWalkDemandAt gc ∧ ¬ c.HasDeepMutLoanRightDemand gc := by
  have hnone :
      (Gen.base (SubtypeVT.covariant
        (mutLoanCmpDeriv (D := D) (Δ := Δ) (Γ := Γ)))).asMutLoanRightLast? =
        none := rfl
  dsimp only [mlrCmpChain]
  refine ⟨?_, ?_⟩
  · refine ⟨trivial, ?_⟩
    intro hfm hwalk
    simp only [GenChain.mutLoanRightForgetWalk?, hnone] at hwalk
    exact absurd hwalk (by simp)
  · intro hdeep
    rcases hdeep with hhead | htail
    · rcases hhead.1 with ⟨α, τ_p, τ_c, heq⟩
      exact Value.noConfusion heq
    · exact htail

#print axioms BorrowCheck.BC.Gen.pairContractBlk?_eq_none_of_noShrBorrow_base

theorem mutLoanCmp_not_intro_or_mutLoanRight :
    ¬ (Gen.IsIntro
        (Gen.base (SubtypeVT.covariant
          (mutLoanCmpDeriv (D := D) (Δ := Δ) (Γ := Γ)))) ∨
      (Gen.base (SubtypeVT.covariant
        (mutLoanCmpDeriv (D := D) (Δ := Δ) (Γ := Γ)))).asMutLoanRightLast?.isSome =
          true) := by
  rintro (h | h)
  · rcases h with h | h
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
  · exact Bool.noConfusion h

/-- A reachable gate-free chain refuting the three-way widening.  It is served
by the existing mutLoanRight whole-chain view, whose shifted-head alternative
reads the comparison tail. -/
theorem mlrCmpChain_refutes_GateFreeLoanDichotomyW :
    let c := mlrCmpChain (D := D) (Δ := Δ) (Γ := Γ)
    c.Reachable ∧ ¬ c.AnyGate ∧ c.NoRefl ∧ c.HeadIsLoanIntroP ∧
      ¬ (c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ c.endReadFires) ∧
      (GenChain.asMutLoanRight? c).isSome = true := by
  let c := mlrCmpChain (D := D) (Δ := Δ) (Γ := Γ)
  have hstep :
      ((Gen.base (.covariant (mlrDeriv (D := D) (Δ := Δ) (Γ := Γ)))).pairStep?
        (Gen.base (.covariant (mutLoanCmpDeriv (D := D) (Δ := Δ) (Γ := Γ))))) =
        none := rfl
  have hpc :
      ((Gen.base (.covariant (mlrDeriv (D := D) (Δ := Δ) (Γ := Γ)))).pairContract?
        (Gen.base (.covariant (mutLoanCmpDeriv (D := D) (Δ := Δ) (Γ := Γ))))) =
        none := by
    unfold Gen.pairContract?
    split
    · rfl
    · rfl
  have hpcb :
      ((Gen.base (.covariant (mlrDeriv (D := D) (Δ := Δ) (Γ := Γ)))).pairContractBlk?
        (Gen.base (.covariant (mutLoanCmpDeriv (D := D) (Δ := Δ) (Γ := Γ))))) =
        none :=
    Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _ hpc rfl rfl
  refine ⟨mlrCmpChain_reachable, ?_, ?_, ?_, ?_, mlrCmpChain_asMutLoanRight_isSome⟩
  · intro h
    rcases h with h | h
    · have hnone :
          (Gen.base (SubtypeVT.covariant
            (mlrDeriv (D := D) (Δ := Δ) (Γ := Γ)))).asForgetGate? = none := rfl
      rw [hnone] at h
      exact absurd h (by simp)
    · change
        (Gen.base (SubtypeVT.covariant
          (mutLoanCmpDeriv (D := D) (Δ := Δ) (Γ := Γ)))).asForgetGate?.isSome =
          true at h
      have hnone :
          (Gen.base (SubtypeVT.covariant
            (mutLoanCmpDeriv (D := D) (Δ := Δ) (Γ := Γ)))).asForgetGate? =
            none := rfl
      rw [hnone] at h
      exact absurd h (by simp)
  · exact ⟨rfl, rfl⟩
  · exact Or.inr rfl
  · intro h
    rcases h with h | h | h
    · rcases h with h | h
      · rw [hstep] at h
        exact absurd h (by simp)
      · rw [hpcb] at h
        exact absurd h (by simp)
    · rcases h with h | h
      · exact mutLoanCmp_not_intro_or_mutLoanRight (Or.inl h)
      · exact mutLoanCmp_not_intro_or_mutLoanRight (Or.inr h)
    · exact h.1

/-- The second corrected residual adds the existing mutLoanRight whole-chain
view.  Serving this fourth disjunct uses the already-named shared splice core. -/
def GateFreeLoanDichotomyW2 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b),
    ¬ c.AnyGate → c.NoRefl → c.HeadIsLoanIntroP →
    c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ c.endReadFires ∨
      (GenChain.asMutLoanRight? c).isSome = true

/-! ## Refutation 3 — an interior loan block before a comparison -/

/-- A one-lifetime declaration used only to construct a covariant symbolic
    mutable-loan block. It need not be a member of `D`. -/
def Tlong : TypeDecl where
  lifetimes := [⟨⟨"w"⟩, .contravariant⟩]
  typeVars := []
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

def σLong : Value := .mutLoan (some ⟨"w"⟩) LoanAtom

theorem substDecl_σLong : σLong.substDecl Tlong [] [] = LoanValue := by
  simp [σLong, LoanValue, LoanAtom, Value.substDecl, TypeDecl.lftArg, Tlong]

noncomputable def loanBlock (hD : D.WellFormed) :
    Gen D Δ Γ .covariant (σLong.substDecl Tlong [] [])
      (σLong.substDecl Tlong [] []) :=
  Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
    Tlong σLong [] [] [] []
    (WfVariance.mutLoan (i := 0) (by simp [Tlong]) rfl rfl rfl
      (WfVariance.lit rfl))
    (by simp [σLong, LoanAtom])
    (by simp [σLong, LoanAtom, Value.ArityOk])
    (by
      intro l hl
      have hl0 : l = 0 := by
        simp only [Tlong, List.length_cons, List.length_nil] at hl
        omega
      subst hl0
      exact LftLe.refl rfl)
    (by intro j hj; simp [Tlong] at hj)
    ⟨hD, rfl, rfl, by simp, by simp, rfl⟩
    (by intro i hi; simp [Tlong] at hi)

def mutLoanSameDerivLong :
    SubtypeT D Δ Γ LoanAtom (σLong.substDecl Tlong [] []) :=
  .mutLoanSame rfl substDecl_σLong (.refl rfl)

def mutLoanCmpDerivLong :
    SubtypeT D Δ Γ (σLong.substDecl Tlong [] [])
      (σLong.substDecl Tlong [] []) :=
  .mutLoan substDecl_σLong substDecl_σLong (LftLe.refl rfl) (.refl rfl)

/-- `[mutLoanSame, subst@mutLoan, mutLoan comparison]`. The block is
    deliberately interior, so neither the trailing-block end read nor the
    shifted-head `mutLoanRight` view recognizes it. -/
noncomputable def interiorLoanBlockChain (hD : D.WellFormed) :
    GenChain D Δ Γ .covariant LoanAtom (σLong.substDecl Tlong [] []) :=
  .cons (.base (.covariant mutLoanSameDerivLong))
    (.cons (loanBlock hD)
      (.single (.base (.covariant mutLoanCmpDerivLong))))

theorem mutLoanSameLong_forgetGate_none :
    (Gen.base (SubtypeVT.covariant
      (mutLoanSameDerivLong (D := D) (Δ := Δ) (Γ := Γ)))).asForgetGate? =
        none := by
  unfold mutLoanSameDerivLong
  rfl

theorem mutLoanCmpLong_forgetGate_none :
    (Gen.base (SubtypeVT.covariant
      (mutLoanCmpDerivLong (D := D) (Δ := Δ) (Γ := Γ)))).asForgetGate? =
        none := by
  unfold mutLoanCmpDerivLong
  rfl

theorem interiorLoanBlockChain_gateFree (hD : D.WellFormed) :
    ¬ (interiorLoanBlockChain (Δ := Δ) (Γ := Γ) hD).AnyGate := by
  intro h
  rcases h with hhead | hblock | htail
  case inl =>
    rw [mutLoanSameLong_forgetGate_none] at hhead
    exact Bool.noConfusion hhead
  case inr.inl =>
    change (loanBlock (D := D) (Δ := Δ) (Γ := Γ) hD).asForgetGate?.isSome =
      true at hblock
    have hnone :
        (loanBlock (D := D) (Δ := Δ) (Γ := Γ) hD).asForgetGate? = none := rfl
    rw [hnone] at hblock
    exact Bool.noConfusion hblock
  case inr.inr =>
    change (Gen.base (SubtypeVT.covariant
      (mutLoanCmpDerivLong (D := D) (Δ := Δ) (Γ := Γ)))).asForgetGate?.isSome =
        true at htail
    rw [mutLoanCmpLong_forgetGate_none] at htail
    exact Bool.noConfusion htail

theorem interiorLoanBlockChain_noRefl (hD : D.WellFormed) :
    (interiorLoanBlockChain (Δ := Δ) (Γ := Γ) hD).NoRefl :=
  ⟨rfl, rfl, rfl⟩

theorem interiorLoanBlockChain_normal (hD : D.WellFormed) :
    (interiorLoanBlockChain (Δ := Δ) (Γ := Γ) hD).Normal :=
  ⟨rfl, rfl, rfl⟩

theorem interiorLoanBlockChain_headIntro (hD : D.WellFormed) :
    (interiorLoanBlockChain (Δ := Δ) (Γ := Γ) hD).HeadIsLoanIntroP :=
  Or.inl (Or.inl rfl)

theorem intro_block_pairStep_none (hD : D.WellFormed) :
    (Gen.base (SubtypeVT.covariant
      (mutLoanSameDerivLong (D := D) (Δ := Δ) (Γ := Γ)))).pairStep?
      (loanBlock hD) = none := rfl

theorem intro_block_pairContract_none (hD : D.WellFormed) :
    (Gen.base (SubtypeVT.covariant
      (mutLoanSameDerivLong (D := D) (Δ := Δ) (Γ := Γ)))).pairContract?
      (loanBlock hD) = none := by
  unfold Gen.pairContract?
  split
  case isTrue => rfl
  case isFalse => rfl

theorem intro_block_pairContractBlk_none (hD : D.WellFormed) :
    (Gen.base (SubtypeVT.covariant
      (mutLoanSameDerivLong (D := D) (Δ := Δ) (Γ := Γ)))).pairContractBlk?
      (loanBlock hD) = none :=
  Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _ 
    (intro_block_pairContract_none hD) rfl rfl

theorem block_cmp_pairStep_none (hD : D.WellFormed) :
    (loanBlock hD).pairStep?
      (Gen.base (SubtypeVT.covariant
        (mutLoanCmpDerivLong (D := D) (Δ := Δ) (Γ := Γ)))) = none := rfl

theorem block_cmp_pairContract_none (hD : D.WellFormed) :
    (loanBlock hD).pairContract?
      (Gen.base (SubtypeVT.covariant
        (mutLoanCmpDerivLong (D := D) (Δ := Δ) (Γ := Γ)))) = none := by
  unfold Gen.pairContract?
  split
  case isTrue => rfl
  case isFalse => rfl

theorem block_cmp_pairContractBlk_none (hD : D.WellFormed) :
    (loanBlock hD).pairContractBlk?
      (Gen.base (SubtypeVT.covariant
        (mutLoanCmpDerivLong (D := D) (Δ := Δ) (Γ := Γ)))) = none :=
  Gen.pairContractBlk?_eq_none_of_noShrBorrow _ _
    (block_cmp_pairContract_none hD) rfl rfl rfl rfl

theorem interiorLoanBlockChain_not_hasContractiblePair
    (hD : D.WellFormed) :
    ¬ (interiorLoanBlockChain (Δ := Δ) (Γ := Γ) hD).HasContractiblePair := by
  simp [interiorLoanBlockChain, GenChain.HasContractiblePair,
    intro_block_pairStep_none hD, intro_block_pairContractBlk_none hD,
    block_cmp_pairStep_none hD, block_cmp_pairContractBlk_none hD]

theorem interiorLoanBlockChain_not_lastIntro (hD : D.WellFormed) :
    ¬ (interiorLoanBlockChain (Δ := Δ) (Γ := Γ) hD).LastElemIsIntroP := by
  change ¬ (Gen.IsIntro (Gen.base (SubtypeVT.covariant
      (mutLoanCmpDerivLong (D := D) (Δ := Δ) (Γ := Γ)))) ∨
    (Gen.base (SubtypeVT.covariant
      (mutLoanCmpDerivLong (D := D) (Δ := Δ) (Γ := Γ)))).asMutLoanRightLast?.isSome =
        true)
  rintro (h | h)
  case inl =>
    rcases h with hmut | hshr
    case inl =>
      exact Bool.noConfusion hmut
    case inr =>
      exact Bool.noConfusion hshr
  case inr =>
    exact Bool.noConfusion h

theorem interiorLoanBlockChain_not_endReadFires (hD : D.WellFormed) :
    ¬ (interiorLoanBlockChain (Δ := Δ) (Γ := Γ) hD).endReadFires := by
  simp [interiorLoanBlockChain, GenChain.endReadFires, loanBlock,
    Gen.IsMutLoanSameBase, Gen.IsBlock]

theorem interiorLoanBlockChain_asMutLoanRight_none (hD : D.WellFormed) :
    (GenChain.asMutLoanRight?
      (interiorLoanBlockChain (Δ := Δ) (Γ := Γ) hD)) = none := by
  rfl

/-- The four-way statement is false even on a `Normal`, gate-free, non-refl
    chain. No one of its four landed serving routes recognizes the family. -/
theorem interiorLoanBlockChain_refutes_GateFreeLoanDichotomyW2
    (hD : D.WellFormed) :
    let c := interiorLoanBlockChain (Δ := Δ) (Γ := Γ) hD
    c.Normal ∧ ¬ c.AnyGate ∧ c.NoRefl ∧ c.HeadIsLoanIntroP ∧
      ¬ (c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ c.endReadFires ∨
        (GenChain.asMutLoanRight? c).isSome = true) := by
  refine ⟨interiorLoanBlockChain_normal hD,
    interiorLoanBlockChain_gateFree hD,
    interiorLoanBlockChain_noRefl hD,
    interiorLoanBlockChain_headIntro hD, ?_⟩
  intro h
  rcases h with hpair | hlast | hend | hright
  case inl =>
    exact interiorLoanBlockChain_not_hasContractiblePair hD hpair
  case inr.inl =>
    exact interiorLoanBlockChain_not_lastIntro hD hlast
  case inr.inr.inl =>
    exact interiorLoanBlockChain_not_endReadFires hD hend
  case inr.inr.inr =>
    rw [interiorLoanBlockChain_asMutLoanRight_none hD] at hright
    exact Bool.noConfusion hright

/-- The empty declaration context supplies an unconditional instance of the
    refuting family. -/
theorem emptyDeclCtx_wellFormed : DeclCtx.empty.WellFormed := by
  intro T hT
  simp [DeclCtx.Mem, DeclCtx.empty] at hT

/-- The current four-way statement is false. -/
theorem not_GateFreeLoanDichotomyW2 : ¬ GateFreeLoanDichotomyW2 := by
  intro H
  let c := interiorLoanBlockChain
    (D := DeclCtx.empty) (Δ := TyVarCtx.empty) (Γ := LftCtx.empty)
    emptyDeclCtx_wellFormed
  have hfamily :=
    interiorLoanBlockChain_refutes_GateFreeLoanDichotomyW2
      (Δ := TyVarCtx.empty) (Γ := LftCtx.empty) emptyDeclCtx_wellFormed
  have hclaimed := H c hfamily.2.1 hfamily.2.2.1 hfamily.2.2.2.1
  exact hfamily.2.2.2.2 hclaimed

/-! ## A typeable normal deep-demand family -/

abbrev DeepBorrow : Value := .mutBorrow none LoanAtom LoanAtom
abbrev DeepLoan : Value := .mutLoan none DeepBorrow
abbrev DeepLoan₂ : Value := .mutLoan none DeepLoan

def deepBorrowForget : ForgettableT D Δ Γ true DeepBorrow :=
  .mutBorrow rfl (.refl rfl) (.lit rfl)

def deepLoanForget : ForgettableT D Δ Γ true DeepLoan :=
  .mutLoan rfl deepBorrowForget (Or.inl rfl)

def deepIntro : SubtypeT D Δ Γ DeepBorrow DeepLoan :=
  .mutLoanSame rfl rfl (.refl rfl)

def deepMLR : SubtypeT D Δ Γ DeepLoan DeepLoan₂ :=
  .mutLoanRight rfl rfl (.refl rfl) deepLoanForget

def deepCmp : SubtypeT D Δ Γ DeepLoan₂ DeepLoan₂ :=
  .mutLoan rfl rfl (LftLe.refl rfl) (.refl rfl)

def deepDemandChain : GenChain D Δ Γ .covariant DeepBorrow DeepLoan₂ :=
  .cons (.base (.covariant deepIntro))
    (.cons (.base (.covariant deepMLR))
      (.single (.base (.covariant deepCmp))))

/-- The exact demand predicate reaches a mutBorrow-source head step on a
well-typed `Normal`/`NoRefl`/`FlipFree` chain.  Reachability of this three-step
family is intentionally not claimed. -/
theorem deepDemandChain_hasDeepDemand (gc : FrozenGC D Δ) :
    let c := deepDemandChain (D := D) (Δ := Δ) (Γ := Γ)
    c.Normal ∧ c.NoRefl ∧ c.FlipFree ∧ c.HasDeepMutLoanRightDemand gc := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  exact Or.inl ⟨⟨none, LoanAtom, LoanAtom, rfl⟩, ⟨deepLoanForget, rfl⟩⟩

end Block1HloanClose
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.HeadIsLoanIntroP
#print axioms BorrowCheck.BC.GenChain.LastElemIsIntroP
#print axioms BorrowCheck.BC.Block1HloanClose.not_intro_or_mutLoanRight_of_isBlock
#print axioms BorrowCheck.BC.Block1HloanClose.isRefl_eq_none_of_isBlock
#print axioms BorrowCheck.BC.Block1HloanClose.tailBlockAfterLoanIntro_refutes_Hloan_conclusion
#print axioms BorrowCheck.BC.Block1HloanClose.reachable_tailBlockAfterLoanIntro_refutes_Hloan
#print axioms BorrowCheck.BC.Block1HloanClose.GateFreeLoanDichotomyW
#print axioms BorrowCheck.BC.Block1HloanClose.tailBlockAfterLoanIntro_endReadFires
#print axioms BorrowCheck.BC.Block1HloanClose.LoanAtom
#print axioms BorrowCheck.BC.Block1HloanClose.LoanValue
#print axioms BorrowCheck.BC.Block1HloanClose.mlrDeriv
#print axioms BorrowCheck.BC.Block1HloanClose.mutLoanCmpDeriv
#print axioms BorrowCheck.BC.Block1HloanClose.mlrCmpChain
#print axioms BorrowCheck.BC.Block1HloanClose.mlrCmpChain_reachable
#print axioms BorrowCheck.BC.Block1HloanClose.mlrCmpChain_asMutLoanRight_isSome
#print axioms BorrowCheck.BC.Block1HloanClose.mlrCmpChain_demand_is_shallow
#print axioms BorrowCheck.BC.Block1HloanClose.mutLoanCmp_not_intro_or_mutLoanRight
#print axioms BorrowCheck.BC.Block1HloanClose.mlrCmpChain_refutes_GateFreeLoanDichotomyW
#print axioms BorrowCheck.BC.Block1HloanClose.GateFreeLoanDichotomyW2
#print axioms BorrowCheck.BC.Block1HloanClose.Tlong
#print axioms BorrowCheck.BC.Block1HloanClose.σLong
#print axioms BorrowCheck.BC.Block1HloanClose.substDecl_σLong
#print axioms BorrowCheck.BC.Block1HloanClose.loanBlock
#print axioms BorrowCheck.BC.Block1HloanClose.mutLoanSameDerivLong
#print axioms BorrowCheck.BC.Block1HloanClose.mutLoanCmpDerivLong
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain
#print axioms BorrowCheck.BC.Block1HloanClose.mutLoanSameLong_forgetGate_none
#print axioms BorrowCheck.BC.Block1HloanClose.mutLoanCmpLong_forgetGate_none
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain_gateFree
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain_noRefl
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain_normal
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain_headIntro
#print axioms BorrowCheck.BC.Block1HloanClose.intro_block_pairStep_none
#print axioms BorrowCheck.BC.Block1HloanClose.intro_block_pairContract_none
#print axioms BorrowCheck.BC.Block1HloanClose.intro_block_pairContractBlk_none
#print axioms BorrowCheck.BC.Block1HloanClose.block_cmp_pairStep_none
#print axioms BorrowCheck.BC.Block1HloanClose.block_cmp_pairContract_none
#print axioms BorrowCheck.BC.Block1HloanClose.block_cmp_pairContractBlk_none
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain_not_hasContractiblePair
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain_not_lastIntro
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain_not_endReadFires
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain_asMutLoanRight_none
#print axioms BorrowCheck.BC.Block1HloanClose.interiorLoanBlockChain_refutes_GateFreeLoanDichotomyW2
#print axioms BorrowCheck.BC.Block1HloanClose.emptyDeclCtx_wellFormed
#print axioms BorrowCheck.BC.Block1HloanClose.not_GateFreeLoanDichotomyW2
#print axioms BorrowCheck.BC.Block1HloanClose.DeepBorrow
#print axioms BorrowCheck.BC.Block1HloanClose.DeepLoan
#print axioms BorrowCheck.BC.Block1HloanClose.DeepLoan₂
#print axioms BorrowCheck.BC.Block1HloanClose.deepBorrowForget
#print axioms BorrowCheck.BC.Block1HloanClose.deepLoanForget
#print axioms BorrowCheck.BC.Block1HloanClose.deepIntro
#print axioms BorrowCheck.BC.Block1HloanClose.deepMLR
#print axioms BorrowCheck.BC.Block1HloanClose.deepCmp
#print axioms BorrowCheck.BC.Block1HloanClose.deepDemandChain
#print axioms BorrowCheck.BC.Block1HloanClose.deepDemandChain_hasDeepDemand
end Audit
