import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdSplitW
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RLoanView
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AndRecWall
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HgfClose
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvLoanFamily

namespace BorrowCheck.BC
namespace Block1ThirdNonInvariantResidue

/-- The surviving non-invariant third-leg slice: a covariant mixed chain with
    a gate away from the final position. The existing covariant gate arm serves
    only `EndsInGate`; the mutable-borrow block arms require uniformity. -/
def CovariantInteriorGateThirdCoveredW : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Split3.Third s →
    (hp : s.p = .covariant) →
    s.w.1.AnyGate →
    ¬ (hp ▸ s.w.1).EndsInGate →
    Block1CoveredPlus.coveredPlusGB s

/-- The remaining reader-completeness statement after landing the mutable
    gate/block contraction row. `asLoanCancelBlk?` scans at every interior
    boundary, so this is position-independent and does not mention recursion. -/
def CovariantInteriorGateThirdPairReadable : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Split3.Third s →
    (hp : s.p = .covariant) →
    s.w.1.AnyGate →
    ¬ (hp ▸ s.w.1).EndsInGate →
    (GenChain.asLoanCancelBlk? s.w.1).isSome = true

/-- The exact two reader predicates used by landed arm 13
    `composeMutLoanRight`: the forgettability walk and the whole-chain
    `Subtype-MutableLoan-Right` view. -/
def MutLoanRightArm13GuardFires {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) (hp : s.p = .covariant) : Prop :=
  (GenChain.mutLoanRightForgetOr?
      ⟨(s.c.comp₁, s.c.decl, s.c.mass), s.recur⟩ (hp ▸ s.w.1)).isSome = true ∧
    (GenChain.asMutLoanRight? (hp ▸ s.w.1)).isSome = true

/-- The corrected reader statement: the interior mixed chain either exposes a
    local pair to arm 19 or fires the exact two-part guard of landed arm 13. -/
def CovariantInteriorGateThirdPairReadableW : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Split3.Third s →
    (hp : s.p = .covariant) →
    s.w.1.AnyGate →
    ¬ (hp ▸ s.w.1).EndsInGate →
    (GenChain.asLoanCancelBlk? s.w.1).isSome = true ∨
      MutLoanRightArm13GuardFires s hp

/-- The converse scan classification: a successful block-aware scan exposes
    exactly one moving or contracting adjacent pair. -/
theorem hasContractiblePair_of_asLoanCancelBlk?_isSome
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.asLoanCancelBlk?.isSome = true → c.HasContractiblePair
  | _, _, .single _, h => by
      simp only [GenChain.asLoanCancelBlk?, Option.isSome_none,
        Bool.false_eq_true] at h
  | _, _, .cons g (.single h), hscan => by
      simp only [GenChain.HasContractiblePair]
      cases hs : g.pairStep? h with
      | some _ =>
          exact Or.inl rfl
      | none =>
          cases hc : g.pairContractBlk? h with
          | some _ =>
              exact Or.inr rfl
          | none =>
              simp only [GenChain.asLoanCancelBlk?, hs, hc,
                Option.isSome_none, Bool.false_eq_true] at hscan
  | _, _, .cons g (.cons h t), hscan => by
      simp only [GenChain.HasContractiblePair]
      cases hs : g.pairStep? h with
      | some _ =>
          exact Or.inl rfl
      | none =>
          cases hc : g.pairContractBlk? h with
          | some _ =>
              exact Or.inr (Or.inl rfl)
          | none =>
              have ht :
                  (GenChain.asLoanCancelBlk?
                    (GenChain.cons h t)).isSome = true := by
                cases htail :
                    GenChain.asLoanCancelBlk? (GenChain.cons h t) with
                | none =>
                    simp only [GenChain.asLoanCancelBlk?, hs, hc, htail,
                      Option.isSome_none, Bool.false_eq_true] at hscan
                | some _ =>
                    rfl
              exact Or.inr (Or.inr
                (hasContractiblePair_of_asLoanCancelBlk?_isSome
                  (GenChain.cons h t) ht))

/-- The splice-free first disjunct is exact: it fires precisely on chains
    carrying a moving or block-contracting adjacent pair. -/
theorem asLoanCancelBlk?_isSome_iff_hasContractiblePair
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (c : GenChain D Δ Γ p a b) :
    c.asLoanCancelBlk?.isSome = true ↔ c.HasContractiblePair :=
  ⟨hasContractiblePair_of_asLoanCancelBlk?_isSome c,
    GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair c⟩

/-- The only remaining family after exact scanner classification: the shared
    arm-13 demand core holds, and every antecedent chain with no contractible
    pair is recognized by arm 13's whole-chain view. -/
def CovariantInteriorGateThirdArm13Residue : Prop :=
  Block1HgfClose.MutLoanRightDemandCore ∧
    ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s →
      (hp : s.p = .covariant) →
      s.w.1.AnyGate →
      ¬ (hp ▸ s.w.1).EndsInGate →
      ¬ s.w.1.HasContractiblePair →
      (GenChain.asMutLoanRight? (hp ▸ s.w.1)).isSome = true

/-- The exact state slice owned by this module. -/
def CovariantInteriorGateThirdSlice {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) : Prop :=
  ∃ hp : s.p = .covariant,
    s.w.1.AnyGate ∧ ¬ (hp ▸ s.w.1).EndsInGate

/-- Coverage of the already-separated complement. This is kept distinct from
    `CovariantInteriorGateThirdArm13Residue`, whose only structural content is
    the scanner-declining arm-13 family. -/
def NonArm13NonInvariantThirdCoveredW : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Split3.Third s →
    s.p ≠ .invariant →
    ¬ CovariantInteriorGateThirdSlice s →
    Block1CoveredPlus.coveredPlusGB s

/-- `MutLoanRightForgetSplice` is exactly the walk half of arm 13 once its
    whole-chain view has fired. -/
theorem mutLoanRightArm13GuardFires_of_forgetSplice
    (Hsplice : Block1HgfClose.MutLoanRightForgetSplice)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (hp : s.p = .covariant)
    (hview : (GenChain.asMutLoanRight? (hp ▸ s.w.1)).isSome = true) :
    MutLoanRightArm13GuardFires s hp := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  cases p with
  | covariant =>
      rw [Subsingleton.elim hp rfl] at hview ⊢
      have hwalk :
          (GenChain.mutLoanRightForgetOr?
            ⟨(c.comp₁, c.decl, c.mass), recur⟩ w.1).isSome = true :=
        Hsplice c w recur hview
      exact ⟨hwalk, hview⟩
  | contravariant =>
      exact False.elim (Variance.noConfusion hp)
  | invariant =>
      exact False.elim (Variance.noConfusion hp)

/-- The demand-restricted common core implies this module's exact arm-13
    guard requirement. -/
theorem mutLoanRightArm13GuardFires_of_demandCore
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (hp : s.p = .covariant)
    (hview : (GenChain.asMutLoanRight? (hp ▸ s.w.1)).isSome = true) :
    MutLoanRightArm13GuardFires s hp :=
  mutLoanRightArm13GuardFires_of_forgetSplice
    (Block1HgfClose.mutLoanRightForgetSplice_of_demandCore Hcore)
    s hp hview

/-- The stronger unconditional per-step common core also implies the exact
    arm-13 guard requirement. -/
theorem mutLoanRightArm13GuardFires_of_forgetStepOrSpliceCore
    (Hcore : Block1HgfClose.ForgetStepOrSpliceCore)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (hp : s.p = .covariant)
    (hview : (GenChain.asMutLoanRight? (hp ▸ s.w.1)).isSome = true) :
    MutLoanRightArm13GuardFires s hp :=
  mutLoanRightArm13GuardFires_of_forgetSplice
    (Block1HgfClose.mutLoanRightForgetSplice_of_core Hcore)
    s hp hview

/-- The narrowed arm-13 residue proves the complete widened reader: every
    `HasContractiblePair` family takes the splice-free scan branch, and only
    its exact complement reaches arm 13. -/
theorem pairReadableW_of_arm13Residue
    (H : CovariantInteriorGateThirdArm13Residue) :
    CovariantInteriorGateThirdPairReadableW := by
  intro D Δ s ht hp hg hne
  by_cases hpair : s.w.1.HasContractiblePair
  case pos =>
    exact Or.inl
      (GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair s.w.1 hpair)
  case neg =>
    have hview := H.2 s ht hp hg hne hpair
    exact Or.inr
      (mutLoanRightArm13GuardFires_of_demandCore H.1 s hp hview)

/-- The original statement injects into the corrected widening. -/
theorem pairReadableW_of_pairReadable
    (H : CovariantInteriorGateThirdPairReadable) :
    CovariantInteriorGateThirdPairReadableW := by
  intro D Δ s ht hp hg hne
  exact Or.inl (H s ht hp hg hne)

/-- The widened arm-13 reader really fires landed arm 13 and hence contributes
    the corresponding shipped `Covered` disjunct. -/
theorem covered_of_mutLoanRightArm13GuardFires
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (hp : s.p = .covariant) (h : MutLoanRightArm13GuardFires s hp) :
    s.Covered := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  cases p with
  | covariant =>
      rw [Subsingleton.elim hp rfl] at h
      have h13 := AndRecWall.composeMutLoanRight_isSome_of_view_of_walk
        hwa hwb c hr hf w recur h.1 h.2
      exact H4RRecFloor.covered_of_recArmResidual
        ⟨Γ, .covariant, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13)))))
  | contravariant =>
      exact False.elim (Variance.noConfusion hp)
  | invariant =>
      exact False.elim (Variance.noConfusion hp)

/-- Once the interior pair scanner reads the residue, existing arm 19 supplies
    `coveredPlusGB`; no new cover or recursive arm is required. -/
theorem covariantInteriorGateThirdCoveredW_of_pairReadable
    (H : CovariantInteriorGateThirdPairReadable) :
    CovariantInteriorGateThirdCoveredW := by
  intro D Δ s ht hp hg hne
  exact Block1CoveredPlus.coveredPlusGB_of_covered s
    (H4RLoanView.covered_of_loanChainViewFires s
      (Or.inr (Or.inr (Or.inr (Or.inr (H s ht hp hg hne))))))

/-- The corrected connector routes the scan branch to arm 19 and the widened
    branch to landed arm 13, then injects either shipped arm into
    `coveredPlusGB`. -/
theorem covariantInteriorGateThirdCoveredW_of_pairReadableW
    (H : CovariantInteriorGateThirdPairReadableW) :
    CovariantInteriorGateThirdCoveredW := by
  intro D Δ s ht hp hg hne
  rcases H s ht hp hg hne with hscan | h13
  case inl =>
    exact Block1CoveredPlus.coveredPlusGB_of_covered s
      (H4RLoanView.covered_of_loanChainViewFires s
        (Or.inr (Or.inr (Or.inr (Or.inr hscan)))))
  case inr =>
    exact Block1CoveredPlus.coveredPlusGB_of_covered s
      (covered_of_mutLoanRightArm13GuardFires s hp h13)

/-- The narrowed residue mechanically supplies the covariant interior-gate
    coverage slice. -/
theorem covariantInteriorGateThirdCoveredW_of_arm13Residue
    (H : CovariantInteriorGateThirdArm13Residue) :
    CovariantInteriorGateThirdCoveredW :=
  covariantInteriorGateThirdCoveredW_of_pairReadableW
    (pairReadableW_of_arm13Residue H)

/-- Once the complement provider is supplied, the narrowed arm-13 residue
    gives the complete non-invariant third leg. -/
theorem nonInvariantThirdCoveredW_of_arm13Residue
    (Hrest : NonArm13NonInvariantThirdCoveredW)
    (H : CovariantInteriorGateThirdArm13Residue) :
    Block1ThirdSplitW.NonInvariantThirdCoveredW := by
  intro D Δ s ht hni
  by_cases hslice : CovariantInteriorGateThirdSlice s
  case pos =>
    rcases hslice with ⟨hp, hg, hne⟩
    exact covariantInteriorGateThirdCoveredW_of_arm13Residue H
      s ht hp hg hne
  case neg =>
    exact Hrest s ht hni hslice

/-- The final `HsplitW` interface becomes a one-line substitution from the
    narrowed residue once the complementary third slices are available. -/
theorem HsplitW_of_arm13Residue
    (Hrest : NonArm13NonInvariantThirdCoveredW)
    (H : CovariantInteriorGateThirdArm13Residue)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (ht : Block1Split3.Third s) :
    s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s :=
  Block1ThirdSplitW.HsplitW_of_nonInvariantThirdCoveredW
    (nonInvariantThirdCoveredW_of_arm13Residue Hrest H) s ht

end Block1ThirdNonInvariantResidue
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.CovariantInteriorGateThirdCoveredW
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.CovariantInteriorGateThirdPairReadable
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.MutLoanRightArm13GuardFires
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.CovariantInteriorGateThirdPairReadableW
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.hasContractiblePair_of_asLoanCancelBlk?_isSome
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.asLoanCancelBlk?_isSome_iff_hasContractiblePair
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.CovariantInteriorGateThirdArm13Residue
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.CovariantInteriorGateThirdSlice
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.NonArm13NonInvariantThirdCoveredW
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.mutLoanRightArm13GuardFires_of_forgetSplice
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.mutLoanRightArm13GuardFires_of_demandCore
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.mutLoanRightArm13GuardFires_of_forgetStepOrSpliceCore
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.pairReadableW_of_arm13Residue
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.pairReadableW_of_pairReadable
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.covered_of_mutLoanRightArm13GuardFires
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.covariantInteriorGateThirdCoveredW_of_pairReadable
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.covariantInteriorGateThirdCoveredW_of_pairReadableW
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.covariantInteriorGateThirdCoveredW_of_arm13Residue
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.nonInvariantThirdCoveredW_of_arm13Residue
#print axioms BorrowCheck.BC.Block1ThirdNonInvariantResidue.HsplitW_of_arm13Residue
end Audit
