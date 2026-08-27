import BorrowCheck.BC.Proofs.Transitivity.FrontWalk
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusGB
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanClassify
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AndRecWall
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RRecFloor
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HgateAttack

/-! # Gate-free coverage at the mutBorrow forget-back splice

This file records the exact computational splice obligation used by the
gate-free walk.  It is deliberately restricted to elements of the normalised
chain and to the frozen budget carried by its `AdmittedState`; unlike the
refuted `Coverage.ForgetBackTotalOn`, it does not quantify over adversarial
budgets or unrelated chains.
-/

namespace BorrowCheck.BC
namespace Block1HgfClose

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- `Gen.forgetStepOr?` succeeds on every actual element of `c` whose left
endpoint is a mutable borrow, at the one frozen budget supplied to the walk. -/
def GenChain.MutBorrowForgetBackSpliceAt (gc : FrozenGC D Δ) :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | a, b, .single g =>
      ∀ {inside : Bool} (hf : ForgettableT D Δ Γ inside b),
        (∃ α τ_p τ_c, a = .mutBorrow α τ_p τ_c) →
        (Gen.forgetStepOr? gc g hf).isSome = true
  | a, _, .cons (b := m) g t =>
      (∀ {inside : Bool} (hf : ForgettableT D Δ Γ inside m),
          (∃ α τ_p τ_c, a = .mutBorrow α τ_p τ_c) →
          (Gen.forgetStepOr? gc g hf).isSome = true) ∧
        GenChain.MutBorrowForgetBackSpliceAt gc t

/-- **The precise `Hpres` contract.**  Only mutBorrow-left elements of the
normalised chain, and only the state's real `ComposeRec` budget, are covered. -/
def MutBorrowForgetBackSplice : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    GenChain.MutBorrowForgetBackSpliceAt
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1

/-- The payload-only consequence of the computational splice contract. -/
def GenChain.MutBorrowForgettableAt :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | a, b, .single _ =>
      ∀ {inside : Bool} (_ : ForgettableT D Δ Γ inside b),
        (∃ α τ_p τ_c, a = .mutBorrow α τ_p τ_c) →
        Nonempty (ForgettableT D Δ Γ inside a)
  | a, _, .cons (b := m) _ t =>
      (∀ {inside : Bool} (_ : ForgettableT D Δ Γ inside m),
          (∃ α τ_p τ_c, a = .mutBorrow α τ_p τ_c) →
          Nonempty (ForgettableT D Δ Γ inside a)) ∧
        GenChain.MutBorrowForgettableAt t

#print axioms Option.isSome_iff_exists

/-- The splice-success form implies the weaker payload-only form. -/
theorem mutBorrowForgettableAt_of_spliceAt (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
      GenChain.MutBorrowForgetBackSpliceAt gc c →
      GenChain.MutBorrowForgettableAt c
  | _, _, .single g, h => by
      intro hf hshape
      obtain ⟨hfa, _⟩ := Option.isSome_iff_exists.mp (h hf hshape)
      exact ⟨hfa⟩
  | _, _, .cons g t, h => by
      refine ⟨(fun {inside} hf hshape => ?_), mutBorrowForgettableAt_of_spliceAt gc t h.2⟩
      obtain ⟨hfa, _⟩ := Option.isSome_iff_exists.mp (h.1 (inside := inside) hf hshape)
      exact ⟨hfa⟩

/-- The coverage connector still missing from the landed tree.  Its premise is
exactly the mutBorrow splice property above; all non-mutBorrow coverage is meant
to be discharged by the loan engine, the no-subst/block routing, and the
stranded-serving arm. -/
def GateFreeCoverageFromMutBorrowSplice : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    MutBorrowForgetBackSplice →
    Block1CoveredPlus.coveredPlusGB s

/-- Gate-free coverage from the precise splice fact and the remaining coverage
connector.  The second hypothesis is retained explicitly because no theorem in
the landed tree currently derives it from the three advertised ingredients. -/
theorem Hgf_of_hpres
    (Hpres : MutBorrowForgetBackSplice)
    (Hcoverage : GateFreeCoverageFromMutBorrowSplice)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (hbv : Block1Empty.blockView s) (hgR : ¬ s.GateBlockR) :
    Block1CoveredPlus.coveredPlusGB s :=
  Hcoverage s hbv hgR Hpres

/-! ## The `Hstranded` consumer of the shared splice core -/

/-- The weakest whole-walk fact the stranded mutLoanRight consumer needs.  It
does not prescribe how the shared `FrozenGC.splice?` bound is proved. -/
def MutLoanRightForgetSplice : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (GenChain.asMutLoanRight? w.1).isSome = true →
    (GenChain.mutLoanRightForgetOr?
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1).isSome = true

#print axioms BorrowCheck.BC.AndRecWall.composeMutLoanRight_isSome_of_view_of_walk
#print axioms BorrowCheck.BC.H4RRecFloor.covered_of_recArmResidual
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlusGB_of_covered

/-- `Hstranded` is a pure consumer of the shared splice fact: the mutLoanRight
view and walk fire arm 13, which injects into `coveredPlusGB`. -/
theorem coveredPlusGB_of_stranded_of_splice
    (Hsplice : MutLoanRightForgetSplice)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (h : Block1LoanClassify.StrandedMutLoanRight s) :
    Block1CoveredPlus.coveredPlusGB s := by
  rcases s with ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  unfold Block1LoanClassify.StrandedMutLoanRight at h
  change p = .covariant ∧ (GenChain.asMutLoanRight? w.1).isSome = true ∧
    (GenChain.asLoanCancelBlk? w.1).isSome = false at h
  obtain ⟨hp, hview, _⟩ := h
  subst p
  let s' : AdmittedState D Δ :=
    ⟨Γ, .covariant, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  have hwalk := Hsplice c w rec hview
  have harm :=
    AndRecWall.composeMutLoanRight_isSome_of_view_of_walk
      hwa hwb c hr hf w rec hwalk hview
  have hrec : H4RRecFloor.RecArmResidual s' :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl harm))))
  exact Block1CoveredPlus.coveredPlusGB_of_covered s'
    (H4RRecFloor.covered_of_recArmResidual s' hrec)

/-! ## One splice target implying both per-element and whole-walk forms -/

/-- Totality of `Gen.forgetStepOr?` at every actual element of one chain and
one frozen budget. -/
def _root_.BorrowCheck.BC.GenChain.ForgetStepOrTotalAt (gc : FrozenGC D Δ) :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, b, .single g =>
      ∀ {inside : Bool} (hf : ForgettableT D Δ Γ inside b),
        (Gen.forgetStepOr? gc g hf).isSome = true
  | _, _, .cons (b := m) g t =>
      (∀ {inside : Bool} (hf : ForgettableT D Δ Γ inside m),
          (Gen.forgetStepOr? gc g hf).isSome = true) ∧
        GenChain.ForgetStepOrTotalAt gc t

/-- The common consumer-ready splice proposition: all actual normalised-chain
steps succeed at the chain's real frozen `ComposeRec` budget. -/
def ForgetStepOrSpliceCore : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    GenChain.ForgetStepOrTotalAt
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1

/-- Full per-element totality implies the mutBorrow-restricted per-element
contract. -/
theorem mutBorrowForgetBackSpliceAt_of_totalAt (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
      c.ForgetStepOrTotalAt gc →
      GenChain.MutBorrowForgetBackSpliceAt gc c
  | _, _, .single _, h => fun hf _ => h hf
  | _, _, .cons _ t, h =>
      ⟨(fun hf _ => h.1 hf), mutBorrowForgetBackSpliceAt_of_totalAt gc t h.2⟩

/-- The common splice target implies the original per-element `Hpres`. -/
theorem mutBorrowForgetBackSplice_of_core
    (Hcore : ForgetStepOrSpliceCore) : MutBorrowForgetBackSplice :=
  fun c w rec =>
    mutBorrowForgetBackSpliceAt_of_totalAt
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 (Hcore c w rec)

/-- Whole-walk success from totality at each actual element. -/
theorem mutLoanRightForgetWalk_isSome_of_totalAt (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
      c.ForgetStepOrTotalAt gc → GenChain.HoldsMutLoanRight c →
      (GenChain.mutLoanRightForgetWalk? gc c).isSome = true
  | _, _, .single g, _, h => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      simp only [GenChain.mutLoanRightForgetWalk?, hw]
      rfl
  | _, _, .cons g t, htotal, h => by
      cases hrec : GenChain.mutLoanRightForgetWalk? gc t with
      | some hfm =>
          simpa only [GenChain.mutLoanRightForgetWalk?, hrec] using htotal.1 hfm
      | none =>
          rcases h with htail | hhead
          · have hbad :=
              mutLoanRightForgetWalk_isSome_of_totalAt gc t htotal.2 htail
            rw [hrec] at hbad
            exact absurd hbad (by simp)
          · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hhead
            simp only [GenChain.mutLoanRightForgetWalk?, hrec, hw]
            rfl

#print axioms BorrowCheck.BC.HgateAttack.holds_of_asMutLoanRight_isSome

/-- The common splice target also implies the whole mutLoanRight walk contract
consumed by `Hstranded`. -/
theorem mutLoanRightForgetSplice_of_core
    (Hcore : ForgetStepOrSpliceCore) : MutLoanRightForgetSplice := by
  intro D Δ Γ a b c w rec hview
  have hholds :=
    HgateAttack.holds_of_asMutLoanRight_isSome w.1 hview
  have hwalk :=
    mutLoanRightForgetWalk_isSome_of_totalAt
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 (Hcore c w rec) hholds
  obtain ⟨hfa, hhfa⟩ := Option.isSome_iff_exists.mp hwalk
  simp only [GenChain.mutLoanRightForgetOr?]
  cases horig : GenChain.mutLoanRightForget?
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 with
  | none => simp only [hhfa, Option.isSome_some]
  | some _ => rfl

/-! ## Exact arm-13 demand set -/

/-- The steps actually demanded by `mutLoanRightForgetWalk?`: a head step is
required only when the tail walk has already returned a forgettability payload. -/
def _root_.BorrowCheck.BC.GenChain.MutLoanRightWalkDemandAt (gc : FrozenGC D Δ) :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single _ => True
  | _, _, .cons g t =>
      t.MutLoanRightWalkDemandAt gc ∧
        ∀ hfm, GenChain.mutLoanRightForgetWalk? gc t = some hfm →
          (Gen.forgetStepOr? gc g hfm).isSome = true

/-- The weakest whole-family proposition consumed by arm 13: demand totality
only on normalised chains whose mutLoanRight view actually fires. -/
def MutLoanRightDemandCore : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (GenChain.asMutLoanRight? w.1).isSome = true →
    w.1.MutLoanRightWalkDemandAt ⟨(c.comp₁, c.decl, c.mass), rec⟩

/-- The exact demand predicate suffices for the walk. -/
theorem mutLoanRightForgetWalk_isSome_of_demand (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
      c.MutLoanRightWalkDemandAt gc → GenChain.HoldsMutLoanRight c →
      (GenChain.mutLoanRightForgetWalk? gc c).isSome = true
  | _, _, .single g, _, h => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      simp only [GenChain.mutLoanRightForgetWalk?, hw]
      rfl
  | _, _, .cons g t, hdemand, h => by
      cases hrec : GenChain.mutLoanRightForgetWalk? gc t with
      | some hfm =>
          simpa only [GenChain.mutLoanRightForgetWalk?, hrec] using
            hdemand.2 hfm hrec
      | none =>
          rcases h with htail | hhead
          · have hbad :=
              mutLoanRightForgetWalk_isSome_of_demand gc t hdemand.1 htail
            rw [hrec] at hbad
            exact absurd hbad (by simp)
          · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hhead
            simp only [GenChain.mutLoanRightForgetWalk?, hrec, hw]
            rfl

/-- The demand-restricted core implies the existing Hstranded/Hloan consumer. -/
theorem mutLoanRightForgetSplice_of_demandCore
    (Hcore : MutLoanRightDemandCore) : MutLoanRightForgetSplice := by
  intro D Δ Γ a b c w rec hview
  have hholds :=
    HgateAttack.holds_of_asMutLoanRight_isSome w.1 hview
  have hwalk :=
    mutLoanRightForgetWalk_isSome_of_demand
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 (Hcore c w rec hview) hholds
  obtain ⟨hfa, hhfa⟩ := Option.isSome_iff_exists.mp hwalk
  simp only [GenChain.mutLoanRightForgetOr?]
  cases horig : GenChain.mutLoanRightForget?
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 with
  | none => simp only [hhfa, Option.isSome_some]
  | some _ => rfl

/-- Direct demand-core discharge of the stranded arm-13 state. -/
theorem coveredPlusGB_of_stranded_of_demandCore
    (Hcore : MutLoanRightDemandCore)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (h : Block1LoanClassify.StrandedMutLoanRight s) :
    Block1CoveredPlus.coveredPlusGB s :=
  coveredPlusGB_of_stranded_of_splice
    (mutLoanRightForgetSplice_of_demandCore Hcore) s h

/-- A demanded head step whose source is a mutable borrow — precisely the
arm-13 slice that can enter `forgetMutBorrow` and request `FrozenGC.splice?`. -/
def _root_.BorrowCheck.BC.GenChain.HasDeepMutLoanRightDemand (gc : FrozenGC D Δ) :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single _ => False
  | a, _, .cons _ t =>
      ((∃ α τ_p τ_c, a = .mutBorrow α τ_p τ_c) ∧
        ∃ hfm, GenChain.mutLoanRightForgetWalk? gc t = some hfm) ∨
      t.HasDeepMutLoanRightDemand gc

/-- The exact unresolved intersection with the shipped path: a reachable,
fresh, actual normalisation output whose firing arm-13 view demands a
mutBorrow-source forget step. -/
def ReachableDeepMutLoanRightDemand : Prop :=
  ∃ (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (a b : Value)
    (c : GenChain D Δ Γ .covariant a b),
    c.Reachable ∧ c.Fresh ∧
    ∃ (w : Normalised c),
      GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) = .inr w ∧
      ∃ (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
        (GenChain.asMutLoanRight? w.1).isSome = true ∧
        w.1.HasDeepMutLoanRightDemand
          ⟨(c.comp₁, c.decl, c.mass), rec⟩

end Block1HgfClose
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1HgfClose.GenChain.MutBorrowForgetBackSpliceAt
#print axioms BorrowCheck.BC.Block1HgfClose.MutBorrowForgetBackSplice
#print axioms BorrowCheck.BC.Block1HgfClose.mutBorrowForgettableAt_of_spliceAt
#print axioms BorrowCheck.BC.Block1HgfClose.GateFreeCoverageFromMutBorrowSplice
#print axioms BorrowCheck.BC.Block1HgfClose.Hgf_of_hpres
#print axioms BorrowCheck.BC.Block1HgfClose.MutLoanRightForgetSplice
#print axioms BorrowCheck.BC.Block1HgfClose.coveredPlusGB_of_stranded_of_splice
#print axioms BorrowCheck.BC.GenChain.ForgetStepOrTotalAt
#print axioms BorrowCheck.BC.Block1HgfClose.ForgetStepOrSpliceCore
#print axioms BorrowCheck.BC.Block1HgfClose.mutBorrowForgetBackSpliceAt_of_totalAt
#print axioms BorrowCheck.BC.Block1HgfClose.mutBorrowForgetBackSplice_of_core
#print axioms BorrowCheck.BC.Block1HgfClose.mutLoanRightForgetWalk_isSome_of_totalAt
#print axioms BorrowCheck.BC.Block1HgfClose.mutLoanRightForgetSplice_of_core
#print axioms BorrowCheck.BC.GenChain.MutLoanRightWalkDemandAt
#print axioms BorrowCheck.BC.Block1HgfClose.MutLoanRightDemandCore
#print axioms BorrowCheck.BC.Block1HgfClose.mutLoanRightForgetWalk_isSome_of_demand
#print axioms BorrowCheck.BC.Block1HgfClose.mutLoanRightForgetSplice_of_demandCore
#print axioms BorrowCheck.BC.Block1HgfClose.coveredPlusGB_of_stranded_of_demandCore
#print axioms BorrowCheck.BC.GenChain.HasDeepMutLoanRightDemand
#print axioms BorrowCheck.BC.Block1HgfClose.ReachableDeepMutLoanRightDemand
end Audit
