module

public import BorrowCheck.LLBCA.Proofs.Typing.ActRealizedKit257
public import BorrowCheck.LLBCA.Proofs.RetargetComplete
public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.MbOrigin
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePhysical
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared

/-!
# The realized retarget G1: statements, wrappers, local steps (round m260A, G1a / G1b)

`reports/bc3-wA-m260.md`; design `reports/bc3-wI-m257.md` cp. 6 (investigator m257I). Additive: the
existing entries keep their statements and their callers.

1. The realized statements `…R_m257I` of every entry of the retarget: the 9 of m257
   (`Tests/M257IG1FinalScratch.lean`) and the 3 untwinned ones
   (`transportNoHardSubtypeSequenceBackwardKept`, `transportLiveSubtypeSequenceBackward(Res)`): every
   original hypothesis and conclusion, plus `v.ActRealized0_m257I → … ∧ v'.ActRealized0_m257I`.
2. The strict view keeps the conjunct (F6).
3. Every entry from the realized core `transportSubtypeBackwardCoreHKeptFR_m257I` (`….of_core`).
4. The local steps of the post-pass (`Tests/M257IRetargetScratch.lean`): exactness, the raise with an
   exact child (ARL, ARB), the `…Right` wrappers, the raise of a lifted reservation given its BC
   facts, the absorption of the post-pass by the last step of a sequence.
5. G1b: the inversion of the node's own re-check at a lifted node.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ## 1. The realized statements -/

def transportSubtypeBackwardCoreHKeptFR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ Γ' Γh : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Ty},
    D.WellFormed →
    v.loanSet ⊆ Λ →
    v.WellFormed D Δ Γ Α allowDead →
    v.AllValidLifetimesH Γ' Γh →
    (∀ α, BC.LftLive Γ' α → BC.LftLive Γh α) →
    v.toBC = τ →
    BC.Ty.ValidLifetimes Γ' τ' →
    BC.Subtype D Δ.toBC Γ Α τ τ' → v.HiddenLive Γ →
    v.AnchorsDead Γ →
    v.ActRealized0_m257I →
    (∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.TransportKeptF D Δ Γ Α v' ∧
      v'.ActRealized0_m257I) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Ty},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
      subtypeSequence D Δ Γ Α τ τs →
      ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimesH Γ' Γh ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
        v.TransportKeptF D Δ Γ Α v' ∧
        v'.ActRealized0_m257I)

def retargetValueR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty},
    BC.Subtype D Δ.toBC Γ Α τ τ' →
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Ty.ValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      v.ActRealized0_m257I →
      ∃ target : Value,
        Subtype D Δ Γ Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        target.ActRealized0_m257I

def retargetValueResFfkR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty},
    BC.Subtype D Δ.toBC Γ Α τ τ' →
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Ty.ValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      v.ActRealized0_m257I →
      ∃ target : Value,
        Subtype D Δ Γ Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        v.ResKept target ∧ v.ACKept target ∧ v.FoldFieldsKept target ∧
        target.ActRealized0_m257I

def retargetValueResAnchorsR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty},
    BC.Subtype D Δ.toBC Γ Α τ τ' →
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Ty.ValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      v.ActRealized0_m257I →
      ∃ target : Value,
        Subtype D Δ Γ Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        v.ResKept target ∧ v.ACKept target ∧
        target.ActRealized0_m257I

def retargetValueKeptR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {τ τ' : BC.Ty},
    BC.Subtype D Δ.toBC Γ Α τ τ' → ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
    v.toBC = τ → Value.AllValidLifetimes Γ v →
    Value.WellFormed D Δ Γ Α v →
    v.MutBorrowLinked D Δ Γ Ω → v.SharedBorrowLinked D Δ Γ Ω →
    v.loanSet ⊆ Λ → BC.Ty.ValidLifetimes Γ τ' →
    D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
    v.ActRealized0_m257I →
    ∃ target : Value,
      (Subtype D Δ Γ Α Λ v target ∧ target.toBC = τ' ∧ Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target ∧ target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧ target.SharedBorrowLinked D Δ Γ Ω) ∧
      v.FoldsKept D Δ Γ Α target ∧ v.ResKept target ∧ v.ACKept target ∧
      v.FoldFieldsKept target ∧
      target.ActRealized0_m257I

def transportSubtypeSequenceBackwardR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty},
    D.WellFormed →
    Λ₀ ⊆ Λ →
    v.loanSet ⊆ Λ →
    v.WellFormed D Δ Γ Α allowDead →
    v.toBC = τ →
    v.AllValidLifetimes Γ' →
    (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
    subtypeSequence D Δ Γ Α τ τs → v.HiddenLive Γ →
    v.AnchorsDead Γ →
    v.ActRealized0_m257I →
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ACKept v' ∧
      v'.ActRealized0_m257I

def transportSubtypeSequenceBackwardFrozenR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γk Γ Γf : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId}
    {allowDead : Bool} {v : Value} {τ : BC.Ty} {τs : List BC.Ty} {P : Prop},
    D.WellFormed →
    Λ₀ ⊆ Λ →
    v.loanSet ⊆ Λ →
    v.WellFormed D Δ Γk Α allowDead →
    v.toBC = τ →
    v.AllValidLifetimes Γ →
    (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ σ) →
    (∀ α, BC.LftLive Γf α → BC.LftLive Γ α) →
    (P → v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γf ∧
      ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γf σ) →
    subtypeSequence D Δ Γk Α τ τs → v.HiddenLive Γk →
    v.AnchorsDead Γk →
    v.ActRealized0_m257I →
    ∃ v', subtypedValSequence D Δ Γk Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γk Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γk (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      (P → v'.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γf) ∧
      v'.ActRealized0_m257I

def transportNoHardSubtypeSequenceBackwardFrozenR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γk Γ Γf : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId}
    {allowDead : Bool} {v : Value} {τ : BC.Ty} {τs : List BC.Ty} {P : Prop},
    D.WellFormed →
    Λ₀ ⊆ Λ →
    v.loanSet ⊆ Λ →
    v.WellFormed D Δ Γk Α allowDead →
    v.NoHardPendingIn Γk →
    v.toBC = τ →
    v.AllValidLifetimes Γ →
    (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ σ) →
    (∀ α, BC.LftLive Γf α → BC.LftLive Γ α) →
    (P → v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γf ∧
      ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γf σ) →
    subtypeSequence D Δ Γk Α τ τs → v.HiddenLive Γk →
    v.AnchorsDead Γk →
    v.ActRealized0_m257I →
    ∃ v', subtypedValSequence D Δ Γk Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γk Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γk (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      (P → v'.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γf) ∧
      v'.ActRealized0_m257I

def transportSubtypeSequenceBackwardInR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId}
    {allowDead : Bool} {v : Value} {τ : BC.Ty} {τs : List BC.Ty},
    D.WellFormed →
    Λ₀ ⊆ Λ →
    v.loanSet ⊆ Λ →
    v.WellFormed D Δ Γ Α allowDead →
    v.toBC = τ →
    v.AllValidLifetimes Γ' →
    (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
    subtypeSequence D Δ Γ Α τ τs → v.HiddenLive Γ →
    v.AnchorsDead Γ →
    v.ActRealized0_m257I →
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      v'.toBC = latestFuture τ τs ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      v'.hardCountIn Γ ≤ v.hardCountIn Γ ∧
      v'.ActRealized0_m257I

/-- The realized twin of `transportNoHardSubtypeSequenceBackwardKept`
    (`Typing/TransportLiveSubtypeBackward.lean`; 4 call sites). -/
def transportNoHardSubtypeSequenceBackwardKeptR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty},
    D.WellFormed →
    Λ₀ ⊆ Λ →
    v.loanSet ⊆ Λ →
    v.WellFormed D Δ Γ Α allowDead →
    v.NoHardPendingIn Γ →
    v.toBC = τ →
    v.AllValidLifetimes Γ' →
    (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ) →
    subtypeSequence D Δ Γ Α τ τs → v.HiddenLive Γ →
    v.AnchorsDead Γ →
    v.ActRealized0_m257I →
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.FoldsKept D Δ Γ Α v' ∧ v.ACKept v' ∧
      v'.ActRealized0_m257I

/-- The realized twin of `transportLiveSubtypeSequenceBackward`. -/
def transportLiveSubtypeSequenceBackwardR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty},
    D.WellFormed →
    Λ₀ ⊆ Λ →
    v.loanSet ⊆ Λ →
    v.WellFormed D Δ Γ Α allowDead →
    v.toBC = τ →
    v.AllValidLifetimes Γ →
    (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ σ) →
    subtypeSequence D Δ Γ Α τ τs → v.HiddenLive Γ →
    v.AnchorsDead Γ →
    v.ActRealized0_m257I →
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.ActRealized0_m257I

/-- The realized twin of `transportLiveSubtypeSequenceBackwardRes`. -/
def transportLiveSubtypeSequenceBackwardResR_m257I (D : BC.DeclCtx) : Prop :=
  ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty},
    D.WellFormed →
    Λ₀ ⊆ Λ →
    v.loanSet ⊆ Λ →
    v.WellFormed D Δ Γ Α allowDead →
    v.toBC = τ →
    v.AllValidLifetimes Γ →
    (∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ σ) →
    subtypeSequence D Δ Γ Α τ τs → v.HiddenLive Γ →
    v.AnchorsDead Γ →
    v.ActRealized0_m257I →
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ResKept v' ∧ v.ACKept v' ∧ v.FoldFieldsKeptV v' ∧
      v'.ActRealized0_m257I

/-! ## 2. The strict view keeps `act_realized` (flag F6 of m257 cp. 6.4)

`Value.strictView` drops the hidden empty shared loans and is structural elsewhere; it keeps the view
of every value (`Value.strictView_toBC`), the loan view of a live reservation or activated loan, and
the stored types of every activated node. -/

/-- An activated reserved loan read in a strict view is the strict view of an activated reserved
    loan with the same stored types. -/
theorem Value.strictView_eq_arl_m260A {x c' : Value} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} (h : x.strictView = .activatedResLoan α τ_p τ_c β τ_f c')
    (hx : ∀ ℓ u, x ≠ .shrLoan false ℓ none u) :
    ∃ c, x = .activatedResLoan α τ_p τ_c β τ_f c ∧ c' = c.strictView := by
  cases x with
  | activatedResLoan α₁ p₁ c₁ β₁ f₁ v₁ =>
      simp only [Value.strictView, Value.activatedResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨v₁, rfl, rfl⟩
  | shrLoan vis ℓ a u =>
      cases vis with
      | true => simp only [Value.strictView, reduceCtorEq] at h
      | false =>
          cases a with
          | none => exact (hx ℓ u rfl).elim
          | some a => simp only [Value.strictView, reduceCtorEq] at h
  | deadMutBorrow α₁ p₀ p c₀ c o =>
      cases o with
      | none => simp only [Value.strictView, reduceCtorEq] at h
      | some w => simp only [Value.strictView, reduceCtorEq] at h
  | deadShrBorrow α₁ τ₀ τ o =>
      cases o with
      | none => simp only [Value.strictView, reduceCtorEq] at h
      | some w => simp only [Value.strictView, reduceCtorEq] at h
  | bot o τ =>
      cases o with
      | none => simp only [Value.strictView, reduceCtorEq] at h
      | some w => simp only [Value.strictView, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resLoan | resBorrow | activatedResBorrow
  | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
      simp only [Value.strictView, reduceCtorEq] at h

/-- An activated reserved borrow read in a strict view is the strict view of an activated reserved
    borrow with the same stored types. -/
theorem Value.strictView_eq_arb_m260A {x c' : Value} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} (h : x.strictView = .activatedResBorrow α τ_p β τ_f c')
    (hx : ∀ ℓ u, x ≠ .shrLoan false ℓ none u) :
    ∃ c, x = .activatedResBorrow α τ_p β τ_f c ∧ c' = c.strictView := by
  cases x with
  | activatedResBorrow α₁ p₁ β₁ f₁ v₁ =>
      simp only [Value.strictView, Value.activatedResBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨v₁, rfl, rfl⟩
  | shrLoan vis ℓ a u =>
      cases vis with
      | true => simp only [Value.strictView, reduceCtorEq] at h
      | false =>
          cases a with
          | none => exact (hx ℓ u rfl).elim
          | some a => simp only [Value.strictView, reduceCtorEq] at h
  | deadMutBorrow α₁ p₀ p c₀ c o =>
      cases o with
      | none => simp only [Value.strictView, reduceCtorEq] at h
      | some w => simp only [Value.strictView, reduceCtorEq] at h
  | deadShrBorrow α₁ τ₀ τ o =>
      cases o with
      | none => simp only [Value.strictView, reduceCtorEq] at h
      | some w => simp only [Value.strictView, reduceCtorEq] at h
  | bot o τ =>
      cases o with
      | none => simp only [Value.strictView, reduceCtorEq] at h
      | some w => simp only [Value.strictView, reduceCtorEq] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resLoan | resBorrow | activatedResLoan
  | cyclicResLoan | cyclicResBorrow | box | adt | ifThenElse | fnPtr =>
      simp only [Value.strictView, reduceCtorEq] at h

/-- The strict view keeps a live reservation / activated loan and its loan view. -/
theorem Value.resNode_strictView_m260A {c : Value} (hr : c.IsResNode_m257I) :
    c.strictView.IsResNode_m257I ∧ c.strictView.loanView_m257I = c.loanView_m257I := by
  cases c with
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      cases res with
      | false => exact hr.elim
      | true =>
          refine ⟨by simp only [Value.strictView, Value.IsResNode_m257I], ?_⟩
          simp only [Value.strictView, Value.loanView_m257I]
  | activatedResLoan α p c β f v =>
      refine ⟨by simp only [Value.strictView, Value.IsResNode_m257I], ?_⟩
      simp only [Value.strictView, Value.loanView_m257I]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hr.elim

theorem Value.ArlOk0_m257I.strictView_m260A {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (h : c.ArlOk0_m257I β τ_f) : c.strictView.ArlOk0_m257I β τ_f := by
  rcases h with h | ⟨hr, h⟩
  · refine .inl ?_
    rw [Value.strictView_spineView_m275B]
    exact h
  · obtain ⟨hr', hl⟩ := Value.resNode_strictView_m260A hr
    refine .inr ⟨hr', ?_⟩
    rw [hl]
    exact h

theorem Value.ArbOk0_m257I.strictView_m260A {τ_p : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {c : Value} (h : c.ArbOk0_m257I τ_p β τ_f) : c.strictView.ArbOk0_m257I τ_p β τ_f := by
  unfold Value.ArbOk0_m257I at h ⊢
  rw [Value.strictView_spineView_m275B]
  exact h

/-- **F6: the strict view keeps `act_realized`.** -/
theorem Value.ActRealized0_m257I.strictView_m260A {v : Value} (h : v.ActRealized0_m257I) :
    v.strictView.ActRealized0_m257I := by
  refine ⟨fun Q α τ_p τ_c β τ_f c hr => ?_, fun Q α τ_p β τ_f c hr => ?_⟩
  · obtain ⟨Q₀, x, hx, hc, -⟩ := Value.strictView_read_back hr
    rcases hc with he | ⟨he, hnot⟩
    · subst he
      exact h.1 Q₀ α τ_p τ_c β τ_f c hx
    · obtain ⟨c₀, rfl, rfl⟩ := Value.strictView_eq_arl_m260A he.symm hnot
      exact (h.1 Q₀ α τ_p τ_c β τ_f c₀ hx).strictView_m260A
  · obtain ⟨Q₀, x, hx, hc, -⟩ := Value.strictView_read_back hr
    rcases hc with he | ⟨he, hnot⟩
    · subst he
      exact h.2 Q₀ α τ_p β τ_f c hx
    · obtain ⟨c₀, rfl, rfl⟩ := Value.strictView_eq_arb_m260A he.symm hnot
      exact (h.2 Q₀ α τ_p β τ_f c₀ hx).strictView_m260A

/-! ## 3. Every realized entry from the realized core

Each realized entry follows from `transportSubtypeBackwardCoreHKeptFR_m257I` exactly as the existing
entry follows from `transportSubtypeBackwardCoreHKeptF` (same proof, one more conjunct carried; the
strict view of the `retargetValue*` entries keeps the conjunct by F6). The realized core is the ONE
remaining statement of G1 (`reports/bc3-wA-m260.md`, checkpoint 3: why it is not a wrapper of the
existing core). -/

theorem transportNoHardSubtypeSequenceBackwardKeptR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) :
    transportNoHardSubtypeSequenceBackwardKeptR_m257I D := by
  intro Δ Γ Γ' Α Λ₀ Λ allowDead v τ τs hD hΛ₀ hΛ hwf hnh hto hvalid hallτs hseq hHL hAD hact
  obtain ⟨v', hs, he, hw, hv, hc, hkept, hact'⟩ := (hG (Γh := Γ') hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) hHL hAD hact).2 hΛ₀ hallτs hseq
  have hlive := Value.hardCountIn_eq_zero.mp (Value.hardCountIn_eq_zero_iff_noHard.mpr hnh)
  refine ⟨v', hs, he, hw, hv.valid, ?_, hkept.1, hkept.2.2.1, hact'⟩
  intro Alpha hdead
  have hz : v.hardCount Alpha = 0 := by
    rw [Value.hardCount_eq_countP, List.countP_eq_zero]
    intro a ha
    simp only [decide_eq_true_eq]
    intro hmem
    exact (hdead a hmem).not_live (hlive a ha)
  have hb := hc Alpha hdead
  rw [hz] at hb
  exact Nat.le_trans hb (Nat.zero_le _)

theorem transportLiveSubtypeSequenceBackwardResR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) :
    transportLiveSubtypeSequenceBackwardResR_m257I D := by
  intro Δ Γ Α Λ₀ Λ allowDead v τ τs hD hΛ₀ hΛ hwf hto hvalid hallτs hseq hHL hAD hact
  obtain ⟨v', hs, he, hw, hv, hc, hkept, hact'⟩ := (hG (Γh := Γ) hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) hHL hAD hact).2 hΛ₀ hallτs hseq
  exact ⟨v', hs, he, hw, hv.valid, hc, hkept.2.1, hkept.2.2.1, hkept.2.2.2, hact'⟩

theorem transportLiveSubtypeSequenceBackwardR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) :
    transportLiveSubtypeSequenceBackwardR_m257I D := by
  intro Δ Γ Α Λ₀ Λ allowDead v τ τs hD hΛ₀ hΛ hwf hto hvalid hallτs hseq hHL hAD hact
  obtain ⟨v', hs, he, hw, hv, hc, -, -, -, hact'⟩ :=
    transportLiveSubtypeSequenceBackwardResR_m257I.of_core hG hD hΛ₀ hΛ hwf hto hvalid hallτs
      hseq hHL hAD hact
  exact ⟨v', hs, he, hw, hv, hc, hact'⟩

theorem transportSubtypeSequenceBackwardR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) :
    transportSubtypeSequenceBackwardR_m257I D := by
  intro Δ Γ Γ' Α Λ₀ Λ allowDead v τ τs hD hΛ₀ hΛ hwf hto hvalid hallτs hseq hHL hAD hact
  obtain ⟨v', hs, he, hw, hv, hc, hkept, hact'⟩ := (hG (Γh := Γ') hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) hHL hAD hact).2 hΛ₀ hallτs hseq
  exact ⟨v', hs, he, hw, hv.valid, hc, hkept.2.2.1, hact'⟩

theorem transportSubtypeSequenceBackwardFrozenR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) :
    transportSubtypeSequenceBackwardFrozenR_m257I D := by
  intro Δ Γk Γ Γf Α Λ₀ Λ allowDead v τ τs P hD hΛ₀ hΛ hwf hto hvalid hallτs hl hfrozen hseq
    hHL hAD hact
  by_cases hP : P
  · obtain ⟨hfv, hfτs⟩ := hfrozen hP
    have hH := Value.AllValidLifetimesH.of_erase hfv hvalid
    obtain ⟨v', hs, he, hw, hv, hc, -, hact'⟩ := (hG hD hΛ hwf hH hl
      hto (toBC_allLiveH (hwf.weak hD) hH hto) (BC.Subtype.refl' τ) hHL hAD hact).2 hΛ₀ hfτs hseq
    exact ⟨v', hs, he, hw, hv.toValid hl, hc, fun _ => hv.eraseHidden, hact'⟩
  · obtain ⟨v', hs, he, hw, hv, hc, -, hact'⟩ :=
      transportSubtypeSequenceBackwardR_m257I.of_core hG hD hΛ₀ hΛ hwf hto hvalid hallτs hseq
        hHL hAD hact
    exact ⟨v', hs, he, hw, hv, hc, fun h => absurd h hP, hact'⟩

theorem transportNoHardSubtypeSequenceBackwardFrozenR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) :
    transportNoHardSubtypeSequenceBackwardFrozenR_m257I D := by
  intro Δ Γk Γ Γf Α Λ₀ Λ allowDead v τ τs P hD hΛ₀ hΛ hwf hnh hto hvalid hallτs hl hfrozen hseq
    hHL hAD hact
  obtain ⟨v', hs, he, hw, hv, hc, hf, hact'⟩ :=
    transportSubtypeSequenceBackwardFrozenR_m257I.of_core hG hD hΛ₀ hΛ hwf hto hvalid hallτs hl
      hfrozen hseq hHL hAD hact
  have hlive := Value.hardCountIn_eq_zero.mp (Value.hardCountIn_eq_zero_iff_noHard.mpr hnh)
  refine ⟨v', hs, he, hw, hv, ?_, hf, hact'⟩
  intro Alpha hdead
  have hz : v.hardCount Alpha = 0 := by
    rw [Value.hardCount_eq_countP, List.countP_eq_zero]
    intro a ha
    simp only [decide_eq_true_eq]
    intro hmem
    exact (hdead a hmem).not_live (hlive a ha)
  have hb := hc Alpha hdead
  rw [hz] at hb
  exact Nat.le_trans hb (Nat.zero_le _)

theorem transportSubtypeSequenceBackwardInR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) :
    transportSubtypeSequenceBackwardInR_m257I D := by
  intro Δ Γ Γ' Α Λ₀ Λ allowDead v τ τs hD hΛ₀ hΛ hwf hto hvalid hallτs hseq hHL hAD hact
  obtain ⟨v', hsub, hto', hwf', hvalid', hcount, -, hact'⟩ :=
    transportSubtypeSequenceBackwardR_m257I.of_core hG hD hΛ₀ hΛ hwf hto hvalid hallτs hseq hHL
      hAD hact
  exact ⟨v', hsub, hto', hwf', hvalid', Value.hardCountIn_le_of_forall hcount, hact'⟩

theorem retargetValueResFfkR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) : retargetValueResFfkR_m257I D := by
  intro Δ Γ Α allowDead τ τ' hsub Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD hact
  have hseq : subtypeSequence D Δ Γ Α τ [τ'] := ⟨hsub, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Ty.ValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hl, -, hres, hac, hff, hact'⟩ :=
    transportLiveSubtypeSequenceBackwardResR_m257I.of_core hG hD (Finset.Subset.refl Λ) hvalid
      hwt hto hal htargets hseq hHL hAD hact
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb, hres, hac, hff.toFoldFieldsKept,
        hact'⟩
  | false =>
      have hislands := hsu.strictIslands hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ Γ Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb, hres.trans w.resKept_strictView,
        hac.trans w.acKept_strictView, hff.strictView, hact'.strictView_m260A⟩

theorem retargetValueResAnchorsR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) : retargetValueResAnchorsR_m257I D := by
  intro Δ Γ Α allowDead τ τ' hsub Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD hact
  obtain ⟨t, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11⟩ :=
    retargetValueResFfkR_m257I.of_core hG hsub hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
      hact
  exact ⟨t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11⟩

theorem retargetValueR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) : retargetValueR_m257I D := by
  intro Δ Γ Α allowDead τ τ' hsub Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD hact
  obtain ⟨t, h1, h2, h3, h4, h5, h6, h7, -, -, -, h11⟩ :=
    retargetValueResFfkR_m257I.of_core hG hsub hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
      hact
  exact ⟨t, h1, h2, h3, h4, h5, h6, h7, h11⟩

/-- The realized `retargetValueR_m257I` gives `Value.Retargets` and the conjunct on the SAME
    witness. -/
theorem retargetValueR_m257I.retargets (h : retargetValueR_m257I D) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty} (hsub : BC.Subtype D Δ.toBC Γ Α τ τ')
    {Ω : Env} {Λ : Finset LoanId} {v : Value} (hto : v.toBC = τ)
    (hal : Value.AllValidLifetimes Γ v) (hwt : Value.WellFormed D Δ Γ Α v allowDead)
    (hmb : v.MutBorrowLinked D Δ Γ Ω) (hsb : v.SharedBorrowLinked D Δ Γ Ω) (hΛ : v.loanSet ⊆ Λ)
    (hal' : BC.Ty.ValidLifetimes Γ τ') (hD : D.WellFormed) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) (hact : v.ActRealized0_m257I) :
    ∃ target : Value, (Subtype D Δ Γ Α Λ v target ∧ target.toBC = τ' ∧
      Value.AllValidLifetimes Γ target ∧ Value.WellFormed D Δ Γ Α target allowDead ∧
      target.MutLoanLinked D Δ Γ ∧ target.MutBorrowLinked D Δ Γ Ω ∧
      target.SharedBorrowLinked D Δ Γ Ω) ∧ target.ActRealized0_m257I := by
  obtain ⟨t, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h hsub hto hal hwt hmb hsb hΛ hal' hD hHL hAD hact
  exact ⟨t, ⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩

theorem retargetValueKeptR_m257I.of_core
    (hG : transportSubtypeBackwardCoreHKeptFR_m257I D) : retargetValueKeptR_m257I D := by
  intro Δ Γ Α τ τ' hsub Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD hact
  have hseq : subtypeSequence D Δ Γ Α τ [τ'] := ⟨hsub, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Ty.ValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hlH, -, hkk, hact'⟩ := (hG (Γh := Γ) hD
    hvalid hwt (Value.AllValidLifetimesH.of_valid hal) (fun _ h => h) hto
    (toBC_allLive (hwt.weak hD) hal hto) (BC.Subtype.refl' τ) hHL hAD hact).2
    (Finset.Subset.refl Λ) htargets hseq
  have hl := hlH.valid
  have hkept := hkk.1
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  have hislands := hsu.strictIslands hwt.strictIslands
  obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
  have hcombined : Subtype D Δ Γ Α Λ v w.strictView :=
    .transRule hsu (hcleanup (Λ ∪ v.loanSet))
  obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
  exact ⟨w.strictView, ⟨hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
    hstrict, hstrict.mutLoanLinked, hmb, hsb⟩,
    fun _ _ _ hle hlv hcov h => (hkept hle hlv hcov h).strictView,
    Value.ResKept.trans hkk.2.1 (Value.resKept_strictView w),
    Value.ACKept.trans hkk.2.2.1 (Value.acKept_strictView w), hkk.2.2.2.strictView,
    hact'.strictView_m260A⟩

/-! ## 4. The local steps of the post-pass -/

/-! ## 1. Exactness -/

/-- every activated node read in `v` has a child whose view is the stored re-check type -/
def Value.ActExact_m257I (Γ : BC.LftCtx) (v : Value) : Prop :=
  (∀ (Q : PathElems) (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), Read v Q (.activatedResLoan α τ_p τ_c β τ_f c) →
      c.toBC = .mutLoan (BC.LftVar.ofOpt β) τ_f ∨ (BC.LftDead Γ β ∧ c.toBC = τ_f) ∨
      (c.IsResNode_m257I ∧ c.loanView_m257I = .mutLoan (BC.LftVar.ofOpt β) τ_f)) ∧
  (∀ (Q : PathElems) (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), Read v Q (.activatedResBorrow α τ_p β τ_f c) →
      c.toBC = .mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p)

/-- The three exact shapes of the child of an activated reserved loan give the fact, in ANY
    context (the death of `β` in the hidden shape is not even used). -/
theorem Value.ArlOk_m257I.of_exact {Γ' : BC.LftCtx} {β : Option Lifetime} {τ_f : BC.Ty}
    {c : Value}
    (h : c.toBC = .mutLoan (BC.LftVar.ofOpt β) τ_f ∨ c.toBC = τ_f ∨
      (c.IsResNode_m257I ∧ c.loanView_m257I = .mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    c.ArlOk_m257I Γ' β τ_f := by
  rcases h with h | h | ⟨hr, h⟩
  · exact .of_eq h
  · exact .of_hidden h
  · exact .inr ⟨hr, TyRef_m257I.of_eq h⟩

/-- **Exact implies realized**, in every context `Γ'` (exactness is context-free up to the side
    condition of the hidden shape, which the fact does not need). -/
theorem Value.ActExact_m257I.realized {Γ Γ' : BC.LftCtx} {v : Value} (h : v.ActExact_m257I Γ) :
    v.ActRealized_m257I Γ' := by
  refine ⟨fun Q α τ_p τ_c β τ_f c hr => ?_, fun Q α τ_p β τ_f c hr => ?_⟩
  · rcases h.1 Q α τ_p τ_c β τ_f c hr with h | ⟨-, h⟩ | h
    · exact .of_exact (.inl h)
    · exact .of_exact (.inr (.inl h))
    · exact .of_exact (.inr (.inr h))
  · exact TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq (h.2 Q α τ_p β τ_f c hr))

/-- Exactness goes to a context with more dead lifetimes. -/
theorem Value.ActExact_m257I.mono {Γ Γ' : BC.LftCtx} {v : Value}
    (hΓ : ∀ a, BC.LftDead Γ a → BC.LftDead Γ' a) (h : v.ActExact_m257I Γ) :
    v.ActExact_m257I Γ' := by
  refine ⟨fun Q α τ_p τ_c β τ_f c hr => ?_, h.2⟩
  rcases h.1 Q α τ_p τ_c β τ_f c hr with h | ⟨hd, h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨hΓ _ hd, h⟩)
  · exact .inr (.inr h)

/-! ## 3. The local steps of the post-pass -/

/-! ### (a) the raise with a retargeted child -/

/-- **The raise of an activated reserved loan with the child retargeted to the new re-check
    type** (port of `Subtype.arl_raise_exact_m253I`; the alternative to the case at
    `Typing/TransportLiveSubtypeBackward.lean:1603`, which keeps the child). -/
theorem Subtype.arl_raise_exact_m257I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {a b α' β' : Option Lifetime} {p c f p' c' f' : BC.Ty}
    {inner inner' : Value}
    (hsub : BC.Subtype D Δ.toBC Γ Α (.resLoan a p c b f) (.resLoan α' p' c' β' f'))
    (hdead : BC.LftDead Γ α') (hin : Subtype D Δ Γ Α Λ inner inner')
    (hex : inner'.toBC = .mutLoan (BC.LftVar.ofOpt β') f') :
    Subtype D Δ Γ Α Λ (.activatedResLoan a p c b f inner)
        (.activatedResLoan α' p' c' β' f' inner') ∧
      inner'.ArlOk_m257I Γ β' f' := by
  refine ⟨.activatedResLoan rfl rfl hsub hdead hin ?_, .of_eq hex⟩
  rw [hex, BC.LftVar.monadLift_eq_ofOpt]
  exact .refl

/-- The twin for an activated reserved borrow (the case at
    `Typing/TransportLiveSubtypeBackward.lean:1754`). -/
theorem Subtype.arb_raise_exact_m257I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {a b α' β' : Option Lifetime} {p f p' f' : BC.Ty}
    {inner inner' : Value}
    (hsub : BC.Subtype D Δ.toBC Γ Α (.resBorrow a p b f) (.resBorrow α' p' β' f'))
    (hin : Subtype D Δ Γ Α Λ inner inner')
    (hex : inner'.toBC = .mutBorrow (BC.LftVar.ofOpt β') f' p') :
    Subtype D Δ Γ Α Λ (.activatedResBorrow a p b f inner)
        (.activatedResBorrow α' p' β' f' inner') ∧
      inner'.ArbOk_m257I Γ p' β' f' := by
  refine ⟨.activatedResBorrow rfl rfl hsub hin ?_,
    TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hex)⟩
  rw [hex, BC.LftVar.monadLift_eq_ofOpt]
  exact .refl

/-- The wrapper `activatedResLoanRight` (the case at `…:1495`) over a retargeted source. -/
theorem Subtype.arl_right_exact_m257I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {α β : Option Lifetime} {p c f : BC.Ty} {v v' : Value}
    (hdead : BC.LftDead Γ α) (hpc : BC.Compat D p c) (hcf : BC.Compat D c f)
    (hin : Subtype D Δ Γ Α Λ v v')
    (hex : v'.toBC = .mutLoan (BC.LftVar.ofOpt β) f) :
    Subtype D Δ Γ Α Λ v (.activatedResLoan α p c β f v') ∧ v'.ArlOk_m257I Γ β f := by
  refine ⟨.transRule hin (.activatedResLoanRight rfl hdead hpc hcf ?_), .of_eq hex⟩
  rw [hex, BC.LftVar.monadLift_eq_ofOpt]
  exact .refl

/-- The wrapper `activatedResBorrowRight` (the cases at `…:1512`, `…:1708`) over a retargeted
    source. -/
theorem Subtype.arb_right_exact_m257I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {α β : Option Lifetime} {p f : BC.Ty} {v v' : Value}
    (hin : Subtype D Δ Γ Α Λ v v')
    (hex : v'.toBC = .mutBorrow (BC.LftVar.ofOpt β) f p) :
    Subtype D Δ Γ Α Λ v (.activatedResBorrow α p β f v') ∧ v'.ArbOk_m257I Γ p β f := by
  refine ⟨.transRule hin (.activatedResBorrowRight rfl ?_),
    TyRef_m257I.spineView_of_toBC_m275B (TyRef_m257I.of_eq hex)⟩
  rw [hex, BC.LftVar.monadLift_eq_ofOpt]
  exact .refl

/-! ### (b) the raise over a LIFTED node: the child is a live reservation -/

/-- **The raise of a lifted node, general form.** The child `RL(true, ℓ, α₀, α, τ_p, v_c, vis, β₀,
    β_r, τ_f, τs)` is raised by `Subtype.resLoan` to `RL(true, …, vis', β₀, β', τ_f, τs ++ [f'])`:
    its loan view becomes EXACTLY the new re-check type `mut_loan β' f'` (third disjunct of
    `ActExact`). The BC facts needed:
    * `hβr : β_r ≤ β'` and `hfr : latestFuture τ_f τs ≤ f'` (in `Α`),
    * `hre`: the re-check of the raised reservation,
    * `hvis'`: the raised reservation is visible unless `β'` is dead. -/
theorem Subtype.arl_raise_lifted_gen_m257I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {a b α' β' : Option Lifetime} {p c f p' c' f' : BC.Ty}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β_r : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis vis' : Bool} {τs : List BC.Ty}
    (hsub : BC.Subtype D Δ.toBC Γ Α (.resLoan a p c b f) (.resLoan α' p' c' β' f'))
    (hdead : BC.LftDead Γ α')
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hβr : BC.LftLe Γ β_r β')
    (hfr : BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) f')
    (hvis' : vis' = false → BC.LftDead Γ β')
    (hre : BC.Subtype D Δ.toBC Γ Α (.resLoan α τ_p v_c.toBC β' f') (.mutLoan β' f')) :
    Subtype D Δ Γ Α Λ
        (.activatedResLoan a p c b f (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β_r τ_f τs))
        (.activatedResLoan α' p' c' β' f'
          (.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f']))) ∧
      (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).IsResNode_m257I ∧
      (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).loanView_m257I =
        .mutLoan (BC.LftVar.ofOpt β') f' ∧
      (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).ArlOk_m257I Γ β' f' := by
  have hview : (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).loanView_m257I =
      .mutLoan (BC.LftVar.ofOpt β') f' := by
    simp only [Value.loanView_m257I, latestFuture_append_one]
  have hstep : Subtype D Δ Γ Α Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β_r τ_f τs)
      (.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])) :=
    .resLoan rfl rfl .refl hβr .refl (.refl rfl) (List.prefix_append _ _) (hseq.snoc hfr)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hvis'
  refine ⟨.activatedResLoan rfl rfl hsub hdead hstep ?_, trivial, hview,
    .inr ⟨trivial, TyRef_m257I.of_eq hview⟩⟩
  simp only [Value.toBC, latestFuture_append_one]
  exact hre

/-- **The raise of a lifted node whose source is EXACT** (third disjunct of
    `Value.ActExact_m257I` at the source node: the reservation's own loan view is the stored
    re-check type, i.e. `β_r = b` and `latestFuture τ_f τs = f`). Then the two order facts are the
    ones available in the raise case of the transport (`hβ`, `hf` at
    `Typing/TransportLiveSubtypeBackward.lean:1616`). -/
theorem Subtype.arl_raise_lifted_m257I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {a b α' β' : Option Lifetime} {p c f p' c' f' : BC.Ty}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β_r : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis vis' : Bool} {τs : List BC.Ty}
    (hsub : BC.Subtype D Δ.toBC Γ Α (.resLoan a p c b f) (.resLoan α' p' c' β' f'))
    (hdead : BC.LftDead Γ α')
    (hβ : BC.LftLe Γ b β') (hf : BC.Subtype D Δ.toBC Γ Α f f')
    (hex : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β_r τ_f τs).loanView_m257I =
      .mutLoan (BC.LftVar.ofOpt b) f)
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hvis' : vis' = false → BC.LftDead Γ β')
    (hre : BC.Subtype D Δ.toBC Γ Α (.resLoan α τ_p v_c.toBC β' f') (.mutLoan β' f')) :
    Subtype D Δ Γ Α Λ
        (.activatedResLoan a p c b f (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β_r τ_f τs))
        (.activatedResLoan α' p' c' β' f'
          (.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f']))) ∧
      (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).IsResNode_m257I ∧
      (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).loanView_m257I =
        .mutLoan (BC.LftVar.ofOpt β') f' ∧
      (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).ArlOk_m257I Γ β' f' := by
  simp only [Value.loanView_m257I, BC.Ty.mutLoan.injEq] at hex
  obtain ⟨hb, hlf⟩ := hex
  have hb' : β_r = b := BC.LftVar.ofOpt_inj.mp hb
  subst hb'
  exact Subtype.arl_raise_lifted_gen_m257I hsub hdead hseq hβ (hlf ▸ hf) hvis' hre

/-- **The re-check of the raised reservation**, from the re-check of the source one
    (`hwf.2.2.2` at an exact lifted node: `⌊α res (τ_p | c) b f⌋ ≤ mut_loan b f`), in trans-free
    form: it holds when the source re-check is an ACTIVATION (`resLoanLeft`) and the current is
    compatible with the new future; the two other derivations of the source re-check
    (`Subtype-MutableLoan-Right`: the whole reserved-loan type below its own future `f`;
    `Subtype-MutableLoan-RightForget`) are returned. -/
theorem BC.SubtypeTF.resLoan_recheck_raise_m257I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {α b β' : Option Lifetime} {p c f f' : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.resLoan α p c b f) (.mutLoan b f))
    (hcf' : BC.Compat D c f') :
    BC.Subtype D Δ Γ Α (.resLoan α p c β' f') (.mutLoan β' f') ∨
      BC.SubtypeTF D Δ Γ Α (.resLoan α p c b f) f ∨
      (BC.SubtypeTF D Δ (Γ.killOpt b) Α (.resLoan α p c b f) f ∧
        BC.Forgettable D Δ Γ Α true (.resLoan α p c b f)) := by
  rcases BC.SubtypeTF.resLoan_mutLoan_inv_ws h ⟨_, _, _, _, _, rfl⟩ with h | h |
    ⟨α₁, β₁, p₁, c₁, f₁, e, he, hc₁, -, hs, hc₃, hfg, -, hwf⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · simp only [BC.Ty.resLoan.injEq] at he
    obtain ⟨hα, rfl, rfl, -, rfl⟩ := he
    have hα' : α = α₁ := by simpa [BC.LftVar.monadLift_inj] using hα
    subst hα'
    exact .inl (BC.SubtypeTF.toSubtype (.resLoanLeft rfl hc₁ hcf' hs hc₃ hfg (.refl rfl) hwf))

/-! ### (c) composition with a sequence -/

/-- The result of an EMPTY sequence is the source: nothing can be rebuilt. -/
theorem subtypedValSequence.nil_result_m257I {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v_f : Value} (h : subtypedValSequence D Δ Γ Α Λ v [] v_f) :
    v_f = v := h.symm

/-- The result of a non-empty sequence is the target of an actual LAST step, which realizes the
    last type of the sequence. -/
theorem subtypedValSequence.last_step_m257I {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} :
    ∀ {τs : List BC.Ty} {Λ : Finset LoanId} {v v_f : Value},
      subtypedValSequence D Δ Γ Α Λ v τs v_f → τs ≠ [] →
      ∃ (Λ' : Finset LoanId) (u : Value) (τ : BC.Ty), Subtype D Δ Γ Α Λ' u v_f ∧
        v_f.toBC = τ ∧ τs.getLast? = some τ ∧ ∃ Γ' : LftCtx, v_f.AllValidLifetimes Γ'
  | [], _, _, _, _, hne => (hne rfl).elim
  | [τ], Λ, v, v_f, ⟨v', hs, hto, hval, hrest⟩, _ => by
      have he : v' = v_f := hrest
      subst he
      exact ⟨Λ, v, τ, hs, hto, rfl, hval⟩
  | _ :: τ₂ :: τs, _, _, _, ⟨_, _, _, _, hrest⟩, _ => by
      obtain ⟨Λ', u, τ, hs, hto, hl, hval⟩ :=
        subtypedValSequence.last_step_m257I (τs := τ₂ :: τs) hrest (by simp)
      exact ⟨Λ', u, τ, hs, hto, by simpa using hl, hval⟩

/-- **The post-pass composes with a non-empty sequence**: a further subtyping of the result which
    keeps its view (and is valid somewhere) is absorbed by the last step (`transRule`). The
    post-pass is asked at every freshness set: it is obtained at `Λ' ∪ v_f.loanSet` and narrowed
    (`Subtype.narrowLoans`). -/
theorem subtypedValSequence.post_m257I {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {P : Value → Prop} :
    ∀ {τs : List BC.Ty} {Λ : Finset LoanId} {v v_f : Value},
      subtypedValSequence D Δ Γ Α Λ v τs v_f → τs ≠ [] →
      (∀ Λ' : Finset LoanId, ∃ w, Subtype D Δ Γ Α Λ' v_f w ∧ w.toBC = v_f.toBC ∧
        (∃ Γ' : LftCtx, w.AllValidLifetimes Γ') ∧ P w) →
      ∃ w, subtypedValSequence D Δ Γ Α Λ v τs w ∧ w.toBC = v_f.toBC ∧ P w
  | [], _, _, _, _, hne, _ => (hne rfl).elim
  | [τ], Λ, v, v_f, ⟨v', hs, hto, _, hrest⟩, _, hpost => by
      have he : v' = v_f := hrest
      subst he
      obtain ⟨w, hw, htw, hvw, hP⟩ := hpost (Λ ∪ v.loanSet)
      exact ⟨w, ⟨w, .transRule hs hw, htw.trans hto, hvw, rfl⟩, htw, hP⟩
  | _ :: τ₂ :: τs, _, _, _, ⟨v', hs, hto, hval, hrest⟩, _, hpost => by
      obtain ⟨w, hseq, htw, hP⟩ :=
        subtypedValSequence.post_m257I (τs := τ₂ :: τs) hrest (by simp) hpost
      exact ⟨w, ⟨v', hs, hto, hval, hseq⟩, htw, hP⟩

/-- (c), as asked: exactness of the value produced by the last step is exactness of the result
    of the sequence; for the empty sequence it is exactness of the source. -/
theorem subtypedValSequence.actExact_m257I {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τs : List BC.Ty} {Λ : Finset LoanId} {v v_f : Value}
    (h : subtypedValSequence D Δ Γ Α Λ v τs v_f) (hsrc : τs = [] → v.ActExact_m257I Γ)
    (hpost : τs ≠ [] → ∀ Λ' : Finset LoanId, ∃ w, Subtype D Δ Γ Α Λ' v_f w ∧
      w.toBC = v_f.toBC ∧ (∃ Γ' : LftCtx, w.AllValidLifetimes Γ') ∧ w.ActExact_m257I Γ) :
    ∃ w, subtypedValSequence D Δ Γ Α Λ v τs w ∧ w.toBC = v_f.toBC ∧ w.ActExact_m257I Γ := by
  by_cases hτs : τs = []
  · subst hτs
    have he : v = v_f := h
    subst he
    exact ⟨v, h, rfl, hsrc rfl⟩
  · exact subtypedValSequence.post_m257I h hτs (hpost hτs)


/-! ## 5. G1b: the lifted node (the direct child is a live reservation) -/

/-- **G1b, the inversion of the node's own re-check** at a node whose direct child is a live
    reservation: the re-check `⌊α res (p | c) β_r L⌋ ≤ mut_loan b f` of the child is
    (a) the activation followed by the loan congruence (or reflexivity): the order facts `β_r ≤ b`,
        `L ≤ f` (then the reservation itself is raised, `Subtype.arl_raise_lifted_gen_m257I`);
    (b) Subtype-MutableLoan-Right, possibly after the activation: the reservation's full view is
        below `f`;
    (c) Subtype-MutableLoan-RightForget;
    (d) the activation followed by Subtype-MutableLoan-RightForget;
    (e) the activation followed by Subtype-MutableLoan-Dead-Left (the reservation lifetime is dead). -/
theorem BC.SubtypeTF.lifted_recheck_inv_m260A {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {α β_r b : Option Lifetime} {p c L f : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.resLoan α p c β_r L) (.mutLoan b f)) :
    (BC.LftLe Γ β_r b ∧ BC.Subtype D Δ Γ Α L f) ∨
      BC.Subtype D Δ Γ Α (.resLoan α p c β_r L) f ∨
      (BC.SubtypeTF D Δ (Γ.killOpt b) Α (.resLoan α p c β_r L) f ∧
        BC.Forgettable D Δ Γ Α true (.resLoan α p c β_r L)) ∨
      (BC.SubtypeTF D Δ (Γ.killOpt b) Α (.mutLoan β_r L) f ∧
        BC.Forgettable D Δ Γ Α true (.mutLoan β_r L)) ∨
      (BC.LftDead Γ β_r ∧ BC.SubtypeTF D Δ Γ Α L (.mutLoan b f)) := by
  rcases BC.SubtypeTF.resLoan_mutLoan_inv_ws h ⟨_, _, _, _, _, rfl⟩ with h | h |
    ⟨α₁, β₁, p₁, c₁, f₁, e, he, hc₁, hcf, hs, hc₃, hfg, hml, hwf⟩
  · exact .inr (.inl h.toSubtype)
  · exact .inr (.inr (.inl h))
  · simp only [BC.Ty.resLoan.injEq] at he
    obtain ⟨hα, rfl, rfl, hβ, rfl⟩ := he
    have hα' : α = α₁ := by simpa [BC.LftVar.monadLift_inj] using hα
    have hβ' : β_r = β₁ := by simpa [BC.LftVar.monadLift_inj] using hβ
    subst hα' hβ'
    have hact : BC.SubtypeTF D Δ Γ Α (.resLoan α p c β_r L) (.mutLoan β_r L) :=
      .resLoanLeft rfl hc₁ hcf hs hc₃ hfg (.refl rfl) hwf
    rcases BC.SubtypeTF.mutLoanTarget_inv_m72D hml with ⟨hk, hfo⟩ | hr
    · exact .inr (.inr (.inr (.inl ⟨hk, hfo⟩)))
    · cases hr with
      | refl he =>
          simp only [BC.Ty.mutLoan.injEq] at he
          obtain ⟨hb, rfl⟩ := he
          have hb' : β_r = b := by simpa [BC.LftVar.monadLift_inj] using hb
          subst hb'
          exact .inl ⟨.refl, BC.Subtype.refl' L⟩
      | @congr a σ₂ he hle hsub =>
          simp only [BC.Ty.mutLoan.injEq] at he
          obtain ⟨ha, rfl⟩ := he
          have ha' : β_r = a := by simpa [BC.LftVar.monadLift_inj] using ha
          subst ha'
          exact .inl ⟨hle, hsub.toSubtype⟩
      | right hsub => exact .inr (.inl (BC.Subtype.trans hact.toSubtype hsub.toSubtype))
      | @mutDeadLeft a σ₂ he hd hsub =>
          simp only [BC.Ty.mutLoan.injEq] at he
          obtain ⟨ha, rfl⟩ := he
          have ha' : β_r = a := by simpa [BC.LftVar.monadLift_inj] using ha
          subst ha'
          exact .inr (.inr (.inr (.inr ⟨hd, hsub⟩)))
      | shrDeadLeft he => cases he
      | shrSubsumed he => cases he
      | resLeft he => cases he
      | resBorrowLeft he => cases he
      | symbolic he => cases he
      | literal he => cases he

/-- **G1b, case (a) at the raise**: the order facts of the inversion, composed with the raise's own
    (`b ≤ β'`, `f ≤ f'`), raise the lifted node with the reservation raised to the new future; its
    loan view is the new re-check type (second disjunct of the fact). The other cases (b)–(e) of
    `BC.SubtypeTF.lifted_recheck_inv_m260A` are returned: there the reservation's (killed) full view is
    below the future and the child is retargeted as a whole (first disjunct), which needs the realized
    retarget of the child itself. -/
theorem Subtype.arl_raise_lifted_inv_m260A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {a b α' β' : Option Lifetime} {p c f p' c' f' : BC.Ty}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β_r : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis vis' : Bool} {τs : List BC.Ty}
    (hrc : BC.SubtypeTF D Δ.toBC Γ Α (.resLoan α τ_p v_c.toBC β_r (latestFuture τ_f τs))
      (.mutLoan b f))
    (hsub : BC.Subtype D Δ.toBC Γ Α (.resLoan a p c b f) (.resLoan α' p' c' β' f'))
    (hdead : BC.LftDead Γ α') (hβ : BC.LftLe Γ b β') (hf : BC.Subtype D Δ.toBC Γ Α f f')
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hvis' : vis' = false → BC.LftDead Γ β')
    (hre : BC.Subtype D Δ.toBC Γ Α (.resLoan α τ_p v_c.toBC β' f') (.mutLoan β' f')) :
    (Subtype D Δ Γ Α Λ
        (.activatedResLoan a p c b f (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β_r τ_f τs))
        (.activatedResLoan α' p' c' β' f'
          (.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f']))) ∧
      (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).IsResNode_m257I ∧
      (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).loanView_m257I =
        .mutLoan (BC.LftVar.ofOpt β') f' ∧
      (Value.resLoan true ℓ α₀ α τ_p v_c vis' β₀ β' τ_f (τs ++ [f'])).ArlOk_m257I Γ β' f') ∨
      BC.Subtype D Δ.toBC Γ Α (.resLoan α τ_p v_c.toBC β_r (latestFuture τ_f τs)) f ∨
      (BC.SubtypeTF D Δ.toBC (Γ.killOpt b) Α
          (.resLoan α τ_p v_c.toBC β_r (latestFuture τ_f τs)) f ∧
        BC.Forgettable D Δ.toBC Γ Α true (.resLoan α τ_p v_c.toBC β_r (latestFuture τ_f τs))) ∨
      (BC.SubtypeTF D Δ.toBC (Γ.killOpt b) Α (.mutLoan β_r (latestFuture τ_f τs)) f ∧
        BC.Forgettable D Δ.toBC Γ Α true (.mutLoan β_r (latestFuture τ_f τs))) ∨
      (BC.LftDead Γ β_r ∧ BC.SubtypeTF D Δ.toBC Γ Α (latestFuture τ_f τs) (.mutLoan b f)) := by
  rcases BC.SubtypeTF.lifted_recheck_inv_m260A hrc with ⟨hβr, hL⟩ | hrest
  · exact .inl (Subtype.arl_raise_lifted_gen_m257I hsub hdead hseq (.trans hβr hβ)
      (BC.Subtype.trans hL hf) hvis' hre)
  · exact .inr hrest

end BorrowCheck.LLBCA

end
