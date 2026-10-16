/-
  One-step unfoldings of the BC lifetime predicates.

  `BC.Value.AllValidLifetimes` and `BC.Value.AllLiveLifetimes` are defined by
  well-founded recursion on `Value.size` (their function-pointer cases open the
  binder), so their unfoldings at a known head constructor are not definitional
  and anonymous-constructor projections (`hal.1`) do not typecheck. The
  non-recursive `…Step` predicates below restate one unfolding step by a plain
  `match`: `hal.unfoldStep.1` and `.ofUnfoldStep ⟨…⟩` work at a known head.
-/
module

public import BorrowCheck.BC.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- One unfolding step of `BC.Value.AllValidLifetimes`. -/
def bcValidStep (Γ : LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => BC.Values.AllValidLifetimes Γ τs
  | .mutBorrow α τ_p τ_c =>
      BC.LftLiveOpt Γ α ∧ BC.Value.AllValidLifetimes Γ τ_p ∧ BC.Value.AllValidLifetimes Γ τ_c
  | .shrBorrow α τ => BC.LftLiveOpt Γ α ∧ BC.Value.AllValidLifetimes Γ τ
  | .mutLoan α τ => BC.LftLiveOpt Γ α ∧ BC.Value.AllValidLifetimes Γ τ
  | .shrLoan α τ => BC.LftLiveOpt Γ α ∧ BC.Value.AllValidLifetimes Γ τ
  | .resBorrow α τ_p β τ_f =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .resLoan α τ_p τ_c β τ_f =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧
        τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .box τ => BC.Value.AllValidLifetimes Γ τ
  | .adt _ αs τs => (∀ α ∈ αs, BC.LftLiveOpt Γ α) ∧ BC.Values.AllValidLifetimes Γ τs
  | .cons _ _ _ υs => BC.Values.AllValidLifetimes Γ υs
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.AllValidLifetimes Γ ∧ τ₁.AllValidLifetimes Γ
  | .fnPtr n C τs τ =>
      ∃ βs : List BC.Lifetime,
        BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) ∧
        BC.LftVarConstraint.AllValid (Γ.addLives βs)
          (BC.LftVarConstraint.openBody (βs.map some) C) ∧
        BC.Values.AllValidLifetimes (Γ.addLives βs) (τs.map (·.openBody (βs.map some))) ∧
        (τ.openBody (βs.map some)).AllValidLifetimes (Γ.addLives βs)

theorem bcValidStep_iff {Γ : LftCtx} {τ : BC.Value} :
    BC.Value.AllValidLifetimes Γ τ ↔ bcValidStep Γ τ := by
  rw [BC.Value.AllValidLifetimes.eq_def]
  rfl

theorem _root_.BorrowCheck.BC.Value.AllValidLifetimes.unfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : BC.Value.AllValidLifetimes Γ τ) : bcValidStep Γ τ :=
  bcValidStep_iff.mp h

theorem _root_.BorrowCheck.BC.Value.AllValidLifetimes.ofUnfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : bcValidStep Γ τ) : BC.Value.AllValidLifetimes Γ τ :=
  bcValidStep_iff.mpr h

/-- One unfolding step of `BC.Values.AllValidLifetimes`. -/
def bcValidsStep (Γ : LftCtx) : List BC.Value → Prop
  | [] => True
  | τ :: τs => BC.Value.AllValidLifetimes Γ τ ∧ BC.Values.AllValidLifetimes Γ τs

theorem bcValidsStep_iff {Γ : LftCtx} {τs : List BC.Value} :
    BC.Values.AllValidLifetimes Γ τs ↔ bcValidsStep Γ τs := by
  rw [BC.Values.AllValidLifetimes.eq_def]
  rfl

theorem _root_.BorrowCheck.BC.Values.AllValidLifetimes.unfoldStep {Γ : LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllValidLifetimes Γ τs) : bcValidsStep Γ τs :=
  bcValidsStep_iff.mp h

theorem _root_.BorrowCheck.BC.Values.AllValidLifetimes.ofUnfoldStep {Γ : LftCtx}
    {τs : List BC.Value} (h : bcValidsStep Γ τs) : BC.Values.AllValidLifetimes Γ τs :=
  bcValidsStep_iff.mpr h

/-- One unfolding step of `BC.Value.AllLiveLifetimes`. -/
def bcLiveStep (Γ : LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => BC.Values.AllLiveLifetimes Γ τs
  | .mutBorrow α τ_p τ_c =>
      BC.LftLiveNonempty Γ α ∧ BC.Value.AllLiveLifetimes Γ τ_p ∧
        BC.Value.AllLiveLifetimes Γ τ_c
  | .shrBorrow α τ => BC.LftLiveNonempty Γ α ∧ BC.Value.AllLiveLifetimes Γ τ
  | .mutLoan α τ => BC.LftLiveNonempty Γ α ∧ BC.Value.AllLiveLifetimes Γ τ
  | .shrLoan α τ => BC.LftLiveNonempty Γ α ∧ BC.Value.AllLiveLifetimes Γ τ
  | .resBorrow α τ_p β τ_f =>
      BC.LftLiveNonempty Γ α ∧ BC.LftLiveNonempty Γ β ∧
        τ_p.AllLiveLifetimes Γ ∧ τ_f.AllLiveLifetimes Γ
  | .resLoan α τ_p τ_c β τ_f =>
      BC.LftLiveNonempty Γ α ∧ BC.LftLiveNonempty Γ β ∧
        τ_p.AllLiveLifetimes Γ ∧ τ_c.AllLiveLifetimes Γ ∧ τ_f.AllLiveLifetimes Γ
  | .box τ => BC.Value.AllLiveLifetimes Γ τ
  | .adt _ αs τs => (∀ α ∈ αs, BC.LftLiveNonempty Γ α) ∧ BC.Values.AllLiveLifetimes Γ τs
  | .cons _ _ _ υs => BC.Values.AllLiveLifetimes Γ υs
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.AllLiveLifetimes Γ ∧ τ₁.AllLiveLifetimes Γ
  | .fnPtr n C τs τ =>
      ∃ βs : List BC.Lifetime,
        BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) ∧
        BC.LftVarConstraint.AllLive (Γ.addLives βs)
          (BC.LftVarConstraint.openBody (βs.map some) C) ∧
        BC.Values.AllLiveLifetimes (Γ.addLives βs) (τs.map (·.openBody (βs.map some))) ∧
        (τ.openBody (βs.map some)).AllLiveLifetimes (Γ.addLives βs)

theorem bcLiveStep_iff {Γ : LftCtx} {τ : BC.Value} :
    BC.Value.AllLiveLifetimes Γ τ ↔ bcLiveStep Γ τ := by
  rw [BC.Value.AllLiveLifetimes.eq_def]
  rfl

theorem _root_.BorrowCheck.BC.Value.AllLiveLifetimes.unfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : BC.Value.AllLiveLifetimes Γ τ) : bcLiveStep Γ τ :=
  bcLiveStep_iff.mp h

theorem _root_.BorrowCheck.BC.Value.AllLiveLifetimes.ofUnfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : bcLiveStep Γ τ) : BC.Value.AllLiveLifetimes Γ τ :=
  bcLiveStep_iff.mpr h

end BorrowCheck.LLBCA

end
