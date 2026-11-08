/-
  One-step unfoldings of the BC lifetime predicates.

  `BC.Value.AllValidLifetimes` and `BC.Value.AllLiveLifetimes` are stated with
  `BC.Value.allLifetimes`. The non-recursive `…Step` predicates below restate
  them at a known head constructor by a plain `match` (a lifetime of the type
  must be valid, `BC.LftLiveOptV`, bound lifetimes being ignored):
  `hal.unfoldStep.1` and `.ofUnfoldStep ⟨…⟩` work at a known head.
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.LftVar
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.BC.Proofs.AllValid

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- One unfolding step of `BC.Value.AllValidLifetimes`. -/
def bcValidStep (Γ : LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => BC.Values.AllValidLifetimes Γ τs
  | .mutBorrow α τ_p τ_c =>
      BC.LftLiveOptV Γ α ∧
        BC.Value.AllValidLifetimes Γ τ_p ∧ BC.Value.AllValidLifetimes Γ τ_c
  | .shrBorrow α τ =>
      BC.LftLiveOptV Γ α ∧ BC.Value.AllValidLifetimes Γ τ
  | .mutLoan α τ =>
      BC.LftLiveOptV Γ α ∧ BC.Value.AllValidLifetimes Γ τ
  | .shrLoan α τ =>
      BC.LftLiveOptV Γ α ∧ BC.Value.AllValidLifetimes Γ τ
  | .resBorrow α τ_p β τ_f =>
      BC.LftLiveOptV Γ α ∧
      BC.LftLiveOptV Γ β ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .resLoan α τ_p τ_c β τ_f =>
      BC.LftLiveOptV Γ α ∧
      BC.LftLiveOptV Γ β ∧
        τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .box τ => BC.Value.AllValidLifetimes Γ τ
  | .adt _ αs τs =>
      (∀ α ∈ αs, BC.LftLiveOptV Γ α) ∧
        BC.Values.AllValidLifetimes Γ τs
  | .cons _ _ _ υs => BC.Values.AllValidLifetimes Γ υs
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.AllValidLifetimes Γ ∧ τ₁.AllValidLifetimes Γ
  | .fnPtr _ C τs τ =>
      (∀ c ∈ C, BC.LftLiveOptV Γ c.shorter ∧ BC.LftLiveOptV Γ c.longer) ∧
        BC.Values.AllValidLifetimes Γ τs ∧ τ.AllValidLifetimes Γ

theorem bcValidStep_iff {Γ : LftCtx} {τ : BC.Value} :
    BC.Value.AllValidLifetimes Γ τ ↔ bcValidStep Γ τ := by
  cases τ with
  | lit => exact BC.Value.AllValidLifetimes_lit
  | var => exact BC.Value.AllValidLifetimes_var
  | tuple => exact BC.Value.AllValidLifetimes_tuple
  | mutBorrow => exact BC.Value.AllValidLifetimes_mutBorrow
  | shrBorrow => exact BC.Value.AllValidLifetimes_shrBorrow
  | mutLoan => exact BC.Value.AllValidLifetimes_mutLoan
  | shrLoan => exact BC.Value.AllValidLifetimes_shrLoan
  | resBorrow => exact BC.Value.AllValidLifetimes_resBorrow
  | resLoan => exact BC.Value.AllValidLifetimes_resLoan
  | box => exact BC.Value.AllValidLifetimes_box
  | adt => exact BC.Value.AllValidLifetimes_adt
  | cons => exact BC.Value.AllValidLifetimes_cons
  | bot => exact BC.Value.AllValidLifetimes_bot
  | symbolic => exact BC.Value.AllValidLifetimes_symbolic
  | ifThenElse => exact BC.Value.AllValidLifetimes_ifThenElse
  | fnPtr => exact BC.Value.AllValidLifetimes_fnPtr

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
  cases τs with
  | nil => simp [BC.Values.AllValidLifetimes, bcValidsStep]
  | cons τ τs => simp [BC.Values.AllValidLifetimes, bcValidsStep]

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
      BC.LftLiveNonemptyV Γ α ∧ BC.Value.AllLiveLifetimes Γ τ_p ∧
        BC.Value.AllLiveLifetimes Γ τ_c
  | .shrBorrow α τ => BC.LftLiveNonemptyV Γ α ∧ BC.Value.AllLiveLifetimes Γ τ
  | .mutLoan α τ => BC.LftLiveNonemptyV Γ α ∧ BC.Value.AllLiveLifetimes Γ τ
  | .shrLoan α τ => BC.LftLiveNonemptyV Γ α ∧ BC.Value.AllLiveLifetimes Γ τ
  | .resBorrow α τ_p β τ_f =>
      BC.LftLiveNonemptyV Γ α ∧ BC.LftLiveNonemptyV Γ β ∧
        τ_p.AllLiveLifetimes Γ ∧ τ_f.AllLiveLifetimes Γ
  | .resLoan α τ_p τ_c β τ_f =>
      BC.LftLiveNonemptyV Γ α ∧ BC.LftLiveNonemptyV Γ β ∧
        τ_p.AllLiveLifetimes Γ ∧ τ_c.AllLiveLifetimes Γ ∧ τ_f.AllLiveLifetimes Γ
  | .box τ => BC.Value.AllLiveLifetimes Γ τ
  | .adt _ αs τs => (∀ α ∈ αs, BC.LftLiveNonemptyV Γ α) ∧ BC.Values.AllLiveLifetimes Γ τs
  | .cons _ _ _ υs => BC.Values.AllLiveLifetimes Γ υs
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.AllLiveLifetimes Γ ∧ τ₁.AllLiveLifetimes Γ
  | .fnPtr _ C τs τ =>
      (∀ c ∈ C, BC.LftLiveNonemptyV Γ c.shorter ∧ BC.LftLiveNonemptyV Γ c.longer) ∧
        BC.Values.AllLiveLifetimes Γ τs ∧ τ.AllLiveLifetimes Γ

theorem bcLiveStep_iff {Γ : LftCtx} {τ : BC.Value} :
    BC.Value.AllLiveLifetimes Γ τ ↔ bcLiveStep Γ τ := by
  cases τ with
  | lit => exact BC.Value.AllLiveLifetimes_lit
  | var => exact BC.Value.AllLiveLifetimes_var
  | tuple => exact BC.Value.AllLiveLifetimes_tuple
  | mutBorrow => exact BC.Value.AllLiveLifetimes_mutBorrow
  | shrBorrow => exact BC.Value.AllLiveLifetimes_shrBorrow
  | mutLoan => exact BC.Value.AllLiveLifetimes_mutLoan
  | shrLoan => exact BC.Value.AllLiveLifetimes_shrLoan
  | resBorrow => exact BC.Value.AllLiveLifetimes_resBorrow
  | resLoan => exact BC.Value.AllLiveLifetimes_resLoan
  | box => exact BC.Value.AllLiveLifetimes_box
  | adt => exact BC.Value.AllLiveLifetimes_adt
  | cons => exact BC.Value.AllLiveLifetimes_cons
  | bot => exact BC.Value.AllLiveLifetimes_bot
  | symbolic => exact BC.Value.AllLiveLifetimes_symbolic
  | ifThenElse => exact BC.Value.AllLiveLifetimes_ifThenElse
  | fnPtr => exact BC.Value.AllLiveLifetimes_fnPtr

theorem _root_.BorrowCheck.BC.Value.AllLiveLifetimes.unfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : BC.Value.AllLiveLifetimes Γ τ) : bcLiveStep Γ τ :=
  bcLiveStep_iff.mp h

theorem _root_.BorrowCheck.BC.Value.AllLiveLifetimes.ofUnfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : bcLiveStep Γ τ) : BC.Value.AllLiveLifetimes Γ τ :=
  bcLiveStep_iff.mpr h

end BorrowCheck.LLBCA

end
