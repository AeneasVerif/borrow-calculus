/-
  One-step unfoldings of the BC lifetime predicates.

  `BC.Ty.ValidLifetimes` and `BC.Ty.LiveLifetimes` are stated with
  `BC.Ty.allLifetimes`. The non-recursive `…Step` predicates below restate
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

/-- One unfolding step of `BC.Ty.ValidLifetimes`. -/
def bcValidStep (Γ : LftCtx) : BC.Ty → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => BC.Tys.ValidLifetimes Γ τs
  | .mutBorrow α τ_p τ_c =>
      BC.LftValidV Γ α ∧
        BC.Ty.ValidLifetimes Γ τ_p ∧ BC.Ty.ValidLifetimes Γ τ_c
  | .shrBorrow α τ =>
      BC.LftValidV Γ α ∧ BC.Ty.ValidLifetimes Γ τ
  | .mutLoan α τ =>
      BC.LftValidV Γ α ∧ BC.Ty.ValidLifetimes Γ τ
  | .shrLoan α τ =>
      BC.LftValidV Γ α ∧ BC.Ty.ValidLifetimes Γ τ
  | .resBorrow α τ_p β τ_f =>
      BC.LftValidV Γ α ∧
      BC.LftValidV Γ β ∧
        τ_p.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ
  | .resLoan α τ_p τ_c β τ_f =>
      BC.LftValidV Γ α ∧
      BC.LftValidV Γ β ∧
        τ_p.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ
  | .box τ => BC.Ty.ValidLifetimes Γ τ
  | .adt _ αs τs =>
      (∀ α ∈ αs, BC.LftValidV Γ α) ∧
        BC.Tys.ValidLifetimes Γ τs
  | .cons _ _ _ υs => BC.Tys.ValidLifetimes Γ υs
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.ValidLifetimes Γ ∧ τ₁.ValidLifetimes Γ
  | .fnPtr _ C τs τ =>
      (∀ c ∈ C, BC.LftValidV Γ c.shorter ∧ BC.LftValidV Γ c.longer) ∧
        BC.Tys.ValidLifetimes Γ τs ∧ τ.ValidLifetimes Γ
  | .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, BC.Ty.ValidLifetimes Γ υ

theorem bcValidStep_iff {Γ : LftCtx} {τ : BC.Ty} :
    BC.Ty.ValidLifetimes Γ τ ↔ bcValidStep Γ τ := by
  cases τ with
  | lit => exact BC.Ty.ValidLifetimes_lit
  | var => exact BC.Ty.ValidLifetimes_var
  | tuple => exact BC.Ty.ValidLifetimes_tuple
  | mutBorrow => exact BC.Ty.ValidLifetimes_mutBorrow
  | shrBorrow => exact BC.Ty.ValidLifetimes_shrBorrow
  | mutLoan => exact BC.Ty.ValidLifetimes_mutLoan
  | shrLoan => exact BC.Ty.ValidLifetimes_shrLoan
  | resBorrow => exact BC.Ty.ValidLifetimes_resBorrow
  | resLoan => exact BC.Ty.ValidLifetimes_resLoan
  | box => exact BC.Ty.ValidLifetimes_box
  | adt => exact BC.Ty.ValidLifetimes_adt
  | cons => exact BC.Ty.ValidLifetimes_cons
  | bot => exact BC.Ty.ValidLifetimes_bot
  | symbolic => exact BC.Ty.ValidLifetimes_symbolic
  | ifThenElse => exact BC.Ty.ValidLifetimes_ifThenElse
  | fnPtr => exact BC.Ty.ValidLifetimes_fnPtr
  | variants => exact BC.Ty.ValidLifetimes_variants

theorem _root_.BorrowCheck.BC.Ty.ValidLifetimes.unfoldStep {Γ : LftCtx} {τ : BC.Ty}
    (h : BC.Ty.ValidLifetimes Γ τ) : bcValidStep Γ τ :=
  bcValidStep_iff.mp h

theorem _root_.BorrowCheck.BC.Ty.ValidLifetimes.ofUnfoldStep {Γ : LftCtx} {τ : BC.Ty}
    (h : bcValidStep Γ τ) : BC.Ty.ValidLifetimes Γ τ :=
  bcValidStep_iff.mpr h

/-- One unfolding step of `BC.Tys.ValidLifetimes`. -/
def bcValidsStep (Γ : LftCtx) : List BC.Ty → Prop
  | [] => True
  | τ :: τs => BC.Ty.ValidLifetimes Γ τ ∧ BC.Tys.ValidLifetimes Γ τs

theorem bcValidsStep_iff {Γ : LftCtx} {τs : List BC.Ty} :
    BC.Tys.ValidLifetimes Γ τs ↔ bcValidsStep Γ τs := by
  cases τs with
  | nil => simp [BC.Tys.ValidLifetimes, bcValidsStep]
  | cons τ τs => simp [BC.Tys.ValidLifetimes, bcValidsStep]

theorem _root_.BorrowCheck.BC.Tys.ValidLifetimes.unfoldStep {Γ : LftCtx}
    {τs : List BC.Ty} (h : BC.Tys.ValidLifetimes Γ τs) : bcValidsStep Γ τs :=
  bcValidsStep_iff.mp h

theorem _root_.BorrowCheck.BC.Tys.ValidLifetimes.ofUnfoldStep {Γ : LftCtx}
    {τs : List BC.Ty} (h : bcValidsStep Γ τs) : BC.Tys.ValidLifetimes Γ τs :=
  bcValidsStep_iff.mpr h

/-- One unfolding step of `BC.Ty.LiveLifetimes`. -/
def bcLiveStep (Γ : LftCtx) : BC.Ty → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => BC.Tys.LiveLifetimes Γ τs
  | .mutBorrow α τ_p τ_c =>
      BC.LftLiveOptV Γ α ∧ BC.Ty.LiveLifetimes Γ τ_p ∧
        BC.Ty.LiveLifetimes Γ τ_c
  | .shrBorrow α τ => BC.LftLiveOptV Γ α ∧ BC.Ty.LiveLifetimes Γ τ
  | .mutLoan α τ => BC.LftLiveOptV Γ α ∧ BC.Ty.LiveLifetimes Γ τ
  | .shrLoan α τ => BC.LftLiveOptV Γ α ∧ BC.Ty.LiveLifetimes Γ τ
  | .resBorrow α τ_p β τ_f =>
      BC.LftLiveOptV Γ α ∧ BC.LftLiveOptV Γ β ∧
        τ_p.LiveLifetimes Γ ∧ τ_f.LiveLifetimes Γ
  | .resLoan α τ_p τ_c β τ_f =>
      BC.LftLiveOptV Γ α ∧ BC.LftLiveOptV Γ β ∧
        τ_p.LiveLifetimes Γ ∧ τ_c.LiveLifetimes Γ ∧ τ_f.LiveLifetimes Γ
  | .box τ => BC.Ty.LiveLifetimes Γ τ
  | .adt _ αs τs => (∀ α ∈ αs, BC.LftLiveOptV Γ α) ∧ BC.Tys.LiveLifetimes Γ τs
  | .cons _ _ _ υs => BC.Tys.LiveLifetimes Γ υs
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.LiveLifetimes Γ ∧ τ₁.LiveLifetimes Γ
  | .fnPtr _ C τs τ =>
      (∀ c ∈ C, BC.LftLiveOptV Γ c.shorter ∧ BC.LftLiveOptV Γ c.longer) ∧
        BC.Tys.LiveLifetimes Γ τs ∧ τ.LiveLifetimes Γ
  | .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, BC.Ty.LiveLifetimes Γ υ

theorem bcLiveStep_iff {Γ : LftCtx} {τ : BC.Ty} :
    BC.Ty.LiveLifetimes Γ τ ↔ bcLiveStep Γ τ := by
  cases τ with
  | lit => exact BC.Ty.LiveLifetimes_lit
  | var => exact BC.Ty.LiveLifetimes_var
  | tuple => exact BC.Ty.LiveLifetimes_tuple
  | mutBorrow => exact BC.Ty.LiveLifetimes_mutBorrow
  | shrBorrow => exact BC.Ty.LiveLifetimes_shrBorrow
  | mutLoan => exact BC.Ty.LiveLifetimes_mutLoan
  | shrLoan => exact BC.Ty.LiveLifetimes_shrLoan
  | resBorrow => exact BC.Ty.LiveLifetimes_resBorrow
  | resLoan => exact BC.Ty.LiveLifetimes_resLoan
  | box => exact BC.Ty.LiveLifetimes_box
  | adt => exact BC.Ty.LiveLifetimes_adt
  | cons => exact BC.Ty.LiveLifetimes_cons
  | bot => exact BC.Ty.LiveLifetimes_bot
  | symbolic => exact BC.Ty.LiveLifetimes_symbolic
  | ifThenElse => exact BC.Ty.LiveLifetimes_ifThenElse
  | fnPtr => exact BC.Ty.LiveLifetimes_fnPtr
  | variants => exact BC.Ty.LiveLifetimes_variants

theorem _root_.BorrowCheck.BC.Ty.LiveLifetimes.unfoldStep {Γ : LftCtx} {τ : BC.Ty}
    (h : BC.Ty.LiveLifetimes Γ τ) : bcLiveStep Γ τ :=
  bcLiveStep_iff.mp h

theorem _root_.BorrowCheck.BC.Ty.LiveLifetimes.ofUnfoldStep {Γ : LftCtx} {τ : BC.Ty}
    (h : bcLiveStep Γ τ) : BC.Ty.LiveLifetimes Γ τ :=
  bcLiveStep_iff.mpr h

end BorrowCheck.LLBCA

end
