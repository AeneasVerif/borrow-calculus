import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed
import BorrowCheck.LLBCA.Proofs.Subtyping.TransportForgettableBackward
import BorrowCheck.LLBCA.Proofs.Subtyping.TransportBackward
import BorrowCheck.LLBCA.Proofs.Lifetime
import BorrowCheck.LLBCA.Typing
import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.BC.Proofs.Reorganization

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

attribute [local aesop safe]
  ToBC.lit ToBC.pair ToBC.mutLoan
  ToBC.mutBorrow ToBC.deadMutBorrow ToBC.virtualMutLoan
  ToBC.shrLoan ToBC.shrBorrow ToBC.deadShrBorrow ToBC.box ToBC.bot
  Forgettable.lit Forgettable.pair Forgettable.mutBorrow
  Forgettable.deadMutBorrow Forgettable.mutLoan
  Forgettable.virtualMutLoan Forgettable.shrLoan Forgettable.shrBorrow
  Forgettable.fakeMutLoan Forgettable.deadShrBorrow Forgettable.box Forgettable.bot

/-- A well-formed value admits its deterministic BC conversion as a shared view. -/
theorem Value.WellFormed.shared_toBC {Γ : LftCtx} {v : Value}
    (hwf : v.WellFormed Γ) :
    SharedSubtypeVT Γ v v.toBC :=
  match v with
  | .lit lv => .lit rfl rfl
  | .pair v₁ v₂ =>
      .pair rfl rfl
        (Value.WellFormed.shared_toBC hwf.1)
        (Value.WellFormed.shared_toBC hwf.2)
  | .mutLoan ℓ α₀ α τ_f τs =>
      .mutLoan rfl rfl hwf.1 (latestFuture_mem τ_f τs)
        (BC.SharedSubtype.refl rfl)
  | .mutBorrow ℓ α₀ α τ_p v =>
      .mutBorrow rfl rfl hwf.1 BC.Compat.refl
        (Value.WellFormed.shared_toBC hwf.2.2)
  | .deadMutBorrow α τ_p τ_c v_inner =>
      .deadMutBorrow rfl rfl (BC.LftLe.refl rfl)
        BC.Compat.refl (BC.SharedSubtype.refl rfl)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan rfl rfl hwf.2.1 (latestFuture_mem τ_f τs)
        (BC.SharedSubtype.refl rfl)
  | .fakeMutLoan α v =>
      .fakeMutLoan rfl rfl (BC.LftLe.refl rfl)
        (Value.WellFormed.shared_toBC hwf)
  | .shrLoan ℓ α v =>
      .shrLoan rfl rfl (BC.LftLe.refl rfl)
        (Value.WellFormed.shared_toBC hwf)
  | .shrBorrow ℓ P α₀ τ₀ α τ =>
      .shrBorrow rfl rfl hwf.1 hwf.2
  | .deadShrBorrow α τ v_inner =>
      .deadShrBorrow rfl rfl (BC.LftLe.refl rfl)
        (BC.SharedSubtype.refl rfl)
  | .box v =>
      .box rfl rfl (Value.WellFormed.shared_toBC hwf)
  | .bot v τ =>
      .botBot rfl rfl BC.Compat.refl
termination_by sizeOf v
decreasing_by
  repeat' (simp only [Value.pair.sizeOf_spec, Value.mutBorrow.sizeOf_spec,
    Value.fakeMutLoan.sizeOf_spec,
    Value.shrLoan.sizeOf_spec, Value.box.sizeOf_spec]; omega)

/-- A well-formed LLBCα value is compatible with each of its shared BC views. -/
theorem SharedSubtypeVT.toCompat {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed Γ) (h : SharedSubtypeVT Γ v τ) :
    CompatType v τ := by
  sorry

/-- LLBCα typing implies compatibility with the observed BC type. -/
theorem HasType.toCompat {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : HasType Γ v τ) :
    CompatType v τ := by
  sorry

/-- LLBCα value subtyping preserves the value's BC memory layout. -/
theorem Subtype.toCompat {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Λ v v') :
    Compat v v' := by
  sorry

/-- Shared subtyping from well-formed LLBCα values composes with BC shared
    subtyping. -/
theorem SharedSubtypeVT.trans {Γ : LftCtx} {v : Value} {τ τ' : BC.Value}
    (hwf : v.WellFormed Γ)
    (h : SharedSubtypeVT Γ v τ)
    (h' : BC.SharedSubtype Γ τ τ') :
    SharedSubtypeVT Γ v τ' := by
  sorry

/-- BC forgettability of an LLBCα value's type implies LLBCα forgettability. -/
theorem HasType.forgettable {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
    {v : Value} {τ : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hlive : BC.Value.AllLive Γ τ)
    (hty : HasType Γ v τ) (hforget : BC.Forgettable Γ α inside τ) :
    Forgettable Γ α inside v := by
  sorry

/-- LLBCα typing is preserved when an endable lifetime group is ended in the
    observed BC type. -/
theorem HasType.endLifetimes {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : HasType Γ v τ)
    (hendv : v.EndLifetimes Alpha v')
    (hend : τ.EndLifetimes Alpha τ') :
    HasType (Γ.killSet Alpha) v' τ' := by
  sorry

/-- LLBCα shared typing is preserved when an endable lifetime group is ended
    in the observed BC type. -/
theorem SharedSubtypeVT.endLifetimes {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT Γ v τ)
    (hendv : v.EndLifetimes Alpha v')
    (hend : τ.EndLifetimes Alpha τ') :
    SharedSubtypeVT (Γ.killSet Alpha) v' τ' := by
  sorry

/-- Almost-equal shared subtyping is preserved when an endable lifetime group
    is ended on both sides. -/
theorem EqSharedSubtype.endLifetimes {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value}
    (h : EqSharedSubtype Γ τ₀ τ₁)
    (hend₀ : τ₀.EndLifetimes Alpha τ'₀)
    (hend₁ : τ₁.EndLifetimes Alpha τ'₁) :
    EqSharedSubtype (Γ.killSet Alpha) τ'₀ τ'₁ := by
  have hctx := BC.EndCtx.of_group hgroup
  induction h generalizing τ'₀ τ'₁ with
  | refl heq =>
      subst heq
      exact .refl (hend₀.unique hend₁)
  | mutBorrow he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, ha, ha_p, ha_c⟩ :=
        BC.Value.EndLifetimes.mutBorrow_inv (out := τ'₀) hend₀
      obtain ⟨b_p, b_c, hb, hb_p, hb_c⟩ :=
        BC.Value.EndLifetimes.mutBorrow_inv (out := τ'₁) hend₁
      have hp := ha_p.unique hb_p
      subst b_p
      rw [ha, hb]
      exact .mutBorrow rfl rfl (ih ha_c hb_c)
  | mutLoan he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, ha, ha_inner⟩ :=
        BC.Value.EndLifetimes.mutLoan_inv (out := τ'₀) hend₀
      obtain ⟨b, hb, hb_inner⟩ :=
        BC.Value.EndLifetimes.mutLoan_inv (out := τ'₁) hend₁
      rw [ha, hb]
      exact .mutLoan rfl rfl (ih ha_inner hb_inner)
  | shrLoan he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, ha, ha_inner⟩ :=
        BC.Value.EndLifetimes.shrLoan_inv (out := τ'₀) hend₀
      obtain ⟨b, hb, hb_inner⟩ :=
        BC.Value.EndLifetimes.shrLoan_inv (out := τ'₁) hend₁
      rw [ha, hb]
      exact .shrLoan rfl rfl (hctx.lftLe hle) (ih ha_inner hb_inner)
  | shrLoanRight he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨b, hb, hb_inner⟩ :=
        BC.Value.EndLifetimes.shrLoan_inv (out := τ'₁) hend₁
      rw [hb]
      exact .shrLoanRight rfl rfl (ih hend₀ hb_inner)
  | box he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      simp only [BC.Value.EndLifetimes] at hend₀ hend₁
      obtain ⟨a, rfl, ha⟩ := hend₀
      obtain ⟨b, rfl, hb⟩ := hend₁
      exact .box rfl rfl (ih ha hb)
  | pair he₀ he₁ hleft hright ihleft ihright =>
      subst he₀
      subst he₁
      simp only [BC.Value.EndLifetimes] at hend₀ hend₁
      obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := hend₀
      obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := hend₁
      exact .pair rfl rfl (ihleft ha₀ hb₀) (ihright ha₁ hb₁)
  | bot he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      simp only [BC.Value.EndLifetimes] at hend₀ hend₁
      subst τ'₀
      subst τ'₁
      exact .bot rfl rfl
        (hinner.mono (BC.Ctx.Le.killSet_self Γ Alpha))

/-- Transporting BC subtyping back to LLBCα requires concrete mutable loans
    in the source to have live current lifetimes. Without this premise,
    BC `Subtype-MutableLoan-Dead-Left` can erase an `ML`, while an LLBCα
    concrete `ML` stores no value and therefore has no corresponding
    value-level dead-left rule. VML, FML, and shared-loan dead-left cases have
    explicit LLBCα rules and need no analogous liveness restriction. -/
theorem subtypingTransportToBC {Γ : LftCtx} {v : Value} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hto : ToBC v τ) (hinv : v.WellFormed Γ)
    (hml : v.MutLoansLive Γ)
    (hsub : BC.Subtype Γ τ τ') :
    ∃ v', Subtype Γ v.loanSet v v' ∧ ToBC v' τ' :=
  transportSubtypeBackward hΓ Finset.Subset.rfl hml hinv hto hsub

end BorrowCheck.LLBCA
