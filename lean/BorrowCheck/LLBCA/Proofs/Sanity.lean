import BorrowCheck.LLBCA.Proofs.Subtyping
import BorrowCheck.LLBCA.Proofs.Lifetime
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

/-- Recursive well-formedness obligations for LLBCα values. -/
def Value.WellFormed (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .pair v₁ v₂ => v₁.WellFormed Γ ∧ v₂.WellFormed Γ
  | .mutLoan _ α₀ α τ_f τs =>
      BC.LftLe Γ (some α₀) (some α) ∧
      subtypeSequence Γ τ_f τs
  | .mutBorrow _ α₀ α τ_p v =>
      BC.LftLe Γ α (some α₀) ∧
      CompatType v τ_p ∧
      v.WellFormed Γ
  | .deadMutBorrow _ v => v.WellFormed Γ
  | .virtualMutLoan α₀ α v τ_f τs =>
      v.WellFormed Γ ∧
      BC.LftLe Γ (some α₀) (some α) ∧
      HasType (Γ.kill (some α₀)) v τ_f ∧
      subtypeSequence Γ τ_f τs ∧
      Forgettable Γ (some α₀) true v
  | .fakeMutLoan _ v => v.WellFormed Γ
  | .shrLoan _ _ v => v.WellFormed Γ
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      BC.LftLe Γ α (some α₀) ∧ BC.SharedSubtype Γ τ₀ τ
  | .deadShrBorrow _ => True
  | .box v => v.WellFormed Γ
  | .bot none _ => True
  | .bot (some v) _ => v.WellFormed Γ

theorem latestFuture_mem (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture τ_f τs ∈ τ_f :: τs := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture]
      exact List.mem_cons_of_mem τ_f (ih τ)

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
  | .deadMutBorrow τ_p v =>
      .deadMutBorrow rfl rfl BC.Compat.refl
        (Value.WellFormed.shared_toBC hwf)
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
  | .deadShrBorrow τ =>
      .deadShrBorrow rfl rfl BC.Compat.refl
  | .box v =>
      .box rfl rfl (Value.WellFormed.shared_toBC hwf)
  | .bot v τ =>
      .botBot rfl rfl BC.Compat.refl
termination_by sizeOf v
decreasing_by
  repeat' (simp only [Value.pair.sizeOf_spec, Value.mutBorrow.sizeOf_spec,
    Value.deadMutBorrow.sizeOf_spec, Value.fakeMutLoan.sizeOf_spec,
    Value.shrLoan.sizeOf_spec, Value.box.sizeOf_spec]; omega)

-- TODO: prove that (shared) subtyping implies compatibility, that is:
-- Gamma |- v <=^& tau => |- v ~ tau
-- Gamma |- v <= tau => |- v ~ tau
-- Gamma, Lambda |- v <= v' => |- v ~ v'

/-- Shared subtyping from LLBCα values composes with BC shared subtyping. -/
theorem SharedSubtypeVT.trans {Γ : LftCtx} {v : Value} {τ τ' : BC.Value}
    (h : SharedSubtypeVT Γ v τ) (hcompat : CompatType v τ) -- TODO: the hcompat hypothesis is not needed
    (h' : BC.SharedSubtype Γ τ τ') :
    SharedSubtypeVT Γ v τ' := by
  sorry

-- TODO: prove transitivity of subtyping if not already proven

-- TODO: split this theorem in two.
-- we should have transportSubtypeBackward and transportForgettableBackward
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem transportBoth :
    (∀ {Γ : LftCtx} {v : Value} {τ τ' : BC.Value},
      LftCtxWellFormed Γ →
      ToBC v τ → v.WellFormed Γ → BC.Subtype Γ τ τ' →
      BC.Value.AllLive Γ τ' →
      ∃ v', Subtype Γ v.loanSet v v' ∧ ToBC v' τ') ∧
    (∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {τ : BC.Value},
      ToBC v τ → BC.Forgettable Γ α inside τ →
      Forgettable Γ α inside v) := by
  sorry
/-
  have key : ∀ n,
      (∀ {Γ : LftCtx} {Λ : Finset LoanId} {v : Value}
        {τ τ' : BC.Value},
        LftCtxWellFormed Γ →
        v.loanSet ⊆ Λ →
        ToBC v τ → v.WellFormed Γ → BC.Subtype Γ τ τ' →
        BC.Value.AllLive Γ τ' →
        sizeOf τ + sizeOf τ' < n →
        ∃ v', Subtype Γ Λ v v' ∧ ToBC v' τ') ∧
      (∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
        {v : Value} {τ : BC.Value},
        ToBC v τ → BC.Forgettable Γ α inside τ →
        sizeOf τ < n → Forgettable Γ α inside v) := by
    intro n
    induction n with
    | zero =>
        constructor <;> intro <;> omega
    | succ n ih =>
        constructor
        · intro Γ Λ v τ τ' hΓ hΛ hto hinv hsub hlive hsize
          cases hsub <;>
            simp_all [BC.Literal.Val.toType] <;>
            try { exact ⟨v, .refl rfl, hto⟩ } <;>
            cases hto <;> simp_all [BC.Literal.Val.toType] <;> aesop
        · intro Γ α inside v τ hto hforget hsize
          cases hforget <;> cases hto <;>
            simp_all [BC.Literal.Val.toType] <;> aesop
  constructor
  · intro Γ v τ τ' hΓ hto hinv hsub hlive
    exact (key (sizeOf τ + sizeOf τ' + 1)).1
      hΓ Finset.Subset.rfl hto hinv hsub hlive (by omega)
  · intro Γ α inside v τ hto hforget
    exact (key (sizeOf τ + 1)).2 hto hforget (by omega)
-/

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

-- TODO: remove this theorem
private theorem factorSharedSubtype {Γ : LftCtx} {τ τ' : BC.Value}
    (h : BC.Subtype Γ τ τ') :
    ∃ τ_s,
      EqSharedSubtype Γ τ τ_s ∧
      BC.Subtype Γ τ_s τ' ∧
      BC.SharedSubtype Γ τ_s τ' := by
  /-
  This statement is false.  A minimal counterexample uses three distinct live
  lifetimes `a`, `b`, and `c` in a context with no constraints, and a literal
  type `ι`:

      B := shrLoan (some b) ι
      X := mutBorrow (some c) ι ι
      Y := mutBorrow (some c) ι B
      Z := mutLoan (some a) Y

  Under `Γ.kill (some a)`, `ι ≤ B` by `Subtype.shrLoanRight`, hence
  `X ≤ Y`.  Moreover `X` is forgettable inside `a`, so
  `Γ ⊢ X ≤ Z` by `Subtype.mutLoanRight`.

  Any factor for `X ≤ Z` would have current type `D` with
  `ι ⊑ˢ D`.  Regular subtyping into `Z` requires `D ≤ ι` under
  `Γ.kill (some c)`, so `D` cannot expose a live `b`-loan.  Shared
  subtyping into `Z` requires `D ≤ˢ B` under `Γ.kill (some a)`, so `D`
  must expose that `b`-loan.  Thus no such factor exists.  Taking
  `τ_s = τ_f = X` and `τ'_f = Z` also refutes `mlInvariantPreservation`.
  -/
  sorry
/-
  have key : ∀ n, ∀ {Γ : LftCtx} {τ τ' : BC.Value},
      BC.Subtype Γ τ τ' → sizeOf τ + sizeOf τ' < n →
      ∃ τ_s,
        EqSharedSubtype Γ τ τ_s ∧
        BC.Subtype Γ τ_s τ' ∧
        BC.SharedSubtype Γ τ_s τ' := by
    intro n
    induction n with
    | zero => intro _ _ hsize; omega
    | succ n ih =>
        intro Γ τ τ' h hsize
        cases h with
        | refl he =>
            subst he
            exact ⟨_, .refl rfl, .refl rfl, .refl rfl⟩
        | mutBorrow he₀ he₁ hle hp hinner =>
            subst he₀; subst he₁
            obtain ⟨τ_c, heq, hreg, hshared⟩ :=
              ih hinner (by simp_all; omega)
            exact ⟨.mutBorrow _ _ τ_c, .mutBorrow rfl rfl heq,
              .mutBorrow rfl rfl hle hp hreg,
              .mutBorrow rfl rfl hle (BC.Compat.symm hp.toCompat) hshared⟩
        | shrBorrow he₀ he₁ hle hshared =>
            subst he₀; subst he₁
            exact ⟨_, .refl rfl, .shrBorrow rfl rfl hle hshared,
              .shrBorrow rfl rfl hle hshared⟩
        | mutLoan he₀ he₁ hle hinner =>
            subst he₀; subst he₁
            obtain ⟨τ_s, heq, hreg, hshared⟩ :=
              ih hinner (by simp_all; omega)
            exact ⟨.mutLoan _ τ_s, .mutLoan rfl rfl heq,
              .mutLoan rfl rfl hle hreg,
              .mutLoan rfl rfl hle
                (hshared.mono (BC.Ctx.Le.kill_self Γ _))⟩
        | shrLoan he₀ he₁ hle hinner =>
            subst he₀; subst he₁
            obtain ⟨τ_s, heq, hreg, hshared⟩ :=
              ih hinner (by simp_all; omega)
            exact ⟨.shrLoan _ τ_s, .shrLoan rfl rfl hle heq,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) hreg,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) hshared⟩
        | box he₀ he₁ hinner =>
            subst he₀; subst he₁
            obtain ⟨τ_s, heq, hreg, hshared⟩ :=
              ih hinner (by simp_all; omega)
            exact ⟨.box τ_s, .box rfl rfl heq, .box rfl rfl hreg,
              .box rfl rfl hshared⟩
        | pair he₀ he₁ hinner₁ hinner₂ =>
            subst he₀; subst he₁
            obtain ⟨τ_s₁, heq₁, hreg₁, hshared₁⟩ :=
              ih hinner₁ (by simp_all; omega)
            obtain ⟨τ_s₂, heq₂, hreg₂, hshared₂⟩ :=
              ih hinner₂ (by simp_all; omega)
            exact ⟨.pair τ_s₁ τ_s₂, .pair rfl rfl heq₁ heq₂,
              .pair rfl rfl hreg₁ hreg₂,
              .pair rfl rfl hshared₁ hshared₂⟩
        | bot he₀ he₁ hforget hcompat =>
            subst he₀; subst he₁
            exact ⟨_, .refl rfl, .bot rfl rfl hforget hcompat,
              .bot rfl rfl (BC.Compat.symm hcompat)⟩
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            subst he₀; subst he₁
            obtain ⟨τ_s, heq, hreg, hshared⟩ :=
              ih hinner (by simp_all; omega)
            exact ⟨.mutLoan _ τ_s, .mutLoan rfl rfl heq,
              .mutLoanDeadLeft rfl rfl hdead hreg,
              .mutLoanDeadLeft rfl rfl hdead hshared⟩
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            subst he₀; subst he₁
            obtain ⟨τ_s, heq, hreg, hshared⟩ :=
              ih hinner (by simp_all; omega)
            exact ⟨.shrLoan _ τ_s,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) heq,
              .shrLoanDeadLeft rfl rfl hdead hreg,
              .shrLoanLeft rfl rfl hshared⟩
        | mutLoanRight he₀ he₁ hinner =>
            subst he₀; subst he₁
            obtain ⟨τ_s, heq, hreg, hshared⟩ :=
              ih hinner (by simp_all; omega)
            exact ⟨τ_s, heq, .mutLoanRight rfl rfl hreg,
              .mutLoanRight rfl rfl
                (hshared.mono (BC.Ctx.Le.kill_self Γ _))⟩
        | shrLoanRight he₀ he₁ hinner =>
            subst he₀; subst he₁
            obtain ⟨τ_s, heq, hreg, hshared⟩ :=
              ih hinner (by simp_all; omega)
            exact ⟨.shrLoan _ τ_s, .shrLoanRight rfl rfl heq,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) hreg,
              .shrLoan rfl rfl (BC.LftLe.refl rfl) hshared⟩
  exact key (sizeOf τ + sizeOf τ' + 1) h (Nat.lt_succ_self _)
 -/

-- TODO: remove this theorem
/-- Updating a future type preserves a compatible shared view. -/
theorem mlInvariantPreservation {Γ : LftCtx} {τ_s τ_f τ'_f : BC.Value}
    (hshared : BC.SharedSubtype Γ τ_s τ_f)
    (hregular : BC.Subtype Γ τ_s τ_f)
    (hfuture : BC.Subtype Γ τ_f τ'_f) :
    ∃ τ'_s,
      EqSharedSubtype Γ τ_s τ'_s ∧
      BC.SharedSubtype Γ τ'_s τ'_f ∧
      BC.Subtype Γ τ'_s τ'_f := by
  obtain ⟨τ'_s, heq, hreg, hshared'⟩ :=
    factorSharedSubtype (BC.Subtype.trans hregular hfuture)
  exact ⟨τ'_s, heq, hshared', hreg⟩

-- TODO: remove this theorem
/-- Retargeting a hidden value preserves the mutable-loan view and future typing
    obligations under a killed lifetime group. -/
theorem vmlInvariantPreservation {Γ : LftCtx} {Alpha : Finset Lifetime}
    {v : Value} {τ_s τ_f τ'_f : BC.Value}
    (hΓ : LftCtxWellFormed (Γ.killSet Alpha))
    (hlive : BC.Value.AllLive (Γ.killSet Alpha) τ'_f)
    (hsharedV : SharedSubtypeVT (Γ.killSet Alpha) v τ_s)
    (htypeV : HasType (Γ.killSet Alpha) v τ_f)
    (hshared : BC.SharedSubtype Γ τ_s τ_f)
    (hregular : BC.Subtype Γ τ_s τ_f)
    (hfuture : BC.Subtype Γ τ_f τ'_f) :
    ∃ τ'_s v',
      Subtype Γ v.loanSet v v' ∧
      EqSharedSubtype Γ τ_s τ'_s ∧
      SharedSubtypeVT (Γ.killSet Alpha) v' τ'_s ∧
      HasType (Γ.killSet Alpha) v' τ'_f ∧
      BC.SharedSubtype Γ τ'_s τ'_f ∧
      BC.Subtype Γ τ'_s τ'_f := by
  sorry

theorem subtypingTransportToBC {Γ : LftCtx} {v : Value} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hto : ToBC v τ) (hinv : v.WellFormed Γ)
    (hsub : BC.Subtype Γ τ τ') (hlive : BC.Value.AllLive Γ τ') :
    ∃ v', Subtype Γ v.loanSet v v' ∧ ToBC v' τ' :=
  transportBoth.1 hΓ hto hinv hsub hlive

end BorrowCheck.LLBCA
