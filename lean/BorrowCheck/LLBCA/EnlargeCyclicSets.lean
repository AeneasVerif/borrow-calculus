module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.DocGen.Attr

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- One step of `Γ ⊢ Ω ≈_cyclic Ω'`: replace the set `Α_c` stored in both halves of a
    cyclic pair by a larger set of lifetimes valid in `Γ ∪ {hidden(Ω), ∅}`. The contents are
    unchanged, so neither the BC view nor the LLBC view of the environment changes. -/
@[rules "LLBCα rules for enlarging cyclic sets (without reflexivity and transitivity)",
  "EnlargeCyclicSets", typst "jenlargecyc" [true, true, true]]
inductive DirectEnlargeCyclicSets (Γ : LftCtx) (Ω Ω' : Env) : Prop where
  /-- EnlargeCyclicSets-Mutable -/
  | mutable : ∀ {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
      {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value} {Ω₁ : Env},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s) →
      Α_c ⊆ Α'_c →
      (∀ γ ∈ Α'_c, BC.LftLiveOpt (Env.hctx Γ Ω) γ) →
      EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁ →
      EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω' →
      DirectEnlargeCyclicSets Γ Ω Ω'
  /-- EnlargeCyclicSets-Reserved -/
  | reserved : ∀ {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
      {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
      {τ_f τ_b_0 τ_b τ_p : BC.Value} {τ_s τ'_s : List BC.Value} {v_c : Value} {Ω₁ : Env},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c) →
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) →
      Α_c ⊆ Α'_c →
      (∀ γ ∈ Α'_c, BC.LftLiveOpt (Env.hctx Γ Ω) γ) →
      EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁ →
      EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω' →
      DirectEnlargeCyclicSets Γ Ω Ω'

/-- `Γ ⊢ Ω ≈_cyclic Ω'`. As for `ReorgEnd`, the reference states reflexivity and
    transitivity as rules of the judgement; here the judgement is the
    reflexive-transitive closure of the direct rules above. -/
@[typst "jenlargecyc" [true, true, true]]
def EnlargeCyclicSets (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectEnlargeCyclicSets Γ) Ω Ω'

attribute [docRule "Mutable"] DirectEnlargeCyclicSets.mutable
attribute [docRule "Reserved"] DirectEnlargeCyclicSets.reserved

end BorrowCheck.LLBCA

end
