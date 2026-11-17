module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActCongAt
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActCrossKeep133

/-!
# The activated node's stored type and the step clause `Env.ActHidBelow_m128C` (round m118A)

Round m118A moved here, below the P3D residue, the definition of ACT-TU⁺
(`Env.TrackedActUnimaged_m96C`, with `Value.ActImagedAt_m96C`) and the activated node's stored
type `Value.actStored`; round m128C added its weakening ACT-HF (`Env.TrackedActHiddenFree_m124A`,
`Env.TrackedActAvoids_m124A`, ACT-FR) and the step clause `Env.ActHidBelow_m128C`, read by ACT-HF's
consumer. Round m133A (design KEEP, `reports/bc3-wA-m131.md` Checkpoint 5): no fact is threaded
through the End exit any more; ACT-TU⁺, ACT-HF, ACT-FR and `Value.ActImagedAt_m96C` had no user
left and are deleted. What remains: `Value.actStored` and the step clause `Env.ActHidBelow_m128C`
(still recorded by the activated WRAP, ActNORM, WRAP-DR and WRAP-V steps, read by nothing since
round m133A; a cleanup candidate). This file imports `ActCrossKeep133.lean` (the KEEP clause and
the gap predicates), so that `P3DResidue.lean` sees them. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The stored type an activated reserved node re-checks its content against (`mutBorrow β τ_f
    τ_p` for a borrow, `mutLoan β τ_f` for a loan); `none` for any other node. Round m118A: moved
    here from `ExitActNorm.lean`. -/
def Value.actStored : Value → Option BC.Ty
  | .activatedResBorrow _ τ_p β τ_f _ => some (.mutBorrow β τ_f τ_p)
  | .activatedResLoan _ _ _ β τ_f _ => some (.mutLoan β τ_f)
  | _ => none

/-- Proof-only (round m128C): **the step clause of the End exit's activated rewrites read by
    ACT-HF's consumer** (round m133A: ACT-HF is deleted, the clause has no reader left): a mutable borrow whose view is hidden sits at or below the rewritten node
    (the end of the loan spine `P` of the activated node's content `c`), along a loan spine of `c`
    crossing no activated node. Every producer rewrites the walk's violator `M`
    (`Env.WalkViolator.view_hidden`) or a node above it on its structural path. -/
def Env.ActHidBelow_m128C (Ω : Env) (c : Value) (P : PathElems) : Prop :=
  ∃ (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    c.LoanSpineAlong false (P ++ S) ∧ Read c (P ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
    a ∈ Ω.hidden

/-- The clause at the normed borrow itself (`P = []`: the content of an activated reserved
    borrow). -/
theorem Env.ActHidBelow_m128C.of_self {Ω : Env} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (ha : a ∈ Ω.hidden) :
    Env.ActHidBelow_m128C Ω (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) [] :=
  ⟨[], ℓ, α₀, a, τ_p_0, τ_p, w, trivial, .base rfl rfl, ha⟩

/-- The clause below a fake loan, from a structural path to the hidden-view borrow through the
    rewritten node at `R`. -/
theorem Env.ActHidBelow_m128C.of_fml {Ω : Env} {γ : Option Lifetime} {v : Value}
    {R S : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hR : v.StructAlong (R ++ S)) (hrM : Read v (R ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (ha : a ∈ Ω.hidden) : Env.ActHidBelow_m128C Ω (.fakeMutLoan γ v) (.loan :: R) :=
  ⟨S, ℓ, α₀, a, τ_p_0, τ_p, w, Value.StructAlong.loanSpine (R ++ S) hR,
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩, ha⟩

/-- The clause below a fake loan at the hidden-view borrow itself. -/
theorem Env.ActHidBelow_m128C.of_fmlM {Ω : Env} {γ : Option Lifetime} {v : Value}
    {R : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (ha : a ∈ Ω.hidden) : Env.ActHidBelow_m128C Ω (.fakeMutLoan γ v) (.loan :: R) :=
  Env.ActHidBelow_m128C.of_fml (S := []) (by simpa using hR) (by simpa using hrM) ha

/-- The clause for a rewrite of the whole content `FML(γ, v)` of an activated reserved loan, the
    hidden-view borrow at the structural path `R` of `v`. -/
theorem Env.ActHidBelow_m128C.of_fmlTop {Ω : Env} {γ : Option Lifetime} {v : Value}
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : ∃ a, α = some a ∧ a ∈ Ω.hidden) : Env.ActHidBelow_m128C Ω (.fakeMutLoan γ v) [] := by
  obtain ⟨a, rfl, ha⟩ := hα
  exact ⟨.loan :: R, ℓ, α₀, a, τ_p_0, τ_p, w, Value.StructAlong.loanSpine R hR,
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩, ha⟩

/-- The clause for a rewrite at `loan :: R₁` of `FML(γ, v)`, the hidden-view borrow at the
    structural path `R₁ ++ R₂` of `v`. -/
theorem Env.ActHidBelow_m128C.of_fmlIn {Ω : Env} {γ : Option Lifetime} {v : Value}
    {R₁ R₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hR : v.StructAlong (R₁ ++ R₂))
    (hrM : Read v (R₁ ++ R₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : ∃ a, α = some a ∧ a ∈ Ω.hidden) :
    Env.ActHidBelow_m128C Ω (.fakeMutLoan γ v) (.loan :: R₁) := by
  obtain ⟨a, rfl, ha⟩ := hα
  exact Env.ActHidBelow_m128C.of_fml hR hrM ha

end BorrowCheck.LLBCA

end
