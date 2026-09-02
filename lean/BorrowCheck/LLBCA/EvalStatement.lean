/-
  BorrowCheck.LLBCA.EvalStatement — Statement evaluation for LLBC^α

  Unlike BC (which overwrites the destination and drops the old value), LLBC^α *moves the value
  that would be overwritten to an anonymous binding*, matching the hand-written Eval-Assign rule
  in `doc/Proofs/llbca.typ`:

      𝒟,Δ,Γ,Ω ⊢ rv ⇓ (v_rv, Ω₁)    Γ,Ω₁ ⊢ p ⇒[mut] (v_dest, π_dest)
      ⊢ v_dest ⇝ τ_dest
      forget(𝒟, Δ, Γ, false, v_dest)    forget(𝒟, Δ_BC, Γ, false, τ_dest)
      𝒟 ⊢ v_rv ~ v_dest    Ω₁ ⊢ π_dest ← v_rv ⇒ Ω₂
      Ω' = (_ : τ_dest ↦ v_dest), Ω₂
      ─────────────────────────────────────────────────────────────
      𝒟,Δ,Γ,Ω ⊢ p := rv ⇓ Ω'
-/
module

public import BorrowCheck.BC.Statement
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement)

/-- Statement evaluation judgement: `Γ, Ω ⊢ s ⇓ Ω'`. -/
@[rules "Assignment rule", "Eval", typst "jevalstmt" [true, true, true, true, true, true]]
inductive EvalStmt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (s : Statement) (Ω' : Env) : Prop where
  /-- Eval-Assign: evaluate the rvalue, access the droppable destination, write the rvalue there,
      and move the overwritten value `v_dest` to a fresh anonymous binding at the front of the
      resulting environment. The new and displaced values must be compatible. -/
  | assign :
      ∀ {p rv v_rv Ω₁ v_dest τ_dest π_dest Ω₂},
      s = .assign p rv →
      EvalRv D Δ Γ Ω rv v_rv Ω₁ →
      Place Γ Ω₁ p .mut v_dest π_dest →
      ToBC v_dest τ_dest →
      Forgettable D Δ Γ ∅ false v_dest →
      BC.Forgettable D Δ.toBC Γ ∅ false τ_dest →
      Compat D v_rv v_dest →
      EnvWrite Ω₁ π_dest v_rv Ω₂ →
      Ω' = Ω₂.pushAnon τ_dest v_dest →
      EvalStmt D Δ Γ Ω s Ω'

/-! ### DocGen annotations -/
attribute [docRule "Assign"] EvalStmt.assign

end BorrowCheck.LLBCA

end
