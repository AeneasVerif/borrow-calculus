module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.CyclicRefinement

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Reflexive-transitive closure of environment subtyping and compatible annotation changes. -/
@[rules "LLBCα environment refinement", "Refine",
  typst "jrefine" [true, true, true, false, false]]
inductive RawRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Env → Env → Prop where
  | subtype : ∀ {Ω Ω' : Env},
      EnvSubtype D Δ Γ Ω Ω' →
      RawRefine D Δ Γ Ω Ω'
  | eqModComp : ∀ {Ω Ω' : Env},
      EnvEqModComp D Ω Ω' →
      RawRefine D Δ Γ Ω Ω'
  | refl : ∀ {Ω Ω' : Env},
      Ω' = Ω →
      RawRefine D Δ Γ Ω Ω'
  | trans : ∀ {Ω₀ Ω₁ Ω₂ : Env},
      RawRefine D Δ Γ Ω₀ Ω₁ →
      RawRefine D Δ Γ Ω₁ Ω₂ →
      RawRefine D Δ Γ Ω₀ Ω₂

attribute [docRule "Subtype"] RawRefine.subtype
attribute [docRule "EqModComp"] RawRefine.eqModComp
attribute [docRule "Refl"] RawRefine.refl
attribute [docRule "Trans"] RawRefine.trans

end BorrowCheck.LLBCA

end
