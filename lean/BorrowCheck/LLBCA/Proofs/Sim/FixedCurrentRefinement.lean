module

public import BorrowCheck.LLBCA.Proofs.Sim.FixedSuffixRefinement

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Historical cyclic representation before SB current lowering. The current
    structural relation supplies all other clauses; every physical SB keeps
    its complete annotation. This is evidence, not inspection of proof tags. -/
structure FixedCurrentCyclicRepr (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (v w : Value) : Prop extends FixedSuffixCyclicRepr D Δ Γ v w where
  shared : ∀ {P : PathElems} {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime}
    {τ₀ τ : BC.Value} {α : Option Lifetime},
    Read v P (.shrBorrow ℓ P_b α₀ τ₀ α τ) →
    Read w P (.shrBorrow ℓ P_b α₀ τ₀ α τ)

theorem FixedCurrentCyclicRepr.subread
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w r s : Value} {P : PathElems}
    (h : FixedCurrentCyclicRepr D Δ Γ v w) (hr : Read v P r) (hs : Read w P s)
    (hrel : CyclicRepr D Δ Γ r s) : FixedCurrentCyclicRepr D Δ Γ r s := by
  refine ⟨h.toFixedSuffixCyclicRepr.subread hr hs hrel, ?_⟩
  intro Q ℓ P_b α₀ τ₀ τ α hsb
  obtain ⟨mid, hmid, hout⟩ := (h.shared (hr.append hsb)).split
  have heq := hs.det hmid
  subst mid
  exact hout

theorem FixedCurrentCyclicRepr.read
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w r : Value} {P : PathElems}
    (h : FixedCurrentCyclicRepr D Δ Γ v w) (hr : Read v P r) :
    ∃ s, Read w P s ∧ FixedCurrentCyclicRepr D Δ Γ r s := by
  obtain ⟨s, hs, hrel⟩ := h.views.read hr
  exact ⟨s, hs, h.subread hr hs hrel⟩

/-- Four-generator historical restriction: the three earlier rules, plus
    checked cyclic representation with all SB current annotations fixed. -/
inductive FixedCurrentDirectRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop where
  | earlier : LegacyDirectRefine D Δ Γ Ω Ω' → FixedCurrentDirectRefine D Δ Γ Ω Ω'
  | cyclic : ∀ {i : Nat} {v w : Value},
      Ω.lookup i = some v → FixedCurrentCyclicRepr D Δ Γ v w →
      CheckBinding D Δ Γ Ω i w → CyclicPairs D Δ Γ w →
      EnvWrite Ω ⟨i, []⟩ w Ω' → FixedCurrentDirectRefine D Δ Γ Ω Ω'

inductive FixedCurrentRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → Env → Prop where
  | refl : ∀ {Ω Ω' : Env}, Ω' = Ω → FixedCurrentRefine D Δ Γ Ω Ω'
  | step : ∀ {Ω₀ Ω₁ Ω₂ : Env}, FixedCurrentDirectRefine D Δ Γ Ω₀ Ω₁ →
      FixedCurrentRefine D Δ Γ Ω₁ Ω₂ → FixedCurrentRefine D Δ Γ Ω₀ Ω₂

theorem FixedCurrentDirectRefine.toCurrent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FixedCurrentDirectRefine D Δ Γ Ω Ω') : DirectRefine D Δ Γ Ω Ω' := by
  cases h with
  | earlier h => exact h.toCurrent
  | cyclic hl hr hc hp hw => exact .cyclic hl hr.views hc hp hw

theorem FixedCurrentRefine.toCurrent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FixedCurrentRefine D Δ Γ Ω Ω') : Refine D Δ Γ Ω Ω' := by
  induction h with
  | refl heq => exact .refl heq
  | step hs ht ih => exact .step hs.toCurrent ih

theorem FixedCurrentDirectRefine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FixedCurrentDirectRefine D Δ Γ Ω Ω')
    (hi : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.BorrowDepAcyclic :=
  h.toCurrent.preserves hi ha

theorem FixedCurrentRefine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FixedCurrentRefine D Δ Γ Ω Ω')
    (hi : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.BorrowDepAcyclic :=
  h.toCurrent.preserves hi ha

/-- Historical match boundary. Branches may use current evaluation, but the
    original pre-branch refinement is restricted to fixed-current cyclic steps. -/
inductive FixedCurrentMatchEval (D : BC.DeclCtx) (Δ : TyVarCtx) :
    BC.LftCtx → Env → Nat → BC.Statement → Outcome → Prop where
  | matchCons : ∀ {Γ : BC.LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement}
      {o : Outcome} {p T c αs τs υs π b_l} {l : Nat} {branches : List (Nat × BC.Block)},
      s = .match p branches →
      BC.EnvAccess Γ Ω.toBC p .immut (.cons T c αs τs υs) π →
      branches[l]? = some (c, b_l) → EvalBlock D Δ Γ Ω n b_l o →
      FixedCurrentMatchEval D Δ Γ Ω n s o
  | matchAdt : ∀ {Γ : BC.LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p T c cons αs τs αs₀ τs₀ vs π π_BC T_d Ω_l «Ω_BC,l» b_l} {l : Nat}
      {branches : List (Nat × BC.Block)},
      s = .match p branches →
      BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π_BC →
      Place Γ Ω p .immut (.adt T (some c) cons αs₀ τs₀ vs) π →
      D.HasTypeDecl T T_d → branches[l]? = some (c, b_l) →
      SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs₀ τs₀ vs)
        (.cons T c αs τs (T_d.fieldTypes c αs τs)) →
      BC.EnvWrite Ω.toBC π_BC (.cons T c αs τs (T_d.fieldTypes c αs τs)) «Ω_BC,l» →
      FixedCurrentRefine D Δ Γ Ω Ω_l → Ω_l.toBC = «Ω_BC,l» →
      EvalBlock D Δ Γ Ω_l n b_l o → FixedCurrentMatchEval D Δ Γ Ω n s o

theorem FixedCurrentMatchEval.toCurrent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {n : Nat} {s : BC.Statement} {out : Outcome}
    (h : FixedCurrentMatchEval D Δ Γ Ω n s out) : EvalStmt D Δ Γ Ω n s out := by
  cases h with
  | matchCons hs ha hb he => exact .matchCons hs ha hb he
  | matchAdt hs ha hp hd hb ht hw hr hc he =>
      exact .matchAdt hs ha hp hd hb ht hw hr.toCurrent hc he

def FixedCurrentStmtSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (n : Nat) (Ω : Env) (s : BC.Statement) : Prop :=
  Env.SimInvariant D Δ Γ [] Ω → Ω.BorrowDepAcyclic →
  ∀ Out : Set BC.Outcome, BC.EvalStmt D Δ.toBC Γ Ω.toBC s Out →
    ∃ out, FixedCurrentMatchEval D Δ Γ Ω n s out ∧ Outcome.Sim D Δ Out out

end BorrowCheck.LLBCA

end
