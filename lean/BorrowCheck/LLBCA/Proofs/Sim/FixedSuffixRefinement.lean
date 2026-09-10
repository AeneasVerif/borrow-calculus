module

public import BorrowCheck.LLBCA.Proofs.Sim.LegacyRefinement

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The historical cyclic relation before whole-chain lowering. Every physical
    CML keeps its suffix; its base and supported SB currents may still lower. -/
structure FixedSuffixCyclicRepr (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (v w : Value) : Prop where
  views : CyclicRepr D Δ Γ v w
  suffixes : ∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value},
    Read v P (.cyclicMutLoan vis ℓ α τ_f τs) →
    ∃ σ_f, Read w P (.cyclicMutLoan vis ℓ α σ_f τs)

theorem FixedSuffixCyclicRepr.subread
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w r s : Value} {P : PathElems}
    (h : FixedSuffixCyclicRepr D Δ Γ v w) (hr : Read v P r) (hs : Read w P s)
    (hrel : CyclicRepr D Δ Γ r s) : FixedSuffixCyclicRepr D Δ Γ r s := by
  refine ⟨hrel, ?_⟩
  intro Q vis ℓ α τ_f τs hl
  obtain ⟨σ_f, hout⟩ := h.suffixes (hr.append hl)
  obtain ⟨mid, hmid, htail⟩ := hout.split
  have heq := hs.det hmid
  subst mid
  exact ⟨σ_f, htail⟩

theorem FixedSuffixCyclicRepr.read
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w r : Value} {P : PathElems}
    (h : FixedSuffixCyclicRepr D Δ Γ v w) (hr : Read v P r) :
    ∃ s, Read w P s ∧ FixedSuffixCyclicRepr D Δ Γ r s := by
  obtain ⟨s, hs, hrel⟩ := h.views.read hr
  exact ⟨s, hs, h.subread hr hs hrel⟩

inductive FixedSuffixDirectRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop where
  | earlier : LegacyDirectRefine D Δ Γ Ω Ω' → FixedSuffixDirectRefine D Δ Γ Ω Ω'
  | cyclic : ∀ {i : Nat} {v w : Value},
      Ω.lookup i = some v → FixedSuffixCyclicRepr D Δ Γ v w →
      CheckBinding D Δ Γ Ω i w → CyclicPairs D Δ Γ w →
      EnvWrite Ω ⟨i, []⟩ w Ω' → FixedSuffixDirectRefine D Δ Γ Ω Ω'

inductive FixedSuffixRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → Env → Prop where
  | refl : ∀ {Ω Ω' : Env}, Ω' = Ω → FixedSuffixRefine D Δ Γ Ω Ω'
  | step : ∀ {Ω₀ Ω₁ Ω₂ : Env}, FixedSuffixDirectRefine D Δ Γ Ω₀ Ω₁ →
      FixedSuffixRefine D Δ Γ Ω₁ Ω₂ → FixedSuffixRefine D Δ Γ Ω₀ Ω₂

theorem FixedSuffixDirectRefine.toCurrent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FixedSuffixDirectRefine D Δ Γ Ω Ω') : DirectRefine D Δ Γ Ω Ω' := by
  cases h with
  | earlier h => exact h.toCurrent
  | cyclic hl hr hc hp hw => exact .cyclic hl hr.views hc hp hw

theorem FixedSuffixRefine.toCurrent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FixedSuffixRefine D Δ Γ Ω Ω') : Refine D Δ Γ Ω Ω' := by
  induction h with
  | refl heq => exact .refl heq
  | step hs ht ih => exact .step hs.toCurrent ih

theorem FixedSuffixDirectRefine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FixedSuffixDirectRefine D Δ Γ Ω Ω')
    (hi : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.BorrowDepAcyclic :=
  h.toCurrent.preserves hi ha

theorem FixedSuffixRefine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FixedSuffixRefine D Δ Γ Ω Ω')
    (hi : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.BorrowDepAcyclic :=
  h.toCurrent.preserves hi ha

/-- Historical match boundary with fixed-suffix preparation, not current
    statement semantics. Branch evaluation may use current EvalBlock. -/
inductive FixedSuffixMatchEval (D : BC.DeclCtx) (Δ : TyVarCtx) :
    BC.LftCtx → Env → Nat → BC.Statement → Outcome → Prop where
  | matchCons : ∀ {Γ : BC.LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement}
      {o : Outcome} {p T c αs τs υs π b_l} {l : Nat} {branches : List (Nat × BC.Block)},
      s = .match p branches →
      BC.EnvAccess Γ Ω.toBC p .immut (.cons T c αs τs υs) π →
      branches[l]? = some (c, b_l) → EvalBlock D Δ Γ Ω n b_l o →
      FixedSuffixMatchEval D Δ Γ Ω n s o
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
      FixedSuffixRefine D Δ Γ Ω Ω_l → Ω_l.toBC = «Ω_BC,l» →
      EvalBlock D Δ Γ Ω_l n b_l o → FixedSuffixMatchEval D Δ Γ Ω n s o

def FixedSuffixStmtSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (n : Nat) (Ω : Env) (s : BC.Statement) : Prop :=
  Env.SimInvariant D Δ Γ [] Ω → Ω.BorrowDepAcyclic →
  ∀ Out : Set BC.Outcome, BC.EvalStmt D Δ.toBC Γ Ω.toBC s Out →
    ∃ out, FixedSuffixMatchEval D Δ Γ Ω n s out ∧ Outcome.Sim D Δ Out out

end BorrowCheck.LLBCA

end
