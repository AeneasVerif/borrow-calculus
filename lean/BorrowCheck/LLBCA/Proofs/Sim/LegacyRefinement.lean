module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.Contracts

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Historical three-generator fragment, before checked cyclic refinement.
    Explicit old-generation evidence avoids inspecting proof-irrelevant
    DirectRefine proofs to decide which constructor they used. -/
inductive LegacyDirectRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop where
  | physical : ∀ {i : Nat} {v v' : Value},
      Ω.lookup i = some v →
      Subtype D Δ Γ ∅ Ω.loanSet v v' →
      CheckBinding D Δ Γ Ω i v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      LegacyDirectRefine D Δ Γ Ω Ω'
  | initial : ∀ {i : Nat} {v v' : Value} {Pi : PathElems}
      {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
      {α : Option Lifetime},
      Ω.lookup i = some v →
      Read v Pi (.shrBorrow ℓ P_b α₀ τ₀ α τ) →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ →
      Write v Pi (.shrBorrow ℓ P_b α₀ τ'₀ α τ) v' →
      CheckBinding D Δ Γ Ω i v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      LegacyDirectRefine D Δ Γ Ω Ω'
  | current : ∀ {i : Nat} {v v' : Value} {Pi : PathElems}
      {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime} {τ₀ τ τ' : BC.Value}
      {α : Option Lifetime},
      Ω.lookup i = some v →
      CurrentViewSpine Γ v Pi (.shrBorrow ℓ P_b α₀ τ₀ α τ) →
      α ≠ none →
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ' →
      BC.SharedSubtype D Δ.toBC Γ τ' τ →
      Write v Pi (.shrBorrow ℓ P_b α₀ τ₀ α τ') v' →
      CheckBinding D Δ Γ Ω i v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      LegacyDirectRefine D Δ Γ Ω Ω'

inductive LegacyRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → Env → Prop where
  | refl : ∀ {Ω Ω' : Env}, Ω' = Ω → LegacyRefine D Δ Γ Ω Ω'
  | step : ∀ {Ω₀ Ω₁ Ω₂ : Env},
      LegacyDirectRefine D Δ Γ Ω₀ Ω₁ →
      LegacyRefine D Δ Γ Ω₁ Ω₂ →
      LegacyRefine D Δ Γ Ω₀ Ω₂

theorem LegacyDirectRefine.toCurrent {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : LegacyDirectRefine D Δ Γ Ω Ω') :
    DirectRefine D Δ Γ Ω Ω' := by
  cases h with
  | physical hl hs hc hw => exact .physical hl hs hc hw
  | initial hl hr hs ht hw hc hroot => exact .initial hl hr hs ht hw hc hroot
  | current hl hp hn hi hs hw hc hroot => exact .current hl hp hn hi hs hw hc hroot

theorem LegacyRefine.toCurrent {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : LegacyRefine D Δ Γ Ω Ω') :
    Refine D Δ Γ Ω Ω' := by
  induction h with
  | refl heq => exact .refl heq
  | step hs ht ih => exact .step hs.toCurrent ih

theorem LegacyDirectRefine.preserves {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : LegacyDirectRefine D Δ Γ Ω Ω')
    (hi : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.BorrowDepAcyclic :=
  h.toCurrent.preserves hi ha

theorem LegacyRefine.preserves {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : LegacyRefine D Δ Γ Ω Ω')
    (hi : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.BorrowDepAcyclic :=
  h.toCurrent.preserves hi ha

/-- Historical match boundary: only the pre-branch refinement is restricted to
    the old three generators. Branch blocks may use current evaluation, making
    impossibility here stronger than with old branch rules. This is NOT the
    current EvalStmt judgement and makes no assertion about other statements. -/
inductive LegacyMatchEval (D : BC.DeclCtx) (Δ : TyVarCtx) :
    BC.LftCtx → Env → Nat → BC.Statement → Outcome → Prop where
  | matchCons : ∀ {Γ : BC.LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement}
      {o : Outcome} {p T c αs τs υs π b_l} {l : Nat}
      {branches : List (Nat × BC.Block)},
      s = .match p branches →
      BC.EnvAccess Γ Ω.toBC p .immut (.cons T c αs τs υs) π →
      branches[l]? = some (c, b_l) →
      EvalBlock D Δ Γ Ω n b_l o →
      LegacyMatchEval D Δ Γ Ω n s o
  | matchAdt : ∀ {Γ : BC.LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement}
      {o : Outcome}
      {p T c cons αs τs αs₀ τs₀ vs π π_BC T_d Ω_l «Ω_BC,l» b_l} {l : Nat}
      {branches : List (Nat × BC.Block)},
      s = .match p branches →
      BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π_BC →
      Place Γ Ω p .immut (.adt T (some c) cons αs₀ τs₀ vs) π →
      D.HasTypeDecl T T_d →
      branches[l]? = some (c, b_l) →
      SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs₀ τs₀ vs)
        (.cons T c αs τs (T_d.fieldTypes c αs τs)) →
      BC.EnvWrite Ω.toBC π_BC
        (.cons T c αs τs (T_d.fieldTypes c αs τs)) «Ω_BC,l» →
      LegacyRefine D Δ Γ Ω Ω_l →
      Ω_l.toBC = «Ω_BC,l» →
      EvalBlock D Δ Γ Ω_l n b_l o →
      LegacyMatchEval D Δ Γ Ω n s o

theorem LegacyMatchEval.toCurrent {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement} {out : Outcome}
    (h : LegacyMatchEval D Δ Γ Ω n s out) : EvalStmt D Δ Γ Ω n s out := by
  cases h with
  | matchCons hs ha hb he => exact .matchCons hs ha hb he
  | matchAdt hs ha hp hd hb ht hw hr hc he =>
      exact .matchAdt hs ha hp hd hb ht hw hr.toCurrent hc he

/-- Historical match-boundary analogue of StmtSim, not the current contract. -/
def LegacyStmtSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (n : Nat)
    (Ω : Env) (s : BC.Statement) : Prop :=
  Env.SimInvariant D Δ Γ [] Ω →
  Ω.BorrowDepAcyclic →
  ∀ Out : Set BC.Outcome,
    BC.EvalStmt D Δ.toBC Γ Ω.toBC s Out →
    ∃ out : Outcome, LegacyMatchEval D Δ Γ Ω n s out ∧ Outcome.Sim D Δ Out out

end BorrowCheck.LLBCA

end
