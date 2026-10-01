/-
  BorrowCheck.LLBCA.Proofs.CheckedCyclicRefinement — Checked cyclic representation

  Proof-side certificates for checked cyclic representation and pair support.
  These helper contracts are not operational rules or canonical reference rules.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

mutual
/-- Structural cyclic representation permits ADT exposure and shared lowering
    of all CML future views and SB current types. Actual children, including
    retained values, are related recursively. CML suffixes preserve length and
    order; SB initial types remain identical. ADT exposure erases lifetime
    metadata; unchanged flags preserve it. The target binding check requires
    initial support for new SB currents and validity of the new ordinary chain.
    An activated loan with empty future lifetime may synchronize its future
    annotation with the prepared payload's actual BC image. Activated-borrow
    promises decrease ordinarily. A cyclic reserved borrow's base may
    decrease ordinarily, and pending/cyclic reserved-borrow suffixes may
    align with their source base promise. Target-local pair checks retain
    typing at a changed cyclic reserved base. Symbolic literals preserve their
    identifier and complete literal; conditionals preserve their guard, stored
    Boolean, and alternative annotation while relating actual payloads. -/
@[typst "pcyclicrepr" [true, true, true, true, true] false]
def CyclicRepr (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Value → Value → Prop
  | .lit l, .lit l' => l' = l
  | .var a v, .var a' v' => a' = a ∧ CyclicRepr D Δ Γ v v'
  | .tuple vs, .tuple vs' => CyclicReprList D Δ Γ vs vs'
  | .box v, .box v' => CyclicRepr D Δ Γ v v'
  | .mutLoan vis ℓ α₀ α τ_f τ_s, .mutLoan vis' ℓ' α'₀ α' τ'_f τ'_s =>
      vis' = vis ∧ ℓ' = ℓ ∧ α'₀ = α₀ ∧ α' = α ∧ τ'_f = τ_f ∧ τ'_s = τ_s
  | .mutBorrow ℓ α₀ α τ_p v, .mutBorrow ℓ' α'₀ α' τ'_p v' =>
      ℓ' = ℓ ∧ α'₀ = α₀ ∧ α' = α ∧ τ'_p = τ_p ∧ CyclicRepr D Δ Γ v v'
  | .deadMutBorrow α τ_p τ_c v, .deadMutBorrow α' τ'_p τ'_c v' =>
      α' = α ∧ τ'_p = τ_p ∧ τ'_c = τ_c ∧ CyclicReprOpt D Δ Γ v v'
  | .cyclicMutBorrow ℓ β τ_p τ_c v, .cyclicMutBorrow ℓ' β' τ'_p τ'_c v' =>
      ℓ' = ℓ ∧ β' = β ∧ τ'_p = τ_p ∧ τ'_c = τ_c ∧ CyclicRepr D Δ Γ v v'
  | .virtualMutLoan α₀ α v τ_f τ_s, .virtualMutLoan α'₀ α' v' τ'_f τ'_s =>
      α'₀ = α₀ ∧ α' = α ∧ τ'_f = τ_f ∧ τ'_s = τ_s ∧ CyclicRepr D Δ Γ v v'
  | .fakeMutLoan α v, .fakeMutLoan α' v' =>
      α' = α ∧ CyclicRepr D Δ Γ v v'
  | .shrLoan vis ℓ α v, .shrLoan vis' ℓ' α' v' =>
      vis' = vis ∧ ℓ' = ℓ ∧ α' = α ∧ CyclicRepr D Δ Γ v v'
  | .shrBorrow ℓ P_b α₀ τ₀ α τ, .shrBorrow ℓ' P'_b α'₀ τ'₀ α' τ' =>
      ℓ' = ℓ ∧ P'_b = P_b ∧ α'₀ = α₀ ∧ τ'₀ = τ₀ ∧ α' = α ∧
      BC.SharedSubtype D Δ.toBC Γ τ' τ
  | .deadShrBorrow α τ v, .deadShrBorrow α' τ' v' =>
      α' = α ∧ τ' = τ ∧ CyclicReprOpt D Δ Γ v v'
  | .bot v τ, .bot v' τ' =>
      τ' = τ ∧ CyclicReprOpt D Δ Γ v v'
  | .adt Τ n? q αs τs vs, .adt Τ' n'? q' αs' τs' vs' =>
      Τ' = Τ ∧ n'? = n? ∧ τs' = τs ∧
      ((q' = q ∧ αs' = αs) ∨ (q = false ∧ q' = true ∧ αs' = none)) ∧
      CyclicReprList D Δ Γ vs vs'
  | .cyclicMutLoan vis ℓ α τ_f τ_s, .cyclicMutLoan vis' ℓ' α' τ'_f τ'_s =>
      vis' = vis ∧ ℓ' = ℓ ∧ α' = α ∧
      BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f ∧
      List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) τ'_s τ_s
  | .resLoan res ℓ a₀ α p c vis b₀ β f ts, .resLoan res' k a'₀ α' p' c' vis' b'₀ β' f' ts' =>
      (res', k, a'₀, α', p', vis', b'₀, β', f', ts') =
        (res, ℓ, a₀, α, p, vis, b₀, β, f, ts) ∧
        CyclicRepr D Δ Γ c c'
  | .resBorrow res ℓ a₀ α p ts b₀ β f, .resBorrow res' k a'₀ α' p' ts' b'₀ β' f' =>
      (res', k, a'₀, α', p', b'₀, β', f') = (res, ℓ, a₀, α, p, b₀, β, f) ∧
        (ts' = ts ∨ ts' = List.replicate ts.length p) ∧
        List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) ts' ts
  | .activatedResLoan α p c β f v, .activatedResLoan α' p' c' β' f' w =>
      (α', p', c', β') = (α, p, c, β) ∧
        (f' = f ∨ (β = none ∧ f' = w.toBC)) ∧ CyclicRepr D Δ Γ v w
  | .activatedResBorrow α p β f v, .activatedResBorrow α' p' β' f' w =>
      (α', β', f') = (α, β, f) ∧
        BC.Subtype D Δ.toBC Γ ∅ p' p ∧ CyclicRepr D Δ Γ v w
  | .cyclicResLoan vis ℓ b₀ β f ts v, .cyclicResLoan vis' k b'₀ β' f' ts' w =>
      (vis', k, b'₀, β', f', ts') = (vis, ℓ, b₀, β, f, ts) ∧ CyclicRepr D Δ Γ v w
  | .cyclicResBorrow ℓ b₀ β f p ts, .cyclicResBorrow k b'₀ β' f' p' ts' =>
      (k, b'₀, β', f') = (ℓ, b₀, β, f) ∧
        BC.Subtype D Δ.toBC Γ ∅ p' p ∧
        (ts' = ts ∨ ts' = List.replicate ts.length p) ∧
        List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) ts' ts
  | .symbolic s l, .symbolic s' l' => s' = s ∧ l' = l
  | .ifThenElse s b v τ, .ifThenElse s' b' v' τ' =>
      s' = s ∧ b' = b ∧ τ' = τ ∧ CyclicRepr D Δ Γ v v'
  | _, _ => False

/-- Pointwise cyclic representation with identical list length and order. -/
@[typst "pcyclicreprlist" [true, true, true, true, true] false]
def CyclicReprList (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    List Value → List Value → Prop
  | [], [] => True
  | v :: vs, v' :: vs' => CyclicRepr D Δ Γ v v' ∧ CyclicReprList D Δ Γ vs vs'
  | _, _ => False

/-- Cyclic representation with identical optional-value shape. -/
@[typst "pcyclicrepropt" [true, true, true, true, true] false]
def CyclicReprOpt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Option Value → Option Value → Prop
  | none, none => True
  | some v, some v' => CyclicRepr D Δ Γ v v'
  | _, _ => False
end

/-- Target-local pair checks for both cyclic families. These are proof-side
    certificates discharged by checked cyclic-refinement construction. -/
@[typst "pcyclicpairs" [true, true, true, true] false]
def CyclicPairs (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v' : Value) : Prop :=
  (∀ {Pi_l : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τ_s : List BC.Value},
    Read v' Pi_l (.cyclicMutLoan vis ℓ α τ_f τ_s) →
    ∃ (Pi_b : PathElems) (β : Option Lifetime) (τ_p τ_c : BC.Value) (v_c : Value),
      Read v' Pi_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) ∧
      HasType D Δ Γ ∅ v_c τ_f) ∧
  (∀ {Pi_l : PathElems} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value},
    Read v' Pi_l (.cyclicResLoan vis ℓ β₀ β τ_f τ_s v_c) →
    ∃ (Pi_b : PathElems) (β_b : Option Lifetime) (τ_b τ_p : BC.Value) (τ_s_b : List BC.Value),
      Read v' Pi_b (.cyclicResBorrow ℓ β₀ β_b τ_b τ_p τ_s_b) ∧
      HasType D Δ Γ ∅ v_c τ_p ∧ BC.Subtype D Δ.toBC Γ ∅ τ_b τ_f)

end BorrowCheck.LLBCA

end
