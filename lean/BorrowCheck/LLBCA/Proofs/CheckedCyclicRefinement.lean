/-
  BorrowCheck.LLBCA.Proofs.CheckedCyclicRefinement — Checked cyclic representation

  Proof-side certificates for checked cyclic representation and pair support.
  These helper contracts are not operational rules or canonical reference rules.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.Proofs.SnapErase

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A future-view sequence extended at its end, whose latest view decreases at the
    empty index. -/
def ViewExt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (b : BC.Value)
    (τs τs' : List BC.Value) : Prop :=
  ∃ xs, τs' = τs ++ xs ∧ BC.Subtype D Δ.toBC Γ ∅ (latestFuture b τs') (latestFuture b τs)

mutual
/-- Structural cyclic representation permits ADT exposure and shared lowering
    of all CML future views and SB current types. Actual children, including
    retained values, are related recursively. CML suffixes keep their order;
    SB initial types remain identical. ADT exposure erases lifetime
    metadata; unchanged flags preserve it. The target binding check requires
    initial support for new SB currents and validity of the new ordinary chain.
    An activated loan may synchronize its future annotation with a smaller one
    (an erasure of the prepared payload's actual BC image, or of the old future).
    Activated-borrow promises decrease ordinarily; the other alternative of a
    conditional is erased (`SnapErasure`), keeping its pinned initial view.
    A cyclic reserved borrow's base may decrease ordinarily, and pending/cyclic
    reserved-borrow suffixes may lower sharedly. Every future-view sequence may be
    extended at its end by views lowering its latest one (`ViewExt`), and a visible
    shared loan may be hidden: both realize the erasure of an exposed ADT's fields
    towards their declared types. Target-local pair checks retain
    typing at a changed cyclic reserved base. Literals preserve their complete
    optional identifier/visibility tag and literal; conditionals preserve their guard
    and stored Boolean while relating actual payloads. Cyclic
    values keep their stored lifetime set, so cyclic partners keep sharing it. -/
@[typst "pcyclicrepr" [true, true, true, true, true] false]
def CyclicRepr (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Value → Value → Prop
  | .lit q l, .lit q' l' => q' = q ∧ l' = l
  | .var a v, .var a' v' => a' = a ∧ CyclicRepr D Δ Γ v v'
  | .tuple vs, .tuple vs' => CyclicReprList D Δ Γ vs vs'
  | .box v, .box v' => CyclicRepr D Δ Γ v v'
  | .mutLoan vis ℓ α₀ α τ_f τ_s, .mutLoan vis' ℓ' α'₀ α' τ'_f τ'_s =>
      vis' = vis ∧ ℓ' = ℓ ∧ α'₀ = α₀ ∧ α' = α ∧ τ'_f = τ_f ∧ ViewExt D Δ Γ τ_f τ_s τ'_s
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v, .mutBorrow ℓ' α'₀ α' τ'_p_0 τ'_p v' =>
      ℓ' = ℓ ∧ α'₀ = α₀ ∧ α' = α ∧ τ'_p_0 = τ_p_0 ∧ τ'_p = τ_p ∧ CyclicRepr D Δ Γ v v'
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs, .deadMutBorrow α' τ'_p_0 τ'_p τ'_c_0 τ'_c ηs' =>
      α' = α ∧ τ'_p_0 = τ_p_0 ∧ τ'_p = τ_p ∧ τ'_c_0 = τ_c_0 ∧ τ'_c = τ_c ∧ ηs' = ηs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v,
      .cyclicMutBorrow ℓ' Α_c' β' τ'_p_0 τ'_p τ'_c_0 τ'_c v' =>
      ℓ' = ℓ ∧ Α_c' = Α_c ∧ β' = β ∧ τ'_p_0 = τ_p_0 ∧ τ'_p = τ_p ∧ τ'_c_0 = τ_c_0 ∧
        τ'_c = τ_c ∧ CyclicRepr D Δ Γ v v'
  | .virtualMutLoan α₀ α v τ_f τ_s, .virtualMutLoan α'₀ α' v' τ'_f τ'_s =>
      α'₀ = α₀ ∧ α' = α ∧ τ'_f = τ_f ∧ ViewExt D Δ Γ τ_f τ_s τ'_s ∧ CyclicRepr D Δ Γ v v'
  | .fakeMutLoan α v, .fakeMutLoan α' v' =>
      α' = α ∧ CyclicRepr D Δ Γ v v'
  | .shrLoan vis ℓ α v, .shrLoan vis' ℓ' α' v' =>
      (vis' = vis ∨ vis' = false) ∧ ℓ' = ℓ ∧ α' = α ∧ CyclicRepr D Δ Γ v v'
  | .shrBorrow ℓ α₀ τ₀ α τ, .shrBorrow ℓ' α'₀ τ'₀ α' τ' =>
      ℓ' = ℓ ∧ α'₀ = α₀ ∧ τ'₀ = τ₀ ∧ α' = α ∧
      BC.SharedSubtype D Δ.toBC Γ τ' τ
  | .deadShrBorrow α τ₀ τ, .deadShrBorrow α' τ'₀ τ' =>
      α' = α ∧ τ'₀ = τ₀ ∧ τ' = τ
  | .bot v τ, .bot v' τ' =>
      τ' = τ ∧ CyclicReprOpt D Δ Γ v v'
  | .adt Τ n? q αs τs vs ηs, .adt Τ' n'? q' αs' τs' vs' ηs' =>
      Τ' = Τ ∧ n'? = n? ∧ τs' = τs ∧ ηs' = ηs ∧
      ((q' = q ∧ αs' = αs) ∨ (q = false ∧ q' = true ∧ αs' = none)) ∧
      CyclicReprList D Δ Γ vs vs'
  | .cyclicMutLoan vis ℓ Α_c α τ_f τ_s, .cyclicMutLoan vis' ℓ' Α_c' α' τ'_f τ'_s =>
      vis' = vis ∧ ℓ' = ℓ ∧ Α_c' = Α_c ∧ α' = α ∧
      BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f ∧
      ∃ σs, List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs τ_s ∧ ViewExt D Δ Γ τ'_f σs τ'_s
  | .resLoan res ℓ a₀ α p c vis b₀ β f ts, .resLoan res' k a'₀ α' p' c' vis' b'₀ β' f' ts' =>
      (res', k, a'₀, α', p', vis', b'₀, β', f') =
        (res, ℓ, a₀, α, p, vis, b₀, β, f) ∧ ViewExt D Δ Γ f ts ts' ∧
        CyclicRepr D Δ Γ c c'
  | .resBorrow res ℓ a₀ α p ts b₀ β f₀ f, .resBorrow res' k a'₀ α' p' ts' b'₀ β' f'₀ f' =>
      (res', k, a'₀, α', p', b'₀, β', f'₀, f') = (res, ℓ, a₀, α, p, b₀, β, f₀, f) ∧
        ∃ σs, List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs ts ∧ ViewExt D Δ Γ p σs ts'
  | .activatedResLoan α p c β f v ηs, .activatedResLoan α' p' c' β' f' w ηs' =>
      (α', p', c', β') = (α, p, c, β) ∧
        (f' = f ∨ BC.Subtype D Δ.toBC Γ ∅ f' f) ∧ CyclicRepr D Δ Γ v w ∧ ηs' = ηs
  | .activatedResBorrow α p β f v, .activatedResBorrow α' p' β' f' w =>
      (α', β', f') = (α, β, f) ∧
        BC.Subtype D Δ.toBC Γ ∅ p' p ∧ CyclicRepr D Δ Γ v w
  | .cyclicResLoan vis ℓ Α_c b₀ β f ts v, .cyclicResLoan vis' k Α_c' b'₀ β' f' ts' w =>
      (vis', k, Α_c', b'₀, β', f') = (vis, ℓ, Α_c, b₀, β, f) ∧ ViewExt D Δ Γ f ts ts' ∧
        CyclicRepr D Δ Γ v w
  | .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts, .cyclicResBorrow k Α_c' b'₀ β' f'₀ f' p' ts' =>
      (k, Α_c', b'₀, β', f'₀, f') = (ℓ, Α_c, b₀, β, f₀, f) ∧
        BC.Subtype D Δ.toBC Γ ∅ p' p ∧
        ∃ σs, List.Forall₂ (BC.SharedSubtype D Δ.toBC Γ) σs ts ∧ ViewExt D Δ Γ p' σs ts'
  | .ifThenElse s b v τ_i_0 τ, .ifThenElse s' b' v' τ'_i_0 τ' =>
      s' = s ∧ b' = b ∧ τ'_i_0 = τ_i_0 ∧ (∃ F, BC.SnapErasure D Γ F τ τ') ∧
        CyclicRepr D Δ Γ v v'
  | .fnPtr f τs τ_fn τ_fn_0, .fnPtr f' τs' τ'_fn τ'_fn_0 =>
      f' = f ∧ τs' = τs ∧ τ'_fn = τ_fn ∧ τ'_fn_0 = τ_fn_0
  | .ghost v ηs, .ghost v' ηs' => ηs' = ηs ∧ CyclicRepr D Δ Γ v v'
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
    certificates discharged by checked cyclic-refinement construction. The
    mutable family mirrors `Env.WellFormed.cmlToCmb`: the borrow's current type is
    compatible with the loan's base future type. The reserved family mirrors
    `Env.WellFormed.crlToCrb`: the loan's retained value is typed at a type
    compatible with the borrow's promised type. Both families also record the
    typing of the retained value at the partner's type, mirroring the content
    conjuncts `Env.WellFormed.cmbContent` / `crlContent` (P-SHV). -/
@[typst "pcyclicpairs" [true, true, true, true] false]
def CyclicPairs (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v' : Value) : Prop :=
  (∀ {Pi_l : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Value} {τ_s : List BC.Value},
    Read v' Pi_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s) →
    ∃ (Pi_b : PathElems) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (v_c : Value),
      Read v' Pi_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
      BC.Compat D τ_c τ_f ∧ HasType D Δ Γ ∅ v_c τ_f) ∧
  (∀ {Pi_l : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value},
    Read v' Pi_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c) →
    ∃ (Pi_b : PathElems) (β_b : Option Lifetime) (τ_b_0 τ_b τ_p : BC.Value)
      (τ_s_b : List BC.Value),
      Read v' Pi_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ_s_b) ∧
      (∃ τ_c, HasType D Δ Γ ∅ v_c τ_c ∧ BC.Compat D τ_c τ_p) ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_b τ_f ∧ HasType D Δ Γ ∅ v_c τ_p)

end BorrowCheck.LLBCA

end
