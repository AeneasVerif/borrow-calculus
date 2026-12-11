module

public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

/-! # VGE: the definition of the value-level guided erasure (round m123D; split out round m605B)

Proof-only. The relation `Value.VGE_m123D` and its two stored-type helpers, moved verbatim (names,
namespaces and statements kept) from `Environment/HidingShapesVGE123.lean` (round m605B,
`reports/bc3-wB-m605.md`) so that the post-phase walk's FF-NORM step kind
(`Env.PostWalkStepFF_m605B`, `Cleanup/PostWalkFFDef605.lean`, below `Cleanup/PostWalk.lean`) can state
its fields' relation. Its lemmas stay in `Environment/HidingShapesVGE123.lean` and above.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (round m123D): a stored future / promise sequence `τs` extended by at most one view
    that is a BC shared-loan erasure (at some index) of the latest one. -/
def StoredErase_m123D (D : BC.DeclCtx) (Γ : BC.LftCtx) (τ₀ : BC.Ty) (τs τs' : List BC.Ty) :
    Prop :=
  τs' = τs ∨ ∃ τ' X, τs' = τs ++ [τ'] ∧ BC.SnapErasure D Γ X (latestFuture τ₀ τs) τ'

/-- Proof-only (round m123D): a stored single view moved to a BC shared-loan erasure of it (at
    some index). -/
def TyErase_m123D (D : BC.DeclCtx) (Γ : BC.LftCtx) (τ τ' : BC.Ty) : Prop :=
  ∃ X, BC.SnapErasure D Γ X τ τ'

/-- Proof-only (round m123D): **the value-level guided erasure** `Γ, A ⊢ v ⇝ v'` (see the module
    docstring). Each constructor is one LLBCα subtyping rule instance at the index `A`; the side
    premises of the rule are carried. -/
inductive Value.VGE_m123D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    BC.LftSet → Value → Value → Prop where
  | refl {A : BC.LftSet} {v : Value} : Value.VGE_m123D D Δ Γ A v v
  /-- A hide: Subtype-SharedLoan with `vis = true`, `vis' = false`. -/
  | hide {A : BC.LftSet} {ℓ : LoanId} {δ : Option Lifetime} {w w' : Value} :
      (∃ γ ∈ A, BC.LftLe Γ δ γ ∧ ¬ BC.LftDead Γ γ) →
      Value.VGE_m123D D Δ Γ A w w' →
      Value.VGE_m123D D Δ Γ A (.shrLoan true ℓ δ w) (.shrLoan false ℓ δ w')
  /-- Subtype-SharedLoan, visibility kept. -/
  | shrLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {δ : Option Lifetime} {w w' : Value} :
      (vis = false → BC.LftDead Γ δ ∨ ∃ γ ∈ A, BC.LftLe Γ δ γ) →
      Value.VGE_m123D D Δ Γ (if vis then insert δ A else A) w w' →
      Value.VGE_m123D D Δ Γ A (.shrLoan vis ℓ δ w) (.shrLoan vis ℓ δ w')
  | box {A : BC.LftSet} {w w' : Value} :
      Value.VGE_m123D D Δ Γ A w w' → Value.VGE_m123D D Δ Γ A (.box w) (.box w')
  | fakeMutLoan {A : BC.LftSet} {α : Option Lifetime} {w w' : Value} :
      Value.VGE_m123D D Δ Γ A w w' →
      Value.VGE_m123D D Δ Γ A (.fakeMutLoan α w) (.fakeMutLoan α w')
  | tuple {A : BC.LftSet} {vs vs' : List Value} (hlen : vs.length = vs'.length) :
      (∀ i (hi : i < vs.length), Value.VGE_m123D D Δ Γ A vs[i] vs'[i]) →
      Value.VGE_m123D D Δ Γ A (.tuple vs) (.tuple vs')
  /-- Subtype-MutableBorrow, header kept, content rewritten at the filtered index. -/
  | mutBorrow {A : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w w' : Value} :
      Value.VGE_m123D D Δ Γ (BC.LftSet.filterLe Γ (some α₀) A) w w' →
      Value.VGE_m123D D Δ Γ A (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')
  /-- Subtype-MutableLoan: the stored future sequence extended. -/
  | mutLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
      {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      (vis = false → BC.LftDead Γ (some α)) →
      Value.VGE_m123D D Δ Γ A (.mutLoan vis ℓ α₀ α τ_f τs) (.mutLoan vis ℓ α₀ α τ_f τs')
  /-- Subtype-CyclicMutableLoan: the stored future sequence extended. -/
  | cyclicMutLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Ty} {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      (vis = false → BC.LftDead Γ α) →
      Value.VGE_m123D D Δ Γ A (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
        (.cyclicMutLoan vis ℓ Α_c α τ_f τs')
  /-- Subtype-VirtualMutableLoan: the stored future sequence extended, the content kept (so no
      content is released). -/
  | virtualMutLoan {A : BC.LftSet} {α₀ α : Lifetime} {w : Value} {τ_f : BC.Ty}
      {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      BC.Subtype D Δ.toBC (Γ.killOpt (some α₀)) A w.toBC τ_f →
      Forgettable D Δ Γ A true w →
      Value.VGE_m123D D Δ Γ A (.virtualMutLoan α₀ α w τ_f τs) (.virtualMutLoan α₀ α w τ_f τs')
  /-- Subtype-DeadMutableBorrow: the stored current view moved. -/
  | deadMutBorrow {A : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_c' : BC.Ty}
      {v? : Option Value} :
      TyErase_m123D D Γ τ_c τ_c' → BC.Subtype D Δ.toBC Γ ∅ τ_c τ_c' →
      Value.VGE_m123D D Δ Γ A (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?)
        (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c' v?)
  /-- Subtype-CyclicMutableBorrow: the stored current view moved. -/
  | cyclicMutBorrow {A : BC.LftSet} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_c' : BC.Ty} {w : Value} :
      TyErase_m123D D Γ τ_c τ_c' → BC.Subtype D Δ.toBC Γ ∅ τ_c τ_c' →
      Value.VGE_m123D D Δ Γ A (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w)
        (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c' w)
  /-- Subtype-PinnedMutableBorrow: the stored current view moved. -/
  | pinnedMutBorrow {A : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c τ_c' : BC.Ty} {w : Value} :
      TyErase_m123D D Γ τ_c τ_c' → BC.Subtype D Δ.toBC Γ ∅ τ_c τ_c' →
      Value.VGE_m123D D Δ Γ A (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c w)
        (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c' w)
  /-- Subtype-ReservedBorrow: the stored promise sequence extended. -/
  | resBorrow {A : BC.LftSet} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty} {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_p τs τs' →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) A) τ_p τs' →
      (res = false → BC.LftDead Γ (some α)) →
      Value.VGE_m123D D Δ Γ A (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
        (.resBorrow res ℓ α₀ α τ_p τs' β₀ β τ_f_0 τ_f)
  /-- Subtype-CyclicReservedBorrow: the stored promise sequence extended. -/
  | cyclicResBorrow {A : BC.LftSet} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty} {τs τs' : List BC.Ty} :
      StoredErase_m123D D Γ τ_p τs τs' →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) A) τ_p τs' →
      Value.VGE_m123D D Δ Γ A (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
        (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs')
  /-- Subtype-ActivatedReservedBorrow: the stored promise moved, the borrow kept. -/
  | activatedResBorrow {A : BC.LftSet} {α β : Option Lifetime} {τ_p τ_p' τ_f : BC.Ty}
      {w : Value} :
      TyErase_m123D D Γ τ_p τ_p' →
      BC.Subtype D Δ.toBC Γ A (.resBorrow α τ_p β τ_f) (.resBorrow α τ_p' β τ_f) →
      BC.Subtype D Δ.toBC Γ A w.toBC (.mutBorrow β τ_f τ_p') →
      Value.VGE_m123D D Δ Γ A (.activatedResBorrow α τ_p β τ_f w)
        (.activatedResBorrow α τ_p' β τ_f w)
  /-- Subtype-ReservedLoan, reservation kept: the content rewritten at the filtered index and
      the stored future sequence extended. -/
  | resLoan {A : BC.LftSet} {res : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {w w' : Value} {vis : Bool}
      {τs τs' : List BC.Ty} :
      Value.VGE_m123D D Δ Γ (BC.LftSet.filterLe Γ (some α₀) A) w w' →
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      (res = false → BC.LftDead Γ α) →
      (res = false → Forgettable D Δ Γ ∅ true w') →
      (res = false → BC.Subtype D Δ.toBC Γ ∅ w'.toBC τ_p) →
      (vis = false → BC.LftDead Γ β) →
      Value.VGE_m123D D Δ Γ A (.resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs)
        (.resLoan res ℓ α₀ α τ_p w' vis β₀ β τ_f τs')
  /-- Subtype-CyclicReservedLoan: the stored future sequence extended. -/
  | cyclicResLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f : BC.Ty} {τs τs' : List BC.Ty} {w : Value} :
      StoredErase_m123D D Γ τ_f τs τs' → subtypeSequence D Δ Γ A τ_f τs' →
      (vis = false → BC.LftDead Γ (some β)) →
      Value.VGE_m123D D Δ Γ A (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w)
        (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs' w)
  /-- Subtype-ActivatedReservedLoan: the stored current and future views moved, the loan
      kept. -/
  | activatedResLoan {A : BC.LftSet} {α β : Option Lifetime} {τ_p τ_c τ_c' τ_f τ_f' : BC.Ty}
      {w : Value} :
      TyErase_m123D D Γ τ_c τ_c' → TyErase_m123D D Γ τ_f τ_f' →
      BC.Subtype D Δ.toBC Γ A (.resLoan α τ_p τ_c β τ_f) (.resLoan α τ_p τ_c' β τ_f') →
      BC.LftDead Γ α →
      BC.Subtype D Δ.toBC Γ A w.toBC (.mutLoan β τ_f') →
      Value.VGE_m123D D Δ Γ A (.activatedResLoan α τ_p τ_c β τ_f w)
        (.activatedResLoan α τ_p τ_c' β τ_f' w)
  /-- Subtype-If-Then-Else: the active branch rewritten, the inactive (stored) one moved. -/
  | ifThenElse {A : BC.LftSet} {s : SymbolicId} {b : Bool} {w w' : Value} {τ_i_0 τ τ' : BC.Ty} :
      Value.VGE_m123D D Δ Γ A w w' → TyErase_m123D D Γ τ τ' → BC.Subtype D Δ.toBC Γ A τ τ' →
      Value.VGE_m123D D Δ Γ A (.ifThenElse s b w τ_i_0 τ) (.ifThenElse s b w' τ_i_0 τ')
  /-- Subtype-Adt between constructor values: the fields rewritten (no anchor, no flag on the
      target, as the rule asks of a constructor value). -/
  | cons {A : BC.LftSet} {T : String} {n : Nat} {τs : List BC.Ty} {vs vs' : List Value}
      {ζ : Option Lifetime} {φ : Bool} (hlen : vs.length = vs'.length) :
      (∀ k (hk : k < vs.length), Value.VGE_m123D D Δ Γ A vs[k] vs'[k]) →
      Value.VGE_m123D D Δ Γ A (.adt T n true none τs vs [] ζ φ)
        (.adt T n true none τs vs' [] none false)
  /-- **The in-place unfold**: Subtype-Adt from a folded value with no hidden lifetime to a
      constructor value, the fields rewritten. -/
  | unfold {A : BC.LftSet} {T : String} {n : Nat} {h : AdtHeader} {τs : List BC.Ty}
      {vs vs' : List Value} {ζ : Option Lifetime} {φ : Bool} (hlen : vs.length = vs'.length) :
      (∃ T_d, D.HasTypeDecl T T_d ∧ T_d.ctorExists n = []) →
      (∀ k (hk : k < vs.length), Value.VGE_m123D D Δ Γ A vs[k] vs'[k]) →
      /- round m126D: the unfolded view is below the folded one at `∅` (the realization's
         fields are below the declared field types; without this an unfold may leave a field
         whose view is typed only at the index, `Tests/M126DRiderCrateScratch.lean`) -/
      BC.Subtype D Δ.toBC Γ ∅ (Value.adt T n true none τs vs' [] none false).toBC
        (Value.adt T n false (some h) τs vs [] ζ φ).toBC →
      Value.VGE_m123D D Δ Γ A (.adt T n false (some h) τs vs [] ζ φ)
        (.adt T n true none τs vs' [] none false)
  /-- Subtype-Variants (round m637A): the fields of the actual constructor rewritten, the other
      variants (stored views) moved to an erased view, below them at the index. The declaration
      premises of the rule (arity of the type arguments and of the other variants, the actual
      constructor out of the other variants) are carried. -/
  | variants {A : BC.LftSet} {T : String} {n : Nat} {τs : List BC.Ty} {vs vs' : List Value}
      {V V' : List (Option (List BC.Ty))} (hlen : vs.length = vs'.length) :
      (∀ k (hk : k < vs.length), Value.VGE_m123D D Δ Γ A vs[k] vs'[k]) →
      TyErase_m123D D Γ (.variants T τs V) (.variants T τs V') →
      (∀ m μs μs', BC.Variants.lookup V m = some μs → BC.Variants.lookup V' m = some μs' →
        ∀ l (hl : l < μs.length) (hl' : l < μs'.length), BC.Subtype D Δ.toBC Γ A μs[l] μs'[l]) →
      (BC.Variants.lookup V n = none ∧ ∃ T_d, D.HasTypeDecl T T_d ∧
        τs.length = T_d.typeVars.length ∧ V.length = T_d.constructors.length) →
      Value.VGE_m123D D Δ Γ A (.variants T n τs vs V) (.variants T n τs vs' V')

end BorrowCheck.LLBCA

end
