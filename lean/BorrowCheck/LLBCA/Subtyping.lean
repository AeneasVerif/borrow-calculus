module

public import Mathlib.Data.Finset.Basic
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

mutual
/-- `Γ ⊢ valid(v)` — every inspected lifetime is empty or live in `Γ`.
    Bottom and unfolded constructor layout annotations are ignored, as are the
    type arguments of sets of variants. -/
@[typst "jallvalid" [true, true]]
def Value.AllValidLifetimes (Γ : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.AllValidLifetimes Γ
  | .tuple vs => Values.AllValidLifetimes Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftValid Γ α ∧ τ_p_0.ValidLifetimes Γ ∧
      τ_p.ValidLifetimes Γ ∧ Value.AllValidLifetimes Γ v_cur
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      BC.LftValid Γ α ∧ τ_p_0.ValidLifetimes Γ ∧ τ_p.ValidLifetimes Γ ∧
      τ_c_0.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      BC.LftValid Γ α ∧ τ_p_0.ValidLifetimes Γ ∧ τ_p.ValidLifetimes Γ ∧
      τ_c_0.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ ∧ Value.AllValidLifetimes Γ v
  | .virtualMutLoan α₀ α v τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      Value.AllValidLifetimes Γ v ∧
      τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .cyclicMutLoan _ _ Α_c α τ_f τs =>
      BC.LftValid Γ α ∧ (∀ γ ∈ Α_c, BC.LftValid Γ γ) ∧
      τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .cyclicMutBorrow _ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_cur =>
      BC.LftValid Γ β ∧ (∀ γ ∈ Α_c, BC.LftValid Γ γ) ∧ τ_p_0.ValidLifetimes Γ ∧
      τ_p.ValidLifetimes Γ ∧ τ_c_0.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v_cur
  | .pinnedMutBorrow _ α₀ β τ_p_0 τ_p τ_c v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftValid Γ β ∧ τ_p_0.ValidLifetimes Γ ∧ τ_p.ValidLifetimes Γ ∧
      τ_c.ValidLifetimes Γ ∧ Value.AllValidLifetimes Γ v_cur
  | .fakeMutLoan α v =>
      BC.LftValid Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrLoan _ _ α v => BC.LftValid Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrBorrow _ α₀ τ₀ α τ =>
      BC.LftLive Γ α₀ ∧ τ₀.ValidLifetimes Γ ∧
      BC.LftValid Γ α ∧ τ.ValidLifetimes Γ
  | .deadShrBorrow α τ₀ τ none =>
      BC.LftValid Γ α ∧ τ₀.ValidLifetimes Γ ∧ τ.ValidLifetimes Γ
  | .deadShrBorrow α τ₀ τ (some v) =>
      BC.LftValid Γ α ∧ τ₀.ValidLifetimes Γ ∧ τ.ValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ BC.LftLive Γ β₀ ∧
        BC.LftValid Γ β ∧ τ_p.ValidLifetimes Γ ∧ τ_f_0.ValidLifetimes Γ ∧
        τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.LftValid Γ α ∧ BC.LftValid Γ β ∧ v_b.AllValidLifetimes Γ ∧
        τ_p.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      BC.LftLive Γ β₀ ∧ BC.LftValid Γ β ∧ (∀ γ ∈ Α_c, BC.LftValid Γ γ) ∧
        τ_f_0.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ ∧
        τ_p.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftValid Γ α ∧
        BC.LftLive Γ β₀ ∧ BC.LftValid Γ β ∧ v_c.AllValidLifetimes Γ ∧
        τ_p.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ ∧
        ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftValid Γ α ∧ BC.LftValid Γ β ∧ v_l.AllValidLifetimes Γ ∧
        τ_p.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ ∧ τ_f.ValidLifetimes Γ
  | .cyclicResLoan _ _ Α_c β₀ β τ_f τs v_c =>
      BC.LftLive Γ β₀ ∧ BC.LftLive Γ β ∧ (∀ γ ∈ Α_c, BC.LftValid Γ γ) ∧ v_c.AllValidLifetimes Γ ∧
        τ_f.ValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.ValidLifetimes Γ
  | .box v => Value.AllValidLifetimes Γ v
  | .adt _ _ _ none _ vs _ ζ _ => BC.LftValid Γ ζ ∧ Values.AllValidLifetimes Γ vs
  | .adt _ _ _ (some (αs, θ₀)) τs vs _ ζ _ =>
      (∀ α ∈ αs, BC.LftValid Γ α) ∧
      (∀ τ ∈ τs, τ.ValidLifetimes Γ) ∧ θ₀.ValidLifetimes Γ ∧
      BC.LftValid Γ ζ ∧ Values.AllValidLifetimes Γ vs
  | .variants T _ τs vs V =>
      Values.AllValidLifetimes Γ vs ∧ (BC.Ty.variants T τs V).ValidLifetimes Γ
  | .bot none _ => True
  | .bot (some v) _ => Value.AllValidLifetimes Γ v
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      (∀ τ ∈ τs, τ.ValidLifetimes Γ) ∧ τ_fn.ValidLifetimes Γ ∧
        τ_fn_0.ValidLifetimes Γ
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.AllValidLifetimes Γ ∧ τ_i_0.ValidLifetimes Γ ∧ τ.ValidLifetimes Γ

def Values.AllValidLifetimes (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs =>
      Value.AllValidLifetimes Γ v ∧ Values.AllValidLifetimes Γ vs
end

/-- The stored future views form a chain of ordinary BC subtypes. -/
@[typst "psubtype_sequence" [true, true, true, true, true, true] false]
def subtypeSequence (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet) :
    BC.Ty → List BC.Ty → Prop
  | _, [] => True
  | τ, τ' :: τ_seq =>
      BC.Subtype D Δ.toBC Γ Α τ τ' ∧ subtypeSequence D Δ Γ Α τ' τ_seq

/-- Shared subtyping from an LLBC^α value to a BC type, `Γ ⊢ v ≤ˢ τ`. This judgement is
    fully environment-free: live mutable/shared borrows use their stored initial
    lifetime/type views, and dead and cyclic mutable/shared borrows their retained lifetime
    and pinned initial type views, so no rule looks up a matching loan. -/
@[rules "Shared subtyping from LLBCα values to BC types", "SharedSubtype",
  typst "jshared_type" [true, true, true, true, true]]
inductive SharedSubtypeVT : BC.DeclCtx → TyVarCtx → LftCtx → Value → BC.Ty → Prop where
  /-- SharedSubtype-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {transparent : Bool} {lit : BC.Literal.Val} {τ_lit : BC.Literal.Ty},
      v = .lit none ⟨transparent, lit⟩ →
      τ = .lit τ_lit →
      BC.SharedSubtype D Δ.toBC Γ (.lit (.val lit)) (.lit τ_lit) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {name : String} {v_inner : Value},
      v = .var name v_inner →
      τ = .var name →
      Δ.Contains name →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ'_c : BC.Ty} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      BC.SharedSubtype D Δ.toBC Γ τ'_p τ_p_0 →
      SharedSubtypeVT D Δ Γ v_c τ'_c →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Ty} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ'_p τ_p_0 →
      BC.SharedSubtype D Δ.toBC Γ τ_c_0 τ'_c →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-PinnedMutableBorrow -/
  | pinnedMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c τ'_p τ'_c : BC.Ty} {v_c : Value},
      v = .pinnedMutBorrow ℓ α₀ α τ_p_0 τ_p τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      BC.SharedSubtype D Δ.toBC Γ τ'_p τ_p_0 →
      SharedSubtypeVT D Δ Γ v_c τ'_c →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Ty}
      {v? : Option Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ'_p τ_p_0 →
      BC.SharedSubtype D Δ.toBC Γ τ_c_0 τ'_c →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-SharedBorrow (uses the borrow's stored initial view `τ₀`, not a
      loan lookup). -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α : Option Lifetime} {β : Option Lifetime} {τ_b τ' : BC.Ty},
      v = .shrBorrow ℓ α₀ τ₀ α τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ (some α₀) β →
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {α : Option Lifetime} {β : Option Lifetime} {τ₀ τ_b τ' : BC.Ty} {v? : Option Value},
      v = .deadShrBorrow α τ₀ τ_b v? →
      τ = .shrBorrow β τ' →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Ty} {τ_seq : List BC.Ty},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value}
      {τ_f τ_view : BC.Ty} {τ_seq : List BC.Ty},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Ty} {τ_seq : List BC.Ty},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      /- Unlike `SharedSubtype-MutableLoan` there is no lower bound on `β`: that
         rule anchors at the loan's *initial* lifetime `α₀`, and a cyclic loan's
         `α₀` is the lifetime of a borrow that has already ended. A dead
         lifetime is below everything, so `α₀ ≤ β` would hold for every `β`.
         Anchoring at the *current* `α` instead would be unsound in the other
         direction: `Subtype-CyclicMutableLoan` raises it, which would shrink the
         admissible shared views. -/
      τ_view ∈ τ_f :: τ_seq →
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Ty},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVT D Δ Γ v_inner τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-VirtualMutableLoan-Skip -/
  | virtualMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {α₀ α : Lifetime} {v_inner : Value}
      {τ_f : BC.Ty} {τ_seq : List BC.Ty},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-FakeMutableLoan-Skip -/
  | fakeMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {α : Option Lifetime} {v_inner : Value},
      v = .fakeMutLoan α v_inner →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-SharedLoan (the lifetimes of the shared loans are unconstrained) -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
      {v_inner : Value}
      {τ' : BC.Ty},
      v = .shrLoan vis ℓ α v_inner →
      τ = .shrLoan β τ' →
      SharedSubtypeVT D Δ Γ v_inner τ' →
      SharedSubtypeVT D Δ Γ v τ
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Ty} {τs : List BC.Ty}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      LftLe Γ (some α₀) α' → LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs → BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f_0 →
      BC.SharedSubtype D Δ.toBC Γ (.resBorrow α' τ_view β' τ'_f) τ →
      SharedSubtypeVT D Δ Γ v τ
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Ty}
      {τs : List BC.Ty} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {β' : Option Lifetime},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β' τ'_f τ'_c →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f_0 →
      BC.SharedSubtype D Δ.toBC Γ τ_view τ'_c →
      SharedSubtypeVT D Δ Γ v τ
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_b : Value} {τ τ_p τ'_p τ_f τ'_f : BC.Ty}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      τ = .resBorrow α' τ'_p β' τ'_f →
      SharedSubtypeVT D Δ Γ v_b (.mutBorrow β' τ'_f τ'_p) →
      SharedSubtypeVT D Δ Γ v τ
  | activatedResBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_b : Value} {τ τ_p τ_f : BC.Ty} {α β : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      SharedSubtypeVT D Δ Γ v_b τ → SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ τ_p τ_f : BC.Ty} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      SharedSubtypeVT D Δ Γ v (.mutBorrow β τ_f τ_p) →
      SharedSubtypeVT D Δ Γ v τ
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v_c : Value}
      {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Ty} {τs : List BC.Ty}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      LftGe Γ (some α₀) α' → LftLe Γ (some β₀) β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVT D Δ Γ v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      BC.SharedSubtype D Δ.toBC Γ (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      SharedSubtypeVT D Δ Γ v τ
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_c : Value} {τ τ_f τ_view : BC.Ty} {τs : List BC.Ty}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      LftLe Γ (some β₀) β' → τ_view ∈ τ_f :: τs →
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β' τ_view) τ →
      SharedSubtypeVT D Δ Γ v τ
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_l : Value} {τ τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Ty}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      τ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftDead Γ α' →
      BC.Compat D τ_p τ'_p →
      BC.SharedSubtype D Δ.toBC Γ τ_c τ'_c →
      SharedSubtypeVT D Δ Γ v_l (.mutLoan β' τ'_f) →
      SharedSubtypeVT D Δ Γ v τ
  | activatedResLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_l : Value} {τ τ_p τ_c τ_f : BC.Ty} {α β : Option Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      SharedSubtypeVT D Δ Γ v_l τ → SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ τ_p τ_c τ_f : BC.Ty} {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      SharedSubtypeVT D Δ Γ v (.mutLoan β τ_f) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {v_inner : Value} {τ' : BC.Ty},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVT D Δ Γ v_inner τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {vs : List Value} {τs : List BC.Ty},
      v = .tuple vs →
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length),
        SharedSubtypeVT D Δ Γ vs[i] τs[i]) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-FnPtr: the pinned initial visible type `τ_fn,0` of the
      pointer, which subtyping does not change, is compared with the BC shared
      subtyping judgement. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ' : BC.Ty}
      {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
      {n : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Ty} {τ'_out : BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      τ' = .fnPtr n C' τs' τ'_out →
      BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ' →
      SharedSubtypeVT D Δ Γ v τ'
  /-- SharedSubtype-Bot-Bot -/
  | botBot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {v_inner : Option Value} {τ₀ τ_b : BC.Ty},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat D τ₀ τ_b →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Bot-Enter -/
  | botEnter : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {v_inner : Value} {τ₀ : BC.Ty},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-DeadMutableBorrow-Enter -/
  | deadMutBorrowEnter : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Ty} {v_inner : Value} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v_inner) →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-DeadSharedBorrow-Enter -/
  | deadShrBorrowEnter : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Ty} {v_inner : Value} {α : Option Lifetime} {τ₀ τ_b : BC.Ty},
      v = .deadShrBorrow α τ₀ τ_b (some v_inner) →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Ty} {α : Option Lifetime} {τ_p τ_c : BC.Ty},
      τ = .mutBorrow α τ_p τ_c →
      BC.LftDead Γ α →
      CompatType D v (.mutBorrow α τ_p τ_c) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Ty} {α : Option Lifetime} {τ_b : BC.Ty},
      τ = .shrBorrow α τ_b →
      BC.LftDead Γ α →
      CompatType D v (.shrBorrow α τ_b) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {τ_b : BC.Ty},
      τ = .bot τ_b →
      CompatType D v τ_b →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-SharedLoan-Left -/
  | shrLoanLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value},
      v = .shrLoan vis ℓ α v_inner →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {α : Option Lifetime} {τ' : BC.Ty},
      τ = .mutLoan α τ' →
      SharedSubtypeVT D Δ (Γ.killOpt α) v τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-SharedLoan-Right (no dead premise) -/
  | shrLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {α : Option Lifetime} {τ' : BC.Ty},
      τ = .shrLoan α τ' →
      SharedSubtypeVT D Δ Γ v τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Adt: every field value must be below the declared field
      type instantiated at the *target* arguments, and the two argument vectors
      must be compatible.

      The compatibility premise replaces a subtyping header: it is exactly
      "the arguments have the same shape" (`BC.Compat_iff_shape`), which is what
      `CompatType` at an ADT target demands, yet being symmetric it survives
      `Subtype-Adt` moving the value's arguments -- an ordering premise does
      not. Without it the rule is vacuous at a nullary constructor, which has
      no field for *every* instantiation. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Ty} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {cons : Bool}
      {αs? : Option AdtHeader} {τs : List BC.Ty}
      {αs' : List (Option Lifetime)} {τs' : List BC.Ty} {σ : BC.Subst}
      {vs : List Value} {φ : Bool},
      v = .adt T n cons αs? τs vs [] none φ →
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      T_d.ctorExists n = [] →
      σ = T_d.substParams αs' τs' →
      (hlen : vs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < vs.length),
        SharedSubtypeVT D Δ Γ vs[k] (BC.Ty.subst σ (T_d.ctor n).fields[k])) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Folded: a folded value with hidden lifetimes or a fold anchor is seen
      through its pinned initial header `θ₀`. -/
  | folded : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ' θ₀ : BC.Ty} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {τs : List BC.Ty}
      {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool},
      v = .adt T n false (some (αs, θ₀)) τs υs ηs ζ φ →
      (ηs ≠ [] ∨ ζ ≠ none) →
      BC.SharedSubtype D Δ.toBC Γ θ₀ τ' →
      SharedSubtypeVT D Δ Γ v τ'
  /-- SharedSubtype-Cons: as for `SharedSubtype-Adt`, the two argument vectors are
      related by compatibility rather than by shared subtyping. Everything that
      consumes this premise needs only compatibility out of it, and being
      symmetric it survives `Subtype-Adt` moving the value's arguments -- which
      an ordering premise does not. -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Ty} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option AdtHeader} {τs τs' : List BC.Ty}
      {vs : List Value} {μs : List BC.Ty} {φ : Bool},
      v = .adt T n cons αs? τs vs [] none φ →
      τ = .cons T n τs' μs →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ Γ vs[k] μs[k]) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Variants: the actual constructor is in the set, with
      shared supertypes of its fields; the other variants of the set need only
      have the declared layout, as the new variants of BC's `Subtype-Variants`
      (the other variants `V` of the value are not looked at). The bounds `hl'`
      are Lean-only: they follow from the preceding length premise. -/
  | variants : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {T : String} {T_d : BC.TypeDecl} {n : Nat} {τs τs' : List BC.Ty} {vs : List Value}
      {V V' : List (Option (List BC.Ty))} {μs : List BC.Ty} {σ : BC.Subst},
      v = .variants T n τs vs V →
      τ = .variants T τs' V' →
      D.HasTypeDecl T T_d →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      V'.length = T_d.constructors.length →
      BC.Variants.lookup V' n = some μs →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ Γ vs[k] μs[k]) →
      σ = T_d.substParams T_d.emptyLftArgs τs' →
      (∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
        μs'.length = (T_d.ctor m).fields.length) →
      (∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
        ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
          BC.Compat D (BC.Ty.subst σ (T_d.ctor m).fields[l]) μs'[l]) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Cons-Variants: as `SharedSubtype-Variants`, for an ADT
      value. The bounds `hl'` are Lean-only. -/
  | consVariants : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons : Bool}
      {αs? : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value}
      {V' : List (Option (List BC.Ty))} {μs : List BC.Ty} {σ : BC.Subst} {φ : Bool},
      v = .adt T n cons αs? τs vs [] none φ →
      τ = .variants T τs' V' →
      D.HasTypeDecl T T_d →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      V'.length = T_d.constructors.length →
      BC.Variants.lookup V' n = some μs →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ Γ vs[k] μs[k]) →
      σ = T_d.substParams T_d.emptyLftArgs τs' →
      (∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
        μs'.length = (T_d.ctor m).fields.length) →
      (∀ m μs', m ≠ n ∧ BC.Variants.lookup V' m = some μs' →
        ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
          BC.Compat D (BC.Ty.subst σ (T_d.ctor m).fields[l]) μs'[l]) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Variants-Adt: as `SharedSubtype-Adt`, for a set of variants
      (only its actual constructor is looked at). -/
  | variantsAdt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Ty}
      {T : String} {T_d : BC.TypeDecl} {n : Nat} {τs : List BC.Ty}
      {V : List (Option (List BC.Ty))}
      {αs' : List (Option Lifetime)} {τs' : List BC.Ty} {σ : BC.Subst}
      {vs : List Value},
      v = .variants T n τs vs V →
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      T_d.ctorExists n = [] →
      σ = T_d.substParams αs' τs' →
      (hlen : vs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < vs.length),
        SharedSubtypeVT D Δ Γ vs[k] (BC.Ty.subst σ (T_d.ctor n).fields[k])) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Variants-Cons: as `SharedSubtype-Cons`, for a set of variants
      whose actual constructor is the constructor of the target. -/
  | variantsCons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Ty} {T : String} {n : Nat} {τs τs' : List BC.Ty}
      {V : List (Option (List BC.Ty))} {vs : List Value} {μs : List BC.Ty},
      v = .variants T n τs vs V →
      τ = .cons T n τs' μs →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ Γ vs[k] μs[k]) →
      SharedSubtypeVT D Δ Γ v τ
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ : BC.Ty} {s : SymbolicId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .lit τ_lit →
      SharedSubtypeVT D Δ Γ (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVT D Δ Γ v τ
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ : BC.Ty} {s : SymbolicId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .symbolic s τ_lit →
      SharedSubtypeVT D Δ Γ (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVT D Δ Γ v τ
  | ifThenElseTrue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Ty} {s : SymbolicId},
      source = .ifThenElse s true v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      SharedSubtypeVT D Δ Γ v τ'₀ →
      BC.SharedSubtype D Δ.toBC Γ τ_i_0 τ'₁ →
      SharedSubtypeVT D Δ Γ source target
  | ifThenElseFalse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Ty} {s : SymbolicId},
      source = .ifThenElse s false v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      BC.SharedSubtype D Δ.toBC Γ τ_i_0 τ'₀ →
      SharedSubtypeVT D Δ Γ v τ'₁ →
      SharedSubtypeVT D Δ Γ source target

/-- Loan set used at step `i` of `subtypedValSequence`.
    This explicit form lets the mutually inductive subtyping rule state the
    same accumulating-freshness condition without a forward reference. -/
def accumulatedLoanSet (Λ : Finset LoanId) (vs : List Value)
    (i : Nat) : Finset LoanId :=
  (vs.take i).foldl (fun loans v => loans ∪ v.loanSet) Λ

/-- Forgettability of an LLBC^α value, `Γ, Α ⊢_inside v ≤ ⊥`. The structural judgement
    follows BC forgettability: `inside` records whether the current position is inside a
    mutable borrow, and `Α` is the same set of enclosing target-side shared-loan lifetimes
    that subtyping carries. It has no environment parameter and performs no loan lookup.

    Note that at `inside = true` the index is inert: `Forgettable-SharedLoan`'s first
    disjunct always fires, so `Forgettable Α true v ↔ Forgettable ∅ true v`. The rules
    where the choice of index is load-bearing are the `inside = false` ones. -/
@[rules "LLBCα forgettability rules", "Forgettable", typst "jforgetv" [true, true, true, true, true]]
inductive Forgettable :
    BC.DeclCtx → TyVarCtx → LftCtx → BC.LftSet → Bool → Value → Prop where
  /-- Forgettable-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {inside : Bool} {v v_inner : Value} {name : String},
      v = .var name v_inner →
      TyVarForget Δ name →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {q : Option (SymbolicId × Bool)} {lv : Literal},
      v = .lit q lv →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value},
      v = .deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c v? →
      BC.Subtype D Δ.toBC (Γ.killOpt β) ∅ τ_c τ_p →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τ_seq : List BC.Ty},
      v = .mutLoan vis ℓ β₀ β τ_f τ_seq →
      BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_f : BC.Ty} {τ_seq : List BC.Ty},
      v = .cyclicMutLoan vis ℓ Α_c β τ_f τ_seq →
      BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan β (latestFuture τ_f τ_seq)) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-CyclicMutableBorrow: a cyclic mutable borrow is a dead borrow,
      so this matches `Forgettable-MutableBorrow` at the empty
      lifetime, with the stored current type `τ_c` in the subtyping premise. -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      BC.Subtype D Δ.toBC Γ ∅ τ_c τ_p →
      Forgettable D Δ Γ (BC.LftSet.filterLe Γ α Α) true v_c →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-PinnedMutableBorrow: `Forgettable-MutableBorrow` at the (dead) current
      view `β`, with the stored current type `τ_c` in the subtyping premise. -/
  | pinnedMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      BC.Subtype D Δ.toBC (Γ.killOpt β) ∅ τ_c τ_p →
      Forgettable D Δ Γ (BC.LftSet.filterLe Γ β Α) true v_c →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_inner : Value} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τ_seq : List BC.Ty},
      v = .virtualMutLoan β₀ β v_inner τ_f τ_seq →
      BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      Forgettable D Δ Γ Α inside v_inner →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-FakeMutableLoan -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_inner : Value} {β : Option Lifetime},
      v = .fakeMutLoan β v_inner →
      (inside = true ∨ LftDead Γ β) →
      Forgettable D Δ Γ Α inside v_inner →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-SharedLoan.

      Only a *visible* shared loan carries the loan obligation: BC does not see a
      hidden one at all (`ToBc-SharedLoan-Hidden`), so forgetting it is exactly
      forgetting its content. -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_inner : Value} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime},
      v = .shrLoan vis ℓ β v_inner →
      (vis = true → inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) →
      Forgettable D Δ Γ (if vis = true then insert β Α else Α) inside v_inner →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {ℓ : LoanId} {β₀ : Lifetime} {τ₀ : BC.Ty}
      {β : Option Lifetime} {τ : BC.Ty},
      v = .shrBorrow ℓ β₀ τ₀ β τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ₀ τ : BC.Ty} {v? : Option Value},
      v = .deadShrBorrow β τ₀ τ v? →
      Forgettable D Δ Γ Α inside v
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside res : Bool} {v : Value} {ℓ : LoanId}
      {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) →
      Forgettable D Δ Γ Α inside v
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      BC.Forgettable D Δ.toBC Γ Α inside (.resBorrow α τ_p β τ_f) →
      Forgettable D Δ Γ Α inside v_b →
      Forgettable D Δ Γ Α inside v
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) →
      Forgettable D Δ Γ Α inside v
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v v_c : Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Ty} {τs : List BC.Ty},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ v_c.toBC τ_p →
      Forgettable D Δ Γ (BC.LftSet.filterLe Γ α Α) true v_c →
      BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan β (latestFuture τ_f τs)) →
      Forgettable D Δ Γ Α inside v
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ τ_c τ_p →
      Forgettable D Δ Γ Α inside v_l →
      Forgettable D Δ Γ Α inside v
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v v_c : Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty}
      {τs : List BC.Ty},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan (some β) (latestFuture τ_f τs)) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_inner : Value},
      v = .box v_inner →
      Forgettable D Δ Γ Α true v_inner →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Bottom -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {v_inner : Option Value} {τ : BC.Ty},
      v = .bot v_inner τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-FnPtr -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {f : String} {τs : List BC.Ty}
      {τ_fn τ_fn_0 : BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ i (hi : i < vs.length),
        Forgettable D Δ Γ Α inside vs[i]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-MutableBorrow: the structural counterpart of the canonical BC rule. -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty},
      v = .mutBorrow ℓ β₀ β τ_p_0 τ_p v_c →
      BC.Subtype D Δ.toBC (Γ.killOpt β) ∅ v_c.toBC τ_p →
      Forgettable D Δ Γ (BC.LftSet.filterLe Γ β Α) true v_c →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Adt -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {cons : Bool}
      {αs? : Option AdtHeader} {τs : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {Γ_h : LftCtx},
      v = .adt T n cons αs? τs vs ηs ζ φ →
      D.HasTypeDecl T T_d →
      /- The type arguments carry the declared arity, the value names its
         constructor, and the fields have the declared layout -- the same facts
         `Value.WellFormed` records for an ADT value. Whichever of
         `BC.Forgettable-Adt` and `BC.Forgettable-Cons` the converted value
         meets, these are the premises it needs. -/
      (cons = true ↔ αs? = none) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (hn : n < T_d.constructors.length) →
      (hlenvs : vs.length = (T_d.ctor n).fields.length) →
      -- guarded to match `Value.toBC` exactly: since the value names its
      -- constructor it converts to `BC.Ty.cons` precisely when it is seen as
      -- a constructor application, in which case `BC.Forgettable-Cons` applies
      -- and its remaining premises are the ones above; otherwise it converts to
      -- the folded `BC.Ty.adt` and must satisfy `BC.Forgettable-Adt` outright,
      -- unless it was folded by `Reorg-Forget-MutableBorrow` (`φ`)
      (cons = false ∧ φ = false →
        ∃ αs θ₀, αs? = some (αs, θ₀) ∧ T_d.lifetimes.length = αs.length ∧
          BC.Forgettable D Δ.toBC Γ Α inside (.adt T (αs.map BC.LftVar.ofOpt) τs)) →
      Γ_h = Γ.extend ηs
        (ζ.toList.flatMap fun ζ => ηs.map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) →
      (∀ k (hk : k < vs.length), Forgettable D Δ Γ_h Α inside vs[k]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Variants: the fields of the actual constructor are
      forgettable, and so is the set `T⟨τs⟩.V` of the other variants in BC. -/
  | variants : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {inside : Bool} {v : Value} {T : String} {n : Nat} {τs : List BC.Ty}
      {vs : List Value} {V : List (Option (List BC.Ty))},
      v = .variants T n τs vs V →
      (∀ k (hk : k < vs.length), Forgettable D Δ Γ Α inside vs[k]) →
      BC.Forgettable D Δ.toBC Γ Α inside (.variants T τs V) →
      Forgettable D Δ Γ Α inside v
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {inside : Bool} {source v : Value} {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty},
      source = .ifThenElse s b v τ_i_0 τ →
      Forgettable D Δ Γ Α inside v →
      BC.Forgettable D Δ.toBC Γ Α inside τ →
      Forgettable D Δ Γ Α inside source

mutual

/-- Explicit subtyping/retargeting between LLBC^α values, `Γ, Α, Λ ⊢ v ≤ v'`. This judgement
    is environment-free apart from the lifetime context `Γ`, the set `Α` of lifetimes of the
    enclosing *target*-side shared loans, and the set `Λ` of loan identifiers already in use;
    rules which introduce a shared loan require freshness with respect to both `Λ` and the
    source value. `Α` plays exactly the role it plays in `BC.Subtype`: it is what allows a
    shared loan to be hidden from the BC view. -/
@[rules "LLBCα subtyping rules", "Subtype", typst "jsubv" [true, true, true, true, true, true]]
inductive Subtype : BC.DeclCtx → TyVarCtx → LftCtx → BC.LftSet → Finset LoanId →
    Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value},
      v = v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Trans -/
  | transRule : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v₀ v₁ v₂ : Value},
      Subtype D Δ Γ Α Λ v₀ v₁ →
      Subtype D Δ Γ Α (Λ ∪ v₀.loanSet) v₁ v₂ →
      Subtype D Δ Γ Α Λ v₀ v₂
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {lit : BC.Literal.Val},
      v = .lit none ⟨true, lit⟩ →
      v' = .lit none ⟨false, lit⟩ →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ_p τ'_p : BC.Ty} {v_c v'_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      v' = .mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c →
      LftGe Γ α β →
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p →
      Subtype D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) (insert ℓ Λ) v_c v'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Ty} {v? : Option Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? →
      v' = .deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c v? →
      LftGe Γ α β →
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p →
      BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadMutableBorrow-Value: the retained value evolves as the value of a
      bottom does (`Subtype-Bot-Bot-Value`). -/
  | deadMutBorrowValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' v_inner w_inner : Value}
      {α β : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v_inner) →
      v' = .deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c (some w_inner) →
      LftGe Γ α β →
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p →
      BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c →
      Subtype D Δ Γ Α Λ v_inner w_inner →
      Forgettable D Δ Γ Α false w_inner →
      CompatType D w_inner (.mutBorrow β τ'_p τ'_c) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Ty} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      v' = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ'_p τ_c_0 τ'_c v_c →
      LftGe Γ α β →
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p →
      BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-PinnedMutableBorrow: BC's `Subtype-MutableBorrow` on the (dead) current view; the
      content is unchanged. -/
  | pinnedMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {ℓ : LoanId} {α₀ : Lifetime} {β β' : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ_c τ'_c : BC.Ty} {v_c : Value},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      v' = .pinnedMutBorrow ℓ α₀ β' τ_p_0 τ'_p τ'_c v_c →
      LftGe Γ β β' →
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p →
      BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α β : Option Lifetime} {τ τ' : BC.Ty},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ α₀ τ₀ β τ' →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ₀ τ τ' : BC.Ty} {v? : Option Value},
      v = .deadShrBorrow α τ₀ τ v? →
      v' = .deadShrBorrow β τ₀ τ' v? →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadSharedBorrow-Value: the retained value evolves as the value of a
      bottom does (`Subtype-Bot-Bot-Value`). -/
  | deadShrBorrowValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' v_inner w_inner : Value}
      {α β : Option Lifetime} {τ₀ τ τ' : BC.Ty},
      v = .deadShrBorrow α τ₀ τ (some v_inner) →
      v' = .deadShrBorrow β τ₀ τ' (some w_inner) →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ τ' →
      Subtype D Δ Γ Α Λ v_inner w_inner →
      Forgettable D Δ Γ Α false w_inner →
      CompatType D w_inner (.shrBorrow β τ') →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {vis vis' : Bool} {ℓ : LoanId} {α₀ α β : Lifetime}
      {τ_f : BC.Ty} {τ_seq τ'_seq : List BC.Ty},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      v' = .mutLoan vis' ℓ α₀ β τ_f τ'_seq →
      LftLe Γ (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      (vis' = false → LftDead Γ (some β)) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {vis vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
      {τ_f : BC.Ty} {τ_seq τ'_seq : List BC.Ty},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      v' = .cyclicMutLoan vis' ℓ Α_c β τ_f τ'_seq →
      LftLe Γ α β →
      List.IsPrefix τ_seq τ'_seq →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      (vis' = false → LftDead Γ β) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α₀ α β : Lifetime}
      {τ_f : BC.Ty} {τ_seq τ'_seq : List BC.Ty},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      v' = .virtualMutLoan α₀ β v'_inner τ_f τ'_seq →
      LftLe Γ (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      /- BC's counterpart `Subtype-MutableLoan-RightForget` keeps `Α`. -/
      BC.Subtype D Δ.toBC (Γ.killOpt (some α₀)) Α v'_inner.toBC τ_f →
      Forgettable D Δ Γ Α true v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α β : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      v' = .fakeMutLoan β v'_inner →
      LftLe Γ α β →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan-Dead-Left -/
  | virtualMutLoanDeadLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α₀ α : Lifetime}
      {τ_f : BC.Ty} {τ_s : List BC.Ty} (vl : List Value),
      v = .virtualMutLoan α₀ α v_inner τ_f τ_s →
      LftDead Γ (some α) →
      (hlen : vl.length = (τ_f :: τ_s).length + 1) →
      vl[0] = v_inner →
      vl[(τ_f :: τ_s).length] = v' →
      (∀ i (hi : i < (τ_f :: τ_s).length),
        Subtype D Δ Γ Α (accumulatedLoanSet Λ vl i) vl[i] vl[i + 1]) →
      (∀ i (hi : i < (τ_f :: τ_s).length),
        vl[i + 1].toBC = (τ_f :: τ_s)[i]) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FakeMutableLoan-Dead-Left -/
  | fakeMutLoanDeadLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      LftDead Γ α →
      Subtype D Δ Γ Α Λ v_inner v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedLoan. -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {vis vis' : Bool} {ℓ : LoanId}
      {α β : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner →
      v' = .shrLoan vis' ℓ β v'_inner →
      LftLe Γ α β →
      (vis' = false → LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) →
      Subtype D Δ Γ (if vis' then insert β Α else Α) (insert ℓ Λ) v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {res res' : Bool} {ℓ : LoanId} {α₀ α α' β₀ : Lifetime} {β β' : Option Lifetime}
      {τ_p τ_f_0 τ_f τ'_f : BC.Ty} {τs τs' : List BC.Ty},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      v' = .resBorrow res' ℓ α₀ α' τ_p τs' β₀ β' τ_f_0 τ'_f →
      LftLe Γ (some α) (some α') → LftGe Γ β β' →
      List.IsPrefix τs τs' →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs' →
      BC.Subtype D Δ.toBC Γ ∅ τ'_f τ_f →
      (res' = false → LftDead Γ (some α')) →
      Subtype D Δ Γ Α Λ v v'
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β β' : Option Lifetime}
      {τ_f_0 τ_f τ'_f τ_p : BC.Ty} {τs τs' : List BC.Ty},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      v' = .cyclicResBorrow ℓ Α_c β₀ β' τ_f_0 τ'_f τ_p τs' →
      LftGe Γ β β' → List.IsPrefix τs τs' →
      BC.Subtype D Δ.toBC Γ ∅ τ'_f τ_f →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs' →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_b v'_b : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : BC.Ty},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      v' = .activatedResBorrow α' τ'_p β' τ'_f v'_b →
      BC.Subtype D Δ.toBC Γ Α (.resBorrow α τ_p β τ_f)
        (.resBorrow α' τ'_p β' τ'_f) →
      Subtype D Δ Γ Α Λ v_b v'_b →
      BC.Subtype D Δ.toBC Γ Α v'_b.toBC (.mutBorrow β' τ'_f τ'_p) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrowLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      LftDead Γ α →
      Subtype D Δ Γ Α Λ v_b v' →
      v'.toBC = .mutBorrow β τ_f τ_p →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty},
      v' = .activatedResBorrow α τ_p β τ_f v →
      BC.Subtype D Δ.toBC Γ Α v.toBC (.mutBorrow β τ_f τ_p) →
      Subtype D Δ Γ Α Λ v v'
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_c v'_c : Value}
      {res res' vis vis' : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f : BC.Ty}
      {τs τs' : List BC.Ty},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      v' = .resLoan res' ℓ α₀ α' τ'_p v'_c vis' β₀ β' τ_f τs' →
      LftGe Γ α α' → LftLe Γ β β' →
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p →
      Subtype D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) (insert ℓ Λ) v_c v'_c →
      List.IsPrefix τs τs' → subtypeSequence D Δ Γ Α τ_f τs' →
      (res' = false → LftDead Γ α') →
      (res' = false → Forgettable D Δ Γ ∅ true v'_c) →
      (res' = false → BC.Subtype D Δ.toBC Γ ∅ v'_c.toBC τ'_p) →
      (vis' = false → LftDead Γ β') →
      Subtype D Δ Γ Α Λ v v'
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_c : Value}
      {vis vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β β' : Lifetime}
      {τ_f : BC.Ty} {τs τs' : List BC.Ty},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      v' = .cyclicResLoan vis' ℓ Α_c β₀ β' τ_f τs' v_c →
      LftLe Γ (some β) (some β') →
      List.IsPrefix τs τs' → subtypeSequence D Δ Γ Α τ_f τs' →
      (vis' = false → LftDead Γ (some β')) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_l v'_l : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Ty},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      v' = .activatedResLoan α' τ'_p τ'_c β' τ'_f v'_l →
      BC.Subtype D Δ.toBC Γ Α (.resLoan α τ_p τ_c β τ_f)
        (.resLoan α' τ'_p τ'_c β' τ'_f) →
      LftDead Γ α' →
      Subtype D Δ Γ Α Λ v_l v'_l →
      BC.Subtype D Δ.toBC Γ Α v'_l.toBC (.mutLoan β' τ'_f) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoanLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow α τ_p τ_c) →
      LftDead Γ α →
      Subtype D Δ Γ Α Λ v_l v' →
      v'.toBC = .mutLoan β τ_f →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty},
      v' = .activatedResLoan α τ_p τ_c β τ_f v →
      LftDead Γ α →
      BC.Compat D τ_p τ_c → BC.Compat D τ_c τ_f →
      BC.Subtype D Δ.toBC Γ Α v.toBC (.mutLoan β τ_f) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
        {Λ : Finset LoanId} {v v' v_inner v'_inner : Value},
      v = .box v_inner →
      v' = .box v'_inner →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FnPtr: only the visible type changes, and stays a function
      pointer type; the pinned initial visible type is unchanged. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {f : String}
      {τs : List BC.Ty} {τ_fn τ'_fn τ_fn_0 : BC.Ty} {n' : Nat}
      {C' : List BC.LftVarConstraint} {τs' : List BC.Ty} {τ' : BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs τ'_fn τ_fn_0 →
      τ'_fn = .fnPtr n' C' τs' τ' →
      BC.Subtype D Δ.toBC Γ ∅ τ_fn τ'_fn →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ_b : BC.Ty},
      v = v_inner →
      v' = .bot (some v'_inner) τ_b →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Forgettable D Δ Γ Α false v'_inner →
      CompatType D v'_inner τ_b →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-MutableBorrow-Dead-Right: a value viewed at a dead mutable borrow type,
      the borrow being created with its pinned views equal to its views. -/
  | mutBorrowDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' v'_inner : Value} {α : Option Lifetime} {τ_p τ_c : BC.Ty},
      v' = .deadMutBorrow α τ_p τ_p τ_c τ_c (some v'_inner) →
      BC.LftDead Γ α →
      Subtype D Δ Γ Α Λ v v'_inner →
      Forgettable D Δ Γ Α false v'_inner →
      BC.Compat D τ_p τ_c →
      CompatType D v'_inner (.mutBorrow α τ_p τ_c) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedBorrow-Dead-Right: a value viewed at a dead shared borrow type. -/
  | shrBorrowDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' v'_inner : Value} {α : Option Lifetime} {τ : BC.Ty},
      v' = .deadShrBorrow α τ τ (some v'_inner) →
      BC.LftDead Γ α →
      Subtype D Δ Γ Α Λ v v'_inner →
      Forgettable D Δ Γ Α false v'_inner →
      CompatType D v'_inner (.shrBorrow α τ) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot-Bot-Empty -/
  | botBotEmpty : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Ty},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat D τ τ_b →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot-Bot-Value -/
  | botBotValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ' : BC.Ty},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ' →
      BC.Compat D τ τ' →
      Subtype D Δ Γ Α Λ v_inner w_inner →
      Forgettable D Δ Γ Α false w_inner →
      CompatType D w_inner τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner →
      LftDead Γ α →
      Subtype D Δ Γ Α (insert ℓ Λ) v_inner v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan-Right -/
  | virtualMutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Lifetime}
      {τ_f : BC.Ty} {τ_seq : List BC.Ty},
      v = v_inner →
      v' = .virtualMutLoan α α v'_inner τ_f τ_seq →
      BC.LftLive Γ α →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Forgettable D Δ Γ Α true v'_inner →
      BC.Subtype D Δ.toBC (Γ.killOpt (some α)) Α v'_inner.toBC τ_f →
      subtypeSequence D Δ Γ Α τ_f τ_seq →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FakeMutableLoan-Right -/
  | fakeMutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Option Lifetime},
      v = v_inner →
      v' = .fakeMutLoan α v'_inner →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = v_inner →
      v' = .shrLoan vis ℓ α v'_inner →
      ℓ ∉ Λ →
      ℓ ∉ v.loanSet →
      /- Introducing a *hidden* loan requires the same subsumption side condition
         as hiding an existing one in `Subtype-SharedLoan`. -/
      (vis = false → ∃ β ∈ Α, LftLe Γ α β) →
      Subtype D Δ Γ (if vis then insert α Α else Α) (insert ℓ Λ) v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
            (Value.tuple (vs'.take i)).loanSet)
          vs[i]
          vs'[i]) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Adt: layout arguments are compatible; folded-to-folded headers
      additionally compare by BC subtyping and keep the pinned initial header `θ₀`,
      which folding sets to the new header. Fields evolve pointwise, and folded
      targets retain the declared field types. The `let σ = {…} in` of the
      reference is the hypothesis `σ = T_d.substParams αs' τs'`; the bound
      `k < |T_d.C_n.fields|` is a Lean-only index bound. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {T : String} {n : Nat} {cons cons' : Bool}
      {αs? αs'? : Option AdtHeader} {τs τs' : List BC.Ty}
      {vs vs' : List Value} {ηs : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool},
      v = .adt T n cons αs? τs vs ηs ζ φ →
      v' = .adt T n cons' αs'? τs' vs' ηs ζ' φ' →
      (cons = true ↔ αs? = none) →
      (cons' = true ↔ αs'? = none) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (∀ αs θ₀ αs' θ'₀, αs? = some (αs, θ₀) → αs'? = some (αs', θ'₀) →
        θ'₀ = θ₀ ∧ BC.Subtype D Δ.toBC Γ Α (.adt T αs τs) (.adt T αs' τs')) →
      (ηs ≠ [] → cons = false ∧ cons' = false) →
      φ' = (φ && !cons') →
      ζ' = (if cons' then none else ζ) →
      (cons ≠ cons' → ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.ctorExists n = []) →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          vs[k]
          vs'[k]) →
      (cons' = false →
        ∃ T_d αs' θ'₀, αs'? = some (αs', θ'₀) ∧
        (cons = true → θ'₀ = .adt T (αs'.map BC.LftVar.ofOpt) τs') ∧ D.HasTypeDecl T T_d ∧
        αs'.length = T_d.lifetimes.length ∧
        n < T_d.constructors.length ∧
        ηs.length = (T_d.ctorExists n).length ∧
        ∀ σ, σ = T_d.substParamsExists n αs' τs' (ηs.map some) →
          ∀ k (hk : k < vs'.length) (hk' : k < (T_d.ctor n).fields.length),
            -- `HasType D Δ (Γ.kill ζ) Α vs'[k] σ(T_d.C_n.fields[k])`, inlined: it is
            -- defined after this mutual block.
            BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α vs'[k].toBC
              (BC.Ty.subst σ (T_d.ctor n).fields[k])) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Variants: the other variants of the set evolve as in BC's
      `Subtype-Variants`, the actual constructor stays out of them, and its
      fields evolve pointwise, as in `Subtype-Adt`. The bounds `hl'` are
      Lean-only: they follow from the preceding length premises. -/
  | variants : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {τs τs' : List BC.Ty} {vs vs' : List Value} {V V' : List (Option (List BC.Ty))}
      {σ : BC.Subst},
      v = .variants T n τs vs V →
      v' = .variants T n τs' vs' V' →
      D.HasTypeDecl T T_d →
      (hlenτ : τs.length = τs'.length) →
      τs'.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      V.length = V'.length →
      V'.length = T_d.constructors.length →
      BC.Variants.lookup V' n = none →
      (∀ m, BC.Variants.lookup V m ≠ none → BC.Variants.lookup V' m ≠ none) →
      (∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
        μs.length = μs'.length) →
      (∀ m μs μs', BC.Variants.lookup V m = some μs ∧ BC.Variants.lookup V' m = some μs' →
        ∀ l (hl : l < μs.length) (hl' : l < μs'.length),
          BC.Subtype D Δ.toBC Γ Α μs[l] μs'[l]) →
      σ = T_d.substParams T_d.emptyLftArgs τs' →
      (∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
        μs'.length = (T_d.ctor m).fields.length) →
      (∀ m μs', BC.Variants.lookup V m = none ∧ BC.Variants.lookup V' m = some μs' →
        ∀ l (hl : l < μs'.length) (hl' : l < (T_d.ctor m).fields.length),
          BC.Compat D (BC.Ty.subst σ (T_d.ctor m).fields[l]) μs'[l]) →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          vs[k]
          vs'[k]) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Cons-Variants: a constructor application becomes the singleton set
      of its constructor (no other variant), its fields evolving pointwise. As
      a set of variants has no hidden list, fold anchor or fold flag, the
      constructor application has none either (as every constructor
      application, by well-formedness). -/
  | consVariants : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {τs : List BC.Ty} {vs vs' : List Value} {V : List (Option (List BC.Ty))},
      v = .adt T n true none τs vs [] none false →
      v' = .variants T n τs vs' V →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      V.length = T_d.constructors.length →
      (∀ m, BC.Variants.lookup V m = none) →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          vs[k]
          vs'[k]) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Variants-Cons: a set of variants is downcast to its actual
      constructor; the other variants `V` are dropped (as for the downcast of
      Subtype-Adt, the image of the result is below the image of the source). -/
  | variantsCons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {τs : List BC.Ty} {vs vs' : List Value} {V : List (Option (List BC.Ty))},
      v = .variants T n τs vs V →
      v' = .adt T n true none τs vs' [] none false →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      V.length = T_d.constructors.length →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          vs[k]
          vs'[k]) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Variants-Adt: fold a set of variants into the ADT, as `Subtype-Adt`
      folds a constructor application (the other variants are dropped). The
      `let σ = {…} in` of the reference is the hypothesis
      `σ = T_d.substParams αs' τs'`; the bound `k < |T_d.C_n.fields|` is a
      Lean-only index bound. As for `Subtype-Adt` folding a constructor
      application, the constructor has no existential lifetime, the folded value
      has no hidden list, no fold anchor and is not folded by
      `Reorg-Forget-MutableBorrow`, and its pinned initial header is its
      header. -/
  | variantsAdt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {τs τs' : List BC.Ty} {αs' : List (Option Lifetime)} {σ : BC.Subst}
      {vs vs' : List Value} {V : List (Option (List BC.Ty))},
      v = .variants T n τs vs V →
      v' = .adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' vs' [] none
        false →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          vs[k]
          vs'[k]) →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      n < T_d.constructors.length →
      T_d.ctorExists n = [] →
      σ = T_d.substParams αs' τs' →
      (∀ k (hk : k < vs'.length) (hk' : k < (T_d.ctor n).fields.length),
        -- `HasType D Δ Γ Α vs'[k] σ(T_d.C_n.fields[k])`, inlined: it is defined
        -- after this mutual block.
        BC.Subtype D Δ.toBC Γ Α vs'[k].toBC (BC.Ty.subst σ (T_d.ctor n).fields[k])) →
      Subtype D Δ Γ Α Λ v v'
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {s : SymbolicId} {v_lit : Literal},
      v = .lit (some (s, true)) v_lit →
      v' = .lit (some (s, false)) v_lit →
      Subtype D Δ Γ Α Λ v v'
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {s : SymbolicId} {vis : Bool}
      {v_lit v'_lit : Literal},
      v = .lit (some (s, vis)) v_lit →
      v' = .lit (some (s, vis)) v'_lit →
      Subtype D Δ Γ Α Λ (.lit none v_lit) (.lit none v'_lit) →
      Subtype D Δ Γ Α Λ v v'
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {source target v v' : Value} {s : SymbolicId} {b : Bool}
      {τ_i_0 τ τ' : BC.Ty},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ_i_0 τ' →
      Subtype D Δ Γ Α Λ v v' →
      BC.Subtype D Δ.toBC Γ Α τ τ' →
      Subtype D Δ Γ Α Λ source target

end

/-- Successive subtyping steps whose targets realize the stored BC future
    views, ending at `v_f`. The intermediate values are valid in some lifetime
    context (`∃ Γ'. Γ' ⊢ valid(v')`). -/
@[typst "psubtyped_val_sequence" [true, true, true, true, true, true, true, true] false]
def subtypedValSequence (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (Λ : Finset LoanId) (v : Value) : List BC.Ty → Value → Prop
  | [], v_f => v = v_f
  | τ :: τ_seq, v_f =>
      ∃ v', Subtype D Δ Γ Α Λ v v' ∧ v'.toBC = τ ∧
        (∃ Γ' : LftCtx, v'.AllValidLifetimes Γ') ∧
        subtypedValSequence D Δ Γ Α (Λ ∪ v.loanSet) v' τ_seq v_f

/-- Typing of an LLBC^α value as a BC type: exact conversion followed by
    ordinary BC subtyping. -/
@[typst "phas_type" [true, true, true, true, true, true]]
def HasType (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Ty) : Prop :=
  BC.Subtype D Δ.toBC Γ Α v.toBC τ

/-! ### DocGen annotations -/
attribute [docRule "Refl"] Subtype.refl
attribute [typst "oissome" [true] false] Option.isSome
attribute [typst "oisnone" [true] false] Option.isNone
attribute [typst "ogetd" [true, true] false] Option.getD
attribute [typst "iffprop" [true, true] false] Iff

attribute [docRule "Trans"] Subtype.transRule
attribute [docRule "Literal-Value"] Subtype.literalValue
attribute [docRule "MutableBorrow"] Subtype.mutBorrow
attribute [docRule "DeadMutableBorrow"] Subtype.deadMutBorrow
attribute [docRule "DeadMutableBorrow-Value"] Subtype.deadMutBorrowValue
attribute [docRule "CyclicMutableBorrow"] Subtype.cyclicMutBorrow
attribute [docRule "PinnedMutableBorrow"] Subtype.pinnedMutBorrow
attribute [docRule "SharedBorrow"] Subtype.shrBorrow
attribute [docRule "DeadSharedBorrow"] Subtype.deadShrBorrow
attribute [docRule "DeadSharedBorrow-Value"] Subtype.deadShrBorrowValue
attribute [docRule "MutableLoan"] Subtype.mutLoan
attribute [docRule "CyclicMutableLoan"] Subtype.cyclicMutLoan
attribute [docRule "VirtualMutableLoan"] Subtype.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Subtype.fakeMutLoan
attribute [docRule "VirtualMutableLoan-Dead-Left"] Subtype.virtualMutLoanDeadLeft
attribute [docRule "FakeMutableLoan-Dead-Left"] Subtype.fakeMutLoanDeadLeft
attribute [docRule "SharedLoan"] Subtype.shrLoan
attribute [docRule "ReservedBorrow"] Subtype.resBorrow
attribute [docRule "CyclicReservedBorrow"] Subtype.cyclicResBorrow
attribute [docRule "ActivatedReservedBorrow"] Subtype.activatedResBorrow
attribute [docRule "ActivatedReservedBorrow-Left"] Subtype.activatedResBorrowLeft
attribute [docRule "ActivatedReservedBorrow-Right"] Subtype.activatedResBorrowRight
attribute [docRule "ReservedLoan"] Subtype.resLoan
attribute [docRule "CyclicReservedLoan"] Subtype.cyclicResLoan
attribute [docRule "ActivatedReservedLoan"] Subtype.activatedResLoan
attribute [docRule "ActivatedReservedLoan-Left"] Subtype.activatedResLoanLeft
attribute [docRule "ActivatedReservedLoan-Right"] Subtype.activatedResLoanRight
attribute [docRule "Box"] Subtype.box
attribute [docRule "FnPtr"] Subtype.fnPtr
attribute [docRule "Bot"] Subtype.bot
attribute [docRule "MutableBorrow-Dead-Right"] Subtype.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] Subtype.shrBorrowDeadRight
attribute [docRule "Bot-Bot-Empty"] Subtype.botBotEmpty
attribute [docRule "Bot-Bot-Value"] Subtype.botBotValue
attribute [docRule "SharedLoan-Dead-Left"] Subtype.shrLoanDeadLeft
attribute [docRule "VirtualMutableLoan-Right"] Subtype.virtualMutLoanRight
attribute [docRule "FakeMutableLoan-Right"] Subtype.fakeMutLoanRight
attribute [docRule "SharedLoan-Right"] Subtype.shrLoanRight
attribute [docRule "Tuple"] Subtype.tuple
attribute [docRule "Adt"] Subtype.adt
attribute [docRule "Variants"] Subtype.variants
attribute [docRule "Cons-Variants"] Subtype.consVariants
attribute [docRule "Variants-Cons"] Subtype.variantsCons
attribute [docRule "Variants-Adt"] Subtype.variantsAdt
attribute [docRule "Symbolic-Elim"] Subtype.symbolicElim
attribute [docRule "SymbolicSubtype"] Subtype.symbolicSubtype
attribute [docRule "IfThenElse"] Subtype.ifThenElse
attribute [docRule "Var"] Forgettable.var
attribute [docRule "Literal"] Forgettable.lit
attribute [docRule "DeadMutableBorrow"] Forgettable.deadMutBorrow
attribute [docRule "MutableLoan"] Forgettable.mutLoan
attribute [docRule "CyclicMutableLoan"] Forgettable.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] Forgettable.cyclicMutBorrow
attribute [docRule "PinnedMutableBorrow"] Forgettable.pinnedMutBorrow
attribute [docRule "VirtualMutableLoan"] Forgettable.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Forgettable.fakeMutLoan
attribute [docRule "SharedLoan"] Forgettable.shrLoan
attribute [docRule "SharedBorrow"] Forgettable.shrBorrow
attribute [docRule "DeadSharedBorrow"] Forgettable.deadShrBorrow
attribute [docRule "ReservedBorrow"] Forgettable.resBorrow
attribute [docRule "ActivatedReservedBorrow"] Forgettable.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] Forgettable.cyclicResBorrow
attribute [docRule "ReservedLoan"] Forgettable.resLoan
attribute [docRule "ActivatedReservedLoan"] Forgettable.activatedResLoan
attribute [docRule "CyclicReservedLoan"] Forgettable.cyclicResLoan
attribute [docRule "Box"] Forgettable.box
attribute [docRule "Bottom"] Forgettable.bot
attribute [docRule "FnPtr"] Forgettable.fnPtr
attribute [docRule "Tuple"] Forgettable.tuple
attribute [docRule "MutableBorrow"] Forgettable.mutBorrow
attribute [docRule "Adt"] Forgettable.adt
attribute [docRule "Variants"] Forgettable.variants
attribute [docRule "IfThenElse"] Forgettable.ifThenElse
attribute [docRule "Literal"] SharedSubtypeVT.lit
attribute [docRule "Var"] SharedSubtypeVT.var
attribute [docRule "MutableBorrow"] SharedSubtypeVT.mutBorrow
attribute [docRule "CyclicMutableBorrow"] SharedSubtypeVT.cyclicMutBorrow
attribute [docRule "PinnedMutableBorrow"] SharedSubtypeVT.pinnedMutBorrow
attribute [docRule "DeadMutableBorrow"] SharedSubtypeVT.deadMutBorrow
attribute [docRule "SharedBorrow"] SharedSubtypeVT.shrBorrow
attribute [docRule "DeadSharedBorrow"] SharedSubtypeVT.deadShrBorrow
attribute [docRule "MutableLoan"] SharedSubtypeVT.mutLoan
attribute [docRule "VirtualMutableLoan"] SharedSubtypeVT.virtualMutLoan
attribute [docRule "CyclicMutableLoan"] SharedSubtypeVT.cyclicMutLoan
attribute [docRule "FakeMutableLoan"] SharedSubtypeVT.fakeMutLoan
attribute [docRule "VirtualMutableLoan-Skip"] SharedSubtypeVT.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"] SharedSubtypeVT.fakeMutLoanSkip
attribute [docRule "SharedLoan"] SharedSubtypeVT.shrLoan
attribute [docRule "ReservedBorrow"] SharedSubtypeVT.resBorrow
attribute [docRule "CyclicReservedBorrow"] SharedSubtypeVT.cyclicResBorrow
attribute [docRule "ActivatedReservedBorrow"] SharedSubtypeVT.activatedResBorrow
attribute [docRule "ActivatedReservedBorrow-Skip"] SharedSubtypeVT.activatedResBorrowSkip
attribute [docRule "ReservedBorrow-Right"] SharedSubtypeVT.resBorrowRight
attribute [docRule "ReservedLoan"] SharedSubtypeVT.resLoan
attribute [docRule "CyclicReservedLoan"] SharedSubtypeVT.cyclicResLoan
attribute [docRule "ActivatedReservedLoan"] SharedSubtypeVT.activatedResLoan
attribute [docRule "ActivatedReservedLoan-Skip"] SharedSubtypeVT.activatedResLoanSkip
attribute [docRule "ReservedLoan-Dead-Right"] SharedSubtypeVT.resLoanDeadRight
attribute [docRule "Box"] SharedSubtypeVT.box
attribute [docRule "Tuple"] SharedSubtypeVT.tuple
attribute [docRule "FnPtr"] SharedSubtypeVT.fnPtr
attribute [docRule "Bot-Bot"] SharedSubtypeVT.botBot
attribute [docRule "Bot-Enter"] SharedSubtypeVT.botEnter
attribute [docRule "DeadMutableBorrow-Enter"] SharedSubtypeVT.deadMutBorrowEnter
attribute [docRule "DeadSharedBorrow-Enter"] SharedSubtypeVT.deadShrBorrowEnter
attribute [docRule "MutableBorrow-Dead-Right"] SharedSubtypeVT.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] SharedSubtypeVT.shrBorrowDeadRight
attribute [docRule "Bot"] SharedSubtypeVT.bot
attribute [docRule "SharedLoan-Left"] SharedSubtypeVT.shrLoanLeft
attribute [docRule "MutableLoan-Right"] SharedSubtypeVT.mutLoanRight
attribute [docRule "SharedLoan-Right"] SharedSubtypeVT.shrLoanRight
attribute [docRule "Adt"] SharedSubtypeVT.adt
attribute [docRule "Folded"] SharedSubtypeVT.folded
attribute [docRule "Cons"] SharedSubtypeVT.cons
attribute [docRule "Variants"] SharedSubtypeVT.variants
attribute [docRule "Cons-Variants"] SharedSubtypeVT.consVariants
attribute [docRule "Variants-Adt"] SharedSubtypeVT.variantsAdt
attribute [docRule "Variants-Cons"] SharedSubtypeVT.variantsCons
attribute [docRule "Symbolic-Elim"] SharedSubtypeVT.symbolicElim
attribute [docRule "SymbolicSubtype"] SharedSubtypeVT.symbolicSubtype
attribute [docRule "IfThenElse-True"] SharedSubtypeVT.ifThenElseTrue
attribute [docRule "IfThenElse-False"] SharedSubtypeVT.ifThenElseFalse

end BorrowCheck.LLBCA

end
