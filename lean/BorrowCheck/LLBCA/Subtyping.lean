module

public import Mathlib.Data.Finset.Basic
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.LLBCA.SharedSubtypeMixed
public import BorrowCheck.LLBCA.SubtypeMixed
public import BorrowCheck.LLBCA.Pin
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe)

mutual
/-- `Γ ⊢ valid(v)` — every inspected lifetime is empty or live in `Γ`.
    Bottom and unfolded constructor layout annotations are ignored. -/
@[typst "jallvalid" [true, true]]
def Value.AllValidLifetimes (Γ : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.AllValidLifetimes Γ
  | .tuple vs => Values.AllValidLifetimes Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧ τ_p_0.AllValidLifetimes Γ ∧
      τ_p.AllValidLifetimes Γ ∧ Value.AllValidLifetimes Γ v_cur
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      BC.LftLiveOpt Γ α ∧ τ_p_0.AllValidLifetimes Γ ∧ τ_p.AllValidLifetimes Γ ∧
      τ_c_0.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ
  | .virtualMutLoan α₀ α v τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      Value.AllValidLifetimes Γ v ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .cyclicMutLoan _ _ Α_c α τ_f τs =>
      BC.LftLiveOpt Γ α ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .cyclicMutBorrow _ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_cur =>
      BC.LftLiveOpt Γ β ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧ τ_p_0.AllValidLifetimes Γ ∧
      τ_p.AllValidLifetimes Γ ∧ τ_c_0.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v_cur
  | .fakeMutLoan α v =>
      BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrLoan _ _ α v => BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrBorrow _ α₀ τ₀ α τ =>
      BC.LftLive Γ α₀ ∧ τ₀.AllValidLifetimes Γ ∧
      BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ
  | .deadShrBorrow α τ₀ τ =>
      BC.LftLiveOpt Γ α ∧ τ₀.AllValidLifetimes Γ ∧ τ.AllValidLifetimes Γ
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ BC.LftLive Γ β₀ ∧
        BC.LftLiveOpt Γ β ∧ τ_p.AllValidLifetimes Γ ∧ τ_f_0.AllValidLifetimes Γ ∧
        τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_b.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      BC.LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧
        τ_f_0.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
        BC.LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β ∧ v_c.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ ∧
        ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_l.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .cyclicResLoan _ _ Α_c β₀ β τ_f τs v_c =>
      BC.LftLive Γ β₀ ∧ BC.LftLive Γ β ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧ v_c.AllValidLifetimes Γ ∧
        τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .box v => Value.AllValidLifetimes Γ v
  | .adt _ _ _ none _ vs => Values.AllValidLifetimes Γ vs
  | .adt _ _ _ (some αs) τs vs =>
      (∀ α ∈ αs, BC.LftLiveOpt Γ α) ∧
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧ Values.AllValidLifetimes Γ vs
  | .bot none _ => True
  | .bot (some v) _ => Value.AllValidLifetimes Γ v
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧ τ_fn.AllValidLifetimes Γ ∧
        τ_fn_0.AllValidLifetimes Γ
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.AllValidLifetimes Γ ∧ τ_i_0.AllValidLifetimes Γ ∧ τ.AllValidLifetimes Γ

def Values.AllValidLifetimes (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs =>
      Value.AllValidLifetimes Γ v ∧ Values.AllValidLifetimes Γ vs
end

/-- The stored future views form a chain of subtypes, whose steps are read in the mixed
    subtyping `⊢_ghost` of `Γ` at the link polarity `±Γ`. -/
@[typst "psubtype_sequence" [true, true, true, true, true, true] false]
def subtypeSequence (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet) :
    BC.Value → List BC.Value → Prop
  | _, [] => True
  | τ, τ' :: τ_seq =>
      SubtypeGhostPol D Δ Γ (.pm Γ) Α τ τ' ∧ subtypeSequence D Δ Γ Α τ' τ_seq

/-- Shared subtyping from an LLBC^α value to a BC type, `Γ ⊢ v ≤ˢ τ`. This judgement is
    fully environment-free: live mutable/shared borrows use their stored initial
    lifetime/type views, and dead and cyclic mutable/shared borrows their retained lifetime
    and pinned initial type views, so no rule looks up a matching loan. Its premises
    comparing types (a pinned type `τ₀`, `τ_p_0`, `τ_c_0`, `τ_f_0`, `τ_i_0` or `τ_fn_0`
    against another type, a loan's future type, frozen when the loan is created, against a
    view, and a literal against its type) are read in the mixed shared subtyping
    `SharedSubtypeGhost` (`⊢_ghost`): their lifetime skeleton in `Γ` and their
    function-pointer types in the typing context `Γ^ghost` (`Γ.killGhosts`). The premises
    comparing a view of a value that the shared view reaches (`τ₀` of a live or dead shared
    borrow, the loans' views, the current snapshot of a cyclic reserved borrow) are read at the
    polarity `±Γ_b` (`SharedSubtypeGhostPol`, RC-18), as the pins, so that a later shared read
    composing them with the shared view of that value preserves its pins; so is the promise
    premise `τ'_f ≤ˢ τ_f_0` of a live or cyclic reserved borrow (RC-18c), which compares, with
    the view premise, the reserved-borrow type built from the pins of the borrow with the view
    as a whole; the other type premises stay at `∘`. The lifetime
    premises and the other premises are read in `Γ`.

    The judgement carries a protection context `Γ_b`, `𝒟, Δ, Γ ⊢_{Γ_b} v ≤ˢ τ` (RC-10): the
    pins of `SharedSubtype-FnPtr` are read in `Γ` and protected in `Γ_b` (`PinProt`). Every
    rule passes `Γ_b` unchanged; `SharedSubtype-MutableLoan-Right` reads its premise in
    `kill(Γ, α^?)` but keeps `Γ_b`. `SharedSubtypeVT` is the instance `Γ_b = Γ`. Lean-only:
    `Γ_b` is a parameter. -/
@[rules "Shared subtyping from LLBCα values to BC types", "SharedSubtype",
  typst "jshared_type_prot" [true, true, true, true, true, true]]
inductive SharedSubtypeVTP (Γ_b : LftCtx) :
    BC.DeclCtx → TyVarCtx → LftCtx → Value → BC.Value → Prop where
  /-- SharedSubtype-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {transparent : Bool} {lit : BC.Literal.Val} {τ_lit : BC.Literal.Ty},
      v = .lit none ⟨transparent, lit⟩ →
      τ = .lit τ_lit →
      SharedSubtypeGhost D Δ Γ (.lit (.val lit)) (.lit τ_lit) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {name : String} {v_inner : Value},
      v = .var name v_inner →
      τ = .var name →
      Δ.Contains name →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      SharedSubtypeGhost D Δ Γ τ'_p τ_p_0 →
      SharedSubtypeVTP Γ_b D Δ Γ v_c τ'_c →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SharedSubtypeGhost D Δ Γ τ'_p τ_p_0 →
      SharedSubtypeCore D Δ Γ τ_c_0 τ'_c →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SharedSubtypeGhost D Δ Γ τ'_p τ_p_0 →
      SharedSubtypeCore D Δ Γ τ_c_0 τ'_c →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-SharedBorrow (uses the borrow's stored initial view `τ₀`, not a
      loan lookup). -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ_b τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ (some α₀) β →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ₀ τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ₀ τ_b τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ₀ τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (.mutLoan β τ_view) τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (.mutLoan β τ_view) τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      /- Unlike `SharedSubtype-MutableLoan` there is no lower bound on `β`: that
         rule anchors at the loan's *initial* lifetime `α₀`, and a cyclic loan's
         `α₀` is the lifetime of a borrow that has already ended. A dead
         lifetime is below everything, so `α₀ ≤ β` would hold for every `β`.
         Anchoring at the *current* `α` instead would be unsound in the other
         direction: `Subtype-CyclicMutableLoan` raises it, which would shrink the
         admissible shared views. -/
      τ_view ∈ τ_f :: τ_seq →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (.mutLoan β τ_view) τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVTP Γ_b D Δ Γ v_inner τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-VirtualMutableLoan-Skip -/
  | virtualMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {v_inner : Value}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      SharedSubtypeVTP Γ_b D Δ Γ v_inner τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-FakeMutableLoan-Skip -/
  | fakeMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {v_inner : Value},
      v = .fakeMutLoan α v_inner →
      SharedSubtypeVTP Γ_b D Δ Γ v_inner τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-SharedLoan (the lifetimes of the shared loans are unconstrained) -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
      {v_inner : Value}
      {τ' : BC.Value},
      v = .shrLoan vis ℓ α v_inner →
      τ = .shrLoan β τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v_inner τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      LftLe Γ (some α₀) α' → LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs → SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ'_f τ_f_0 →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (.resBorrow α' τ_view β' τ'_f) τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value}
      {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {β' : Option Lifetime},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β' τ'_f τ'_c →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ'_f τ_f_0 →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ_view τ'_c →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_b : Value} {τ τ_p τ'_p τ_f τ'_f : BC.Value}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      τ = .resBorrow α' τ'_p β' τ'_f →
      SharedSubtypeVTP Γ_b D Δ Γ v_b (.mutBorrow β' τ'_f τ'_p) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | activatedResBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_b : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      SharedSubtypeVTP Γ_b D Δ Γ v_b τ → SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      SharedSubtypeVTP Γ_b D Δ Γ v (.mutBorrow β τ_f τ_p) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v_c : Value}
      {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      LftGe Γ (some α₀) α' → LftLe Γ (some β₀) β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVTP Γ_b D Δ Γ v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_c : Value} {τ τ_f τ_view : BC.Value} {τs : List BC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      LftLe Γ (some β₀) β' → τ_view ∈ τ_f :: τs →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (.mutLoan β' τ_view) τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_l : Value} {τ τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      τ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftDead Γ α' →
      BC.Compat D τ_p τ'_p → SharedSubtypeGhost D Δ Γ τ_c τ'_c →
      SharedSubtypeVTP Γ_b D Δ Γ v_l (.mutLoan β' τ'_f) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | activatedResLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_l : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      SharedSubtypeVTP Γ_b D Δ Γ v_l τ → SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      SharedSubtypeVTP Γ_b D Δ Γ v (.mutLoan β τ_f) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v_inner τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vs : List Value} {τs : List BC.Value},
      v = .tuple vs →
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length),
        SharedSubtypeVTP Γ_b D Δ Γ vs[i] τs[i]) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-FnPtr: the pointer is anchored on its pin: the view `τ'` is checked
      against the signature of the function itself (`Pin`, at the polarity `±`, with
      `allowDead = true`), protected in `Γ_b`. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ' : BC.Value}
      {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
      {n : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_out : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      τ' = .fnPtr n C' τs' τ'_out →
      PinProt D Δ Γ Γ_b f τs τ' true →
      SharedSubtypeVTP Γ_b D Δ Γ v τ'
  /-- SharedSubtype-Bot-Bot -/
  | botBot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat D τ₀ τ_b →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-Bot-Enter -/
  | botEnter : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVTP Γ_b D Δ Γ v_inner τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {τ_b : BC.Value},
      τ = .bot τ_b →
      CompatType D v τ_b →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-SharedLoan-Left -/
  | shrLoanLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value},
      v = .shrLoan vis ℓ α v_inner →
      SharedSubtypeVTP Γ_b D Δ Γ v_inner τ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      SharedSubtypeVTP Γ_b D Δ (Γ.kill α) v τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-SharedLoan-Right (no dead premise) -/
  | shrLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
      τ = .shrLoan α τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v τ' →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-Adt: every field value must be below the declared field
      type instantiated at the *target* arguments, and the two argument vectors
      must be compatible.

      The compatibility premise replaces a subtyping header: it is exactly
      "the arguments have the same shape" (`BC.Compat_iff_shape`), which is what
      `CompatType` at an ADT target demands, yet being symmetric it survives
      `Subtype-Adt` moving the value's arguments -- an ordering premise does
      not. Without it the rule is vacuous at a nullary constructor, where
      `fieldTypes` is empty for *every* instantiation. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {αs' : List (Option Lifetime)} {τs' τf : List BC.Value}
      {vs : List Value},
      v = .adt T n cons αs? τs vs →
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      T_d.fieldTypes n αs' τs' = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        SharedSubtypeVTP Γ_b D Δ Γ vs[k] τf[k]) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  /-- SharedSubtype-Cons: as for `SharedSubtype-Adt`, the two argument vectors are
      related by compatibility rather than by shared subtyping. Everything that
      consumes this premise needs only compatibility out of it, and being
      symmetric it survives `Subtype-Adt` moving the value's arguments -- which
      an ordering premise does not. -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Value} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs : List Value} {μs : List BC.Value},
      v = .adt T n cons αs? τs vs →
      τ = .cons T n τs' μs →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVTP Γ_b D Δ Γ vs[k] μs[k]) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .lit τ_lit →
      SharedSubtypeVTP Γ_b D Δ Γ (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .symbolic s τ_lit →
      SharedSubtypeVTP Γ_b D Δ Γ (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVTP Γ_b D Δ Γ v τ
  | ifThenElseTrue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      source = .ifThenElse s true v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ'₀ →
      SharedSubtypeGhost D Δ Γ τ_i_0 τ'₁ →
      SharedSubtypeVTP Γ_b D Δ Γ source target
  | ifThenElseFalse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      source = .ifThenElse s false v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      SharedSubtypeGhost D Δ Γ τ_i_0 τ'₀ →
      SharedSubtypeVTP Γ_b D Δ Γ v τ'₁ →
      SharedSubtypeVTP Γ_b D Δ Γ source target

/-- `𝒟, Δ, Γ ⊢ v ≤ˢ τ`: shared subtyping protected in the reading context (`Γ_b = Γ`), the
    form of every use of the judgement outside its own rules. -/
@[typst "jshared_type" [true, true, true, true, true]]
abbrev SharedSubtypeVT (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → BC.Value → Prop :=
  SharedSubtypeVTP Γ D Δ Γ

/-- Loan set used at step `i` of `subtypedValSequence`.
    This explicit form lets the mutually inductive subtyping rule state the
    same accumulating-freshness condition without a forward reference. -/
def accumulatedLoanSet (Λ : Finset LoanId) (vs : List Value)
    (i : Nat) : Finset LoanId :=
  (vs.take i).foldl (fun loans v => loans ∪ v.loanSet) Λ

-- Lean-only: `𝒟` and `Δ` are parameters of the block and `Γ` an index, as when `Forgettable`
-- took a BC lifetime context (`Γ` is fixed in every premise, so Lean would otherwise promote it
-- to a parameter, changing the recursors).
set_option inductive.autoPromoteIndices false in
mutual

/-- Explicit subtyping/retargeting between LLBC^α values, `Γ, Α, Λ ⊢ v ≤ v'`. This judgement
    is environment-free apart from the lifetime context `Γ`, the set `Α` of lifetimes of the
    enclosing *target*-side shared loans, and the set `Λ` of loan identifiers already in use;
    rules which introduce a shared loan require freshness with respect to both `Λ` and the
    source value. `Α` plays exactly the role it plays in `BC.Subtype`: it is what allows a
    shared loan to be hidden from the BC view. Its premises comparing BC types (subtyping,
    shared subtyping, typing of a value, subtype sequences) are read in the mixed judgements
    `⊢_ghost` of `Γ` (`SubtypeGhost`, `SharedSubtypeGhost`, `HasTypeGhost`), its
    forgettability premises in the mixed forgettability `⊢_ghost` of `Γ`, and its lifetime
    premises in `Γ`. -/
@[rules "LLBCα subtyping rules", "Subtype", typst "jsubv" [true, true, true, true, true, true]]
inductive Subtype (D : BC.DeclCtx) (Δ : TyVarCtx) : LftCtx → BC.LftSet → Finset LoanId →
    Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value},
      v = v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Trans -/
  | transRule : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v₀ v₁ v₂ : Value},
      Subtype D Δ Γ Α Λ v₀ v₁ →
      Subtype D Δ Γ Α (Λ ∪ v₀.loanSet) v₁ v₂ →
      Subtype D Δ Γ Α Λ v₀ v₂
  | literalValue : ∀ {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {lit : BC.Literal.Val},
      v = .lit none ⟨true, lit⟩ →
      v' = .lit none ⟨false, lit⟩ →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ_p τ'_p : BC.Value} {v_c v'_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      v' = .mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c →
      LftGe Γ α β →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ'_p τ_p →
      Subtype D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) (insert ℓ Λ) v_c v'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      v' = .deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c →
      LftGe Γ α β →
      SubtypeGhost D Δ Γ ∅ τ'_p τ_p →
      SubtypeGhost D Δ Γ ∅ τ_c τ'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c v'_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      v' = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ'_p τ_c_0 τ'_c v'_c →
      LftGe Γ α β →
      SubtypeGhost D Δ Γ ∅ τ'_p τ_p →
      SubtypeGhost D Δ Γ ∅ τ_c τ'_c →
      Subtype D Δ Γ Α_c (insert ℓ Λ) v_c v'_c →
      HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v'_c τ'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α β : Option Lifetime} {τ τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ α₀ τ₀ β τ' →
      LftGe Γ α β →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) τ τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ₀ τ τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ →
      v' = .deadShrBorrow β τ₀ τ' →
      LftGe Γ α β →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) τ τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {vis vis' : Bool} {ℓ : LoanId} {α₀ α β : Lifetime}
      {τ_f : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      v' = .mutLoan vis' ℓ α₀ β τ_f τ'_seq →
      LftLe Γ (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      (vis' = false → LftDead Γ (some β)) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {vis vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
      {τ_f : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      v' = .cyclicMutLoan vis' ℓ Α_c β τ_f τ'_seq →
      LftLe Γ α β →
      List.IsPrefix τ_seq τ'_seq →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      (vis' = false → LftDead Γ β) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α₀ α β : Lifetime}
      {τ_f : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      v' = .virtualMutLoan α₀ β v'_inner τ_f τ'_seq →
      LftLe Γ (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      /- BC's counterpart `Subtype-MutableLoan-Right` keeps `Α`. -/
      /- RC-8: read in `kill(Γ, α₀)`, protected in `Γ`. -/
      SubtypeGhostPol D Δ (Γ.kill (some α₀)) (.pm Γ) Α v'_inner.toBC τ_f →
      ForgettablePol D Δ Γ (.pm Γ) Α true v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α β : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      v' = .fakeMutLoan β v'_inner →
      LftLe Γ α β →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan-Dead-Left -/
  | virtualMutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τ_s : List BC.Value} (vl : List Value),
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
  | fakeMutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      LftDead Γ α →
      Subtype D Δ Γ Α Λ v_inner v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedLoan. -/
  | shrLoan : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {vis vis' : Bool} {ℓ : LoanId}
      {α β : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner →
      v' = .shrLoan vis' ℓ β v'_inner →
      LftLe Γ α β →
      (vis' = false → LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) →
      Subtype D Δ Γ (if vis' then insert β Α else Α) (insert ℓ Λ) v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  | resBorrow : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {res res' : Bool} {ℓ : LoanId} {α₀ α α' β₀ : Lifetime} {β β' : Option Lifetime}
      {τ_p τ_f_0 τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      v' = .resBorrow res' ℓ α₀ α' τ_p τs' β₀ β' τ_f_0 τ'_f →
      LftLe Γ (some α) (some α') → LftGe Γ β β' →
      List.IsPrefix τs τs' →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs' →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ'_f τ_f →
      (res' = false → LftDead Γ (some α')) →
      Subtype D Δ Γ Α Λ v v'
  | cyclicResBorrow : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β β' : Option Lifetime}
      {τ_f_0 τ_f τ'_f τ_p : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      v' = .cyclicResBorrow ℓ Α_c β₀ β' τ_f_0 τ'_f τ_p τs' →
      LftGe Γ β β' → List.IsPrefix τs τs' →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ'_f τ_f →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs' →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrow : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_b v'_b : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      v' = .activatedResBorrow α' τ'_p β' τ'_f v'_b →
      SubtypeGhost D Δ Γ Α (.resBorrow α τ_p β τ_f)
        (.resBorrow α' τ'_p β' τ'_f) →
      Subtype D Δ Γ Α Λ v_b v'_b →
      HasTypeGhostPol D Δ Γ (.pm Γ) Α v'_b (.mutBorrow β' τ'_f τ'_p) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrowLeft : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      LftDead Γ α →
      Subtype D Δ Γ Α Λ v_b v' →
      v'.toBC = .mutBorrow β τ_f τ_p →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrowRight : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v' = .activatedResBorrow α τ_p β τ_f v →
      HasTypeGhostPol D Δ Γ (.pm Γ) Α v (.mutBorrow β τ_f τ_p) →
      Subtype D Δ Γ Α Λ v v'
  | resLoan : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_c v'_c : Value}
      {res res' vis vis' : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      v' = .resLoan res' ℓ α₀ α' τ'_p v'_c vis' β₀ β' τ_f τs' →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ'_p τ_p →
      Subtype D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) (insert ℓ Λ) v_c v'_c →
      List.IsPrefix τs τs' → subtypeSequence D Δ Γ Α τ_f τs' →
      (res' = false → LftDead Γ α') →
      (res' = false → ForgettablePol D Δ Γ (.pm Γ) ∅ true v'_c) →
      (res' = false → HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v'_c τ'_p) →
      (vis' = false → LftDead Γ β') →
      Subtype D Δ Γ Α Λ v v'
  | cyclicResLoan : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_c : Value}
      {vis vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β β' : Lifetime}
      {τ_f : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      v' = .cyclicResLoan vis' ℓ Α_c β₀ β' τ_f τs' v_c →
      LftLe Γ (some β) (some β') →
      List.IsPrefix τs τs' → subtypeSequence D Δ Γ Α τ_f τs' →
      (vis' = false → LftDead Γ (some β')) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoan : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_l v'_l : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      v' = .activatedResLoan α' τ'_p τ'_c β' τ'_f v'_l →
      SubtypeGhost D Δ Γ Α (.resLoan α τ_p τ_c β τ_f)
        (.resLoan α' τ'_p τ'_c β' τ'_f) →
      LftDead Γ α' →
      Subtype D Δ Γ Α Λ v_l v'_l →
      HasTypeGhostPol D Δ Γ (.pm Γ) Α v'_l (.mutLoan β' τ'_f) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoanLeft : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      ForgettableGhost D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      LftDead Γ α →
      Subtype D Δ Γ Α Λ v_l v' →
      v'.toBC = .mutLoan β τ_f →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoanRight : ∀ {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v' = .activatedResLoan α τ_p τ_c β τ_f v →
      LftDead Γ α →
      BC.Compat D τ_p τ_c → BC.Compat D τ_c τ_f →
      HasTypeGhostPol D Δ Γ (.pm Γ) Α v (.mutLoan β τ_f) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {Α : BC.LftSet}
        {Λ : Finset LoanId} {v v' v_inner v'_inner : Value},
      v = .box v_inner →
      v' = .box v'_inner →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FnPtr: only the visible type changes, and stays a function
      pointer type; the initial visible type is unchanged. The value is re-pinned: the new
      view is checked against the signature of the function itself (`Pin`, with
      `allowDead = true`), protected in `Γ_b`. -/
  | fnPtr : ∀ {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {f : String}
      {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 : BC.Value} {n' : Nat}
      {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ' : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs τ'_fn τ_fn_0 →
      τ'_fn = .fnPtr n' C' τs' τ' →
      Pin D Δ Γ f τs τ'_fn true →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ_b : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ_b →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      ForgettablePol D Δ Γ (.pm Γ) Α false v'_inner →
      CompatType D v'_inner τ_b →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot-Bot-Empty -/
  | botBotEmpty : ∀ {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat D τ τ_b →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot-Bot-Value -/
  | botBotValue : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ' : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ' →
      BC.Compat D τ τ' →
      Subtype D Δ Γ Α Λ v_inner w_inner →
      ForgettablePol D Δ Γ (.pm Γ) Α false w_inner →
      CompatType D w_inner τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner →
      LftDead Γ α →
      Subtype D Δ Γ Α (insert ℓ Λ) v_inner v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan-Right -/
  | virtualMutLoanRight : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α α v'_inner τ_f τ_seq →
      BC.LftLive Γ α →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      ForgettablePol D Δ Γ (.pm Γ) Α true v'_inner →
      /- RC-8: read in `kill(Γ, α)`, protected in `Γ`. -/
      SubtypeGhostPol D Δ (Γ.kill (some α)) (.pm Γ) Α v'_inner.toBC τ_f →
      subtypeSequence D Δ Γ Α τ_f τ_seq →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FakeMutableLoan-Right -/
  | fakeMutLoanRight : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Option Lifetime},
      v = v_inner →
      v' = .fakeMutLoan α v'_inner →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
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
  | tuple : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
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
      additionally compare by BC subtyping. Fields evolve pointwise, and folded
      targets retain the declared field types. -/
  | adt : ∀ {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {T : String} {n : Nat} {cons cons' : Bool}
      {αs? αs'? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs vs' : List Value},
      v = .adt T n cons αs? τs vs →
      v' = .adt T n cons' αs'? τs' vs' →
      (cons = true ↔ αs? = none) →
      (cons' = true ↔ αs'? = none) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (∀ αs αs', αs? = some αs → αs'? = some αs' →
        SubtypeGhost D Δ Γ Α (.adt T αs τs) (.adt T αs' τs')) →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          vs[k]
          vs'[k]) →
      (cons' = false →
        ∃ T_d αs', αs'? = some αs' ∧ D.HasTypeDecl T T_d ∧
        αs'.length = T_d.lifetimes.length ∧
        n < T_d.constructors.length ∧
        ∀ (τf : List BC.Value), T_d.fieldTypes n αs' τs' = τf →
          ∀ k (hk : k < vs'.length) (hk' : k < τf.length),
            HasTypeGhostPol D Δ Γ (.pm Γ) Α vs'[k] τf[k]) →
      Subtype D Δ Γ Α Λ v v'
  | symbolicElim : ∀ {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {s : SymbolId} {v_lit : Literal},
      v = .lit (some (s, true)) v_lit →
      v' = .lit (some (s, false)) v_lit →
      Subtype D Δ Γ Α Λ v v'
  | symbolicSubtype : ∀ {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {s : SymbolId} {vis : Bool}
      {v_lit v'_lit : Literal},
      v = .lit (some (s, vis)) v_lit →
      v' = .lit (some (s, vis)) v'_lit →
      Subtype D Δ Γ Α Λ (.lit none v_lit) (.lit none v'_lit) →
      Subtype D Δ Γ Α Λ v v'
  | ifThenElse : ∀ {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {source target v v' : Value} {s : SymbolId} {b : Bool}
      {τ_i_0 τ τ' : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ_i_0 τ' →
      Subtype D Δ Γ Α Λ v v' →
      SubtypeGhost D Δ Γ Α τ τ' →
      Subtype D Δ Γ Α Λ source target

/-- Forgettability of an LLBC^α value at the polarity `ε`, `Γ, Α ⊢_inside^ε v ≤ ⊥` (RC-16a).
    The structural judgement
    mirrors BC forgettability: `inside` records whether the current position is inside a
    mutable borrow, and `Α` is the same set of enclosing target-side shared-loan lifetimes
    that subtyping carries. It has no environment parameter and performs no loan lookup.
    It is a member of the mixed judgements, at a polarity `ε` which every rule passes
    unchanged to its premises: its premises on BC types are read in the mixed
    forgettability `⊢_ghost` of `Γ` at `ε` (`ForgettableGhostPol`), its give-back comparisons
    (`Forgettable-MutableBorrow`, `Forgettable-CyclicMutableBorrow`) and the typing of the
    content of a reserved loan (`Forgettable-ReservedLoan`) in the mixed subtyping at
    `G = Γ.ghosts` and `ε` (in the lifted `kill(Γ, β^?)` and `kill(Γ, α^?)` for the first and
    the last, with the same `ε`, so that `±Γ` keeps the protection context `Γ`), and its
    lifetime premises in `Γ`. `Forgettable` is its instance at `∘` (the evaluation rules);
    the invariant and the subtyping rules which re-establish it read it at `±Γ`.

    Note that at `inside = true` the index is inert: `Forgettable-SharedLoan`'s first
    disjunct always fires, so `Forgettable Α true v ↔ Forgettable ∅ true v`. The rules
    where the choice of index is load-bearing are the `inside = false` ones. -/
@[rules "LLBCα forgettability rules", "Forgettable",
  typst "jforgetv" [true, true, true, true, true, true, true]]
inductive ForgettablePol (D : BC.DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Polarity → BC.LftSet → Bool → Value → Prop where
  /-- Forgettable-Var -/
  | var : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet}
      {inside : Bool} {v v_inner : Value} {name : String},
      v = .var name v_inner →
      TyVarForget Δ name →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-Literal -/
  | lit : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {q : Option (SymbolId × Bool)} {lv : Literal},
      v = .lit q lv →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c →
      ForgettableGhostPol D Δ Γ ε Α inside (.mutBorrow β τ_p τ_c) →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ β₀ β τ_f τ_seq →
      ForgettableGhostPol D Δ Γ ε Α inside
        (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c β τ_f τ_seq →
      ForgettableGhostPol D Δ Γ ε Α inside
        (.mutLoan β (latestFuture τ_f τ_seq)) →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-CyclicMutableBorrow: a cyclic mutable borrow is a dead borrow,
      so this matches BC's `Forgettable-MutableBorrow-Endable` at the empty
      lifetime. The obligation uses the stored current type `τ_c`, not a new
      conversion of the retained value. -/
  | cyclicMutBorrow : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      SubtypeGhostPol D Δ Γ ε ∅ τ_c τ_p →
      ForgettableGhostPol D Δ Γ ε Α true τ_c →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v v_inner : Value} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan β₀ β v_inner τ_f τ_seq →
      ForgettableGhostPol D Δ Γ ε Α inside
        (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      ForgettablePol D Δ Γ ε Α inside v_inner →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-FakeMutableLoan -/
  | fakeMutLoan : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v v_inner : Value} {β : Option Lifetime},
      v = .fakeMutLoan β v_inner →
      (inside = true ∨ LftDead Γ β) →
      ForgettablePol D Δ Γ ε Α inside v_inner →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-SharedLoan.

      Only a *visible* shared loan carries the loan obligation: BC does not see a
      hidden one at all (`ToBc-SharedLoan-Hidden`), so forgetting it is exactly
      forgetting its content. -/
  | shrLoan : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v v_inner : Value} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime},
      v = .shrLoan vis ℓ β v_inner →
      (vis = true → inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) →
      ForgettablePol D Δ Γ ε Α inside v_inner →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {ℓ : LoanId} {β₀ : Lifetime} {τ₀ : BC.Value}
      {β : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ β₀ τ₀ β τ →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ₀ τ : BC.Value},
      v = .deadShrBorrow β τ₀ τ →
      ForgettablePol D Δ Γ ε Α inside v
  | resBorrow : ∀ {Γ : LftCtx} {ε : Polarity}
      {Α : BC.LftSet} {inside res : Bool} {v : Value} {ℓ : LoanId}
      {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      ForgettableGhostPol D Δ Γ ε Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) →
      ForgettablePol D Δ Γ ε Α inside v
  | activatedResBorrow : ∀ {Γ : LftCtx} {ε : Polarity}
      {Α : BC.LftSet} {inside : Bool} {v v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      ForgettableGhostPol D Δ Γ ε Α inside (.resBorrow α τ_p β τ_f) →
      ForgettablePol D Δ Γ ε Α inside v_b →
      ForgettablePol D Δ Γ ε Α inside v
  | cyclicResBorrow : ∀ {Γ : LftCtx} {ε : Polarity}
      {Α : BC.LftSet} {inside : Bool} {v : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      ForgettableGhostPol D Δ Γ ε Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) →
      ForgettablePol D Δ Γ ε Α inside v
  | resLoan : ∀ {Γ : LftCtx} {ε : Polarity}
      {Α : BC.LftSet} {inside : Bool} {v v_c : Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value} {τs : List BC.Value},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      HasTypeMixed D Δ (Γ.kill α) Γ.ghosts ε ∅ v_c τ_p →
      ForgettablePol D Δ Γ ε ∅ true v_c →
      ForgettableGhostPol D Δ Γ ε Α inside
        (.mutLoan β (latestFuture τ_f τs)) →
      ForgettablePol D Δ Γ ε Α inside v
  | activatedResLoan : ∀ {Γ : LftCtx} {ε : Polarity}
      {Α : BC.LftSet} {inside : Bool} {v v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      ForgettableGhostPol D Δ Γ ε Α inside (.resLoan α τ_p τ_c β τ_f) →
      ForgettablePol D Δ Γ ε Α inside v_l →
      ForgettablePol D Δ Γ ε Α inside v
  | cyclicResLoan : ∀ {Γ : LftCtx} {ε : Polarity}
      {Α : BC.LftSet} {inside : Bool} {v v_c : Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      ForgettableGhostPol D Δ Γ ε Α inside (.mutLoan (some β) (latestFuture τ_f τs)) →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-Box -/
  | box : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v v_inner : Value},
      v = .box v_inner →
      ForgettablePol D Δ Γ ε Α true v_inner →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-Bottom -/
  | bot : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {v_inner : Option Value} {τ : BC.Value},
      v = .bot v_inner τ →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-FnPtr -/
  | fnPtr : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {f : String} {τs : List BC.Value}
      {τ_fn τ_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ i (hi : i < vs.length),
        ForgettablePol D Δ Γ ε Α inside vs[i]) →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-MutableBorrow: the structural counterpart of the canonical BC rule. -/
  | mutBorrow : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ β₀ β τ_p_0 τ_p v_c →
      SubtypeMixed D Δ (Γ.kill β) Γ.ghosts ε ∅ v_c.toBC τ_p →
      ForgettablePol D Δ Γ ε ∅ true v_c →
      ForgettablePol D Δ Γ ε Α inside v
  /-- Forgettable-Adt -/
  | adt : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {vs : List Value},
      v = .adt T n cons αs? τs vs →
      D.HasTypeDecl T T_d →
      /- The type arguments carry the declared arity, the value names its
         constructor, and the fields have the declared layout -- the same facts
         `Value.WellFormed` records for an ADT value. Whichever of
         `ForgettableMixed-Adt` and `ForgettableMixed-Cons` the converted value
         meets, these are the premises it needs. -/
      (cons = true ↔ αs? = none) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (hn : n < T_d.constructors.length) →
      (hlenvs : vs.length = (T_d.ctor n).fields.length) →
      -- guarded to match `Value.toBC` exactly: since the value names its
      -- constructor it converts to `BC.Value.cons` precisely when it is seen as
      -- a constructor application, in which case `ForgettableMixed-Cons` applies
      -- and its remaining premises are the ones above; otherwise it converts to
      -- the folded `BC.Value.adt` and must satisfy `ForgettableMixed-Adt` outright
      (cons = false →
        ∃ αs, αs? = some αs ∧ T_d.lifetimes.length = αs.length ∧
          ForgettableGhostPol D Δ Γ ε Α inside (.adt T (αs.map BC.LftVar.ofOpt) τs)) →
      (∀ k (hk : k < vs.length), ForgettablePol D Δ Γ ε Α inside vs[k]) →
      ForgettablePol D Δ Γ ε Α inside v
  | ifThenElse : ∀ {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet}
      {inside : Bool} {source v : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      ForgettablePol D Δ Γ ε Α inside v →
      ForgettableGhostPol D Δ Γ ε Α inside τ →
      ForgettablePol D Δ Γ ε Α inside source

end

/-- `𝒟, Δ, Γ, Α ⊢_inside v ≤ ⊥`: the LLBCα value forgettability at the polarity `∘` (the
    evaluation rules; RC-16a). -/
@[typst "jforgetv" [true, true, true, true, true, true]]
abbrev Forgettable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (inside : Bool) (v : Value) : Prop :=
  ForgettablePol D Δ Γ .circ Α inside v

/-- Successive subtyping steps whose targets realize the stored BC future
    views, ending at `v_f`. The intermediate values are valid in some lifetime
    context (`∃ Γ'. Γ' ⊢ valid(v')`). -/
@[typst "psubtyped_val_sequence" [true, true, true, true, true, true, true, true] false]
def subtypedValSequence (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (Λ : Finset LoanId) (v : Value) : List BC.Value → Value → Prop
  | [], v_f => v = v_f
  | τ :: τ_seq, v_f =>
      ∃ v', Subtype D Δ Γ Α Λ v v' ∧ v'.toBC = τ ∧
        (∃ Γ' : BC.LftCtx, v'.AllValidLifetimes Γ') ∧
        subtypedValSequence D Δ Γ Α (Λ ∪ v.loanSet) v' τ_seq v_f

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
attribute [docRule "CyclicMutableBorrow"] Subtype.cyclicMutBorrow
attribute [docRule "SharedBorrow"] Subtype.shrBorrow
attribute [docRule "DeadSharedBorrow"] Subtype.deadShrBorrow
attribute [docRule "MutableLoan"] Subtype.mutLoan
attribute [docRule "CyclicMutableLoan"] Subtype.cyclicMutLoan
attribute [docRule "VirtualMutableLoan"] Subtype.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Subtype.fakeMutLoan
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
attribute [docRule "Bot-Bot-Empty"] Subtype.botBotEmpty
attribute [docRule "Bot-Bot-Value"] Subtype.botBotValue
attribute [docRule "SharedLoan-Dead-Left"] Subtype.shrLoanDeadLeft
attribute [docRule "VirtualMutableLoan-Right"] Subtype.virtualMutLoanRight
attribute [docRule "FakeMutableLoan-Right"] Subtype.fakeMutLoanRight
attribute [docRule "SharedLoan-Right"] Subtype.shrLoanRight
attribute [docRule "Tuple"] Subtype.tuple
attribute [docRule "Adt"] Subtype.adt
attribute [docRule "Symbolic-Elim"] Subtype.symbolicElim
attribute [docRule "SymbolicSubtype"] Subtype.symbolicSubtype
attribute [docRule "IfThenElse"] Subtype.ifThenElse
attribute [docRule "Var"] ForgettablePol.var
attribute [docRule "Literal"] ForgettablePol.lit
attribute [docRule "DeadMutableBorrow"] ForgettablePol.deadMutBorrow
attribute [docRule "MutableLoan"] ForgettablePol.mutLoan
attribute [docRule "CyclicMutableLoan"] ForgettablePol.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] ForgettablePol.cyclicMutBorrow
attribute [docRule "VirtualMutableLoan"] ForgettablePol.virtualMutLoan
attribute [docRule "FakeMutableLoan"] ForgettablePol.fakeMutLoan
attribute [docRule "SharedLoan"] ForgettablePol.shrLoan
attribute [docRule "SharedBorrow"] ForgettablePol.shrBorrow
attribute [docRule "DeadSharedBorrow"] ForgettablePol.deadShrBorrow
attribute [docRule "ReservedBorrow"] ForgettablePol.resBorrow
attribute [docRule "ActivatedReservedBorrow"] ForgettablePol.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] ForgettablePol.cyclicResBorrow
attribute [docRule "ReservedLoan"] ForgettablePol.resLoan
attribute [docRule "ActivatedReservedLoan"] ForgettablePol.activatedResLoan
attribute [docRule "CyclicReservedLoan"] ForgettablePol.cyclicResLoan
attribute [docRule "Box"] ForgettablePol.box
attribute [docRule "Bottom"] ForgettablePol.bot
attribute [docRule "FnPtr"] ForgettablePol.fnPtr
attribute [docRule "Tuple"] ForgettablePol.tuple
attribute [docRule "MutableBorrow"] ForgettablePol.mutBorrow
attribute [docRule "Adt"] ForgettablePol.adt
attribute [docRule "IfThenElse"] ForgettablePol.ifThenElse
attribute [docRule "Literal"] SharedSubtypeVTP.lit
attribute [docRule "Var"] SharedSubtypeVTP.var
attribute [docRule "MutableBorrow"] SharedSubtypeVTP.mutBorrow
attribute [docRule "CyclicMutableBorrow"] SharedSubtypeVTP.cyclicMutBorrow
attribute [docRule "DeadMutableBorrow"] SharedSubtypeVTP.deadMutBorrow
attribute [docRule "SharedBorrow"] SharedSubtypeVTP.shrBorrow
attribute [docRule "DeadSharedBorrow"] SharedSubtypeVTP.deadShrBorrow
attribute [docRule "MutableLoan"] SharedSubtypeVTP.mutLoan
attribute [docRule "VirtualMutableLoan"] SharedSubtypeVTP.virtualMutLoan
attribute [docRule "CyclicMutableLoan"] SharedSubtypeVTP.cyclicMutLoan
attribute [docRule "FakeMutableLoan"] SharedSubtypeVTP.fakeMutLoan
attribute [docRule "VirtualMutableLoan-Skip"] SharedSubtypeVTP.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"] SharedSubtypeVTP.fakeMutLoanSkip
attribute [docRule "SharedLoan"] SharedSubtypeVTP.shrLoan
attribute [docRule "ReservedBorrow"] SharedSubtypeVTP.resBorrow
attribute [docRule "CyclicReservedBorrow"] SharedSubtypeVTP.cyclicResBorrow
attribute [docRule "ActivatedReservedBorrow"] SharedSubtypeVTP.activatedResBorrow
attribute [docRule "ActivatedReservedBorrow-Skip"] SharedSubtypeVTP.activatedResBorrowSkip
attribute [docRule "ReservedBorrow-Right"] SharedSubtypeVTP.resBorrowRight
attribute [docRule "ReservedLoan"] SharedSubtypeVTP.resLoan
attribute [docRule "CyclicReservedLoan"] SharedSubtypeVTP.cyclicResLoan
attribute [docRule "ActivatedReservedLoan"] SharedSubtypeVTP.activatedResLoan
attribute [docRule "ActivatedReservedLoan-Skip"] SharedSubtypeVTP.activatedResLoanSkip
attribute [docRule "ReservedLoan-Dead-Right"] SharedSubtypeVTP.resLoanDeadRight
attribute [docRule "Box"] SharedSubtypeVTP.box
attribute [docRule "Tuple"] SharedSubtypeVTP.tuple
attribute [docRule "FnPtr"] SharedSubtypeVTP.fnPtr
attribute [docRule "Bot-Bot"] SharedSubtypeVTP.botBot
attribute [docRule "Bot-Enter"] SharedSubtypeVTP.botEnter
attribute [docRule "Bot"] SharedSubtypeVTP.bot
attribute [docRule "SharedLoan-Left"] SharedSubtypeVTP.shrLoanLeft
attribute [docRule "MutableLoan-Right"] SharedSubtypeVTP.mutLoanRight
attribute [docRule "SharedLoan-Right"] SharedSubtypeVTP.shrLoanRight
attribute [docRule "Adt"] SharedSubtypeVTP.adt
attribute [docRule "Cons"] SharedSubtypeVTP.cons
attribute [docRule "Symbolic-Elim"] SharedSubtypeVTP.symbolicElim
attribute [docRule "SymbolicSubtype"] SharedSubtypeVTP.symbolicSubtype
attribute [docRule "IfThenElse-True"] SharedSubtypeVTP.ifThenElseTrue
attribute [docRule "IfThenElse-False"] SharedSubtypeVTP.ifThenElseFalse

end BorrowCheck.LLBCA

end
