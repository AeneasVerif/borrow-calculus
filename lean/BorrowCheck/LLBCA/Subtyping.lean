module

public import Mathlib.Data.Finset.Basic
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.ExtSubtyping
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe)

/-- `ghost_view(𝒟, v, τ)`: `τ` is `toBC(v)` in which ghost types (the currents of dead and
    cyclic mutable borrows and of activated reserved loans, and the BC branches of
    if-then-else values) may be replaced by compatible types. -/
@[rules "LLBCα ghost views", "GhostView", typst "pghostview" [true, true, true] false]
inductive GhostView (D : BC.DeclCtx) : Value → BC.Value → Prop where
  /-- GhostView-Refl -/
  | refl : ∀ {source : Value} {target : BC.Value},
      target = source.toBC →
      GhostView D source target
  /-- GhostView-Box -/
  | box : ∀ {source : Value} {target : BC.Value} {v : Value} {τ : BC.Value},
      source = .box v →
      target = .box τ →
      GhostView D v τ →
      GhostView D source target
  /-- GhostView-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {source : Value} {target : BC.Value} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_c : BC.Value},
      source = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      target = .mutBorrow α τ_p τ'_c →
      BC.Compat D τ_c τ'_c →
      GhostView D source target
  /-- GhostView-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {source : Value} {target : BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_c : BC.Value} {v_c : Value},
      source = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      target = .mutBorrow α τ_p τ'_c →
      BC.Compat D τ_c τ'_c →
      GhostView D source target
  /-- GhostView-ActivatedReservedLoan -/
  | activatedResLoan : ∀ {source : Value} {target : BC.Value} {α β : Option Lifetime} {τ_p τ_c τ'_c τ_f : BC.Value} {v_l : Value},
      source = .activatedResLoan α τ_p τ_c β τ_f v_l →
      target = .resLoan α τ_p τ'_c β τ_f →
      BC.Compat D τ_c τ'_c →
      GhostView D source target
  /-- GhostView-IfThenElse-True -/
  | ifThenElseTrue : ∀ {source : Value} {target : BC.Value} {s : SymbolId} {v : Value} {τ_i_0 τ τ' τ_v : BC.Value},
      source = .ifThenElse s true v τ_i_0 τ →
      target = .ifThenElse s τ_v τ' →
      GhostView D v τ_v →
      BC.Compat D τ τ' →
      GhostView D source target
  /-- GhostView-IfThenElse-False -/
  | ifThenElseFalse : ∀ {source : Value} {target : BC.Value} {s : SymbolId} {v : Value} {τ_i_0 τ τ' τ_v : BC.Value},
      source = .ifThenElse s false v τ_i_0 τ →
      target = .ifThenElse s τ' τ_v →
      GhostView D v τ_v →
      BC.Compat D τ τ' →
      GhostView D source target
  /-- GhostView-MutableBorrow -/
  | mutBorrow : ∀ {source : Value} {target : BC.Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Value} {v_c : Value},
      source = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      target = .mutBorrow α τ_p τ_c →
      GhostView D v_c τ_c →
      GhostView D source target
  /-- GhostView-ReservedLoan -/
  | resLoan : ∀ {source : Value} {target : BC.Value} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {vis : Bool}
      {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      source = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      target = .resLoan α τ_p τ_c β (latestFuture τ_f τs) →
      GhostView D v_c τ_c →
      GhostView D source target
  /-- GhostView-FakeMutableLoan -/
  | fakeMutLoan : ∀ {source : Value} {target : BC.Value} {α : Option Lifetime} {v : Value} {τ : BC.Value},
      source = .fakeMutLoan α v →
      target = .mutLoan α τ →
      GhostView D v τ →
      GhostView D source target
  /-- GhostView-SharedLoan -/
  | shrLoan : ∀ {source : Value} {target : BC.Value} {ℓ : LoanId} {α : Option Lifetime} {v : Value} {τ : BC.Value},
      source = .shrLoan true ℓ α v →
      target = .shrLoan α τ →
      GhostView D v τ →
      GhostView D source target
  /-- GhostView-SharedLoan-Hidden -/
  | shrLoanHidden : ∀ {source : Value} {target : BC.Value} {ℓ : LoanId} {α : Option Lifetime} {v : Value} {τ : BC.Value},
      source = .shrLoan false ℓ α v →
      target = τ →
      GhostView D v τ →
      GhostView D source target
  /-- GhostView-Tuple -/
  | tuple : ∀ {source : Value} {target : BC.Value} {vs : List Value} {τs : List BC.Value},
      source = .tuple vs →
      target = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length), GhostView D vs[i] τs[i]) →
      GhostView D source target
  /-- GhostView-Adt -/
  | adt : ∀ {source : Value} {target : BC.Value} {T : String} {n : Nat} {αs? : Option (List (Option Lifetime))}
      {τs : List BC.Value} {υs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
      {κs : List BC.Value},
      source = .adt T n true αs? τs υs ηs τ_h_0? →
      target = .cons T n τs κs →
      (hlen : υs.length = κs.length) →
      (∀ k (hk : k < υs.length), GhostView D υs[k] κs[k]) →
      GhostView D source target

/-- `ghost_step(𝒟, Δ, Γ, v, v')`: `v'` is `v` with its ghost type replaced by a
    compatible, valid and well-formed type, which also becomes its pin (if any). -/
@[rules "LLBCα ghost steps", "GhostStep", typst "pghoststep" [true, true, true, true, true] false]
inductive GhostStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  /-- GhostStep-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_c : BC.Value},
      source = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      target = .deadMutBorrow α τ_p_0 τ_p τ'_c τ'_c →
      BC.Compat D τ_c τ'_c →
      τ'_c.AllValidLifetimes Γ →
      τ'_c.WellFormed D Δ.toBC →
      GhostStep D Δ Γ source target
  /-- GhostStep-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_c : BC.Value} {v_c : Value},
      source = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      target = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ'_c τ'_c v_c →
      BC.Compat D τ_c τ'_c →
      τ'_c.AllValidLifetimes Γ →
      τ'_c.WellFormed D Δ.toBC →
      GhostStep D Δ Γ source target
  /-- GhostStep-ActivatedReservedLoan -/
  | activatedResLoan : ∀ {α β : Option Lifetime} {τ_p τ_c τ'_c τ_f : BC.Value} {v_l : Value},
      source = .activatedResLoan α τ_p τ_c β τ_f v_l →
      target = .activatedResLoan α τ_p τ'_c β τ_f v_l →
      BC.Compat D τ_c τ'_c →
      τ'_c.AllValidLifetimes Γ →
      τ'_c.WellFormed D Δ.toBC →
      GhostStep D Δ Γ source target
  /-- GhostStep-IfThenElse -/
  | ifThenElse : ∀ {s : SymbolId} {b : Bool} {v : Value} {τ_i_0 τ τ' : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v τ' τ' →
      BC.Compat D τ τ' →
      τ'.AllValidLifetimes Γ →
      τ'.WellFormed D Δ.toBC →
      GhostStep D Δ Γ source target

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
  | .adt _ _ _ none _ vs ηs _ =>
      Values.AllValidLifetimes Γ vs ∧ ∀ η ∈ ηs, BC.LftLive Γ η
  | .adt _ _ _ (some αs) τs vs ηs τ_h_0? =>
      (∀ α ∈ αs, BC.LftLiveOpt Γ α) ∧
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧ Values.AllValidLifetimes Γ vs ∧
      (∀ η ∈ ηs, BC.LftLive Γ η) ∧
      ∀ τ_h_0, τ_h_0? = some τ_h_0 → τ_h_0.AllValidLifetimes Γ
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

/-- The stored future views form a chain of ordinary BC subtypes. -/
@[typst "psubtype_sequence" [true, true, true, true, true, true] false]
def subtypeSequence (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet) :
    BC.Value → List BC.Value → Prop
  | _, [] => True
  | τ, τ' :: τ_seq =>
      BC.Subtype D Δ.toBC Γ Α τ τ' ∧ subtypeSequence D Δ Γ Α τ' τ_seq

/-- Shared subtyping from an LLBC^α value to a BC type, `Γ ⊢ v ≤ˢ τ`. This judgement is
    fully environment-free: live mutable/shared borrows use their stored initial
    lifetime/type views, and dead and cyclic mutable/shared borrows their retained lifetime
    and pinned initial type views, so no rule looks up a matching loan. -/
@[rules "Shared subtyping from LLBCα values to BC types", "SharedSubtype",
  typst "jshared_type" [true, true, true, true, true]]
inductive SharedSubtypeVT : BC.DeclCtx → TyVarCtx → LftCtx → Value → BC.Value → Prop where
  /-- SharedSubtype-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {transparent : Bool} {lit : BC.Literal.Val} {τ_lit : BC.Literal.Ty},
      v = .lit none ⟨transparent, lit⟩ →
      τ = .lit τ_lit →
      BC.SharedSubtype D Δ.toBC Γ (.lit (.val lit)) (.lit τ_lit) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {name : String} {v_inner : Value},
      v = .var name v_inner →
      τ = .var name →
      Δ.Contains name →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      BC.SharedSubtype D Δ.toBC Γ τ'_p τ_p_0 →
      SharedSubtypeVT D Δ Γ v_c τ'_c →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ'_p τ_p_0 →
      BC.SharedSubtype D Δ.toBC Γ τ_c_0 τ'_c →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ'_p τ_p_0 →
      BC.SharedSubtype D Δ.toBC Γ τ_c_0 τ'_c →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-SharedBorrow (uses the borrow's stored initial view `τ₀`, not a
      loan lookup). -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ_b τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ (some α₀) β →
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ₀ τ_b τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ v τ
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
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVT D Δ Γ v_inner τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-VirtualMutableLoan-Skip -/
  | virtualMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {v_inner : Value}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-FakeMutableLoan-Skip -/
  | fakeMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {v_inner : Value},
      v = .fakeMutLoan α v_inner →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-SharedLoan (the lifetimes of the shared loans are unconstrained) -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
      {v_inner : Value}
      {τ' : BC.Value},
      v = .shrLoan vis ℓ α v_inner →
      τ = .shrLoan β τ' →
      SharedSubtypeVT D Δ Γ v_inner τ' →
      SharedSubtypeVT D Δ Γ v τ
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      LftLe Γ (some α₀) α' → LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs → BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f_0 →
      BC.SharedSubtype D Δ.toBC Γ (.resBorrow α' τ_view β' τ'_f) τ →
      SharedSubtypeVT D Δ Γ v τ
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value}
      {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {β' : Option Lifetime},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β' τ'_f τ'_c →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f_0 →
      BC.SharedSubtype D Δ.toBC Γ τ_view τ'_c →
      SharedSubtypeVT D Δ Γ v τ
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_b : Value} {τ τ_p τ'_p τ_f τ'_f : BC.Value}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      τ = .resBorrow α' τ'_p β' τ'_f →
      SharedSubtypeVT D Δ Γ v_b (.mutBorrow β' τ'_f τ'_p) →
      SharedSubtypeVT D Δ Γ v τ
  | activatedResBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_b : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      SharedSubtypeVT D Δ Γ v_b τ → SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      SharedSubtypeVT D Δ Γ v (.mutBorrow β τ_f τ_p) →
      SharedSubtypeVT D Δ Γ v τ
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v_c : Value}
      {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value}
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
      {v v_c : Value} {τ τ_f τ_view : BC.Value} {τs : List BC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      LftLe Γ (some β₀) β' → τ_view ∈ τ_f :: τs →
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β' τ_view) τ →
      SharedSubtypeVT D Δ Γ v τ
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v_l : Value} {τ τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value}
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
      {v v_l : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      SharedSubtypeVT D Δ Γ v_l τ → SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      SharedSubtypeVT D Δ Γ v (.mutLoan β τ_f) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVT D Δ Γ v_inner τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vs : List Value} {τs : List BC.Value},
      v = .tuple vs →
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length),
        SharedSubtypeVT D Δ Γ vs[i] τs[i]) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-FnPtr: the pinned initial visible type `τ_fn,0` of the
      pointer, which subtyping does not change, is compared with the BC shared
      subtyping judgement. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ' : BC.Value}
      {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
      {n : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_out : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      τ' = .fnPtr n C' τs' τ'_out →
      BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ' →
      SharedSubtypeVT D Δ Γ v τ'
  /-- SharedSubtype-Bot-Bot -/
  | botBot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat D τ₀ τ_b →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Bot-Enter -/
  | botEnter : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {τ_b : BC.Value},
      τ = .bot τ_b →
      CompatType D v τ_b →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-SharedLoan-Left -/
  | shrLoanLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value},
      v = .shrLoan vis ℓ α v_inner →
      SharedSubtypeVT D Δ Γ v_inner τ →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      SharedSubtypeVT D Δ (Γ.kill α) v τ' →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-SharedLoan-Right (no dead premise) -/
  | shrLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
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
      not. Without it the rule is vacuous at a nullary constructor, where
      `fieldTypes` is empty for *every* instantiation. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {αs' : List (Option Lifetime)} {τs' τf : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value},
      v = .adt T n cons αs? τs vs ηs τ_h_0? →
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      T_d.ctorExists n = [] →
      /- `σ` has no entry for the existential lifetimes (there is none), hence the
         empty instantiation `[]`. -/
      T_d.fieldTypes n αs' τs' [] = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        SharedSubtypeVT D Δ Γ vs[k] τf[k]) →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Adt-Exists: a folded value of a constructor with existential
      lifetimes is viewed through its pinned header only (its fields are not
      inspected). The pinned header, unlike the current header, is unchanged by
      `Subtype-Adt`. -/
  | adtExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {τ_h_0 : BC.Value},
      v = .adt T n false (some αs) τs vs ηs (some τ_h_0) →
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      T_d.ctorExists n ≠ [] →
      BC.SharedSubtype D Δ.toBC Γ τ_h_0 (.adt T (αs'.map BC.LftVar.ofOpt) τs') →
      SharedSubtypeVT D Δ Γ v τ
  /-- SharedSubtype-Cons: as for `SharedSubtype-Adt`, the two argument vectors are
      related by compatibility rather than by shared subtyping. Everything that
      consumes this premise needs only compatibility out of it, and being
      symmetric it survives `Subtype-Adt` moving the value's arguments -- which
      an ordering premise does not. -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
      {τ : BC.Value} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {μs : List BC.Value},
      v = .adt T n cons αs? τs vs ηs τ_h_0? →
      τ = .cons T n τs' μs →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (cons = true ∨ ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.ctorExists n = []) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ Γ vs[k] μs[k]) →
      SharedSubtypeVT D Δ Γ v τ
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .lit τ_lit →
      SharedSubtypeVT D Δ Γ (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVT D Δ Γ v τ
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .symbolic s τ_lit →
      SharedSubtypeVT D Δ Γ (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVT D Δ Γ v τ
  | ifThenElseTrue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      source = .ifThenElse s true v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      SharedSubtypeVT D Δ Γ v τ'₀ →
      BC.SharedSubtype D Δ.toBC Γ τ_i_0 τ'₁ →
      SharedSubtypeVT D Δ Γ source target
  | ifThenElseFalse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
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
      {τ_p_0 τ_p τ'_p : BC.Value} {v_c v'_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      v' = .mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c →
      LftGe Γ α β →
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p →
      Subtype D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) (insert ℓ Λ) v_c v'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      v' = .deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c →
      LftGe Γ α β →
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p →
      BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      v' = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ'_p τ_c_0 τ'_c v_c →
      LftGe Γ α β →
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p →
      BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Ghost -/
  | ghost : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value},
      Γ.sealed = false →
      GhostStep D Δ Γ v v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α β : Option Lifetime} {τ τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ α₀ τ₀ β τ' →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ₀ τ τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ →
      v' = .deadShrBorrow β τ₀ τ' →
      LftGe Γ α β →
      BC.SharedSubtype D Δ.toBC Γ τ τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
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
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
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
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α₀ α β : Lifetime}
      {τ_f : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      v' = .virtualMutLoan α₀ β v'_inner τ_f τ'_seq →
      LftLe Γ (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      /- BC's counterpart `Subtype-MutableLoan-Right` keeps `Α`. -/
      BC.Subtype D Δ.toBC (Γ.kill (some α₀)) Α v'_inner.toBC τ_f →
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
      {τ_f : BC.Value} {τ_s : List BC.Value} (vl : List Value),
      v = .virtualMutLoan α₀ α v_inner τ_f τ_s →
      LftDead Γ (some α) →
      (hlen : vl.length = (τ_f :: τ_s).length + 1) →
      vl[0] = v_inner →
      vl[(τ_f :: τ_s).length] = v' →
      (∀ i (hi : i < (τ_f :: τ_s).length),
        Subtype D Δ Γ.seal Α (accumulatedLoanSet Λ vl i) vl[i] vl[i + 1]) →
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
      Subtype D Δ Γ.seal (if vis' then insert β Α else Α) (insert ℓ Λ) v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {res res' : Bool} {ℓ : LoanId} {α₀ α α' β₀ : Lifetime} {β β' : Option Lifetime}
      {τ_p τ_f_0 τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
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
      {τ_f_0 τ_f τ'_f τ_p : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      v' = .cyclicResBorrow ℓ Α_c β₀ β' τ_f_0 τ'_f τ_p τs' →
      LftGe Γ β β' → List.IsPrefix τs τs' →
      BC.Subtype D Δ.toBC Γ ∅ τ'_f τ_f →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs' →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_b v'_b : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      v' = .activatedResBorrow α' τ'_p β' τ'_f v'_b →
      BC.Subtype D Δ.toBC Γ Α (.resBorrow α τ_p β τ_f)
        (.resBorrow α' τ'_p β' τ'_f) →
      Subtype D Δ Γ Α Λ v_b v'_b →
      BC.Subtype D Δ.toBC Γ Α v'_b.toBC (.mutBorrow β' τ'_f τ'_p) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrowLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      LftDead Γ α →
      Subtype D Δ Γ Α Λ v_b v' →
      v'.toBC = .mutBorrow β τ_f τ_p →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v' = .activatedResBorrow α τ_p β τ_f v →
      BC.Subtype D Δ.toBC Γ Α v.toBC (.mutBorrow β τ_f τ_p) →
      Subtype D Δ Γ Α Λ v v'
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_c v'_c : Value}
      {res res' vis vis' : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f : BC.Value}
      {τs τs' : List BC.Value},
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
      {τ_f : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      v' = .cyclicResLoan vis' ℓ Α_c β₀ β' τ_f τs' v_c →
      LftLe Γ (some β) (some β') →
      List.IsPrefix τs τs' → subtypeSequence D Δ Γ Α τ_f τs' →
      (vis' = false → LftDead Γ (some β')) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_l v'_l : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value},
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
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      LftDead Γ α →
      Subtype D Δ Γ Α Λ v_l v' →
      v'.toBC = .mutLoan β τ_f →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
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
      {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 : BC.Value} {n' : Nat}
      {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ' : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs τ'_fn τ_fn_0 →
      τ'_fn = .fnPtr n' C' τs' τ' →
      BC.Subtype D Δ.toBC Γ ∅ τ_fn τ'_fn →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ_b : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ_b →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Forgettable D Δ Γ Α false v'_inner →
      CompatType D v'_inner τ_b →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot-Bot-Empty -/
  | botBotEmpty : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat D τ τ_b →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot-Bot-Value -/
  | botBotValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ' : BC.Value},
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
      Subtype D Δ Γ.seal Α (insert ℓ Λ) v_inner v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan-Right -/
  | virtualMutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α α v'_inner τ_f τ_seq →
      BC.LftLive Γ α →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Forgettable D Δ Γ Α true v'_inner →
      BC.Subtype D Δ.toBC (Γ.kill (some α)) Α v'_inner.toBC τ_f →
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
      Subtype D Δ Γ.seal (if vis then insert α Α else Α) (insert ℓ Λ) v_inner v'_inner →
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
      additionally compare by BC subtyping. A fold pins the new header, which
      subtyping then keeps. Fields evolve pointwise, and folded targets retain
      the declared field types. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {T : String} {n : Nat} {cons cons' : Bool}
      {αs? αs'? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs vs' : List Value} {ηs ηs' : List Lifetime} {τ_h_0? τ'_h_0? : Option BC.Value},
      v = .adt T n cons αs? τs vs ηs τ_h_0? →
      v' = .adt T n cons' αs'? τs' vs' ηs' τ'_h_0? →
      (cons = true ↔ αs? = none) →
      (cons' = true ↔ αs'? = none) →
      Γ.HiddenStep cons ηs cons' ηs' →
      (cons' = true → ηs' ≠ [] →
        ∃ T_d, D.HasTypeDecl T T_d ∧ ηs'.length = (T_d.ctorExists n).length) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (∀ αs αs', αs? = some αs → αs'? = some αs' →
        BC.Subtype D Δ.toBC Γ Α (.adt T αs τs) (.adt T αs' τs')) →
      (cons' = true → τ'_h_0? = none) →
      (∀ αs', αs'? = some αs' ∧ cons' = false →
        τ'_h_0? =
          if cons then (if ηs' ≠ [] then some (.adt T αs' τs') else none) else τ_h_0?) →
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
        ηs'.length = (T_d.ctorExists n).length ∧
        ∀ (τf : List BC.Value), T_d.fieldTypes n αs' τs' (ηs'.map some) = τf →
          ∀ k (hk : k < vs'.length) (hk' : k < τf.length),
            -- `HasType D Δ Γ Α vs'[k] τf[k]`, inlined: it is defined after this
            -- mutual block.
            BC.Subtype D Δ.toBC Γ Α vs'[k].toBC τf[k]) →
      Subtype D Δ Γ Α Λ v v'
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {s : SymbolId} {v_lit : Literal},
      v = .lit (some (s, true)) v_lit →
      v' = .lit (some (s, false)) v_lit →
      Subtype D Δ Γ Α Λ v v'
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {s : SymbolId} {vis : Bool}
      {v_lit v'_lit : Literal},
      v = .lit (some (s, vis)) v_lit →
      v' = .lit (some (s, vis)) v'_lit →
      Subtype D Δ Γ Α Λ (.lit none v_lit) (.lit none v'_lit) →
      Subtype D Δ Γ Α Λ v v'
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {source target v v' : Value} {s : SymbolId} {b : Bool}
      {τ_i_0 τ τ' : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ_i_0 τ' →
      Subtype D Δ Γ Α Λ v v' →
      BC.Subtype D Δ.toBC Γ Α τ τ' →
      Subtype D Δ Γ Α Λ source target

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
      {v : Value} {q : Option (SymbolId × Bool)} {lv : Literal},
      v = .lit q lv →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ β₀ β τ_f τ_seq →
      BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c β τ_f τ_seq →
      BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan β (latestFuture τ_f τ_seq)) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-CyclicMutableBorrow: as a dead mutable borrow, a cyclic mutable
      borrow has no premise on its ghost current. -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_inner : Value} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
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
      {v : Value} {ℓ : LoanId} {β₀ : Lifetime} {τ₀ : BC.Value}
      {β : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ β₀ τ₀ β τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ₀ τ : BC.Value},
      v = .deadShrBorrow β τ₀ τ →
      Forgettable D Δ Γ Α inside v
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside res : Bool} {v : Value} {ℓ : LoanId}
      {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) →
      Forgettable D Δ Γ Α inside v
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      BC.Forgettable D Δ.toBC Γ Α inside (.resBorrow α τ_p β τ_f) →
      Forgettable D Δ Γ Α inside v_b →
      Forgettable D Δ Γ Α inside v
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) →
      Forgettable D Δ Γ Α inside v
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v v_c : Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p κ_c τ_c τ_f : BC.Value} {τs : List BC.Value} {H V : Finset Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      (H \ V ≠ ∅ → Value.NotInHiddenLists α v_c) →
      V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
        optionalLifetimeSet α) = ∅ →
      H ⊆ v_c.hiddenLists ∪ V → Value.LocalVis H v_c → GhostView D v_c κ_c →
      BC.Subtype D Δ.toBC (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill α) ∅
        κ_c τ_c →
      ExtSubtype .permissive D Δ.toBC
        (BC.ExtLftCtx.mk (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill α) H ∅ ∅)
        ∅ .regular τ_c τ_p →
      Forgettable D Δ (Γ.extendC (LftOptConstraint.leSet α (H \ V)))
        (BC.LftSet.filterLe Γ α Α) true v_c →
      BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan β (latestFuture τ_f τs)) →
      Forgettable D Δ Γ Α inside v
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan β τ_f) →
      Forgettable D Δ Γ Α inside v_l →
      Forgettable D Δ Γ Α inside v
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {Α : BC.LftSet} {inside : Bool} {v v_c : Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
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
      {v : Value} {v_inner : Option Value} {τ : BC.Value},
      v = .bot v_inner τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-FnPtr -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {f : String} {τs : List BC.Value}
      {τ_fn τ_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ i (hi : i < vs.length),
        Forgettable D Δ Γ Α inside vs[i]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-MutableBorrow: the structural counterpart of BC's
      ExtForgettable-MutableBorrow (without reveal): the content, read through a ghost view,
      may be subtyped, then folded with some lifetimes `H` of its hidden lists or of a set `V`
      of fresh lifetimes, in a context without the constraints on the lifetimes of its hidden
      lists, and is forgettable assuming that the lifetimes of `H ∖ V` outlive the borrow
      (as in ExtForgettable-Cons-Exists). -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p κ_c τ_c : BC.Value} {H V : Finset Lifetime},
      v = .mutBorrow ℓ β₀ β τ_p_0 τ_p v_c →
      (H \ V ≠ ∅ → Value.NotInHiddenLists β v_c) →
      V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
        optionalLifetimeSet β) = ∅ →
      H ⊆ v_c.hiddenLists ∪ V → Value.LocalVis H v_c → GhostView D v_c κ_c →
      BC.Subtype D Δ.toBC (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill β) ∅
        κ_c τ_c →
      ExtSubtype .permissive D Δ.toBC
        (BC.ExtLftCtx.mk (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill β) H ∅ ∅)
        ∅ .regular τ_c τ_p →
      Forgettable D Δ (Γ.extendC (LftOptConstraint.leSet β (H \ V)))
        (BC.LftSet.filterLe Γ β Α) true v_c →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Adt -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
      {v : Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value},
      v = .adt T n cons αs? τs vs ηs τ_h_0? →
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
      -- constructor it converts to `BC.Value.cons` precisely when it is seen as
      -- a constructor application, in which case `BC.Forgettable-Cons` applies
      -- and its remaining premises are the ones above; otherwise it converts to
      -- the folded `BC.Value.adt` and must satisfy `BC.Forgettable-Adt` outright
      (cons = false →
        ∃ αs, αs? = some αs ∧ T_d.lifetimes.length = αs.length ∧
          BC.Forgettable D Δ.toBC Γ Α inside (.adt T (αs.map BC.LftVar.ofOpt) τs)) →
      (∀ k (hk : k < vs.length), Forgettable D Δ Γ Α inside vs[k]) →
      Forgettable D Δ Γ Α inside v
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
      {inside : Bool} {source v : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      Forgettable D Δ Γ Α inside v →
      Forgettable D Δ Γ Α inside source

end

/-- Successive subtyping steps whose targets realize the stored BC future
    views, ending at `v_f`. Only the first step is in `Γ`, the following ones are
    in `Γ.seal`. The intermediate values are valid in some lifetime
    context (`∃ Γ'. Γ' ⊢ valid(v')`). -/
@[typst "psubtyped_val_sequence" [true, true, true, true, true, true, true, true] false]
def subtypedValSequence (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (Λ : Finset LoanId) (v : Value) : List BC.Value → Value → Prop
  | [], v_f => v = v_f
  | τ :: τ_seq, v_f =>
      ∃ v', Subtype D Δ Γ Α Λ v v' ∧ v'.toBC = τ ∧
        (∃ Γ' : LftCtx, v'.AllValidLifetimes Γ') ∧
        subtypedValSequence D Δ Γ.seal Α (Λ ∪ v.loanSet) v' τ_seq v_f

/-- Typing of an LLBC^α value as a BC type: exact conversion followed by
    ordinary BC subtyping. -/
@[typst "phas_type" [true, true, true, true, true, true]]
def HasType (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Value) : Prop :=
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
attribute [docRule "Ghost"] Subtype.ghost
attribute [docRule "Refl"] GhostView.refl
attribute [docRule "Box"] GhostView.box
attribute [docRule "DeadMutableBorrow"] GhostView.deadMutBorrow
attribute [docRule "CyclicMutableBorrow"] GhostView.cyclicMutBorrow
attribute [docRule "ActivatedReservedLoan"] GhostView.activatedResLoan
attribute [docRule "IfThenElse-True"] GhostView.ifThenElseTrue
attribute [docRule "IfThenElse-False"] GhostView.ifThenElseFalse
attribute [docRule "MutableBorrow"] GhostView.mutBorrow
attribute [docRule "ReservedLoan"] GhostView.resLoan
attribute [docRule "FakeMutableLoan"] GhostView.fakeMutLoan
attribute [docRule "SharedLoan"] GhostView.shrLoan
attribute [docRule "SharedLoan-Hidden"] GhostView.shrLoanHidden
attribute [docRule "Tuple"] GhostView.tuple
attribute [docRule "Adt"] GhostView.adt
attribute [docRule "DeadMutableBorrow"] GhostStep.deadMutBorrow
attribute [docRule "CyclicMutableBorrow"] GhostStep.cyclicMutBorrow
attribute [docRule "ActivatedReservedLoan"] GhostStep.activatedResLoan
attribute [docRule "IfThenElse"] GhostStep.ifThenElse
attribute [docRule "Var"] Forgettable.var
attribute [docRule "Literal"] Forgettable.lit
attribute [docRule "DeadMutableBorrow"] Forgettable.deadMutBorrow
attribute [docRule "MutableLoan"] Forgettable.mutLoan
attribute [docRule "CyclicMutableLoan"] Forgettable.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] Forgettable.cyclicMutBorrow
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
attribute [docRule "IfThenElse"] Forgettable.ifThenElse
attribute [docRule "Literal"] SharedSubtypeVT.lit
attribute [docRule "Var"] SharedSubtypeVT.var
attribute [docRule "MutableBorrow"] SharedSubtypeVT.mutBorrow
attribute [docRule "CyclicMutableBorrow"] SharedSubtypeVT.cyclicMutBorrow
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
attribute [docRule "Bot"] SharedSubtypeVT.bot
attribute [docRule "SharedLoan-Left"] SharedSubtypeVT.shrLoanLeft
attribute [docRule "MutableLoan-Right"] SharedSubtypeVT.mutLoanRight
attribute [docRule "SharedLoan-Right"] SharedSubtypeVT.shrLoanRight
attribute [docRule "Adt"] SharedSubtypeVT.adt
attribute [docRule "Adt-Exists"] SharedSubtypeVT.adtExists
attribute [docRule "Cons"] SharedSubtypeVT.cons
attribute [docRule "Symbolic-Elim"] SharedSubtypeVT.symbolicElim
attribute [docRule "SymbolicSubtype"] SharedSubtypeVT.symbolicSubtype
attribute [docRule "IfThenElse-True"] SharedSubtypeVT.ifThenElseTrue
attribute [docRule "IfThenElse-False"] SharedSubtypeVT.ifThenElseFalse

end BorrowCheck.LLBCA

end
