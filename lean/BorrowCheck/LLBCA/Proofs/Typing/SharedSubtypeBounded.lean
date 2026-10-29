/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBounded — a bounded copy of the LLBCα shared
  subtyping judgement (Lean-only proof device).

  `SharedSubtypeVTB U` is `SharedSubtypeVT` in which every SharedSubtype-Lower node, from
  `shared-exists(ρ)` to a shorter mode, requires `Γ ⊢ ρ ≤ u` for every bound `u ∈ U`, and in which
  crossing a mutable borrow (SharedSubtype-MutableBorrow-Exists) or a reserved loan
  (SharedSubtype-ReservedLoan-Exists) of initial lifetime `α₀` adds `α₀` to the bounds. The
  content lifetime `μ` of a SharedSubtype-ReservedLoan-Exists node, and the longer mode
  `shared-exists(μ)` of a pinned step (`PinB`), are bounded by `U` as well. For the
  view of the content of a shared loan, `U` holds the lifetime of a shared loan above it and the
  initial lifetimes of the mutable borrows and reserved loans crossed in between: the hidden
  constraints a Lower node relies on are then admissible as in `hidden_constraints_valid`, so the
  saturation of the hidden constraints provides them (`Value.SatBelowBound.toSatBelowModes`).
  Every bounded view is a view (`SharedSubtypeVTB.toVT`), and every strict view is bounded
  (`SharedSubtypeVT.toVTB_strict`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMono
public import BorrowCheck.LLBCA.Proofs.Typing.SatBelowMode

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe)

/-- Lean-only: the pinned relation `Pin` whose steps in a longer mode `shared-exists(μ)`
    (when `m = shared-exists(ρ)`, `ρ ≤ μ`) are bounded by `U`: `Γ ⊢ μ ≤ u` for every `u ∈ U`.
    Proof-only. -/
def PinB (U : List (Option Lifetime)) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx)
    (Α : BC.LftSet) (m : BC.ExtSubtypeMode) (τ_a τ_b : BC.Value) : Prop :=
  Relation.ReflTransGen
    (fun τ τ' => ∃ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode),
      (m' = m ∨ ∃ ρ μ, m = .sharedExists ρ ∧ m' = .sharedExists μ ∧ LftLe Γ.ctx ρ μ ∧
        ∀ u ∈ U, LftLe Γ.ctx μ u) ∧
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m' τ τ')
    τ_a τ_b

/-- Lean-only: `SharedSubtypeVT` whose SharedSubtype-Lower nodes are bounded by `U` (see the
    module docstring). Proof-only. -/
inductive SharedSubtypeVTB :
    List (Option Lifetime) → BC.DeclCtx → TyVarCtx → LftCtx → BC.ExtSubtypeMode → Value →
      BC.Value → Prop where
  /-- SharedSubtype-Literal (bounded copy) -/
  | lit : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {transparent : Bool} {lit : BC.Literal.Val} {τ_lit : BC.Literal.Ty},
      v = .lit none ⟨transparent, lit⟩ →
      τ = .lit τ_lit →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.lit (.val lit)) (.lit τ_lit) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Var (bounded copy) -/
  | var : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {name : String} {v_inner : Value},
      v = .var name v_inner →
      τ = .var name →
      Δ.Contains name →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-MutableBorrow (bounded copy) -/
  | mutBorrow : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      SharedSubtypeVTB U D Δ Γ m.strict v_c τ'_c →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-MutableBorrow-Exists (bounded copy) -/
  | mutBorrowExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {γ β : Option Lifetime} {τ_p_0 τ_p τ''_p τ''_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ (some α₀) γ →
      LftGe Γ (some α₀) β →
      BC.Compat D τ_p_0 τ''_p →
      SharedSubtypeVTB (some α₀ :: U) D Δ Γ (BC.ExtSubtypeMode.cross Γ m γ) v_c τ''_c →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutBorrow γ τ''_p τ''_c) (.mutBorrow β τ'_p τ'_c) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-CyclicMutableBorrow (bounded copy) -/
  | cyclicMutBorrow : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-CyclicMutableBorrow-Exists (bounded copy) -/
  | cyclicMutBorrowExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      PinB U D Δ (.ext Γ) ∅ m (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-DeadMutableBorrow (bounded copy) -/
  | deadMutBorrow : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {ηs : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-DeadMutableBorrow-Exists (bounded copy) -/
  | deadMutBorrowExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {ηs : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      PinB U D Δ (.ext Γ) ∅ m (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-SharedBorrow (bounded copy) -/
  | shrBorrow : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {β : Option Lifetime} {τ_b τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow (some α₀) τ₀) (.shrBorrow β τ') →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-DeadSharedBorrow (bounded copy) -/
  | deadShrBorrow : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {β : Option Lifetime} {τ₀ τ_b τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow α τ₀) (.shrBorrow β τ') →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-MutableLoan (bounded copy) -/
  | mutLoan : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-MutableLoan-Exists (bounded copy) -/
  | mutLoanExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-VirtualMutableLoan (bounded copy) -/
  | virtualMutLoan : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-VirtualMutableLoan-Exists (bounded copy) -/
  | virtualMutLoanExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-CyclicMutableLoan (bounded copy) -/
  | cyclicMutLoan : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-FakeMutableLoan (bounded copy) -/
  | fakeMutLoan : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVTB U D Δ Γ m.strict v_inner τ' →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-FakeMutableLoan-Exists (bounded copy) -/
  | fakeMutLoanExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      SharedSubtypeVTB U D Δ Γ .sharedStrict v_inner τ' →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-VirtualMutableLoan-Skip (bounded copy) -/
  | virtualMutLoanSkip : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α₀ α : Lifetime} {v_inner : Value} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      SharedSubtypeVTB U D Δ Γ m v_inner τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-FakeMutableLoan-Skip (bounded copy) -/
  | fakeMutLoanSkip : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {v_inner : Value},
      v = .fakeMutLoan α v_inner →
      SharedSubtypeVTB U D Δ Γ m v_inner τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-SharedLoan (bounded copy) -/
  | shrLoan : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .shrLoan vis ℓ α v_inner →
      τ = .shrLoan β τ' →
      SharedSubtypeVTB U D Δ Γ m v_inner τ' →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ReservedBorrow (bounded copy) -/
  | resBorrow : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      LftLe Γ (some α₀) α' →
      LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resBorrow α' τ_view β' τ'_f) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ReservedBorrow-Exists (bounded copy) -/
  | resBorrowExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {ρ : Option Lifetime} {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      m = .sharedExists ρ →
      LftLe Γ ρ α' →
      LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resBorrow α' τ_view β' τ'_f) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-CyclicReservedBorrow (bounded copy) -/
  | cyclicResBorrow : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value} {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β' τ'_f τ'_c →
      LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_view τ'_c →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-CyclicReservedBorrow-Exists (bounded copy) -/
  | cyclicResBorrowExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {ρ : Option Lifetime} {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value} {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β' τ'_f τ'_c →
      m = .sharedExists ρ →
      LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      PinB U D Δ (.ext Γ) ∅ m (.mutBorrow (some β₀) τ_f_0 τ_view) (.mutBorrow β' τ'_f τ'_c) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ActivatedReservedBorrow (bounded copy) -/
  | activatedResBorrow : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_b : Value} {τ τ_p τ'_p τ_f τ'_f : BC.Value} {α : Option Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      τ = .resBorrow α' τ'_p β' τ'_f →
      SharedSubtypeVTB U D Δ Γ m v_b (.mutBorrow β' τ'_f τ'_p) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ActivatedReservedBorrow-Skip (bounded copy) -/
  | activatedResBorrowSkip : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_b : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      SharedSubtypeVTB U D Δ Γ m v_b τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ReservedBorrow-Right (bounded copy) -/
  | resBorrowRight : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      SharedSubtypeVTB U D Δ Γ m v (.mutBorrow β τ_f τ_p) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ReservedLoan (bounded copy) -/
  | resLoan : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_c : Value} {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α : Option Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      LftGe Γ (some α₀) α' →
      LftLe Γ (some β₀) β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVTB U D Δ Γ m.strict v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ReservedLoan-Exists (bounded copy) -/
  | resLoanExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_c : Value} {ρ : Option Lifetime} {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α : Option Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime} {μ : Option Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      m = .sharedExists ρ →
      LftLe Γ ρ μ →
      (∀ u ∈ U, LftLe Γ μ u) →
      LftGe Γ (some α₀) α' →
      LftLe Γ ρ β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVTB (some α₀ :: U) D Δ Γ (BC.ExtSubtypeMode.cross Γ (.sharedExists μ) α') v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-CyclicReservedLoan (bounded copy) -/
  | cyclicResLoan : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_c : Value} {τ τ_f τ_view : BC.Value} {τs : List BC.Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      LftLe Γ (some β₀) β' →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β' τ_view) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-CyclicReservedLoan-Exists (bounded copy) -/
  | cyclicResLoanExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_c : Value} {ρ : Option Lifetime} {τ τ_f τ_view : BC.Value} {τs : List BC.Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      m = .sharedExists ρ →
      LftLe Γ ρ β' →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β' τ_view) τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ActivatedReservedLoan (bounded copy) -/
  | activatedResLoan : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_l : Value} {τ τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value} {α : Option Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      τ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftDead Γ α' →
      BC.Compat D τ_p τ'_p →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_c τ'_c →
      SharedSubtypeVTB U D Δ Γ m v_l (.mutLoan β' τ'_f) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ActivatedReservedLoan-Skip (bounded copy) -/
  | activatedResLoanSkip : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_l : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      SharedSubtypeVTB U D Δ Γ m v_l τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Ghost (bounded copy) -/
  | ghost : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v₀ : Value} {τ : BC.Value} {ηs : List Lifetime},
      v = .ghost v₀ ηs →
      SharedSubtypeVTB U D Δ Γ m v₀ τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ReservedLoan-Dead-Right (bounded copy) -/
  | resLoanDeadRight : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      SharedSubtypeVTB U D Δ Γ m v (.mutLoan β τ_f) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Box (bounded copy) -/
  | box : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVTB U D Δ Γ m v_inner τ' →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Tuple (bounded copy) -/
  | tuple : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vs : List Value} {τs : List BC.Value},
      v = .tuple vs →
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length), SharedSubtypeVTB U D Δ Γ m vs[i] τs[i]) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-FnPtr: (bounded copy) -/
  | fnPtr : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ' : BC.Value} {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {n : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_out : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      τ' = .fnPtr n C' τs' τ'_out →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_fn_0 τ' →
      SharedSubtypeVTB U D Δ Γ m v τ'
  /-- SharedSubtype-Bot-Bot (bounded copy) -/
  | botBot : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat D τ₀ τ_b →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Bot-Enter (bounded copy) -/
  | botEnter : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVTB U D Δ Γ m v_inner τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Bot (bounded copy) -/
  | bot : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {τ_b : BC.Value},
      τ = .bot τ_b →
      CompatType D v τ_b →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-SharedLoan-Left (bounded copy) -/
  | shrLoanLeft : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value},
      v = .shrLoan vis ℓ α v_inner →
      SharedSubtypeVTB U D Δ Γ m v_inner τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-MutableLoan-Right (bounded copy) -/
  | mutLoanRight : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      SharedSubtypeVTB U D Δ (Γ.kill α) .sharedStrict v τ' →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-SharedLoan-Right (bounded copy) -/
  | shrLoanRight : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {τ' : BC.Value},
      τ = .shrLoan α τ' →
      SharedSubtypeVTB U D Δ Γ m v τ' →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-MutableLoan-Right-Exists (bounded copy) -/
  | mutLoanRightExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α : Option Lifetime} {τ₁ τ' : BC.Value},
      τ = .mutLoan α τ' →
      m = .sharedExists ρ →
      SharedSubtypeVTB U D Δ Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.mutLoan α τ') →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-ReservedBorrow-Right-Exists (bounded copy) -/
  | resBorrowRightExists : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α β : Option Lifetime} {τ₁ τ_p τ_f : BC.Value},
      τ = .resBorrow α τ_p β τ_f →
      m = .sharedExists ρ →
      SharedSubtypeVTB U D Δ Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.resBorrow α τ_p β τ_f) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Lower: (bounded copy) -/
  | lower : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ ρ' : Option Lifetime},
      m = .sharedExists ρ' →
      LftLe Γ ρ' ρ →
      (∀ u ∈ U, LftLe Γ ρ u) →
      SharedSubtypeVTB U D Δ Γ (.sharedExists ρ) v τ →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Adt: (bounded copy) -/
  | adt : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {αs' : List (Option Lifetime)} {τs' τf : List BC.Value} {vs : List Value} {ηs : List Lifetime},
      v = .adt T n cons αs? τs vs ηs →
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      ηs.length = (T_d.ctorExists n).length →
      (∀ ρ, m = .sharedExists ρ → ∀ l (hl : l < ηs.length), LftGe Γ (some ηs[l]) ρ) →
      T_d.fieldTypes n αs' τs' (ηs.map some) = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length), SharedSubtypeVTB U D Δ Γ m vs[k] τf[k]) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Adt-View: (bounded copy) -/
  | adtView : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {αs' : List (Option Lifetime)} {τs' τf : List BC.Value} {vs : List Value} {ηs : List Lifetime},
      v = .adt T n cons αs? τs vs ηs →
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      m = .sharedExists ρ →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ) = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length), SharedSubtypeVTB U D Δ Γ m vs[k] τf[k]) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Cons: (bounded copy) -/
  | cons : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime} {μs : List BC.Value},
      v = .adt T n cons αs? τs vs ηs →
      τ = .cons T n τs' μs →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVTB U D Δ Γ m vs[k] μs[k]) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-Symbolic-Elim (bounded copy) -/
  | symbolicElim : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool} {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .lit τ_lit →
      SharedSubtypeVTB U D Δ Γ m (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-SymbolicSubtype (bounded copy) -/
  | symbolicSubtype : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool} {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .symbolic s τ_lit →
      SharedSubtypeVTB U D Δ Γ m (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVTB U D Δ Γ m v τ
  /-- SharedSubtype-IfThenElse-True (bounded copy) -/
  | ifThenElseTrue : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      source = .ifThenElse s true v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      SharedSubtypeVTB U D Δ Γ m v τ'₀ →
      PinB U D Δ (.ext Γ) ∅ m τ_i_0 τ'₁ →
      SharedSubtypeVTB U D Δ Γ m source target
  /-- SharedSubtype-IfThenElse-False (bounded copy) -/
  | ifThenElseFalse : ∀ {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      source = .ifThenElse s false v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      PinB U D Δ (.ext Γ) ∅ m τ_i_0 τ'₀ →
      SharedSubtypeVTB U D Δ Γ m v τ'₁ →
      SharedSubtypeVTB U D Δ Γ m source target

/-- A bounded pinned relation is a pinned relation. -/
theorem PinB.toPin {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : PinB U D Δ Γ Α m a b) : Pin D Δ Γ Α m a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih =>
    obtain ⟨X, m', hm, hX⟩ := hs
    refine ih.tail ⟨X, m', ?_, hX⟩
    rcases hm with hm | ⟨ρ, μ, h1, h2, h3, -⟩
    case inl => exact Or.inl hm
    case inr => exact Or.inr ⟨ρ, μ, h1, h2, h3⟩

/-- Weakening the bounds of a bounded pinned relation. -/
theorem PinB.weaken {U₁ U₂ : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hU : U₂ ⊆ U₁) (h : PinB U₁ D Δ Γ Α m a b) : PinB U₂ D Δ Γ Α m a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨X, m', hm, hX⟩ := hs
    refine ih.tail ⟨X, m', ?_, hX⟩
    rcases hm with hm | ⟨ρ, μ, h1, h2, h3, h4⟩
    case inl => exact Or.inl hm
    case inr => exact Or.inr ⟨ρ, μ, h1, h2, h3, fun u hu => h4 u (hU hu)⟩

/-- Outside `shared-exists`, a pinned relation is bounded by any bounds. -/
theorem Pin.toPinB_of_ne {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (hne : ∀ ρ, m ≠ .sharedExists ρ)
    (h : Pin D Δ Γ Α m a b) (U : List (Option Lifetime)) : PinB U D Δ Γ Α m a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨X, m', hm, hX⟩ := hs
    exact ih.tail ⟨X, m', Or.inl (Pin.StepMode.eq_of_ne hne hm), hX⟩

/-- A bounded pinned relation of one step in the mode of the relation, binding nothing. -/
theorem PinB.of_ext {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC Γ Α m a b) : PinB U D Δ Γ Α m a b :=
  Relation.ReflTransGen.single ⟨∅, m, Or.inl rfl, (Chain.empty_ctx Γ).symm ▸ h⟩

/-- Appending a step binding nothing to a bounded pinned relation. -/
theorem PinB.snoc {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b c : BC.Value}
    (h : PinB U D Δ Γ Α m a b) (h' : BC.ExtSubtype D Δ.toBC Γ Α m b c) :
    PinB U D Δ Γ Α m a c :=
  Relation.ReflTransGen.trans h (PinB.of_ext h')

/-- A bounded pinned relation in `shared-exists(ρ)` with `ρ` bounded by `U` is one in every
    shorter mode `shared-exists(ρ')`: its steps become longer steps. -/
theorem PinB.lower {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {ρ ρ' : Option Lifetime} {a b : BC.Value}
    (hle : LftLe Γ.ctx ρ' ρ) (hU : ∀ u ∈ U, LftLe Γ.ctx ρ u)
    (h : PinB U D Δ Γ Α (.sharedExists ρ) a b) : PinB U D Δ Γ Α (.sharedExists ρ') a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨X, m', hm, hX⟩ := hs
    refine ih.tail ⟨X, m', ?_, hX⟩
    rcases hm with hm | ⟨ρ₀, μ, h1, h2, h3, h4⟩
    case inl => exact Or.inr ⟨ρ', ρ, rfl, hm, hle, hU⟩
    case inr =>
      cases h1
      exact Or.inr ⟨ρ', μ, rfl, h2, BC.LftLe.trans hle h3, h4⟩

/-- A bounded pinned relation in `shared-strict` is one in every shared mode. -/
theorem PinB.strict_to_shared {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hm : m.IsShared) (h : PinB U D Δ Γ Α .sharedStrict a b) : PinB U D Δ Γ Α m a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨X, m', hm', hX⟩ := hs
    rcases hm' with rfl | ⟨_, _, h, _⟩
    case inl => exact ih.tail ⟨X, m, Or.inl rfl, BC.ExtSubtype.strict_to_shared hm hX⟩
    case inr => cases h

/-- A bounded view is a view. -/
theorem SharedSubtypeVTB.toVT {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB U D Δ Γ m v τ) : SharedSubtypeVT D Δ Γ m v τ := by
  induction h with
  | lit h0 h1 h2 =>
      exact .lit h0 h1 h2
  | var h0 h1 h2 =>
      exact .var h0 h1 h2
  | mutBorrow h0 h1 h2 h3 h4 ih4 =>
      exact .mutBorrow h0 h1 h2 h3 ih4
  | mutBorrowExists h0 h1 h2 h3 h4 h5 h6 h7 ih6 =>
      exact .mutBorrowExists h0 h1 h2 h3 h4 h5 ih6 h7
  | cyclicMutBorrow h0 h1 h2 h3 h4 =>
      exact .cyclicMutBorrow h0 h1 h2 h3 h4
  | cyclicMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      exact .cyclicMutBorrowExists h0 h1 h2 h3 h4 h5.toPin
  | deadMutBorrow h0 h1 h2 h3 h4 =>
      exact .deadMutBorrow h0 h1 h2 h3 h4
  | deadMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      exact .deadMutBorrowExists h0 h1 h2 h3 h4 h5.toPin
  | shrBorrow h0 h1 h2 h3 =>
      exact .shrBorrow h0 h1 h2 h3
  | deadShrBorrow h0 h1 h2 h3 =>
      exact .deadShrBorrow h0 h1 h2 h3
  | mutLoan h0 h1 h2 h3 =>
      exact .mutLoan h0 h1 h2 h3
  | mutLoanExists h0 h1 h2 h3 h4 =>
      exact .mutLoanExists h0 h1 h2 h3 h4
  | virtualMutLoan h0 h1 h2 h3 =>
      exact .virtualMutLoan h0 h1 h2 h3
  | virtualMutLoanExists h0 h1 h2 h3 h4 =>
      exact .virtualMutLoanExists h0 h1 h2 h3 h4
  | cyclicMutLoan h0 h1 h2 =>
      exact .cyclicMutLoan h0 h1 h2
  | fakeMutLoan h0 h1 h2 h3 ih3 =>
      exact .fakeMutLoan h0 h1 h2 ih3
  | fakeMutLoanExists h0 h1 h2 h3 h4 ih4 =>
      exact .fakeMutLoanExists h0 h1 h2 h3 ih4
  | virtualMutLoanSkip h0 h1 ih1 =>
      exact .virtualMutLoanSkip h0 ih1
  | fakeMutLoanSkip h0 h1 ih1 =>
      exact .fakeMutLoanSkip h0 ih1
  | shrLoan h0 h1 h2 ih2 =>
      exact .shrLoan h0 h1 ih2
  | resBorrow h0 h1 h2 h3 h4 h5 =>
      exact .resBorrow h0 h1 h2 h3 h4 h5
  | resBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      exact .resBorrowExists h0 h1 h2 h3 h4 h5 h6
  | cyclicResBorrow h0 h1 h2 h3 h4 h5 =>
      exact .cyclicResBorrow h0 h1 h2 h3 h4 h5
  | cyclicResBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      exact .cyclicResBorrowExists h0 h1 h2 h3 h4 h5 h6.toPin
  | activatedResBorrow h0 h1 h2 ih2 =>
      exact .activatedResBorrow h0 h1 ih2
  | activatedResBorrowSkip h0 h1 ih1 =>
      exact .activatedResBorrowSkip h0 ih1
  | resBorrowRight h0 h1 ih1 =>
      exact .resBorrowRight h0 ih1
  | resLoan h0 h1 h2 h3 h4 h5 h6 ih4 =>
      exact .resLoan h0 h1 h2 h3 ih4 h5 h6
  | resLoanExists h0 h1 h2 _ h3 h4 h5 h6 h7 h8 ih6 =>
      exact .resLoanExists h0 h1 h2 h3 h4 h5 ih6 h7 h8
  | cyclicResLoan h0 h1 h2 h3 =>
      exact .cyclicResLoan h0 h1 h2 h3
  | cyclicResLoanExists h0 h1 h2 h3 h4 =>
      exact .cyclicResLoanExists h0 h1 h2 h3 h4
  | activatedResLoan h0 h1 h2 h3 h4 h5 ih5 =>
      exact .activatedResLoan h0 h1 h2 h3 h4 ih5
  | activatedResLoanSkip h0 h1 ih1 =>
      exact .activatedResLoanSkip h0 ih1
  | ghost h0 h1 ih1 =>
      exact .ghost h0 ih1
  | resLoanDeadRight h0 h1 h2 h3 h4 ih4 =>
      exact .resLoanDeadRight h0 h1 h2 h3 ih4
  | box h0 h1 h2 ih2 =>
      exact .box h0 h1 ih2
  | tuple h0 h1 h2 h3 ih3 =>
      exact .tuple h0 h1 h2 ih3
  | fnPtr h0 h1 h2 =>
      exact .fnPtr h0 h1 h2
  | botBot h0 h1 h2 =>
      exact .botBot h0 h1 h2
  | botEnter h0 h1 ih1 =>
      exact .botEnter h0 ih1
  | bot h0 h1 =>
      exact .bot h0 h1
  | shrLoanLeft h0 h1 ih1 =>
      exact .shrLoanLeft h0 ih1
  | mutLoanRight h0 h1 ih1 =>
      exact .mutLoanRight h0 ih1
  | shrLoanRight h0 h1 ih1 =>
      exact .shrLoanRight h0 ih1
  | mutLoanRightExists h0 h1 h2 h3 ih2 =>
      exact .mutLoanRightExists h0 h1 ih2 h3
  | resBorrowRightExists h0 h1 h2 h3 ih2 =>
      exact .resBorrowRightExists h0 h1 ih2 h3
  | lower h0 h1 _ h2 ih2 =>
      exact .lower h0 h1 ih2
  | adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih11 =>
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih11
  | adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih10 =>
      exact .adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih10
  | cons h0 h1 h2 h3 h4 h5 ih5 =>
      exact .cons h0 h1 h2 h3 h4 ih5
  | symbolicElim h0 h1 h2 ih2 =>
      exact .symbolicElim h0 h1 ih2
  | symbolicSubtype h0 h1 h2 ih2 =>
      exact .symbolicSubtype h0 h1 ih2
  | ifThenElseTrue h0 h1 h2 h3 ih2 =>
      exact .ifThenElseTrue h0 h1 ih2 h3.toPin
  | ifThenElseFalse h0 h1 h2 h3 ih3 =>
      exact .ifThenElseFalse h0 h1 h2.toPin ih3

/-- A strict view is bounded by any bounds (no SharedSubtype-Lower node occurs in
    `shared-strict`). -/
theorem SharedSubtypeVT.toVTB_strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ m v τ) :
    m = .sharedStrict → ∀ U, SharedSubtypeVTB U D Δ Γ m v τ := by
  induction h with
  | lit h0 h1 h2 =>
      intro hm U
      exact .lit h0 h1 h2
  | var h0 h1 h2 =>
      intro hm U
      exact .var h0 h1 h2
  | mutBorrow h0 h1 h2 h3 h4 ih4 =>
      intro hm U
      exact .mutBorrow h0 h1 h2 h3 (ih4 (by subst hm; rfl) U)
  | mutBorrowExists h0 h1 h2 h3 h4 h5 h6 h7 ih6 =>
      intro hm _
      cases h2.symm.trans hm
  | cyclicMutBorrow h0 h1 h2 h3 h4 =>
      intro hm U
      exact .cyclicMutBorrow h0 h1 h2 h3 h4
  | cyclicMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro hm _
      cases h2.symm.trans hm
  | deadMutBorrow h0 h1 h2 h3 h4 =>
      intro hm U
      exact .deadMutBorrow h0 h1 h2 h3 h4
  | deadMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro hm _
      cases h2.symm.trans hm
  | shrBorrow h0 h1 h2 h3 =>
      intro hm U
      exact .shrBorrow h0 h1 h2 h3
  | deadShrBorrow h0 h1 h2 h3 =>
      intro hm U
      exact .deadShrBorrow h0 h1 h2 h3
  | mutLoan h0 h1 h2 h3 =>
      intro hm U
      exact .mutLoan h0 h1 h2 h3
  | mutLoanExists h0 h1 h2 h3 h4 =>
      intro hm _
      cases h1.symm.trans hm
  | virtualMutLoan h0 h1 h2 h3 =>
      intro hm U
      exact .virtualMutLoan h0 h1 h2 h3
  | virtualMutLoanExists h0 h1 h2 h3 h4 =>
      intro hm _
      cases h1.symm.trans hm
  | cyclicMutLoan h0 h1 h2 =>
      intro hm U
      exact .cyclicMutLoan h0 h1 h2
  | fakeMutLoan h0 h1 h2 h3 ih3 =>
      intro hm U
      exact .fakeMutLoan h0 h1 h2 (ih3 (by subst hm; rfl) U)
  | fakeMutLoanExists h0 h1 h2 h3 h4 ih4 =>
      intro hm _
      cases h2.symm.trans hm
  | virtualMutLoanSkip h0 h1 ih1 =>
      intro hm U
      exact .virtualMutLoanSkip h0 (ih1 (by subst hm; rfl) U)
  | fakeMutLoanSkip h0 h1 ih1 =>
      intro hm U
      exact .fakeMutLoanSkip h0 (ih1 (by subst hm; rfl) U)
  | shrLoan h0 h1 h2 ih2 =>
      intro hm U
      exact .shrLoan h0 h1 (ih2 (by subst hm; rfl) U)
  | resBorrow h0 h1 h2 h3 h4 h5 =>
      intro hm U
      exact .resBorrow h0 h1 h2 h3 h4 h5
  | resBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro hm _
      cases h1.symm.trans hm
  | cyclicResBorrow h0 h1 h2 h3 h4 h5 =>
      intro hm U
      exact .cyclicResBorrow h0 h1 h2 h3 h4 h5
  | cyclicResBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro hm _
      cases h2.symm.trans hm
  | activatedResBorrow h0 h1 h2 ih2 =>
      intro hm U
      exact .activatedResBorrow h0 h1 (ih2 (by subst hm; rfl) U)
  | activatedResBorrowSkip h0 h1 ih1 =>
      intro hm U
      exact .activatedResBorrowSkip h0 (ih1 (by subst hm; rfl) U)
  | resBorrowRight h0 h1 ih1 =>
      intro hm U
      exact .resBorrowRight h0 (ih1 (by subst hm; rfl) U)
  | resLoan h0 h1 h2 h3 h4 h5 h6 ih4 =>
      intro hm U
      exact .resLoan h0 h1 h2 h3 (ih4 (by subst hm; rfl) U) h5 h6
  | resLoanExists h0 h1 h2 h3 h4 h5 h6 h7 h8 ih6 =>
      intro hm _
      cases h1.symm.trans hm
  | cyclicResLoan h0 h1 h2 h3 =>
      intro hm U
      exact .cyclicResLoan h0 h1 h2 h3
  | cyclicResLoanExists h0 h1 h2 h3 h4 =>
      intro hm _
      cases h1.symm.trans hm
  | activatedResLoan h0 h1 h2 h3 h4 h5 ih5 =>
      intro hm U
      exact .activatedResLoan h0 h1 h2 h3 h4 (ih5 (by subst hm; rfl) U)
  | activatedResLoanSkip h0 h1 ih1 =>
      intro hm U
      exact .activatedResLoanSkip h0 (ih1 (by subst hm; rfl) U)
  | ghost h0 h1 ih1 =>
      intro hm U
      exact .ghost h0 (ih1 (by subst hm; rfl) U)
  | resLoanDeadRight h0 h1 h2 h3 h4 ih4 =>
      intro hm U
      exact .resLoanDeadRight h0 h1 h2 h3 (ih4 (by subst hm; rfl) U)
  | box h0 h1 h2 ih2 =>
      intro hm U
      exact .box h0 h1 (ih2 (by subst hm; rfl) U)
  | tuple h0 h1 h2 h3 ih3 =>
      intro hm U
      exact .tuple h0 h1 h2 (fun x0 x1 => ih3 x0 x1 (by subst hm; rfl) U)
  | fnPtr h0 h1 h2 =>
      intro hm U
      exact .fnPtr h0 h1 h2
  | botBot h0 h1 h2 =>
      intro hm U
      exact .botBot h0 h1 h2
  | botEnter h0 h1 ih1 =>
      intro hm U
      exact .botEnter h0 (ih1 (by subst hm; rfl) U)
  | bot h0 h1 =>
      intro hm U
      exact .bot h0 h1
  | shrLoanLeft h0 h1 ih1 =>
      intro hm U
      exact .shrLoanLeft h0 (ih1 (by subst hm; rfl) U)
  | mutLoanRight h0 h1 ih1 =>
      intro hm U
      exact .mutLoanRight h0 (ih1 (by subst hm; rfl) U)
  | shrLoanRight h0 h1 ih1 =>
      intro hm U
      exact .shrLoanRight h0 (ih1 (by subst hm; rfl) U)
  | mutLoanRightExists h0 h1 h2 h3 ih2 =>
      intro hm _
      cases h1.symm.trans hm
  | resBorrowRightExists h0 h1 h2 h3 ih2 =>
      intro hm _
      cases h1.symm.trans hm
  | lower h0 h1 h2 ih2 =>
      intro hm _
      cases h0.symm.trans hm
  | adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih11 =>
      intro hm U
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 x2 => ih11 x0 x1 x2 (by subst hm; rfl) U)
  | adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih10 =>
      intro hm _
      cases h2.symm.trans hm
  | cons h0 h1 h2 h3 h4 h5 ih5 =>
      intro hm U
      exact .cons h0 h1 h2 h3 h4 (fun x0 x1 => ih5 x0 x1 (by subst hm; rfl) U)
  | symbolicElim h0 h1 h2 ih2 =>
      intro hm U
      exact .symbolicElim h0 h1 (ih2 (by subst hm; rfl) U)
  | symbolicSubtype h0 h1 h2 ih2 =>
      intro hm U
      exact .symbolicSubtype h0 h1 (ih2 (by subst hm; rfl) U)
  | ifThenElseTrue h0 h1 h2 h3 ih2 =>
      intro hm U
      exact .ifThenElseTrue h0 h1 (ih2 (by subst hm; rfl) U)
        (h3.toPinB_of_ne (fun _ h => by subst hm; cases h) U)
  | ifThenElseFalse h0 h1 h2 h3 ih3 =>
      intro hm U
      exact .ifThenElseFalse h0 h1 (h2.toPinB_of_ne (fun _ h => by subst hm; cases h) U)
        (ih3 (by subst hm; rfl) U)

/-- Fewer bounds: a view bounded by `U₁` is bounded by every `U₂ ⊆ U₁`. -/
theorem SharedSubtypeVTB.weaken {U₁ : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB U₁ D Δ Γ m v τ) :
    ∀ U₂ : List (Option Lifetime), U₂ ⊆ U₁ → SharedSubtypeVTB U₂ D Δ Γ m v τ := by
  induction h with
  | lit h0 h1 h2 =>
      intro U₂ hU
      exact .lit h0 h1 h2
  | var h0 h1 h2 =>
      intro U₂ hU
      exact .var h0 h1 h2
  | mutBorrow h0 h1 h2 h3 h4 ih4 =>
      intro U₂ hU
      exact .mutBorrow h0 h1 h2 h3 (ih4 U₂ hU)
  | mutBorrowExists h0 h1 h2 h3 h4 h5 h6 h7 ih6 =>
      intro U₂ hU
      exact .mutBorrowExists h0 h1 h2 h3 h4 h5 (ih6 (_ :: U₂) (List.cons_subset_cons _ hU)) h7
  | cyclicMutBorrow h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .cyclicMutBorrow h0 h1 h2 h3 h4
  | cyclicMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .cyclicMutBorrowExists h0 h1 h2 h3 h4 (h5.weaken hU)
  | deadMutBorrow h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .deadMutBorrow h0 h1 h2 h3 h4
  | deadMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .deadMutBorrowExists h0 h1 h2 h3 h4 (h5.weaken hU)
  | shrBorrow h0 h1 h2 h3 =>
      intro U₂ hU
      exact .shrBorrow h0 h1 h2 h3
  | deadShrBorrow h0 h1 h2 h3 =>
      intro U₂ hU
      exact .deadShrBorrow h0 h1 h2 h3
  | mutLoan h0 h1 h2 h3 =>
      intro U₂ hU
      exact .mutLoan h0 h1 h2 h3
  | mutLoanExists h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .mutLoanExists h0 h1 h2 h3 h4
  | virtualMutLoan h0 h1 h2 h3 =>
      intro U₂ hU
      exact .virtualMutLoan h0 h1 h2 h3
  | virtualMutLoanExists h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .virtualMutLoanExists h0 h1 h2 h3 h4
  | cyclicMutLoan h0 h1 h2 =>
      intro U₂ hU
      exact .cyclicMutLoan h0 h1 h2
  | fakeMutLoan h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .fakeMutLoan h0 h1 h2 (ih3 U₂ hU)
  | fakeMutLoanExists h0 h1 h2 h3 h4 ih4 =>
      intro U₂ hU
      exact .fakeMutLoanExists h0 h1 h2 h3 (ih4 U₂ hU)
  | virtualMutLoanSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .virtualMutLoanSkip h0 (ih1 U₂ hU)
  | fakeMutLoanSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .fakeMutLoanSkip h0 (ih1 U₂ hU)
  | shrLoan h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .shrLoan h0 h1 (ih2 U₂ hU)
  | resBorrow h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .resBorrow h0 h1 h2 h3 h4 h5
  | resBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro U₂ hU
      exact .resBorrowExists h0 h1 h2 h3 h4 h5 h6
  | cyclicResBorrow h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .cyclicResBorrow h0 h1 h2 h3 h4 h5
  | cyclicResBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro U₂ hU
      exact .cyclicResBorrowExists h0 h1 h2 h3 h4 h5 (h6.weaken hU)
  | activatedResBorrow h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .activatedResBorrow h0 h1 (ih2 U₂ hU)
  | activatedResBorrowSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .activatedResBorrowSkip h0 (ih1 U₂ hU)
  | resBorrowRight h0 h1 ih1 =>
      intro U₂ hU
      exact .resBorrowRight h0 (ih1 U₂ hU)
  | resLoan h0 h1 h2 h3 h4 h5 h6 ih4 =>
      intro U₂ hU
      exact .resLoan h0 h1 h2 h3 (ih4 U₂ hU) h5 h6
  | resLoanExists h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih7 =>
      intro U₂ hU
      exact .resLoanExists h0 h1 h2 (fun u hu => h3 u (hU hu)) h4 h5 h6
        (ih7 (_ :: U₂) (List.cons_subset_cons _ hU)) h8 h9
  | cyclicResLoan h0 h1 h2 h3 =>
      intro U₂ hU
      exact .cyclicResLoan h0 h1 h2 h3
  | cyclicResLoanExists h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .cyclicResLoanExists h0 h1 h2 h3 h4
  | activatedResLoan h0 h1 h2 h3 h4 h5 ih5 =>
      intro U₂ hU
      exact .activatedResLoan h0 h1 h2 h3 h4 (ih5 U₂ hU)
  | activatedResLoanSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .activatedResLoanSkip h0 (ih1 U₂ hU)
  | ghost h0 h1 ih1 =>
      intro U₂ hU
      exact .ghost h0 (ih1 U₂ hU)
  | resLoanDeadRight h0 h1 h2 h3 h4 ih4 =>
      intro U₂ hU
      exact .resLoanDeadRight h0 h1 h2 h3 (ih4 U₂ hU)
  | box h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .box h0 h1 (ih2 U₂ hU)
  | tuple h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .tuple h0 h1 h2 (fun x0 x1 => ih3 x0 x1 U₂ hU)
  | fnPtr h0 h1 h2 =>
      intro U₂ hU
      exact .fnPtr h0 h1 h2
  | botBot h0 h1 h2 =>
      intro U₂ hU
      exact .botBot h0 h1 h2
  | botEnter h0 h1 ih1 =>
      intro U₂ hU
      exact .botEnter h0 (ih1 U₂ hU)
  | bot h0 h1 =>
      intro U₂ hU
      exact .bot h0 h1
  | shrLoanLeft h0 h1 ih1 =>
      intro U₂ hU
      exact .shrLoanLeft h0 (ih1 U₂ hU)
  | mutLoanRight h0 h1 ih1 =>
      intro U₂ hU
      exact .mutLoanRight h0 (ih1 U₂ hU)
  | shrLoanRight h0 h1 ih1 =>
      intro U₂ hU
      exact .shrLoanRight h0 (ih1 U₂ hU)
  | mutLoanRightExists h0 h1 h2 h3 ih2 =>
      intro U₂ hU
      exact .mutLoanRightExists h0 h1 (ih2 U₂ hU) h3
  | resBorrowRightExists h0 h1 h2 h3 ih2 =>
      intro U₂ hU
      exact .resBorrowRightExists h0 h1 (ih2 U₂ hU) h3
  | lower h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .lower h0 h1 (fun u hu => h2 u (hU hu)) (ih3 U₂ hU)
  | adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih11 =>
      intro U₂ hU
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 x2 => ih11 x0 x1 x2 U₂ hU)
  | adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih10 =>
      intro U₂ hU
      exact .adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun x0 x1 x2 => ih10 x0 x1 x2 U₂ hU)
  | cons h0 h1 h2 h3 h4 h5 ih5 =>
      intro U₂ hU
      exact .cons h0 h1 h2 h3 h4 (fun x0 x1 => ih5 x0 x1 U₂ hU)
  | symbolicElim h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .symbolicElim h0 h1 (ih2 U₂ hU)
  | symbolicSubtype h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .symbolicSubtype h0 h1 (ih2 U₂ hU)
  | ifThenElseTrue h0 h1 h2 h3 ih2 =>
      intro U₂ hU
      exact .ifThenElseTrue h0 h1 (ih2 U₂ hU) (h3.weaken hU)
  | ifThenElseFalse h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .ifThenElseFalse h0 h1 (h2.weaken hU) (ih3 U₂ hU)

/-- Lean-only: the hidden constraints justified inside `v` (as in `hidden_constraints_valid`)
    below every lifetime which is not in `H` and below every bound of `U` are entailed by `Γ'`:
    the saturation of the hidden constraints at the bounds of a bounded view. Proof-only. -/
def Value.SatBelowBound (Γ' : LftCtx) (H : Finset Lifetime) (U : List (Option Lifetime))
    (v : Value) : Prop :=
  ∀ ρ : Lifetime, ρ ∉ H → (∀ u ∈ U, BC.LftLe Γ' (some ρ) u) → Value.PlainSatBelow Γ' ρ v

/-- Lean-only: the hidden constraints recorded below every mode lifetime bounded by `U` hold in
    `Γ'` (the hypothesis of the bounded view transports at a SharedSubtype-Lower node).
    Proof-only. -/
def Value.SatBelowModes (Γ' : LftCtx) (H : Finset Lifetime) (U : List (Option Lifetime))
    (v : Value) : Prop :=
  ∀ ρ : Option Lifetime, (∀ u ∈ U, BC.LftLe Γ' ρ u) → (∀ r, ρ = some r → r ∉ H) →
    Value.SatBelowMode Γ' H (.sharedExists ρ) v

/-- **Saturation at the bounds gives the recorded constraints at every bounded mode**, in
    particular at every SharedSubtype-Lower node of a view bounded by `U`. -/
theorem Value.SatBelowBound.toSatBelowModes {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v : Value} (h : Value.SatBelowBound Γ' H U v) :
    Value.SatBelowModes Γ' H U v := by
  intro ρ hρ _
  refine Value.SatBelow.toSatBelowMode ?_
  intro α₀ ρ' hm hρ' hle
  have hα : ρ = some α₀ := by
    injection hm
  subst hα
  exact h ρ' hρ' (fun u hu => hle.trans (hρ u hu))

/-- The recorded constraints at a mode lifetime bounded by `U`. -/
theorem Value.SatBelowModes.at {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v : Value} {ρ : Option Lifetime}
    (h : Value.SatBelowModes Γ' H U v) (hρ : ∀ u ∈ U, BC.LftLe Γ' ρ u)
    (hH : ∀ r, ρ = some r → r ∉ H) : Value.SatBelowMode Γ' H (.sharedExists ρ) v :=
  h ρ hρ hH

/-- Fewer bounds. -/
theorem Value.SatBelowModes.weaken {Γ' : LftCtx} {H : Finset Lifetime}
    {U₁ U₂ : List (Option Lifetime)} {v : Value} (h : Value.SatBelowModes Γ' H U₁ v)
    (hU : U₁ ⊆ U₂) : Value.SatBelowModes Γ' H U₂ v :=
  fun ρ hρ hH => h ρ (fun u hu => hρ u (hU hu)) hH

/-- A component whose recorded constraints are among those of `v`. -/
theorem Value.SatBelowModes.sub {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v w : Value}
    (hsub : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w ⊆
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v)
    (h : Value.SatBelowModes Γ' H U v) : Value.SatBelowModes Γ' H U w :=
  fun ρ hρ hH => (h ρ hρ hH).sub hsub

/-- The content of a mutable borrow of initial lifetime `α₀`, with `α₀` added to the bounds
    (SharedSubtype-MutableBorrow-Exists). -/
theorem Value.SatBelowModes.crossMutBorrow {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : Value.SatBelowModes Γ' H U (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    Value.SatBelowModes Γ' H (some α₀ :: U) v_c := by
  intro ρ hρ hH
  have hα : BC.LftLe Γ' ρ (some α₀) := hρ _ List.mem_cons_self
  have h' := Value.SatBelowMode.crossMutBorrow rfl (BC.LftLe.refl rfl)
    (h ρ (fun u hu => hρ u (List.mem_cons_of_mem _ hu)) hH)
  simpa only [BC.ExtSubtypeMode.cross, if_pos hα] using h'

/-- The content of a reserved loan of initial lifetime `α₀`, with `α₀` added to the bounds
    (SharedSubtype-ReservedLoan-Exists). -/
theorem Value.SatBelowModes.crossResLoan {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    (h : Value.SatBelowModes Γ' H U (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) :
    Value.SatBelowModes Γ' H (some α₀ :: U) v_c := by
  intro ρ hρ hH
  have hα : BC.LftLe Γ' ρ (some α₀) := hρ _ List.mem_cons_self
  have h' := Value.SatBelowMode.crossResLoan rfl (BC.LftLe.refl rfl)
    (h ρ (fun u hu => hρ u (List.mem_cons_of_mem _ hu)) hH)
  simpa only [BC.ExtSubtypeMode.cross, if_pos hα] using h'

/-- **The contents of the shared loans of a saturated environment satisfy the hypothesis of the
    bounded view transports**, bounded by the loan's lifetime. -/
theorem Env.LoansHiddenSat.satBelowModes {Γ : LftCtx} {Ω : Env}
    (h : Env.LoansHiddenSat Γ Ω) {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {ρ_ℓ : Option Lifetime} {v_l : Value}
    (hl : EnvRead Ω π_l (.shrLoan vis ℓ ρ_ℓ v_l)) :
    Value.SatBelowModes Γ Γ.hidden [ρ_ℓ] v_l := by
  intro ρ hρ hH
  cases ρ with
  | none =>
      intro ρ' hm
      cases hm
  | some r =>
      exact h.satBelowMode hl (hρ ρ_ℓ List.mem_cons_self) (hH r rfl)

end BorrowCheck.LLBCA

end
