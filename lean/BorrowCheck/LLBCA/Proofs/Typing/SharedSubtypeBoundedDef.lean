/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBoundedDef — definitions of the bounded shared
  views (Lean-only proof device).

  `SharedSubtypeVTB U` (the bounded copy of `SharedSubtypeVT`), the bounded pinned relation
  `PinB`, the saturation hypotheses `Value.SatBelowBound` / `Value.SatBelowModes`, the bounds of a
  value below a shared loan `Value.BoundAt`, and the bounded views up to saturation
  `SharedSubtypeVTB.UpToSat`, with the basic transports of the latter (`here`, `ext`, `map`). They
  are stated here, below the simulation invariant, which states the views of the contents of the
  shared loans with them; their other properties are in `SharedSubtypeBounded.lean` and
  `SharedSubtypeUpToSatB.lean`. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.ViewSat
public import BorrowCheck.LLBCA.Proofs.Typing.HasType

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe)

/-- Lean-only: the mode condition of a step of `PinB U`: `m` itself, or a longer mode
    `shared-exists(μ)` (when `m = shared-exists(ρ)`, `ρ ≤ μ`) bounded by `U`: `Γ ⊢ μ ≤ u` for
    every `u ∈ U`. Proof-only. -/
def PinB.StepMode (U : List (Option Lifetime)) (Γ : BC.ExtLftCtx) (m m' : BC.ExtSubtypeMode) :
    Prop :=
  m' = m ∨ ∃ ρ μ, m = .sharedExists ρ ∧ m' = .sharedExists μ ∧ LftLe Γ.ctx ρ μ ∧
    ∀ u ∈ U, LftLe Γ.ctx μ u

/-- Lean-only: the pinned relation `Pin` whose steps in a longer mode `shared-exists(μ)`
    (when `m = shared-exists(ρ)`, `ρ ≤ μ`) are bounded by `U`: `Γ ⊢ μ ≤ u` for every `u ∈ U`
    (`PinB.StepMode`). As in `Pin`, the steps are taken in the context of some aliases of live
    lifetimes chosen once for the whole chain. Proof-only. -/
def PinB (U : List (Option Lifetime)) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx)
    (Α : BC.LftSet) (m : BC.ExtSubtypeMode) (τ_a τ_b : BC.Value) : Prop :=
  Pin.AliasRel D Δ Γ Α (PinB.StepMode U Γ m) τ_a τ_b

/-- Lean-only: `SharedSubtypeVT` whose SharedSubtype-Lower nodes are bounded by `U` (see the
    module docstring). Proof-only. -/
inductive SharedSubtypeVTB :
    BC.DeclCtx → TyVarCtx → List (Option Lifetime) → LftCtx → BC.ExtSubtypeMode → Value →
      BC.Value → Prop where
  /-- SharedSubtype-Literal (bounded copy) -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {transparent : Bool} {lit : BC.Literal.Val} {τ_lit : BC.Literal.Ty},
      v = .lit none ⟨transparent, lit⟩ →
      τ = .lit τ_lit →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.lit (.val lit)) (.lit τ_lit) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Var (bounded copy) -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {name : String} {v_inner : Value},
      v = .var name v_inner →
      τ = .var name →
      Δ.Contains name →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-MutableBorrow (bounded copy) -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      SharedSubtypeVTB D Δ U Γ m.strict v_c τ'_c →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-MutableBorrow-Exists (bounded copy) -/
  | mutBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {γ β : Option Lifetime} {τ_p_0 τ_p τ''_p τ''_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ (some α₀) γ →
      LftGe Γ (some α₀) β →
      BC.Compat D τ_p_0 τ''_p →
      SharedSubtypeVTB D Δ (some α₀ :: U) Γ (BC.ExtSubtypeMode.cross Γ m γ) v_c τ''_c →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutBorrow γ τ''_p τ''_c) (.mutBorrow β τ'_p τ'_c) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-CyclicMutableBorrow (bounded copy) -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-CyclicMutableBorrow-Exists (bounded copy) -/
  | cyclicMutBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      PinB U D Δ (.ext Γ) ∅ m (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-DeadMutableBorrow (bounded copy) -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {ηs : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-DeadMutableBorrow-Exists (bounded copy) -/
  | deadMutBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {ηs : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      PinB U D Δ (.ext Γ) ∅ m (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-SharedBorrow (bounded copy) -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {β : Option Lifetime} {τ_b τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow (some α₀) τ₀) (.shrBorrow β τ') →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-DeadSharedBorrow (bounded copy) -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {β : Option Lifetime} {τ₀ τ_b τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow α τ₀) (.shrBorrow β τ') →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-MutableLoan (bounded copy) -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-MutableLoan-Exists (bounded copy) -/
  | mutLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-VirtualMutableLoan (bounded copy) -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-VirtualMutableLoan-Exists (bounded copy) -/
  | virtualMutLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-CyclicMutableLoan (bounded copy) -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime} {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      τ_view ∈ τ_f :: τ_seq →
      Pin D Δ (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-FakeMutableLoan (bounded copy) -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVTB D Δ U Γ m.strict v_inner τ' →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-FakeMutableLoan-Exists (bounded copy) -/
  | fakeMutLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      SharedSubtypeVTB D Δ U Γ .sharedStrict v_inner τ' →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-VirtualMutableLoan-Skip (bounded copy) -/
  | virtualMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α₀ α : Lifetime} {v_inner : Value} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      SharedSubtypeVTB D Δ U Γ m v_inner τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-FakeMutableLoan-Skip (bounded copy) -/
  | fakeMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {v_inner : Value},
      v = .fakeMutLoan α v_inner →
      SharedSubtypeVTB D Δ U Γ m v_inner τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-SharedLoan (bounded copy) -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .shrLoan vis ℓ α v_inner →
      τ = .shrLoan β τ' →
      SharedSubtypeVTB D Δ U Γ m v_inner τ' →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ReservedBorrow (bounded copy) -/
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      LftLe Γ (some α₀) α' →
      LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resBorrow α' τ_view β' τ'_f) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ReservedBorrow-Exists (bounded copy) -/
  | resBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {ρ : Option Lifetime} {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      m = .sharedExists ρ →
      LftLe Γ ρ α' →
      LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resBorrow α' τ_view β' τ'_f) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-CyclicReservedBorrow (bounded copy) -/
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value} {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β' τ'_f τ'_c →
      LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_view τ'_c →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-CyclicReservedBorrow-Exists (bounded copy) -/
  | cyclicResBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {ρ : Option Lifetime} {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value} {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β' τ'_f τ'_c →
      m = .sharedExists ρ →
      LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      PinB U D Δ (.ext Γ) ∅ m (.mutBorrow (some β₀) τ_f_0 τ_view) (.mutBorrow β' τ'_f τ'_c) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ActivatedReservedBorrow (bounded copy) -/
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_b : Value} {τ τ_p τ'_p τ_f τ'_f : BC.Value} {α : Option Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      τ = .resBorrow α' τ'_p β' τ'_f →
      SharedSubtypeVTB D Δ U Γ m v_b (.mutBorrow β' τ'_f τ'_p) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ActivatedReservedBorrow-Skip (bounded copy) -/
  | activatedResBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_b : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      SharedSubtypeVTB D Δ U Γ m v_b τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ReservedBorrow-Right (bounded copy) -/
  | resBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      SharedSubtypeVTB D Δ U Γ m v (.mutBorrow β τ_f τ_p) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ReservedLoan (bounded copy) -/
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_c : Value} {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α : Option Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      LftGe Γ (some α₀) α' →
      LftLe Γ (some β₀) β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVTB D Δ U Γ m.strict v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ReservedLoan-Exists (bounded copy) -/
  | resLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_c : Value} {ρ : Option Lifetime} {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α : Option Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime} {μ : Option Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      m = .sharedExists ρ →
      LftLe Γ ρ μ →
      (∀ u ∈ U, LftLe Γ μ u) →
      LftGe Γ (some α₀) α' →
      LftLe Γ ρ β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVTB D Δ (some α₀ :: U) Γ (BC.ExtSubtypeMode.cross Γ (.sharedExists μ) α') v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-CyclicReservedLoan (bounded copy) -/
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_c : Value} {τ τ_f τ_view : BC.Value} {τs : List BC.Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      LftLe Γ (some β₀) β' →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β' τ_view) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-CyclicReservedLoan-Exists (bounded copy) -/
  | cyclicResLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_c : Value} {ρ : Option Lifetime} {τ τ_f τ_view : BC.Value} {τs : List BC.Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      m = .sharedExists ρ →
      LftLe Γ ρ β' →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β' τ_view) τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ActivatedReservedLoan (bounded copy) -/
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_l : Value} {τ τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value} {α : Option Lifetime} {α' : Option Lifetime} {β : Option Lifetime} {β' : Option Lifetime} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      τ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftDead Γ α' →
      BC.Compat D τ_p τ'_p →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_c τ'_c →
      SharedSubtypeVTB D Δ U Γ m v_l (.mutLoan β' τ'_f) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ActivatedReservedLoan-Skip (bounded copy) -/
  | activatedResLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v_l : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      SharedSubtypeVTB D Δ U Γ m v_l τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Ghost (bounded copy) -/
  | ghost : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v v₀ : Value} {τ : BC.Value} {ηs : List Lifetime},
      v = .ghost v₀ ηs →
      SharedSubtypeVTB D Δ U Γ m v₀ τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ReservedLoan-Dead-Right (bounded copy) -/
  | resLoanDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      SharedSubtypeVTB D Δ U Γ m v (.mutLoan β τ_f) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Box (bounded copy) -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVTB D Δ U Γ m v_inner τ' →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Tuple (bounded copy) -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vs : List Value} {τs : List BC.Value},
      v = .tuple vs →
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length), SharedSubtypeVTB D Δ U Γ m vs[i] τs[i]) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-FnPtr: (bounded copy) -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ' : BC.Value} {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {n : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_out : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      τ' = .fnPtr n C' τs' τ'_out →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_fn_0 τ' →
      SharedSubtypeVTB D Δ U Γ m v τ'
  /-- SharedSubtype-Bot-Bot (bounded copy) -/
  | botBot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat D τ₀ τ_b →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Bot-Enter (bounded copy) -/
  | botEnter : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVTB D Δ U Γ m v_inner τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Bot (bounded copy) -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {τ_b : BC.Value},
      τ = .bot τ_b →
      CompatType D v τ_b →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-SharedLoan-Left (bounded copy) -/
  | shrLoanLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value},
      v = .shrLoan vis ℓ α v_inner →
      SharedSubtypeVTB D Δ U Γ m v_inner τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-MutableLoan-Right (bounded copy) -/
  | mutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      SharedSubtypeVTB D Δ U (Γ.kill α) .sharedStrict v τ' →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-SharedLoan-Right (bounded copy) -/
  | shrLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {α : Option Lifetime} {τ' : BC.Value},
      τ = .shrLoan α τ' →
      SharedSubtypeVTB D Δ U Γ m v τ' →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-MutableLoan-Right-Exists (bounded copy) -/
  | mutLoanRightExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α : Option Lifetime} {τ₁ τ' : BC.Value},
      τ = .mutLoan α τ' →
      m = .sharedExists ρ →
      SharedSubtypeVTB D Δ U Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.mutLoan α τ') →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-ReservedBorrow-Right-Exists (bounded copy) -/
  | resBorrowRightExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {α β : Option Lifetime} {τ₁ τ_p τ_f : BC.Value},
      τ = .resBorrow α τ_p β τ_f →
      m = .sharedExists ρ →
      SharedSubtypeVTB D Δ U Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.resBorrow α τ_p β τ_f) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Lower: (bounded copy) -/
  | lower : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ ρ' : Option Lifetime},
      m = .sharedExists ρ' →
      LftLe Γ ρ' ρ →
      (∀ u ∈ U, LftLe Γ ρ u) →
      SharedSubtypeVTB D Δ U Γ (.sharedExists ρ) v τ →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Adt: (bounded copy) -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {αs' : List (Option Lifetime)} {τs' τf : List BC.Value} {vs : List Value} {ηs : List Lifetime},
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
      (∀ k (hk : k < vs.length) (hk' : k < τf.length), SharedSubtypeVTB D Δ U Γ m vs[k] τf[k]) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Adt-View: (bounded copy) -/
  | adtView : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {αs' : List (Option Lifetime)} {τs' τf : List BC.Value} {vs : List Value} {ηs : List Lifetime},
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
      (∀ k (hk : k < vs.length) (hk' : k < τf.length), SharedSubtypeVTB D Δ U Γ m vs[k] τf[k]) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Cons: (bounded copy) -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime} {μs : List BC.Value},
      v = .adt T n cons αs? τs vs ηs →
      τ = .cons T n τs' μs →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVTB D Δ U Γ m vs[k] μs[k]) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-Symbolic-Elim (bounded copy) -/
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool} {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .lit τ_lit →
      SharedSubtypeVTB D Δ U Γ m (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-SymbolicSubtype (bounded copy) -/
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool} {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .symbolic s τ_lit →
      SharedSubtypeVTB D Δ U Γ m (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVTB D Δ U Γ m v τ
  /-- SharedSubtype-IfThenElse-True (bounded copy) -/
  | ifThenElseTrue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      source = .ifThenElse s true v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      SharedSubtypeVTB D Δ U Γ m v τ'₀ →
      PinB U D Δ (.ext Γ) ∅ m τ_i_0 τ'₁ →
      SharedSubtypeVTB D Δ U Γ m source target
  /-- SharedSubtype-IfThenElse-False (bounded copy) -/
  | ifThenElseFalse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      source = .ifThenElse s false v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      PinB U D Δ (.ext Γ) ∅ m τ_i_0 τ'₀ →
      SharedSubtypeVTB D Δ U Γ m v τ'₁ →
      SharedSubtypeVTB D Δ U Γ m source target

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

/-- Lean-only: `v` lies below the content of a shared loan of `Ω` whose lifetime is a bound of
    `U`, along a logical read whose path conditions hold for every lifetime bounded by `U` in
    every context (e.g. the initial lifetimes of the mutable borrows and reserved loans crossed,
    and of the cyclic reserved borrows jumped through, are bounds). Unlike
    `Value.BoundAdmissible`, it only depends on `Ω`. Proof-only. -/
def Value.BoundAt (Ω : Env) (U : List (Option Lifetime)) (v : Value) : Prop :=
  ∃ (π_o : Path) (vis : Bool) (ℓ : LoanId) (ρ_o : Option Lifetime) (w : Value),
    EnvRead Ω π_o (.shrLoan vis ℓ ρ_o w) ∧ ρ_o ∈ U ∧
    ∀ (Γ : BC.LftCtx) (ρ : Lifetime), (∀ u ∈ U, LftLe Γ (some ρ) u) →
      HiddenLogicalRead Γ Ω ρ w v

/-- Lean-only: the positional form of `Value.BoundAt`, recorded by the invariant for the shared
    loan `l` of a shared borrow: `l` lies below a shared loan of `Ω` whose lifetime is a bound of
    `U`, along a logical read which starts at that bounding *loan* and ends at the loan `l`
    itself (not at a value equal to its content; the read is empty when `l` is the bounding
    loan), whose path conditions hold for every lifetime bounded by `U` in every context. Since
    shared loan identifiers are unique, a transport of the read along an environment change lands
    at the image of `l`. `Value.BoundAtLoan.toBoundAt` recovers `Value.BoundAt` for the content
    of `l`. Proof-only. -/
def Value.BoundAtLoan (Ω : Env) (U : List (Option Lifetime)) (l : Value) : Prop :=
  ∃ (π_o : Path) (vis : Bool) (ℓ : LoanId) (ρ_o : Option Lifetime) (w : Value),
    EnvRead Ω π_o (.shrLoan vis ℓ ρ_o w) ∧ ρ_o ∈ U ∧
    ∀ (Γ : BC.LftCtx) (ρ : Lifetime), (∀ u ∈ U, LftLe Γ (some ρ) u) →
      HiddenLogicalRead Γ Ω ρ (.shrLoan vis ℓ ρ_o w) l

/-- Lean-only: the bounded shared view `v ⊑ τ` in the mode `m` holds *up to the saturation of
    the hidden constraints*: in every context `Γ'` extending `Γ` only by orderings of a lifetime
    which is not hidden below a hidden one, in which the hidden constraints justified inside `v`
    below the mode (`Value.SatBelow`) and below every lifetime bounded by `U`
    (`Value.SatBelowBound`), for the lifetimes which are not hidden, hold. Proof-only. -/
def SharedSubtypeVTB.UpToSat (U : List (Option Lifetime)) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : LftCtx) (m : BC.ExtSubtypeMode) (v : Value) (τ : BC.Value) : Prop :=
  BC.Value.WellFormed D Δ.toBC τ → ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' → Γ.NewHiddenFacts Γ' →
    Value.SatBelow Γ' Γ.hidden m v → Value.SatBelowBound Γ' Γ.hidden U v →
    SharedSubtypeVTB D Δ U Γ' m v τ

/-- At a saturated context, a bounded view up to saturation holds. -/
theorem SharedSubtypeVTB.UpToSat.here {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ) (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hsat : Value.SatBelow Γ Γ.hidden m v) (hsatU : Value.SatBelowBound Γ Γ.hidden U v) :
    SharedSubtypeVTB D Δ U Γ m v τ :=
  h hw Γ (BC.Ctx.Le.refl _) (LftCtx.NewHiddenFacts.refl Γ) hsat hsatU

namespace SharedSubtypeVTB.UpToSat

variable {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}

/-- The bounded views up to saturation are kept by an extension of the context by orderings of a
    lifetime not hidden below a hidden one (`SharedSubtypeVT.UpToSat.ext`). -/
theorem ext {Γ₁ : LftCtx} (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ)
    (hle : BC.Ctx.Le Γ Γ₁) (hnew : Γ.NewHiddenFacts Γ₁) (hh : Γ₁.hidden = Γ.hidden) :
    SharedSubtypeVTB.UpToSat U D Δ Γ₁ m v τ := by
  intro hw Γ' hle' hnew' hsat hsatU
  rw [hh] at hsat hsatU
  exact h hw Γ' (hle.trans hle') (hnew.trans hh hnew') hsat hsatU

/-- A bounded view transport that holds in every weakening of the context, along which the hidden
    constraints justified inside the values below the mode and below the bounds are kept, keeps
    the bounded views up to saturation (`SharedSubtypeVT.UpToSat.map`). -/
theorem map {U' : List (Option Lifetime)} {u : Value}
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ)
    (hsat : ∀ Γ' : LftCtx, Value.SatBelow Γ' Γ.hidden m u → Value.SatBelow Γ' Γ.hidden m v)
    (hsatU : ∀ Γ' : LftCtx, Value.SatBelowBound Γ' Γ.hidden U' u →
      Value.SatBelowBound Γ' Γ.hidden U v)
    (hf : ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' →
      SharedSubtypeVTB D Δ U Γ' m v τ → SharedSubtypeVTB D Δ U' Γ' m u τ) :
    SharedSubtypeVTB.UpToSat U' D Δ Γ m u τ :=
  fun hw Γ' hle hnew hs hsU => hf Γ' hle (h hw Γ' hle hnew (hsat Γ' hs) (hsatU Γ' hsU))

end SharedSubtypeVTB.UpToSat

end BorrowCheck.LLBCA

end
