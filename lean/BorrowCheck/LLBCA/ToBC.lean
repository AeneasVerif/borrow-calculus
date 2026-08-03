/-
  BorrowCheck.LLBCA.ToBC — Conversion from LLBC^α values to BC types
-/
import BorrowCheck.LLBCA.Env

namespace BorrowCheck.LLBCA

/-- Deterministic conversion of an LLBC^α value to its BC type. -/
def Value.toBC : Value → BC.Value
  | .lit lv => lv.toType
  | .pair v₁ v₂ => .pair v₁.toBC v₂.toBC
  | .mutLoan _ _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .deadMutLoan α v => .mutLoan α v.toBC
  | .mutBorrow _ _ α τ_p v_c => .mutBorrow α τ_p v_c.toBC
  | .deadMutBorrow τ_p v_c => .mutBorrow none τ_p v_c.toBC
  | .virtualMutLoan _ α _ τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .fakeMutLoan α v => .mutLoan α v.toBC
  | .shrLoan _ α v => .shrLoan α v.toBC
  | .shrBorrow _ _ _ _ α τ => .shrBorrow α τ
  | .deadShrBorrow τ => .shrBorrow none τ
  | .box v => .box v.toBC
  | .bot _ τ => .bot τ

/-- Convert a binding list: anonymous bindings are discarded and named values are converted. -/
def bindingsToBC (bindings : List (TypedBinder × Value)) : List (String × BC.Value) :=
  bindings.filterMap fun (b, v) =>
    match b.binder with
    | .named x => some (x, v.toBC)
    | .anon => none

/-- Exact conversion of an LLBC^α environment. Typed-binder annotations are ignored. -/
def Env.toBC (Ω : Env) : BC.Env :=
  ⟨bindingsToBC Ω.bindings⟩

/-- Conversion judgement: `⊢ v ⇝ τ`
    Converts an LLBC^α value to its corresponding BC type. -/
inductive ToBC : Value → BC.Value → Prop where
  | lit : ∀ {v : Value} {τ : BC.Value} {lv : BC.Literal.Val},
      v = .lit lv →
      τ = lv.toType →
      ToBC v τ
  | pair : ∀ {v : Value} {τ : BC.Value} {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value},
      v = .pair v₁ v₂ →
      τ = .pair τ₁ τ₂ →
      ToBC v₁ τ₁ →
      ToBC v₂ τ₂ →
      ToBC v τ
  | mutLoan : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan ℓ α₀ α τ_f τ_seq →
      τ = .mutLoan α (latestFuture τ_f τ_seq) →
      ToBC v τ
  | deadMutLoan : ∀ {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {v_inner : Value} {τ_inner : BC.Value},
      v = .deadMutLoan α v_inner →
      ToBC v_inner τ_inner →
      τ = .mutLoan α τ_inner →
      ToBC v τ
  | mutBorrow : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v_c : Value} {τ_c : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      ToBC v_c τ_c →
      τ = .mutBorrow α τ_p τ_c →
      ToBC v τ
  | deadMutBorrow : ∀ {v : Value} {τ : BC.Value}
      {τ_p : BC.Value} {v_c : Value} {τ_c : BC.Value},
      v = .deadMutBorrow τ_p v_c →
      ToBC v_c τ_c →
      τ = .mutBorrow none τ_p τ_c →
      ToBC v τ
  | virtualMutLoan : ∀ {v : Value} {τ : BC.Value}
      {α₀ α : Option Lifetime}
      {v_inner : Value} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      τ = .mutLoan α (latestFuture τ_f τ_seq) →
      ToBC v τ
  | fakeMutLoan : ∀ {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {v_inner : Value} {τ_inner : BC.Value},
      v = .fakeMutLoan α v_inner →
      ToBC v_inner τ_inner →
      τ = .mutLoan α τ_inner →
      ToBC v τ
  | shrLoan : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α : Option Lifetime}
      {v_inner : Value} {τ_inner : BC.Value},
      v = .shrLoan ℓ α v_inner →
      ToBC v_inner τ_inner →
      τ = .shrLoan α τ_inner →
      ToBC v τ
  -- ToBc-SharedBorrow. The reference names the borrow's stored type plain `τ`, but that name
  -- is the judgement's result index here, so the stored type is named `τ_b`.
  | shrBorrow : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ_b : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ_b →
      τ = .shrBorrow α τ_b →
      ToBC v τ
  | deadShrBorrow : ∀ {v : Value} {τ : BC.Value}
      {τ_b : BC.Value},
      v = .deadShrBorrow τ_b →
      τ = .shrBorrow none τ_b →
      ToBC v τ
  | box : ∀ {v : Value} {τ : BC.Value} {v_inner : Value} {τ_inner : BC.Value},
      v = .box v_inner →
      ToBC v_inner τ_inner →
      τ = .box τ_inner →
      ToBC v τ
  | bot : ∀ {v : Value} {τ : BC.Value} {v_inner : Option Value} {τ_inner : BC.Value},
      v = .bot v_inner τ_inner →
      τ = .bot τ_inner →
      ToBC v τ

/-- Every LLBC^α value converts to its deterministic BC image. -/
theorem ToBC.total (v : Value) : ToBC v v.toBC := by
  cases v with
  | lit lv => exact ToBC.lit rfl rfl
  | pair v₁ v₂ => exact ToBC.pair rfl rfl (ToBC.total v₁) (ToBC.total v₂)
  | mutLoan ℓ α_s α τ_s τ_f => exact ToBC.mutLoan rfl rfl
  | deadMutLoan α v =>
      exact ToBC.deadMutLoan rfl (ToBC.total v) rfl
  | mutBorrow ℓ α₀ α τ_p v_c => exact ToBC.mutBorrow rfl (ToBC.total v_c) rfl
  | deadMutBorrow τ_p v_c =>
      exact ToBC.deadMutBorrow rfl (ToBC.total v_c) rfl
  | virtualMutLoan α_s α v τ_s τ_f => exact ToBC.virtualMutLoan rfl rfl
  | fakeMutLoan α v => exact ToBC.fakeMutLoan rfl (ToBC.total v) rfl
  | shrLoan ℓ α v => exact ToBC.shrLoan rfl (ToBC.total v) rfl
  | shrBorrow ℓ P α₀ τ₀ α τ => exact ToBC.shrBorrow rfl rfl
  | deadShrBorrow τ => exact ToBC.deadShrBorrow rfl rfl
  | box v => exact ToBC.box rfl (ToBC.total v) rfl
  | bot v τ => exact ToBC.bot rfl rfl
termination_by sizeOf v

/-- The relational conversion agrees with `Value.toBC`. -/
theorem ToBC.toBC_eq {v : Value} {τ : BC.Value} (h : ToBC v τ) : v.toBC = τ := by
  induction h with
  | lit hv hτ => subst hv; exact hτ.symm
  | pair hv hτ _ _ ih₁ ih₂ => subst hv; subst hτ; simp only [Value.toBC, ih₁, ih₂]
  | mutLoan hv hτ => subst hv; exact hτ.symm
  | deadMutLoan hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | mutBorrow hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | deadMutBorrow hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | virtualMutLoan hv hτ => subst hv; exact hτ.symm
  | fakeMutLoan hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | shrLoan hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | shrBorrow hv hτ => subst hv; exact hτ.symm
  | deadShrBorrow hv hτ => subst hv; exact hτ.symm
  | box hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | bot hv hτ => subst hv; exact hτ.symm

theorem toBC_iff {v : Value} {τ : BC.Value} : ToBC v τ ↔ v.toBC = τ :=
  ⟨ToBC.toBC_eq, fun h => h ▸ ToBC.total v⟩

@[simp] theorem Env.toBC_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).toBC = Ω.toBC := by
  rfl

@[simp] theorem Env.toBC_consAnonList (vs : List Value) (Ω : Env) :
    (Env.consAnonList vs Ω).toBC = Ω.toBC := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Env.consAnonList_cons, Env.toBC_consAnon, ih]

@[simp] theorem bindingsToBC_consAnon (b : TypedBinder) (v : Value)
    (rest : List (TypedBinder × Value)) (hb : b.binder = .anon) :
    bindingsToBC ((b, v) :: rest) = bindingsToBC rest := by
  simp [bindingsToBC, hb]

@[simp] theorem bindingsToBC_consNamed (b : TypedBinder) (x : String) (v : Value)
    (rest : List (TypedBinder × Value)) (hb : b.binder = .named x) :
    bindingsToBC ((b, v) :: rest) = (x, v.toBC) :: bindingsToBC rest := by
  simp [bindingsToBC, hb]

end BorrowCheck.LLBCA
