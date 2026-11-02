module

public import BorrowCheck.BC.Endable
public import BorrowCheck.BC.DeclWellFormed

@[expose] public section

/-! Counterexample to "every field type of a non-pending endable ADT has an
endable supertype", even when every declared field type is loan-free
(`DeclCtx.FieldsLoanFree`).

```text
enum   T⟨Y'⁺⟩ forget(Y') := A() | B()
enum   W⟨Z⁻⟩  forget(Z)  := (no constructor)
struct O⟨Y⁻, X⁺⟩ forget(Y) := (W⟨(Y, W⟨T⟨X⟩⟩)⟩)
```

Checked below: every declared field is loan-free; the field of `O` is
forgettable in `O`'s context (Forgettable-Adt on the outer `W`, whose
forget-selected argument `(Y, W⟨T⟨X⟩⟩)` is forgettable: `Y` by
Forgettable-Var, `W⟨T⟨X⟩⟩` by Forgettable-Subtype below
`W⟨cons T 0 [X] []⟩`, the contravariant argument being compared by
Subtype-Cons-Adt); `O⟨b, &d mut (bool | u32)⟩` is endable for a type
variable `b` and any `d`; its instantiated field is
`W⟨(b, W⟨T⟨&d mut (bool | u32)⟩⟩)⟩`.

Argued on paper, not checked here: with `b` not `Forget` and `d` dead, that
field has no endable supertype. Such a supertype is `⊥` (the field must then
be forgettable, which needs a forgettable subtype of `b`; there is none) or
`W⟨S⟩` with `S ≤ (b, W⟨T⟨&d mut (bool | u32)⟩⟩)` endable (loans on the left
only defer the question). The second component of `S` is an endable subtype
of `W⟨T⟨&d mut (bool | u32)⟩⟩`: `W` has no constructor, so it is `W⟨S'⟩` with
`T⟨&d mut (bool | u32)⟩ ≤ S'` endable, and `T` is an enum, so `S'` is
`T⟨S''⟩` with `&d mut (bool | u32) ≤ S''` endable, or `⊥`, which needs a
forgettable supertype of `&d mut (bool | u32)`. Both need `u32 ≤ bool`. -/

namespace BorrowCheck.BC

/-! Loan-free types and declarations (test-only): no loan, reserved borrow, `⊥` or
constructor application anywhere in a type. -/

/-- `τ` contains no loan, reserved borrow, `⊥` or constructor application. -/
inductive Value.LoanFree : Value → Prop where
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      LoanFree v
  | var : ∀ {v : Value} {a : String},
      v = .var a →
      LoanFree v
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ τ ∈ τs, LoanFree τ) →
      LoanFree v
  | mutBorrow : ∀ {v : Value} {α : Option LftVar} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LoanFree τ_p →
      LoanFree τ_c →
      LoanFree v
  | shrBorrow : ∀ {v : Value} {α : Option LftVar} {τ : Value},
      v = .shrBorrow α τ →
      LoanFree τ →
      LoanFree v
  | box : ∀ {v τ : Value},
      v = .box τ →
      LoanFree τ →
      LoanFree v
  | adt : ∀ {v : Value} {T : String} {αs : List (Option LftVar)} {τs : List Value},
      v = .adt T αs τs →
      (∀ τ ∈ τs, LoanFree τ) →
      LoanFree v
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value},
      v = .fnPtr n C τs τ →
      (∀ τ' ∈ τs, LoanFree τ') →
      LoanFree τ →
      LoanFree v
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      LoanFree v
  | ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      LoanFree τ₀ →
      LoanFree τ₁ →
      LoanFree v

/-- Every declared field type of `T_d` is loan-free. -/
def TypeDecl.FieldsLoanFree (T_d : TypeDecl) : Prop :=
  ∀ Ctor ∈ T_d.constructors, ∀ τ ∈ Ctor.types, τ.LoanFree

/-- Every declared field type of every type declaration of `D` is loan-free. -/
def DeclCtx.FieldsLoanFree (D : DeclCtx) : Prop :=
  ∀ T_d ∈ D.types, T_d.FieldsLoanFree

end BorrowCheck.BC

namespace BorrowCheck.BC.Tests.LoanFreeFieldSource

open BorrowCheck.BC

/-- The declared field of `O`. -/
def field : Value :=
  .adt "W" [] [.tuple [.var "Y", .adt "W" [] [.adt "T" [] [.var "X"]]]]

def T_d : TypeDecl where
  name := "T"
  lifetimes := []
  typeVars := [⟨"Y'", .covariant⟩]
  constructors := [⟨some "A", [], []⟩, ⟨some "B", [], []⟩]
  move := none
  copy := none
  forget := [true]
  call := [false]
  lifetimeConstraints := ∅

def W_d : TypeDecl where
  name := "W"
  lifetimes := []
  typeVars := [⟨"Z", .contravariant⟩]
  constructors := []
  move := none
  copy := none
  forget := [true]
  call := [false]
  lifetimeConstraints := ∅

def O_d : TypeDecl where
  name := "O"
  lifetimes := []
  typeVars := [⟨"Y", .contravariant⟩, ⟨"X", .covariant⟩]
  constructors := [⟨none, [], [⟨none, field⟩]⟩]
  move := none
  copy := none
  forget := [true, false]
  call := [false, false]
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[T_d, W_d, O_d], []⟩

/-- The instance of `X`: a mutable borrow whose current type is not below its
    promised type. -/
def argX (d : Lifetime) : Value :=
  .mutBorrow (some (.free d)) (.lit .bool) (.lit (.int .u32))

theorem hasT : D.HasTypeDecl "T" T_d := rfl

theorem hasW : D.HasTypeDecl "W" W_d := rfl

theorem hasO : D.HasTypeDecl "O" O_d := rfl

theorem fieldsLoanFree : D.FieldsLoanFree := by
  have hX : Value.LoanFree (.var "X") := .var rfl
  have hTX : Value.LoanFree (.adt "T" [] [.var "X"]) := .adt rfl (by simp [hX])
  have hWTX : Value.LoanFree (.adt "W" [] [.adt "T" [] [.var "X"]]) := .adt rfl (by simp [hTX])
  have htuple : Value.LoanFree (.tuple [.var "Y", .adt "W" [] [.adt "T" [] [.var "X"]]]) :=
    .tuple rfl (by simp [hWTX, Value.LoanFree.var rfl])
  have hfield : field.LoanFree := .adt rfl (by simp [htuple])
  intro U_d hU Ctor hCtor τ hτ
  simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl
  · simp only [T_d, List.mem_cons, List.not_mem_nil, or_false] at hCtor
    rcases hCtor with rfl | rfl
    · simp [Constructor.types] at hτ
    · simp [Constructor.types] at hτ
  · simp [W_d] at hCtor
  · simp only [O_d, List.mem_cons, List.not_mem_nil, or_false] at hCtor
    subst hCtor
    simp only [Constructor.types, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hτ
    subst hτ
    exact hfield

theorem forget_Y : TyVarForget O_d.tyVarCtx "Y" := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq]
  exact ⟨0, by simp [O_d], rfl, rfl⟩

/-- The field of `O` is forgettable, for any lifetime context (in particular
    `O`'s own, as in `TypeDecl.WfForgettable`). -/
theorem field_forgettable (Γ : LftCtx) :
    Forgettable D O_d.tyVarCtx Γ ∅ false field := by
  have hcons : Forgettable D O_d.tyVarCtx Γ ∅ false (.cons "T" 0 [.var "X"] []) :=
    .cons rfl hasT rfl (by simp [T_d]) (by simp [TypeDecl.ctor, T_d])
      (fun k hk => absurd hk (by simp))
  have hle : SubtypeM D O_d.tyVarCtx Γ ∅ .regular
      (.cons "T" 0 [.var "X"] []) (.adt "T" [] [.var "X"]) :=
    .consAdt (αs' := []) rfl rfl hasT rfl rfl (fun _ _ => .refl rfl) (by simp [T_d]) rfl
      (by simp [TypeDecl.fieldTypes, TypeDecl.ctor, T_d, Constructor.types]) rfl
      (fun k hk => absurd hk (by simp))
  have hsubW : SubtypeM D O_d.tyVarCtx Γ ∅ .regular
      (.adt "W" [] [.adt "T" [] [.var "X"]]) (.adt "W" [] [.cons "T" 0 [.var "X"] []]) := by
    refine .adt (αs := []) (αs' := []) rfl rfl hasW rfl (fun i hi => absurd hi (by simp)) rfl
      fun j hj => ?_
    match j, hj with
    | 0, _ =>
        have hv : W_d.tyVarVariance 0 = .contravariant := by
          simp [TypeDecl.tyVarVariance, W_d]
        have hm : W_d.adtMode 0 .regular = .regular := by
          simp [TypeDecl.adtMode, W_d]
        rw [hv, hm]
        exact .contravariant hle
  have hWcons : Forgettable D O_d.tyVarCtx Γ ∅ false
      (.adt "W" [] [.cons "T" 0 [.var "X"] []]) := by
    refine .adt (αs := []) rfl hasW (by simp [W_d]) (by simp [W_d]) ?_ ?_
    · exact ⟨W_d, hasW, by simp [W_d]⟩
    · intro j hj _
      match j, hj with
      | 0, _ => exact hcons
  have hWTX : Forgettable D O_d.tyVarCtx Γ ∅ false (.adt "W" [] [.adt "T" [] [.var "X"]]) :=
    .subtype hsubW hWcons
  have htuple : Forgettable D O_d.tyVarCtx Γ ∅ false
      (.tuple [.var "Y", .adt "W" [] [.adt "T" [] [.var "X"]]]) := by
    refine .tuple rfl fun i hi => ?_
    match i, hi with
    | 0, _ => exact .var rfl forget_Y
    | 1, _ => exact hWTX
  refine .adt (αs := []) rfl hasW (by simp [W_d]) (by simp [W_d]) ?_ ?_
  · exact ⟨W_d, hasW, by simp [W_d]⟩
  · intro j hj _
    match j, hj with
    | 0, _ => exact htuple

/-- `O⟨b, &d mut (bool | u32)⟩` is endable: it has no lifetime argument, and
    its only forget-selected argument is the type variable `b`. -/
theorem instance_endable (Δ : TyVarCtx) (Γ : LftCtx) (b : String) (d : Lifetime) :
    Value.Endable D Δ Γ (.adt "O" [] [.var b, argX d]) := by
  refine .adt (αs := []) rfl hasO (fun ⟨i, hi, _⟩ => absurd hi (by simp)) fun j hj hsel => ?_
  match j, hj with
  | 0, _ => exact .var rfl
  | 1, _ => simp [O_d] at hsel

/-- The instantiated field. -/
theorem fieldTypes_eq (b : String) (d : Lifetime) :
    O_d.fieldTypes 0 [] [.var b, argX d] [] =
      [.adt "W" [] [.tuple [.var b, .adt "W" [] [.adt "T" [] [argX d]]]]] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, O_d, Constructor.types, field,
    Value.substDecl, TypeDecl.tyArg, List.findIdx?_cons]

end BorrowCheck.BC.Tests.LoanFreeFieldSource

end
