module

public import BorrowCheck.BC.Compatibility

@[expose] public section

namespace BorrowCheck.BC

/-- Memory-layout shapes erase lifetimes and transparent loan/bottom wrappers.
    Mutable borrows retain both promise and current shapes. Constructor
    applications retain the ADT name and layout arguments, dropping their index
    and fields as required by `Compat-Cons-Adt`. Consequently equal shapes imply
    compatibility only under the WF premises of `Compat.ofShape`. -/
inductive Shape where
  | lit : Literal.Ty → Shape
  | var : String → Shape
  | tuple : List Shape → Shape
  | mutBorrow : Shape → Shape → Shape
  | shrBorrow : Shape → Shape
  | box : Shape → Shape
  | adt : String → List Shape → Shape
  | fnPtr : List Shape → Shape → Shape

/-- Singleton literal types have their scalar layout. -/
def Literal.Ty.shape : Literal.Ty → Literal.Ty
  | .val lit => lit.ty
  | ty => ty

/-- Reserved loans have their current layout; reserved borrows have the layout
    of their eventual mutable-borrow endpoint. Symbol identities and singleton
    refinements are erased. A conditional uses its first branch's shape;
    well-formedness ensures both alternatives have the same layout. -/
def Value.shape : Value → Shape
  | .lit l => .lit l.shape
  | .var name => .var name
  | .tuple τs => .tuple (τs.map Value.shape)
  | .mutBorrow _ p c => .mutBorrow p.shape c.shape
  | .shrBorrow _ τ => .shrBorrow τ.shape
  | .box τ => .box τ.shape
  | .mutLoan _ τ => τ.shape
  | .shrLoan _ τ => τ.shape
  | .resLoan _ _ τ_c _ _ => τ_c.shape
  | .resBorrow _ τ_p _ τ_f => .mutBorrow τ_f.shape τ_p.shape
  | .adt T _ τs => .adt T (τs.map Value.shape)
  | .cons T _ τs _ => .adt T (τs.map Value.shape)
  | .bot τ => τ.shape
  | .fnPtr _ _ τs τ => .fnPtr (τs.map Value.shape) τ.shape
  | .symbolic _ l => .lit l.shape
  | .ifThenElse _ τ₀ _ => τ₀.shape

/-- Shifting the bound lifetimes of a value does not change its shape. -/
theorem Value.shape_shiftLft (τ : Value) : ∀ c, (τ.shiftLft c).shape = τ.shape := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).shape = τ.shape)
    (motive_2 := fun τs => ∀ c, (τs.map (Value.shiftLft c)).map Value.shape = τs.map Value.shape)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft]
  case tuple =>
    intro τs ih c
    simp only [Value.shiftLft, Value.shape, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.shape, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih c
    simp only [Value.shiftLft, Value.shape, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.shape, ihp, ihf]
  case resLoan =>
    intro α p q β f _ ihq _ c
    simp only [Value.shiftLft, Value.shape, ihq]
  case adt =>
    intro T αs τs ih c
    simp only [Value.shiftLft, Value.shape, ih]
  case cons =>
    intro T n τs υs ih _ c
    simp only [Value.shiftLft, Value.shape, ih]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Value.shiftLft, Value.shape, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ _ c
    simp only [Value.shiftLft, Value.shape, ih₀]
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]

/-- Opening the bound lifetimes of a value does not change its shape. -/
theorem Value.shape_openLft (βs : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k βs).shape = τ.shape := by
  apply Value.rec
    (motive_1 := fun τ => ∀ k, (τ.openLft k βs).shape = τ.shape)
    (motive_2 := fun τs => ∀ k, (τs.map (Value.openLft k βs)).map Value.shape =
      τs.map Value.shape)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.openLft]
  case tuple =>
    intro τs ih k
    simp only [Value.openLft, Value.shape, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Value.openLft, Value.shape, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih k
    simp only [Value.openLft, Value.shape, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Value.openLft, Value.shape, ihp, ihf]
  case resLoan =>
    intro α p q β f _ ihq _ k
    simp only [Value.openLft, Value.shape, ihq]
  case adt =>
    intro T αs τs ih k
    simp only [Value.openLft, Value.shape, ih]
  case cons =>
    intro T n τs υs ih _ k
    simp only [Value.openLft, Value.shape, ih]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [Value.openLft, Value.shape, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ _ k
    simp only [Value.openLft, Value.shape, ih₀]
  case nil => intro k; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih, ihs]

@[simp] theorem Value.shape_openBody (βs : List (Option Lifetime)) (τ : Value) :
    (τ.openBody βs).shape = τ.shape :=
  Value.shape_openLft βs τ 0

/-- Compatible values have the same shape, without well-formedness premises. -/
theorem Compat.toShape {D : DeclCtx} {v₀ v₁ : Value} (h : Compat D v₀ v₁) :
    v₀.shape = v₁.shape := by
  induction h with
  | refl he => subst he; rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue he0 he1 =>
      subst he0
      subst he1
      rename_i lit
      cases lit with
      | bool b => simp [Value.shape, Literal.Ty.shape, Literal.Val.toType, Literal.Val.ty]
      | u32 n => simp [Value.shape, Literal.Ty.shape, Literal.Val.toType, Literal.Val.ty]
      | i32 n => simp [Value.shape, Literal.Ty.shape, Literal.Val.toType, Literal.Val.ty]
  | tuple he0 he1 hlen _ ih =>
      subst he0
      subst he1
      simp only [Value.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using ih i (by simpa using hi)
  | mutBorrow he0 he1 _ _ ihp ihc =>
      subst he0; subst he1; simp only [Value.shape, ihp, ihc]
  | shrBorrow he0 he1 _ ih => subst he0; subst he1; simp only [Value.shape, ih]
  | box he0 he1 _ ih => subst he0; subst he1; simp only [Value.shape, ih]
  | mutLoan he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | shrLoan he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | resLoan he0 _ _ _ _ _ ih => subst he0; simpa only [Value.shape] using ih
  | resBorrow he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | bot he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | adt he0 he1 hlenα hlen _ ih =>
      subst he0
      subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj)
  | consAdt he0 he1 _ _ hlen _ _ _ _ _ ihArgs _ =>
      subst he0
      subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen
      · intro j hj hj'
        simpa only [List.getElem_map] using ihArgs j (by simpa using hj)
  | fnPtr he0 he1 _ _ hlen _ _ _ _ ihs ih =>
      subst he0
      subst he1
      simp only [Value.shape_openBody] at ihs ih
      simp only [Value.shape, Shape.fnPtr.injEq, ih, and_true]
      apply List.ext_getElem
      · simpa using hlen
      · intro k hk hk'
        simpa only [List.getElem_map] using ihs k (by simpa using hk)
  | symbolic he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | ifThenElse he0 _ _ ih₀ ih₁ => subst he0; simpa only [Value.shape] using ih₀

end BorrowCheck.BC

end
