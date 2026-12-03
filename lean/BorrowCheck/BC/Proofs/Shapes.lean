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
def Ty.shape : Ty → Shape
  | .lit l => .lit l.shape
  | .var name => .var name
  | .tuple τs => .tuple (τs.map Ty.shape)
  | .mutBorrow _ p c => .mutBorrow p.shape c.shape
  | .shrBorrow _ τ => .shrBorrow τ.shape
  | .box τ => .box τ.shape
  | .mutLoan _ τ => τ.shape
  | .shrLoan _ τ => τ.shape
  | .resLoan _ _ τ_c _ _ => τ_c.shape
  | .resBorrow _ τ_p _ τ_f => .mutBorrow τ_f.shape τ_p.shape
  | .adt T _ τs => .adt T (τs.map Ty.shape)
  | .cons T _ τs _ => .adt T (τs.map Ty.shape)
  | .bot τ => τ.shape
  | .fnPtr _ _ τs τ => .fnPtr (τs.map Ty.shape) τ.shape
  | .symbolic _ l => .lit l.shape
  | .ifThenElse _ τ₀ _ => τ₀.shape
  | .variants T τs _ => .adt T (τs.map Ty.shape)

/-- Shifting the bound lifetimes of a value does not change its shape. -/
theorem Ty.shape_shiftLft (τ : Ty) : ∀ c, (τ.shiftLft c).shape = τ.shape := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).shape = τ.shape)
    (motive_2 := fun τs => ∀ c, (τs.map (Ty.shiftLft c)).map Ty.shape = τs.map Ty.shape)
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.shiftLft]
  case tuple =>
    intro τs ih c
    simp only [Ty.shiftLft, Ty.shape, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Ty.shiftLft, Ty.shape, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih c
    simp only [Ty.shiftLft, Ty.shape, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Ty.shiftLft, Ty.shape, ihp, ihf]
  case resLoan =>
    intro α p q β f _ ihq _ c
    simp only [Ty.shiftLft, Ty.shape, ihq]
  case adt =>
    intro T αs τs ih c
    simp only [Ty.shiftLft, Ty.shape, ih]
  case cons =>
    intro T n τs υs ih _ c
    simp only [Ty.shiftLft, Ty.shape, ih]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Ty.shiftLft, Ty.shape, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ _ c
    simp only [Ty.shiftLft, Ty.shape, ih₀]
  case variants =>
    intro T τs V ih _ c
    simp only [Ty.shiftLft, Ty.shape, ih]
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]
  case nil => trivial
  case cons => intros; trivial
  case none => trivial
  case some => intros; trivial

/-- Opening the bound lifetimes of a value does not change its shape. -/
theorem Ty.shape_openLft (βs : List (Option Lifetime)) (τ : Ty) :
    ∀ k, (τ.open βs k).shape = τ.shape := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ k, (τ.open βs k).shape = τ.shape)
    (motive_2 := fun τs => ∀ k, (τs.map (Ty.open βs k)).map Ty.shape =
      τs.map Ty.shape)
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.open]
  case tuple =>
    intro τs ih k
    simp only [Ty.open, Ty.shape, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Ty.open, Ty.shape, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih k
    simp only [Ty.open, Ty.shape, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Ty.open, Ty.shape, ihp, ihf]
  case resLoan =>
    intro α p q β f _ ihq _ k
    simp only [Ty.open, Ty.shape, ihq]
  case adt =>
    intro T αs τs ih k
    simp only [Ty.open, Ty.shape, ih]
  case cons =>
    intro T n τs υs ih _ k
    simp only [Ty.open, Ty.shape, ih]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [Ty.open, Ty.shape, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ _ k
    simp only [Ty.open, Ty.shape, ih₀]
  case variants =>
    intro T τs V ih _ k
    simp only [Ty.open, Ty.shape, ih]
  case nil => intro k; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih, ihs]
  case nil => trivial
  case cons => intros; trivial
  case none => trivial
  case some => intros; trivial

@[simp] theorem Ty.shape_openBody (βs : List (Option Lifetime)) (τ : Ty) :
    (τ.open βs).shape = τ.shape :=
  Ty.shape_openLft βs τ 0

/-- Compatible values have the same shape, without well-formedness premises. -/
theorem Compat.toShape {D : DeclCtx} {v₀ v₁ : Ty} (h : Compat D v₀ v₁) :
    v₀.shape = v₁.shape := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue he0 he1 =>
      subst he0
      subst he1
      rename_i lit
      cases lit with
      | bool b => simp [Ty.shape, Literal.Ty.shape, Literal.Val.toType, Literal.Val.ty]
      | int τ_int n =>
          simp [Ty.shape, Literal.Ty.shape, Literal.Val.toType, Literal.Val.ty]
  | tuple he0 he1 hlen _ ih =>
      subst he0
      subst he1
      simp only [Ty.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using ih i (by simpa using hi)
  | mutBorrow he0 he1 _ _ ihp ihc =>
      subst he0; subst he1; simp only [Ty.shape, ihp, ihc]
  | shrBorrow he0 he1 _ ih => subst he0; subst he1; simp only [Ty.shape, ih]
  | box he0 he1 _ ih => subst he0; subst he1; simp only [Ty.shape, ih]
  | mutLoan he0 _ ih => subst he0; simpa only [Ty.shape] using ih
  | shrLoan he0 _ ih => subst he0; simpa only [Ty.shape] using ih
  | resLoan he0 _ _ _ _ _ ih => subst he0; simpa only [Ty.shape] using ih
  | resBorrow he0 _ ih => subst he0; simpa only [Ty.shape] using ih
  | bot he0 _ ih => subst he0; simpa only [Ty.shape] using ih
  | adt he0 he1 hlenα hlen _ ih =>
      subst he0
      subst he1
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj)
  | consAdt he0 he1 _ _ hlen _ _ _ _ _ _ ihArgs _ =>
      subst he0
      subst he1
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen
      · intro j hj hj'
        simpa only [List.getElem_map] using ihArgs j (by simpa using hj)
  | fnPtr he0 he1 _ _ hlen _ _ _ _ ihs ih =>
      subst he0
      subst he1
      simp only [Ty.shape_openBody] at ihs ih
      simp only [Ty.shape, Shape.fnPtr.injEq, ih, and_true]
      apply List.ext_getElem
      · simpa using hlen
      · intro k hk hk'
        simpa only [List.getElem_map] using ihs k (by simpa using hk)
  | symbolic he0 _ ih => subst he0; simpa only [Ty.shape] using ih
  | ifThenElse he0 _ _ ih₀ ih₁ => subst he0; simpa only [Ty.shape] using ih₀
  | variantsAdt he0 he1 _ _ hlen _ _ _ _ _ _ _ ihArgs _ =>
      subst he0
      subst he1
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen
      · intro j hj hj'
        simpa only [List.getElem_map] using ihArgs j (by simpa using hj)

end BorrowCheck.BC

end
