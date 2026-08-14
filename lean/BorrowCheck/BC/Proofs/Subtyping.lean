import BorrowCheck.BC.Subtyping
import BorrowCheck.BC.DeclWellFormed

/-!
# Properties of BC subtyping

This file proves the "warming up" properties of the BC subtyping judgement:

* `Subtype.toCompat` — subtyping implies compatibility;
* `Subtype.refl'` — subtyping is reflexive;
* `Subtype.trans` — subtyping is transitive.
-/

namespace BorrowCheck.BC

/-- Any variance comparison of a lifetime with itself holds. -/
theorem LftComp.refl_self {Γ : LftCtx} {p : Variance} {α : Option Lifetime} :
    LftComp Γ p α α := by
  cases p
  · exact LftLe.refl rfl
  · exact LftLe.refl rfl
  · exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩

/-- Variance-indexed lifetime comparison is transitive at every variance. -/
theorem LftComp.trans {Γ : LftCtx} {p : Variance} {α β γ : Option Lifetime}
    (h₀ : LftComp Γ p α β) (h₁ : LftComp Γ p β γ) : LftComp Γ p α γ := by
  cases p with
  | covariant => exact LftLe.trans h₁ h₀
  | contravariant => exact LftLe.trans h₀ h₁
  | invariant => exact ⟨LftLe.trans h₀.1 h₁.1, LftLe.trans h₁.2 h₀.2⟩

/-- A variance-indexed comparison follows from having subtyping both ways. -/
theorem SubtypeV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : Subtype D Δ Γ τ τ') (h' : Subtype D Δ Γ τ' τ) :
    SubtypeV D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

theorem SharedSubtypeV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SharedSubtype D Δ Γ τ τ') (h' : SharedSubtype D Δ Γ τ' τ) :
    SharedSubtypeV D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

/-- Structural induction over BC values with one induction hypothesis for
    every component of a tuple. -/
theorem Value.induct {motive : Value → Prop}
    (lit : ∀ l, motive (.lit l))
    (var : ∀ name, motive (.var name))
    (tuple : ∀ τs, (∀ τ ∈ τs, motive τ) → motive (.tuple τs))
    (mutBorrow : ∀ α τ_p τ_c,
      motive τ_p → motive τ_c → motive (.mutBorrow α τ_p τ_c))
    (shrBorrow : ∀ α τ, motive τ → motive (.shrBorrow α τ))
    (mutLoan : ∀ α τ, motive τ → motive (.mutLoan α τ))
    (shrLoan : ∀ α τ, motive τ → motive (.shrLoan α τ))
    (box : ∀ τ, motive τ → motive (.box τ))
    (adt : ∀ T αs τs, (∀ τ ∈ τs, motive τ) → motive (.adt T αs τs))
    (cons : ∀ T n αs τs υs, (∀ τ ∈ τs, motive τ) → (∀ υ ∈ υs, motive υ) →
      motive (.cons T n αs τs υs))
    (bot : ∀ τ, motive τ → motive (.bot τ)) :
    ∀ τ, motive τ :=
  Value.rec
    (motive_2 := fun τs => ∀ τ ∈ τs, motive τ)
    lit var tuple mutBorrow shrBorrow mutLoan shrLoan box
    (fun T αs τs ih => adt T αs τs ih)
    (fun T n αs τs υs ihτ ihυ => cons T n αs τs υs ihτ ihυ)
    bot
    (by intro τ hmem; simp at hmem)
    (by
      intro head tail ihHead ihTail τ hmem
      simp only [List.mem_cons] at hmem
      cases hmem with
      | inl heq =>
          subst heq
          exact ihHead
      | inr htail =>
          exact ihTail τ htail)

/-- Every element of a value list is structurally smaller than the list itself. -/
theorem Values.getElem_sizeOf_lt (τs : List Value) (i : Nat)
    (hi : i < τs.length) : sizeOf τs[i] < 1 + sizeOf τs := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero =>
          simp
          omega
      | succ i =>
          simp only [List.getElem_cons_succ]
          have hi' : i < τs.length := by simpa using hi
          have hlt := ih i hi'
          simp only [List.cons.sizeOf_spec]
          omega

/-- Every tuple component is structurally smaller than the tuple. -/
theorem Value.getElem_size_lt (τs : List Value) (i : Nat)
    (hi : i < τs.length) :
    sizeOf τs[i] < sizeOf (Value.tuple τs) := by
  simpa only [Value.tuple.sizeOf_spec] using Values.getElem_sizeOf_lt τs i hi

/-- The memory-layout *shape* of a BC value: lifetimes are erased and loans and bottoms are
stripped away. Mutable borrows retain both promise and current shapes.

A constructor application is given the shape of the ADT it belongs to, dropping both the
constructor index and the field shapes. This is forced by `Compat-Cons-Adt`: a
well-formed constructor application is compatible with the folded ADT, and (via
`Compat-Symm` and `Compat-Cons-Cons`) with every other constructor of the same ADT,
whose field lists need not even have the same length. Note that no `𝒟`-free shape can
characterise `Compat` exactly — see `Compat.ofShape`, which is why that direction takes a
well-formedness premise. -/
inductive Shape where
  | lit : Literal.Ty → Shape
  | var : String → Shape
  | tuple : List Shape → Shape
  | mutBorrow : Shape → Shape → Shape
  | shrBorrow : Shape → Shape
  | box : Shape → Shape
  /-- An ADT, folded or in constructor form: the type identifier and the shapes of its
      type arguments. -/
  | adt : String → List Shape → Shape

/-- The shape of a value (see `Shape`). -/
def Value.shape : Value → Shape
  | .lit l => .lit l
  | .var name => .var name
  | .tuple τs => .tuple (τs.map Value.shape)
  | .mutBorrow _ p c => .mutBorrow p.shape c.shape
  | .shrBorrow _ τ => .shrBorrow τ.shape
  | .box τ => .box τ.shape
  | .mutLoan _ τ => τ.shape
  | .shrLoan _ τ => τ.shape
  | .adt T _ τs => .adt T (τs.map Value.shape)
  | .cons T _ _ τs _ => .adt T (τs.map Value.shape)
  | .bot τ => τ.shape

/-- Two value lists with equal shape lists have the same length. -/
theorem Values.shape_map_length {τs τs' : List Value}
    (h : τs.map Value.shape = τs'.map Value.shape) : τs.length = τs'.length := by
  simpa using congrArg List.length h

/-- Two value lists with equal shape lists agree pointwise on shapes. -/
theorem Values.shape_map_getElem {τs τs' : List Value}
    (h : τs.map Value.shape = τs'.map Value.shape) (j : Nat) (hj : j < τs.length)
    (hj' : j < τs'.length) :
    τs[j].shape = τs'[j].shape := by
  have hjm : j < (τs.map Value.shape).length := by simpa using hj
  have hget := List.getElem_of_eq h hjm
  simpa only [List.getElem_map] using hget

/-- Instantiating a declared type at type arguments of equal shapes yields values of
    equal shapes: `Value.substDecl` only replaces type variables (whose replacement's
    shape is fixed by the argument list) and rewrites lifetimes, which shapes erase. -/
theorem Value.shape_substDecl {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hτ : τs.map Value.shape = τs'.map Value.shape) :
    ∀ τ : Value,
      (τ.substDecl T_d αs τs).shape = (τ.substDecl T_d αs' τs').shape := by
  have hmap : ∀ vs : List Value, (∀ v ∈ vs, (v.substDecl T_d αs τs).shape
        = (v.substDecl T_d αs' τs').shape) →
      (vs.map (Value.substDecl T_d αs τs)).map Value.shape
        = (vs.map (Value.substDecl T_d αs' τs')).map Value.shape := by
    intro vs ih
    induction vs with
    | nil => rfl
    | cons v vs ihTail =>
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨ih v (by simp), ihTail (fun w hw => ih w (by simp [hw]))⟩
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cBox ?cAdt ?cCons ?cBot
  case cLit => intro _; simp only [Value.substDecl]
  case cVar =>
      intro a
      simp only [Value.substDecl, TypeDecl.tyArg]
      cases hidx : T_d.typeVars.findIdx? (fun b => b.name = a) with
      | none => rfl
      | some j =>
          have hlen : τs.length = τs'.length := Values.shape_map_length hτ
          by_cases hj : j < τs.length
          · have hj' : j < τs'.length := by omega
            simp only [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
              Option.getD_some]
            exact Values.shape_map_getElem hτ j hj hj'
          · have hj' : ¬ j < τs'.length := by omega
            simp only [List.getElem?_eq_none (by omega : τs.length ≤ j),
              List.getElem?_eq_none (by omega : τs'.length ≤ j)]
  case cTuple =>
      intro vs ih
      simp only [Value.substDecl, Value.shape, Shape.tuple.injEq]
      exact hmap vs ih
  case cMutBorrow =>
      intro _ _ _ ihp ihc
      simp only [Value.substDecl, Value.shape, Shape.mutBorrow.injEq]
      exact ⟨ihp, ihc⟩
  case cShrBorrow =>
      intro _ _ ih
      simp only [Value.substDecl, Value.shape, Shape.shrBorrow.injEq]
      exact ih
  case cMutLoan => intro _ _ ih; simpa only [Value.substDecl, Value.shape] using ih
  case cShrLoan => intro _ _ ih; simpa only [Value.substDecl, Value.shape] using ih
  case cBox =>
      intro _ ih
      simp only [Value.substDecl, Value.shape, Shape.box.injEq]
      exact ih
  case cAdt =>
      intro _ _ vs ih
      simp only [Value.substDecl, Value.shape, Shape.adt.injEq, true_and]
      exact hmap vs ih
  case cCons =>
      intro _ _ _ vs ws ihτ _
      simp only [Value.substDecl, Value.shape, Shape.adt.injEq, true_and]
      exact hmap vs ihτ
  case cBot => intro _ ih; simpa only [Value.substDecl, Value.shape] using ih

/-- `TypeDecl.fieldTypes` is defined independently of the instantiation arguments, and the
    resulting field types have argument-independent shapes (see `Value.shape_substDecl`). -/
theorem TypeDecl.fieldTypes_shape {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' τf : List Value}
    (hτ : τs.map Value.shape = τs'.map Value.shape)
    (h : T_d.fieldTypes n αs' τs' = τf) :
    (T_d.fieldTypes n αs τs).map Value.shape = τf.map Value.shape := by
  subst h
  simp only [TypeDecl.fieldTypes, List.map_map]
  apply List.map_congr_left
  intro τ _
  exact Value.shape_substDecl hτ τ

/-- Inverting an ADT-to-ADT subtyping step.  Transitivity is a derived theorem
    rather than a constructor, so only `Subtype-Refl` and `Subtype-Adt` can
    conclude such a judgement, and both fix the argument arities.  This is what
    lets a well-formedness proof transport the declared arity from the source of
    a subtyping step to its target. -/
theorem Subtype.adt_arity {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T T' : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (h : Subtype D Δ Γ (.adt T αs τs) (.adt T' αs' τs')) :
    T = T' ∧ αs.length = αs'.length ∧ τs.length = τs'.length := by
  cases h with
  | refl heq =>
      injection heq with hT hα hτ
      subst hT; subst hα; subst hτ
      exact ⟨rfl, rfl, rfl⟩
  | adt hv hv' hlenα hlft hlenτ hargs =>
      injection hv with hT hα hτ
      injection hv' with hT' hα' hτ'
      subst_vars
      exact ⟨rfl, hlenα, hlenτ⟩
  | _ => simp_all

/-- The `SharedSubtype` analogue of `Subtype.adt_arity`. -/
theorem SharedSubtype.adt_arity {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T T' : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (h : SharedSubtype D Δ Γ (.adt T αs τs) (.adt T' αs' τs')) :
    T = T' ∧ αs.length = αs'.length ∧ τs.length = τs'.length := by
  cases h with
  | refl heq =>
      injection heq with hT hα hτ
      subst hT; subst hα; subst hτ
      exact ⟨rfl, rfl, rfl⟩
  | adt hv hv' hlenα hlft hlenτ hargs =>
      injection hv with hT hα hτ
      injection hv' with hT' hα' hτ'
      subst_vars
      exact ⟨rfl, hlenα, hlenτ⟩
  | _ => simp_all

/-- Compatible values have the same shape. -/
theorem Compat.toShape {D : DeclCtx} {v₀ v₁ : Value} (h : Compat D v₀ v₁) : v₀.shape = v₁.shape := by
  induction h with
  | refl => rfl
  | var he0 he1 => subst he0; subst he1; rfl
  | symm _ ih => exact ih.symm
  | tuple he0 he1 hlen _ ih =>
      subst he0
      subst he1
      simp only [Value.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using
          ih i (by simpa using hi)
  | mutBorrow he0 he1 _ _ ihp ihc =>
      subst he0; subst he1; simp only [Value.shape, ihp, ihc]
  | shrBorrow he0 he1 _ ih => subst he0; subst he1; simp only [Value.shape, ih]
  | box he0 he1 _ ih => subst he0; subst he1; simp only [Value.shape, ih]
  | mutLoan he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | shrLoan he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | adt he0 he1 hlen _ ih =>
      subst he0
      subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj)
  | cons he0 he1 hlenτ _ ihτ =>
      subst he0
      subst he1
      -- `Value.shape` sends a constructor application to the shape of its ADT, so
      -- this is the `adt` case: only the type arguments matter.
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using ihτ j (by simpa using hj)
  | consAdt he0 he1 hlen _ ih =>
      subst he0
      subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj)
  | bot he0 _ ih => subst he0; simpa only [Value.shape] using ih

/-- Values with the same shape are compatible. Proven by well-founded recursion on the
combined size of the two values: outer loans and bottoms are peeled off the left with the
corresponding constructors and off the right via `symm`; the remaining head-normal values
share a head constructor, which the shape equality pins down. -/
theorem Compat.ofShape {D : DeclCtx} : ∀ {v₀ v₁ : Value}, v₀.shape = v₁.shape → Compat D v₀ v₁
  | .mutLoan _ _, _, h => Compat.mutLoan rfl (Compat.ofShape (by simpa only [Value.shape] using h))
  | .shrLoan _ _, _, h => Compat.shrLoan rfl (Compat.ofShape (by simpa only [Value.shape] using h))
  | .bot _, _, h => Compat.bot rfl (Compat.ofShape (by simpa only [Value.shape] using h))
  | .lit _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .lit _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .lit _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .lit _, .lit _, h => by simp only [Value.shape, Shape.lit.injEq] at h; subst h; exact Compat.refl
  | .lit _, .var _, h => by simp [Value.shape] at h
  | .lit _, .tuple _, h => by simp [Value.shape] at h
  | .lit _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .lit _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .lit _, .box _, h => by simp [Value.shape] at h
  | .lit _, .adt _ _ _, h => by simp [Value.shape] at h
  | .lit _, .cons _ _ _ _ _, h => by simp [Value.shape] at h
  | .var _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl
        (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .var _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl
        (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .var _, .bot _, h =>
      Compat.symm (Compat.bot rfl
        (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .var a, .var b, h => by
      simp only [Value.shape, Shape.var.injEq] at h
      subst h
      exact Compat.var rfl rfl
  | .var _, .lit _, h => by simp [Value.shape] at h
  | .var _, .tuple _, h => by simp [Value.shape] at h
  | .var _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .var _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .var _, .box _, h => by simp [Value.shape] at h
  | .var _, .adt _ _ _, h => by simp [Value.shape] at h
  | .var _, .cons _ _ _ _ _, h => by simp [Value.shape] at h
  | .tuple _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .tuple _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .tuple _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .tuple τs, .tuple τs', h => by
      simp only [Value.shape, Shape.tuple.injEq] at h
      have hlen : τs.length = τs'.length := by
        simpa using congrArg List.length h
      exact Compat.tuple rfl rfl hlen (fun i hi => by
        have hget := List.getElem_of_eq h (by simpa using hi)
        apply Compat.ofShape
        simpa only [List.getElem_map] using hget)
  | .tuple _, .lit _, h => by simp [Value.shape] at h
  | .tuple _, .var _, h => by simp [Value.shape] at h
  | .tuple _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .tuple _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .tuple _, .box _, h => by simp [Value.shape] at h
  | .tuple _, .adt _ _ _, h => by simp [Value.shape] at h
  | .tuple _, .cons _ _ _ _ _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .mutBorrow _ _ _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .mutBorrow _ _ _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .mutBorrow _ _ _, .mutBorrow _ _ _, h => by
      simp only [Value.shape, Shape.mutBorrow.injEq] at h
      exact Compat.mutBorrow rfl rfl
        (Compat.ofShape h.1) (Compat.ofShape h.2)
  | .mutBorrow _ _ _, .lit _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .var _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .tuple _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .box _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .adt _ _ _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .cons _ _ _ _ _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .shrBorrow _ _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .shrBorrow _ _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .shrBorrow _ _, .shrBorrow _ _, h => by
      simp only [Value.shape, Shape.shrBorrow.injEq] at h
      exact Compat.shrBorrow rfl rfl (Compat.ofShape h)
  | .shrBorrow _ _, .lit _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .var _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .tuple _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .box _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .adt _ _ _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .cons _ _ _ _ _, h => by simp [Value.shape] at h
  | .box _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .box _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .box _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .box _, .box _, h => by
      simp only [Value.shape, Shape.box.injEq] at h
      exact Compat.box rfl rfl (Compat.ofShape h)
  | .box _, .lit _, h => by simp [Value.shape] at h
  | .box _, .var _, h => by simp [Value.shape] at h
  | .box _, .tuple _, h => by simp [Value.shape] at h
  | .box _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .box _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .box _, .adt _ _ _, h => by simp [Value.shape] at h
  | .box _, .cons _ _ _ _ _, h => by simp [Value.shape] at h
  | .adt _ _ _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .adt _ _ _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .adt _ _ _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .adt T αs τs, .adt T' αs' τs', h => by
      simp only [Value.shape, Shape.adt.injEq] at h
      obtain ⟨hT, hτs⟩ := h
      subst hT
      have hlen : τs.length = τs'.length := by
        simpa using congrArg List.length hτs
      exact Compat.adt rfl rfl hlen (fun i hi => by
        have hget := List.getElem_of_eq hτs (by simpa using hi)
        apply Compat.ofShape
        simpa only [List.getElem_map] using hget)
  | .adt _ _ _, .lit _, h => by simp [Value.shape] at h
  | .adt _ _ _, .var _, h => by simp [Value.shape] at h
  | .adt _ _ _, .tuple _, h => by simp [Value.shape] at h
  | .adt _ _ _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .adt _ _ _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .adt _ _ _, .box _, h => by simp [Value.shape] at h
  | .adt T αs τs, .cons T' n' αs' τs' υs', h => by
      simp only [Value.shape, Shape.adt.injEq] at h
      obtain ⟨hT, hτs⟩ := h
      subst hT
      have hlen : τs'.length = τs.length := by
        simpa using (congrArg List.length hτs).symm
      refine Compat.symm (Compat.consAdt rfl rfl hlen (fun i hi => ?_))
      have hget := List.getElem_of_eq hτs.symm (by simpa using hi)
      apply Compat.ofShape
      simpa only [List.getElem_map] using hget
  | .cons _ _ _ _ _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .cons _ _ _ _ _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .cons _ _ _ _ _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .cons T n αs τs υs, .cons T' n' αs' τs' υs', h => by
      simp only [Value.shape, Shape.adt.injEq] at h
      obtain ⟨hT, hτs⟩ := h
      subst hT
      have hlenτ : τs.length = τs'.length := by
        simpa using congrArg List.length hτs
      refine Compat.cons rfl rfl hlenτ (fun i hi => ?_)
      have hget := List.getElem_of_eq hτs (by simpa using hi)
      apply Compat.ofShape
      simpa only [List.getElem_map] using hget
  | .cons _ _ _ _ _, .lit _, h => by simp [Value.shape] at h
  | .cons _ _ _ _ _, .var _, h => by simp [Value.shape] at h
  | .cons _ _ _ _ _, .tuple _, h => by simp [Value.shape] at h
  | .cons _ _ _ _ _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .cons _ _ _ _ _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .cons _ _ _ _ _, .box _, h => by simp [Value.shape] at h
  | .cons T n αs τs υs, .adt T' αs' τs', h => by
      simp only [Value.shape, Shape.adt.injEq] at h
      obtain ⟨hT, hτs⟩ := h
      subst hT
      have hlen : τs.length = τs'.length := by
        simpa using congrArg List.length hτs
      refine Compat.consAdt rfl rfl hlen (fun i hi => ?_)
      have hget := List.getElem_of_eq hτs (by simpa using hi)
      apply Compat.ofShape
      simpa only [List.getElem_map] using hget
  termination_by v₀ v₁ => sizeOf v₀ + sizeOf v₁
  decreasing_by
    all_goals try
      have hleft := Values.getElem_sizeOf_lt τs i hi
      have hright := Values.getElem_sizeOf_lt τs' i (by grind)
      simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec,
        Value.cons.sizeOf_spec]
      omega
    -- the `adt`/`cons` cross cases recurse with the two argument lists swapped
    all_goals try
      have hleft := Values.getElem_sizeOf_lt τs' i hi
      have hright := Values.getElem_sizeOf_lt τs i (by grind)
      simp only [Value.adt.sizeOf_spec, Value.cons.sizeOf_spec]
      omega
    repeat' (simp only [Value.bot.sizeOf_spec, Value.mutLoan.sizeOf_spec,
      Value.shrLoan.sizeOf_spec, Value.tuple.sizeOf_spec,
      Value.box.sizeOf_spec, Value.adt.sizeOf_spec, Value.cons.sizeOf_spec,
      Value.mutBorrow.sizeOf_spec, Value.shrBorrow.sizeOf_spec]; omega)

/-- Compatibility is equivalent to having the same shape. -/
theorem Compat_iff_shape {D : DeclCtx} {v₀ v₁ : Value} : Compat D v₀ v₁ ↔ v₀.shape = v₁.shape :=
  ⟨Compat.toShape, Compat.ofShape⟩

/-- Compatibility is reflexive. -/
theorem Compat.refl' {D : DeclCtx} (v : Value) : Compat D v v := Compat.refl

/-- Compatibility is transitive. -/
theorem Compat.trans {D : DeclCtx} {v₀ v₁ v₂ : Value} (h₀ : Compat D v₀ v₁) (h₁ : Compat D v₁ v₂) :
    Compat D v₀ v₂ :=
  Compat.ofShape (h₀.toShape.trans h₁.toShape)

/-- The inner type of a bottom is compatible with anything the bottom is compatible with. -/
theorem Compat.bot_left {D : DeclCtx} {τ τ' : Value} (h : Compat D (.bot τ) τ') : Compat D τ τ' :=
  Compat_iff_shape.mpr (by have := Compat_iff_shape.mp h; simpa only [Value.shape] using this)

theorem Compat.bot_right {D : DeclCtx} {τ τ' : Value} (h : Compat D τ' (.bot τ)) : Compat D τ' τ :=
  Compat.symm (Compat.bot_left (Compat.symm h))

/-- Shared subtyping implies compatibility: if `Γ ⊢ v₀ ≤ˢ v₁` then `v₀ ~ v₁`. -/
theorem SharedSubtype.toCompat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) : Compat D v₀ v₁ := by
  refine SharedSubtype.rec
    (motive_1 := fun _ v₀ v₁ _ => Compat D v₀ v₁)
    (motive_2 := fun _ _ τ τ' _ => Compat D τ τ')
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h
  case refl => intro _ _ _ heq; subst heq; exact Compat.refl
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ hp _ ih
      exact Compat.mutBorrow he0 he1 hp ih
  case shrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      exact Compat.shrBorrow he0 he1 ih
  case mutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact Compat.mutLoan rfl (Compat.symm (Compat.mutLoan rfl (Compat.symm ih)))
  case shrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact Compat.shrLoan rfl (Compat.symm (Compat.shrLoan rfl (Compat.symm ih)))
  case box =>
      intro _ _ _ _ _ he0 he1 _ ih
      exact Compat.box he0 he1 ih
  case tuple =>
      intro _ _ _ _ _ he0 he1 hlen _ ih
      exact Compat.tuple he0 he1 hlen ih
  case bot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      exact Compat.symm (Compat.bot rfl (Compat.symm hc))
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ he1 _ hc
      subst he1; exact hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ he1 _ hc
      subst he1; exact hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; exact Compat.mutLoan rfl ih
  case shrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; exact Compat.shrLoan rfl ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact Compat.symm (Compat.mutLoan rfl (Compat.symm ih))
  case shrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact Compat.symm (Compat.shrLoan rfl (Compat.symm ih))
  case adt =>
      intros; rename_i he0 he1 _ _ hlenτ _ ih
      exact Compat.adt he0 he1 hlenτ ih
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ _ he0 he1 _ hlenυ _ ihadt ihυ
      subst he0; subst he1
      have hshape := ihadt.toShape
      simp only [Value.shape, Shape.adt.injEq, true_and] at hshape
      have hlenτ := Values.shape_map_length hshape
      exact Compat.cons rfl rfl hlenτ
        (fun j hj => Compat.ofShape (Values.shape_map_getElem hshape j hj (by omega : j < _)))
  case consAdt =>
      intros; rename_i he0 he1 _ _ hfields hlenυ _ ihadt ihυ
      subst he0; subst he1
      have hshape := ihadt.toShape
      simp only [Value.shape, Shape.adt.injEq, true_and] at hshape
      have hlenτ := Values.shape_map_length hshape
      -- `Compat-Cons-Adt` constrains only the type arguments.
      exact Compat.consAdt rfl rfl hlenτ
        (fun j hj => Compat.ofShape (Values.shape_map_getElem hshape j hj (by omega)))
  case adtStruct =>
      intros; rename_i he0 he1 _ _ hfields hlenυ _ ihadt ihυ
      subst he0; subst he1
      have hshape := ihadt.toShape
      simp only [Value.shape, Shape.adt.injEq, true_and] at hshape
      have hlen := Values.shape_map_length hshape
      exact Compat.symm (Compat.consAdt rfl rfl hlen.symm
        (fun j hj =>
          Compat.symm (Compat.ofShape (Values.shape_map_getElem hshape j (by omega) hj))))
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant => intro _ _ _ _ ih; exact Compat.symm ih
  case invariant => intro _ _ _ _ _ ih _; exact ih

/-- Subtyping implies compatibility: if `Γ ⊢ v₀ ≤ v₁` then `v₀ ~ v₁`. -/
theorem Subtype.toCompat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ v₀ v₁) : Compat D v₀ v₁ := by
  refine Subtype.rec
    (motive_1 := fun _ v₀ v₁ _ => Compat D v₀ v₁)
    (motive_2 := fun _ _ τ τ' _ => Compat D τ τ')
    (motive_3 := fun _ _ _ _ => True)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h
  case refl => intros; rename_i heq; subst heq; exact Compat.refl
  case mutBorrow =>
      intros; rename_i he0 he1 _ _ _ ihp ihc
      exact Compat.mutBorrow he0 he1 (Compat.symm ihp) ihc
  case shrBorrow =>
      intros; rename_i he0 he1 _ hss
      exact Compat.shrBorrow he0 he1 hss.toCompat
  case mutLoan =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      exact Compat.mutLoan rfl (Compat.symm (Compat.mutLoan rfl (Compat.symm ih)))
  case shrLoan =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      exact Compat.shrLoan rfl (Compat.symm (Compat.shrLoan rfl (Compat.symm ih)))
  case box =>
      intros; rename_i he0 he1 _ ih
      exact Compat.box he0 he1 ih
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih
      exact Compat.tuple he0 he1 hlen ih
  case bot =>
      intros; rename_i he0 he1 _ hc _
      subst he0; subst he1
      exact Compat.symm (Compat.bot rfl hc)
  case mutBorrowDeadRight =>
      intros; rename_i he1 _ _ _ hc _
      subst he1; exact hc
  case shrBorrowDeadRight =>
      intros; rename_i he1 _ _ hc _
      subst he1; exact hc
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      exact Compat.mutLoan rfl ih
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      exact Compat.shrLoan rfl ih
  case mutLoanRight =>
      intros; rename_i he0 he1 _ _ ih _
      subst he0; subst he1
      exact Compat.symm (Compat.mutLoan rfl (Compat.symm ih))
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih
      subst he0; subst he1
      exact Compat.symm (Compat.mutLoan rfl (Compat.symm ih))
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih
      subst he0; subst he1
      exact Compat.symm (Compat.shrLoan rfl (Compat.symm ih))
  case adt =>
      intros; rename_i he0 he1 _ _ hlenτ _ ih
      exact Compat.adt he0 he1 hlenτ ih
  case cons =>
      intros; rename_i he0 he1 _ hlenυ _ ihadt ihυ
      subst he0; subst he1
      have hshape := ihadt.toShape
      simp only [Value.shape, Shape.adt.injEq, true_and] at hshape
      have hlenτ := Values.shape_map_length hshape
      exact Compat.cons rfl rfl hlenτ
        (fun j hj => Compat.ofShape (Values.shape_map_getElem hshape j hj (by omega)))
  case consAdt =>
      intros; rename_i he0 he1 _ _ hfields hlenυ _ ihadt ihυ
      subst he0; subst he1
      have hshape := ihadt.toShape
      simp only [Value.shape, Shape.adt.injEq, true_and] at hshape
      have hlenτ := Values.shape_map_length hshape
      -- `Compat-Cons-Adt` constrains only the type arguments.
      exact Compat.consAdt rfl rfl hlenτ
        (fun j hj => Compat.ofShape (Values.shape_map_getElem hshape j hj (by omega)))
  case adtStruct =>
      intros; rename_i he0 he1 _ _ hfields hlenυ _ ihadt ihυ
      subst he0; subst he1
      have hshape := ihadt.toShape
      simp only [Value.shape, Shape.adt.injEq, true_and] at hshape
      have hlenτ := Values.shape_map_length hshape
      exact Compat.symm (Compat.consAdt rfl rfl hlenτ.symm
        (fun j hj =>
          Compat.symm (Compat.ofShape (Values.shape_map_getElem hshape j (by omega) hj))))
  case covariant => intros; rename_i ih; exact ih
  case contravariant => intros; rename_i ih; exact Compat.symm ih
  case invariant => intros; rename_i ih _; exact ih
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fMutBorrowEndable => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial

/-- Subtyping is reflexive. -/
theorem Subtype.refl' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (v : Value) : Subtype D Δ Γ v v :=
  Subtype.refl rfl

/-! ### Lifetime context lemmas (infrastructure for transitivity) -/

@[simp] theorem LftCtx.kill_constraints (Γ : LftCtx)
    (γ : Option Lifetime) :
    (Γ.kill γ).constraints = Γ.constraints := by
  cases γ
  · rfl
  · rfl

/-- Killing a lifetime never makes a live lifetime live: `LftLive` is anti-monotone. -/
theorem not_lftLive_kill {Γ : LftCtx} {γ : Option Lifetime}
    {a : Lifetime} (h : ¬ LftLive Γ a) :
    ¬ LftLive (Γ.kill γ) a := by
  cases γ with
  | none => exact h
  | some γ =>
      intro hc
      exact h hc.1

/-- A dead lifetime is smaller than every lifetime. -/
theorem LftDead.le {Γ : LftCtx} {a : Option Lifetime}
    (h : LftDead Γ a) (b : Option Lifetime) :
    LftLe Γ a b :=
  LftLe.deadLe h

/-- `LftLe` is preserved by killing an optional lifetime. -/
theorem LftLe.kill_mono {Γ : LftCtx}
    {a b : Option Lifetime} (γ : Option Lifetime)
    (h : LftLe Γ a b) : LftLe (Γ.kill γ) a b :=
  LftLe.rec
    (motive_1 := fun a b _ => LftLe (Γ.kill γ) a b)
    (motive_2 := fun a _ => LftDead (Γ.kill γ) a)
    (fun heq => LftLe.refl heq)
    (fun hmem => LftLe.assum (by
      simpa only [LftCtx.kill_constraints] using hmem))
    (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
    (fun _ ih => LftLe.deadLe ih)
    (fun hlive => LftDead.mem (not_lftLive_kill hlive))
    LftDead.empty
    (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
    h

/-- `LftDead` is preserved by killing an optional lifetime. -/
theorem LftDead.kill_mono {Γ : LftCtx}
    {a : Option Lifetime} (γ : Option Lifetime)
    (h : LftDead Γ a) : LftDead (Γ.kill γ) a :=
  LftDead.rec
    (motive_1 := fun a b _ => LftLe (Γ.kill γ) a b)
    (motive_2 := fun a _ => LftDead (Γ.kill γ) a)
    (fun heq => LftLe.refl heq)
    (fun hmem => LftLe.assum (by
      simpa only [LftCtx.kill_constraints] using hmem))
    (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
    (fun _ ih => LftLe.deadLe ih)
    (fun hlive => LftDead.mem (not_lftLive_kill hlive))
    LftDead.empty
    (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
    h

/-! ### Context weakening

`Ctx.Le Γ Δ` holds when `Δ` has at least the constraints of `Γ` and turns every
non-live lifetime of `Γ` into a dead lifetime of `Δ`. This is enough to preserve all
lifetime orderings and dead-lifetime judgements, and hence all subtyping derivations,
into a context in which strictly more lifetimes are dead. -/

/-- `Δ` is a weakening of `Γ`. -/
def Ctx.Le (Γ Γ' : LftCtx) : Prop :=
  Γ.constraints ⊆ Γ'.constraints ∧
    (∀ x, ¬ LftLive Γ x → LftDead Γ' (some x))

/-- Weakening preserves lifetime orderings. -/
theorem Ctx.Le.lftLe {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    {a b : Option Lifetime} (hle : LftLe Γ a b) :
    LftLe Γ' a b :=
  LftLe.rec
    (motive_1 := fun a b _ => LftLe Γ' a b)
    (motive_2 := fun a _ => LftDead Γ' a)
    (fun heq => LftLe.refl heq)
    (fun hmem => LftLe.assum (h.1 hmem))
    (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
    (fun _ ih => LftLe.deadLe ih)
    (fun hlive => h.2 _ hlive)
    LftDead.empty
    (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
    hle

/-- Weakening preserves dead lifetimes. -/
theorem Ctx.Le.lftDead {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    {a : Option Lifetime} (hd : LftDead Γ a) :
    LftDead Γ' a :=
  LftDead.rec
    (motive_1 := fun a b _ => LftLe Γ' a b)
    (motive_2 := fun a _ => LftDead Γ' a)
    (fun heq => LftLe.refl heq)
    (fun hmem => LftLe.assum (h.1 hmem))
    (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
    (fun _ ih => LftLe.deadLe ih)
    (fun hlive => h.2 _ hlive)
    LftDead.empty
    (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
    hd

/-- Variance-indexed lifetime comparison is preserved by context weakening. -/
theorem LftComp.mono {Γ Γ' : LftCtx} {p : Variance} {α β : Option Lifetime}
    (hΓΓ' : Ctx.Le Γ Γ') (h : LftComp Γ p α β) : LftComp Γ' p α β := by
  cases p with
  | covariant => exact hΓΓ'.lftLe h
  | contravariant => exact hΓΓ'.lftLe h
  | invariant => exact ⟨hΓΓ'.lftLe h.1, hΓΓ'.lftLe h.2⟩

/-- Weakening preserves entailment of an ADT's declared lifetime constraints. -/
theorem AdtLftEntailed.mono {D : DeclCtx} {Γ Γ' : LftCtx} {T : String}
    {αs : List (Option Lifetime)}
    (h : AdtLftEntailed D Γ T αs) (hΓ : Ctx.Le Γ Γ') :
    AdtLftEntailed D Γ' T αs := by
  obtain ⟨αs', hlen, hcomp, hcons⟩ := h
  exact ⟨αs', hlen, fun i hi => (hcomp i hi).mono hΓ, fun c hc => hΓ.lftLe (hcons c hc)⟩

/-- The direct reading — the constraints hold at the instantiated arguments
    themselves — is the special case where the witness is the argument list. -/
theorem AdtLftEntailed.of_direct {D : DeclCtx} {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)}
    (h : ∀ c ∈ (D.lookup T).lifetimeConstraints,
      LftLe Γ ((D.lookup T).lftArg αs c.shorter)
        ((D.lookup T).lftArg αs c.longer)) :
    AdtLftEntailed D Γ T αs :=
  ⟨αs, rfl, fun _ _ => LftComp.refl_self, h⟩

/-- **`AdtLftEntailed` is stable under subtyping of the ADT header.** Since
    `LftComp` is transitive at each variance, an entailment at the target
    arguments transports to the source ones by composing with the header's
    comparisons — the witness is reused unchanged. This is what makes
    `Forgettable-Adt` closed under left-subtyping. -/
theorem AdtLftEntailed.ofComp {D : DeclCtx} {Γ : LftCtx} {T : String}
    {αs αs' : List (Option Lifetime)}
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (h : AdtLftEntailed D Γ T αs') :
    AdtLftEntailed D Γ T αs := by
  obtain ⟨αs'', hlen, hcomp, hcons⟩ := h
  exact ⟨αs'', by omega, fun i hi => (hα i hi).trans (hcomp i (by omega)), hcons⟩
theorem Ctx.Le.trans {Γ Γ' Γ'' : LftCtx}
    (hΓΓ' : Ctx.Le Γ Γ') (hΓ'Γ'' : Ctx.Le Γ' Γ'') :
    Ctx.Le Γ Γ'' := by
  refine ⟨Set.Subset.trans hΓΓ'.1 hΓ'Γ''.1, ?_⟩
  intro α hdead
  exact hΓ'Γ''.lftDead (hΓΓ'.2 α hdead)
theorem Ctx.Le.refl (Γ : LftCtx) : Ctx.Le Γ Γ := by
  refine ⟨Set.Subset.rfl, ?_⟩
  intro α hdead
  exact .mem hdead

/-- Killing a lifetime is a weakening. -/
theorem Ctx.Le.kill_self (Γ : LftCtx) (γ : Option Lifetime) :
    Ctx.Le Γ (Γ.kill γ) := by
  cases γ with
  | none =>
      exact ⟨subset_rfl, fun _ hlive => LftDead.mem hlive⟩
  | some γ =>
      exact ⟨subset_rfl, fun _ hlive =>
        (LftDead.mem hlive).kill_mono (some γ)⟩

/-- Weakening is preserved by killing the same lifetime on both sides. -/
theorem Ctx.Le.kill {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    (γ : Option Lifetime) :
    Ctx.Le (Γ.kill γ) (Γ'.kill γ) := by
  cases γ with
  | none => exact h
  | some γ =>
      refine ⟨h.1, fun x hlive => ?_⟩
      by_cases hx : x = γ
      · subst hx
        exact LftDead.mem (fun hc => hc.2 rfl)
      · have hdead : ¬ LftLive Γ x :=
          fun hlv => hlive ⟨hlv, hx⟩
        exact (h.2 x hdead).kill_mono (some γ)

/-- Killing a set of lifetimes is a context weakening. -/
theorem Ctx.Le.killSet_self (Γ : LftCtx)
    (Alpha : Finset Lifetime) :
    Ctx.Le Γ (Γ.killSet Alpha) := by
  refine ⟨subset_rfl, fun x hdead => LftDead.mem ?_⟩
  intro hlive
  exact hdead hlive.1

/-- Shared subtyping is preserved by context weakening. -/
theorem SharedSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v₀ v₁ : Value}
    (hΓΓ' : Ctx.Le Γ Γ') (h : SharedSubtype D Δ Γ v₀ v₁) : SharedSubtype D Δ Γ' v₀ v₁ := by
  refine SharedSubtype.rec
    (motive_1 := fun Γ v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtype D Δ Γ' v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtypeV D Δ Γ' p τ τ')
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h Γ' hΓΓ'
  case refl => intros; rename_i heq _ hle; exact SharedSubtype.refl heq
  case mutBorrow =>
      intros; rename_i he0 he1 hle hc _ ih _ hΓ
      exact SharedSubtype.mutBorrow he0 he1 (hΓ.lftLe hle) hc (ih _ hΓ)
  case shrBorrow =>
      intros; rename_i he0 he1 hlt _ ih _ hΓ
      exact SharedSubtype.shrBorrow he0 he1 (hΓ.lftLe hlt) (ih _ hΓ)
  case mutLoan =>
      intros; rename_i he0 he1 hlt _ ih _ hΓ
      exact SharedSubtype.mutLoan he0 he1 (hΓ.lftLe hlt) (ih _ hΓ)
  case shrLoan =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.shrLoan he0 he1 (ih _ hΓ)
  case box =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.box he0 he1 (ih _ hΓ)
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih _ hΓ
      exact SharedSubtype.tuple he0 he1 hlen (fun i hi => ih i hi _ hΓ)
  case bot =>
      intros; rename_i he0 he1 hcompat _ _
      exact SharedSubtype.bot he0 he1 hcompat
  case mutBorrowDeadRight =>
      intros; rename_i he1 hdead hc _ hΓ
      exact .mutBorrowDeadRight he1 (hΓ.lftDead hdead) hc
  case shrBorrowDeadRight =>
      intros; rename_i he1 hdead hc _ hΓ
      exact .shrBorrowDeadRight he1 (hΓ.lftDead hdead) hc
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih _ hΓ
      exact SharedSubtype.mutLoanDeadLeft he0 he1 (hΓ.lftDead hdead) (ih _ hΓ)
  case shrLoanLeft =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.shrLoanLeft he0 he1 (ih _ hΓ)
  case mutLoanRight =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.mutLoanRight he0 he1 (ih _ (hΓ.kill _))
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.shrLoanRight he0 he1 (ih _ hΓ)
  case adt =>
      intros
      rename_i he0 he1 hlenα hlft hlenτ _ ih _ hΓ
      exact SharedSubtype.adt he0 he1 hlenα
        (fun i hi => LftComp.mono hΓ (hlft i hi))
        hlenτ (fun j hj => ih j hj _ hΓ)
  case cons =>
      intros; rename_i he0 he1 _ hlenυ _ ihadt ihυ _ hΓ
      exact SharedSubtype.cons he0 he1 (ihadt _ hΓ) hlenυ (fun k hk => ihυ k hk _ hΓ)
  case consAdt =>
      intros; rename_i he0 he1 _ hn hfields hlenυ _ ihadt ihυ _ hΓ
      exact SharedSubtype.consAdt he0 he1 (ihadt _ hΓ) hn hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStruct =>
      intros
      rename_i he0 he1 hone _ hfields hlenυ _ ihadt ihυ _ hΓ
      exact SharedSubtype.adtStruct he0 he1 hone (ihadt _ hΓ) hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case covariant => intros; rename_i _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case contravariant => intros; rename_i _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case invariant =>
      intros; rename_i _ _ ih ih' _ hΓ
      exact .invariant (ih _ hΓ) (ih' _ hΓ)

theorem SharedSubtype.kill_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (α : Option Lifetime)
    (h : SharedSubtype D Δ Γ v₀ v₁) :
    SharedSubtype D Δ (Γ.kill α) v₀ v₁ :=
  h.mono (Ctx.Le.kill_self Γ α)

theorem SharedSubtype.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (Alpha : Finset Lifetime)
    (h : SharedSubtype D Δ Γ v₀ v₁) :
    SharedSubtype D Δ (Γ.killSet Alpha) v₀ v₁ :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)

/-- Subtyping is preserved by context weakening. -/
theorem Subtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v₀ v₁ : Value}
    (hΓΓ' : Ctx.Le Γ Γ') (h : Subtype D Δ Γ v₀ v₁) : Subtype D Δ Γ' v₀ v₁ := by
  refine Subtype.rec
    (motive_1 := fun Γ v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → Subtype D Δ Γ' v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeV D Δ Γ' p τ τ')
    (motive_3 := fun Γ inside v _ =>
      ∀ Γ', Ctx.Le Γ Γ' → Forgettable D Δ Γ' inside v)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h Γ' hΓΓ'
  case refl => intros; rename_i heq _ _; exact .refl heq
  case mutBorrow =>
      intros; rename_i he0 he1 hle _ _ ihp ihc _ hΓ
      exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp _ hΓ) (ihc _ hΓ)
  case shrBorrow =>
      intros; rename_i he0 he1 hle hss _ hΓ
      exact .shrBorrow he0 he1 (hΓ.lftLe hle) (hss.mono hΓ)
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih _ hΓ
      exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoan =>
      intros; rename_i he0 he1 hle _ ih _ hΓ
      exact .shrLoan he0 he1 (hΓ.lftLe hle) (ih _ hΓ)
  case box =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact .box he0 he1 (ih _ hΓ)
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih _ hΓ
      exact .tuple he0 he1 hlen (fun i hi => ih i hi _ hΓ)
  case bot =>
      intros; rename_i he0 he1 _ hcompat ih _ hΓ
      exact .bot he0 he1 (ih _ hΓ) hcompat
  case mutBorrowDeadRight =>
      intros; rename_i he1 hdead _ hpc hc ih _ hΓ
      exact .mutBorrowDeadRight he1 (hΓ.lftDead hdead) (ih _ hΓ) hpc hc
  case shrBorrowDeadRight =>
      intros; rename_i he1 hdead _ hc ih _ hΓ
      exact .shrBorrowDeadRight he1 (hΓ.lftDead hdead) (ih _ hΓ) hc
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih _ hΓ
      exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hdead) (ih _ hΓ)
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih _ hΓ
      exact .shrLoanDeadLeft he0 he1 (hΓ.lftDead hdead) (ih _ hΓ)
  case mutLoanRight =>
      intros; rename_i he0 he1 _ _ ih ihf _ hΓ
      exact .mutLoanRight he0 he1 (ih _ (hΓ.kill _)) (ihf _ hΓ)
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact .mutLoanSame he0 he1 (ih _ hΓ)
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact .shrLoanRight he0 he1 (ih _ hΓ)
  case adt =>
      intros
      rename_i he0 he1 hlenα hlft hlenτ _ ih _ hΓ
      exact .adt he0 he1 hlenα
        (fun i hi => LftComp.mono hΓ (hlft i hi))
        hlenτ (fun j hj => ih j hj _ hΓ)
  case cons =>
      intros; rename_i he0 he1 _ hlenυ _ ihadt ihυ _ hΓ
      exact .cons he0 he1 (ihadt _ hΓ) hlenυ (fun k hk => ihυ k hk _ hΓ)
  case consAdt =>
      intros; rename_i he0 he1 _ hn hfields hlenυ _ ihadt ihυ _ hΓ
      exact .consAdt he0 he1 (ihadt _ hΓ) hn hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStruct =>
      intros
      rename_i he0 he1 hone _ hfields hlenυ _ ihadt ihυ _ hΓ
      exact .adtStruct he0 he1 hone (ihadt _ hΓ) hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case covariant => intros; rename_i _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case contravariant => intros; rename_i _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case invariant =>
      intros; rename_i _ _ ih ih' _ hΓ
      exact .invariant (ih _ hΓ) (ih' _ hΓ)
  case fVar => intros; rename_i hv hconstraint hmono _ _; exact .var hv hconstraint hmono
  case fBox => intros; rename_i hv _ ih _ hΓ; exact .box hv (ih _ hΓ)
  case fTuple =>
      intros; rename_i hv _ ih _ hΓ
      exact .tuple hv (fun i hi => ih i hi _ hΓ)
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fMutBorrow =>
      intros; rename_i hv _ _ ihs ihc _ hΓ
      exact .mutBorrow hv (ihs _ (hΓ.kill _)) (ihc _ hΓ)
  case fMutBorrowEndable =>
      intros; rename_i hv _ ih _ hΓ
      exact .mutBorrowEndable hv (ih _ hΓ)
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      exact .mutLoan hv (ih _ hΓ) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      exact .shrLoan hv (ih _ hΓ) (hallow.imp_right hΓ.lftDead)
  case fAdt =>
      intros; rename_i hv hforget hCinside hlft _ ih _ hΓ
      exact .adt hv hforget hCinside (hlft.mono hΓ)
        (fun j hj inside_j hvar => ih j hj inside_j hvar _ hΓ)
  case fCons =>
      intros; rename_i hv _ ih _ hΓ
      exact .cons hv (fun k hk => ih k hk _ hΓ)
  case fStruct =>
      intros; rename_i hv hone hτf _ ih _ hΓ
      exact .struct hv hone hτf (fun k hk => ih k hk _ hΓ)
  case fBot => intros; rename_i hv _ _; exact .bot hv


/-- Every subtyping derivation is also a shared-subtyping derivation: on every
    shape, the shared judgement has the same or weaker premises. The two rules
    that have no exact shared counterpart are still covered:
    `Subtype-SharedLoan-Dead-Left` maps to `SharedSubtype-SharedLoan-Left`,
    which drops the deadness premise, and `Subtype-MutableLoan-Same` maps to
    `SharedSubtype-MutableLoan-Right` after weakening the context with
    `SharedSubtype.kill_mono`. -/
theorem Subtype.toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ v₀ v₁) : SharedSubtype D Δ Γ v₀ v₁ := by
  refine Subtype.rec
    (motive_1 := fun Γ v₀ v₁ _ => SharedSubtype D Δ Γ v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ => SharedSubtypeV D Δ Γ p τ τ')
    (motive_3 := fun _ _ _ _ => True)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h
  case refl => intros; rename_i heq; exact .refl heq
  case mutBorrow =>
      intros; rename_i he0 he1 hle hp _ _ ihc
      exact .mutBorrow he0 he1 hle hp.toCompat.symm ihc
  case shrBorrow =>
      intros; rename_i he0 he1 hle hss
      exact .shrBorrow he0 he1 hle hss
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih
      exact .mutLoan he0 he1 hle ih
  case shrLoan =>
      intros; rename_i he0 he1 _ _ ih
      exact .shrLoan he0 he1 ih
  case box => intros; rename_i he0 he1 _ ih; exact .box he0 he1 ih
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih
      exact .tuple he0 he1 hlen (fun i hi => ih i hi)
  case bot =>
      intros; rename_i he0 he1 _ hcompat _
      exact .bot he0 he1 hcompat.symm
  case mutBorrowDeadRight =>
      intros; rename_i he1 hdead _ _ hc _
      exact .mutBorrowDeadRight he1 hdead hc
  case shrBorrowDeadRight =>
      intros; rename_i he1 hdead _ hc _
      exact .shrBorrowDeadRight he1 hdead hc
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih
      exact .mutLoanDeadLeft he0 he1 hdead ih
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ ih
      exact .shrLoanLeft he0 he1 ih
  case mutLoanRight =>
      intros; rename_i he0 he1 _ _ ih _
      exact .mutLoanRight he0 he1 ih
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih
      exact .mutLoanRight he0 he1 (SharedSubtype.kill_mono _ ih)
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih
      exact .shrLoanRight he0 he1 ih
  case adt =>
      intros
      rename_i he0 he1 hlenα hlft hlenτ _ ih
      exact .adt he0 he1 hlenα hlft hlenτ
        (fun j hj => ih j hj)
  case cons =>
      intros; rename_i he0 he1 _ hlenυ _ ihadt ihυ
      exact .cons he0 he1 ihadt hlenυ (fun k hk => ihυ k hk)
  case consAdt =>
      intros; rename_i he0 he1 _ hn hfields hlenυ _ ihadt ihυ
      exact .consAdt he0 he1 ihadt hn hfields hlenυ
        (fun k hk => ihυ k hk)
  case adtStruct =>
      intros
      rename_i he0 he1 hone _ hfields hlenυ _ ihadt ihυ
      exact .adtStruct he0 he1 hone ihadt hfields hlenυ
        (fun k hk => ihυ k hk)
  case covariant => intros; rename_i _ ih; exact .covariant ih
  case contravariant => intros; rename_i _ ih; exact .contravariant ih
  case invariant => intros; rename_i _ _ ih ih'; exact .invariant ih ih'
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fMutBorrowEndable => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial

theorem SubtypeV.toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') : SharedSubtypeV D Δ Γ p τ τ' := by
  cases h with
  | covariant h => exact .covariant h.toShared
  | contravariant h => exact .contravariant h.toShared
  | invariant h h' => exact .invariant h.toShared h'.toShared

/-- Forgettability is preserved by context weakening. -/
theorem Forgettable.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {inside : Bool} {v : Value}
    (hΓΓ' : Ctx.Le Γ Γ') (h : Forgettable D Δ Γ inside v) :
    Forgettable D Δ Γ' inside v := by
  refine Forgettable.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ inside v _ =>
      ∀ Γ', Ctx.Le Γ Γ' → Forgettable D Δ Γ' inside v)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h Γ' hΓΓ'
  case refl => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar => intros; rename_i hv hconstraint hmono _ _; exact .var hv hconstraint hmono
  case fBox => intros; rename_i hv _ ih _ hΓ; exact .box hv (ih _ hΓ)
  case fTuple =>
      intros; rename_i hv _ ih _ hΓ
      exact .tuple hv (fun i hi => ih i hi _ hΓ)
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fMutBorrow =>
      intros; rename_i hv hsub _ _ ihc _ hΓ
      exact .mutBorrow hv (hsub.mono (hΓ.kill _)) (ihc _ hΓ)
  case fMutBorrowEndable =>
      intros; rename_i hv hsub _ _ hΓ
      exact .mutBorrowEndable hv (hsub.mono hΓ)
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      exact .mutLoan hv (ih _ hΓ) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      exact .shrLoan hv (ih _ hΓ) (hallow.imp_right hΓ.lftDead)
  case fAdt =>
      intros; rename_i hv hforget hCinside hlft _ ih _ hΓ
      exact .adt hv hforget hCinside (hlft.mono hΓ)
        (fun j hj inside_j hvar => ih j hj inside_j hvar _ hΓ)
  case fCons =>
      intros; rename_i hv _ ih _ hΓ
      exact .cons hv (fun k hk => ih k hk _ hΓ)
  case fStruct =>
      intros; rename_i hv hone hτf _ ih _ hΓ
      exact .struct hv hone hτf (fun k hk => ih k hk _ hΓ)
  case fBot => intros; rename_i hv _ _; exact .bot hv

theorem Subtype.kill_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (α : Option Lifetime)
    (h : Subtype D Δ Γ v₀ v₁) :
    Subtype D Δ (Γ.kill α) v₀ v₁ :=
  h.mono (Ctx.Le.kill_self Γ α)

theorem Subtype.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (Alpha : Finset Lifetime)
    (h : Subtype D Δ Γ v₀ v₁) :
    Subtype D Δ (Γ.killSet Alpha) v₀ v₁ :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)

theorem Forgettable.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v : Value}
    (Alpha : Finset Lifetime)
    (h : Forgettable D Δ Γ inside v) :
    Forgettable D Δ (Γ.killSet Alpha) inside v :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)

/-- A value forgettable outside a mutable borrow remains forgettable inside
    one, where live loans are permitted.

    The recursion is on the *derivation* rather than on `sizeOf v`, because
    `Forgettable-Struct`'s premise is about `field_types`, which a recursive
    declaration can make strictly larger than the value it came from. -/
theorem Forgettable.inside_true {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value}
    (h : Forgettable D Δ Γ false v) :
    Forgettable D Δ Γ true v := by
  refine Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ inside v _ =>
      inside = false → Forgettable D Δ Γ true v)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot rfl
  case refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons
    | consAdt | adtStruct | covariant | contravariant | invariant =>
      intros; trivial
  case fVar =>
      intros; rename_i hv hconstraint _ _
      exact .var hv hconstraint (fun _ => rfl)
  case fBox =>
      intros; rename_i hv _ ih hins
      exact .box hv (ih hins)
  case fTuple =>
      intros; rename_i hv _ ih hins
      exact .tuple hv (fun i hi => ih i hi hins)
  case fLit => intros; rename_i hv _; exact .lit hv
  case fMutBorrow =>
      -- the premises are already at `inside = true`, so they are reused as they
      -- stand: `Forgettable-MutableBorrow` concludes at any level
      intros; rename_i hv hsub hinner _ _ _
      exact .mutBorrow hv hsub hinner
  case fMutBorrowEndable =>
      intros; rename_i hv hsub _ _
      exact .mutBorrowEndable hv hsub
  case fShrBorrow => intros; rename_i hv _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ _ ih hins
      exact .mutLoan hv (ih hins) (Or.inl rfl)
  case fShrLoan =>
      intros; rename_i hv _ _ ih hins
      exact .shrLoan hv (ih hins) (Or.inl rfl)
  case fAdt =>
      -- the clause premises are at the absolute `inside_j`, so they too are
      -- reused unchanged
      intros; rename_i hv hforget _ hlft hfields _ _
      exact .adt hv hforget (fun _ => rfl) hlft hfields
  case fCons =>
      intros; rename_i hv _ ih hins
      exact .cons hv (fun k hk => ih k hk hins)
  case fStruct =>
      intros; rename_i hv hone hτf _ ih hins
      exact .struct hv hone hτf (fun k hk => ih k hk hins)
  case fBot => intros; rename_i hv _; exact .bot hv

theorem Forgettable.change_indices {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ false v) :
    Forgettable D Δ Γ inside v := by
  cases inside with
  | false => exact h
  | true => exact h.inside_true

private theorem loanAllowed_of_dead {Γ : LftCtx}
    {β : Option Lifetime} (inside : Bool)
    (hdead : LftDead Γ β) :
    inside = true ∨ LftDead Γ β := by
  cases inside with
  | false => exact Or.inr hdead
  | true => exact Or.inl rfl

/-- Killing an already-dead lifetime is a weakening in the reverse direction: the killed
context is below the original (they have the same dead lifetimes). -/
theorem Ctx.Le.kill_dead {Γ : LftCtx} {β : Option Lifetime}
    (h : LftDead Γ β) :
    Ctx.Le (Γ.kill β) Γ := by
  cases β with
  | none =>
      exact ⟨le_refl _, fun _ hlive => LftDead.mem hlive⟩
  | some β =>
      refine ⟨le_refl _, fun x hlive => ?_⟩
      by_cases hx : x = β
      · subst hx
        exact h
      · have hdead : ¬ LftLive Γ x :=
          fun hlv => hlive ⟨hlv, hx⟩
        exact LftDead.mem hdead

/-- Killing a longer optional lifetime is a weakening of killing a shorter one
    that outlives it. -/
theorem Ctx.Le.kill_le {Γ : LftCtx}
    {α β : Option Lifetime} (h : LftLe Γ β α) :
    Ctx.Le (Γ.kill β) (Γ.kill α) := by
  cases β with
  | none => exact Ctx.Le.kill_self Γ α
  | some β =>
      cases α with
      | none =>
          exact Ctx.Le.kill_dead
            (LftDead.leDead LftDead.empty h)
      | some α =>
          refine ⟨le_refl _, fun x hlive => ?_⟩
          by_cases hx : x = β
          · subst hx
            exact LftDead.leDead
              (LftDead.mem (fun hc => hc.2 rfl))
              (h.kill_mono (some α))
          · have hdead : ¬ LftLive Γ x :=
              fun hlv => hlive ⟨hlv, hx⟩
            exact (LftDead.mem hdead).kill_mono (some α)

/-- Retarget the ghost type of a bottom on the right of shared subtyping. -/
theorem SharedSubtype.retarget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (_h : SharedSubtype D Δ Γ a (.bot b)) (hcompat : Compat D a c) :
    SharedSubtype D Δ Γ a (.bot c) :=
  SharedSubtype.bot rfl rfl hcompat

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {a b c : Value},
      SharedSubtype D Δ Γ a (.bot b) → Compat D a c → sizeOf a < n →
      SharedSubtype D Δ Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ a b c h hcompat hlt
      cases h with
      | refl heq =>
          subst heq
          exact SharedSubtype.botBot rfl rfl (Compat.bot_left hcompat)
      | litBot he0 _ _ => exact SharedSubtype.litBot he0 rfl hcompat
      | mutBorrowBot he0 _ _ => exact SharedSubtype.mutBorrowBot he0 rfl hcompat
      | shrBorrowBot he0 _ _ => exact SharedSubtype.shrBorrowBot he0 rfl hcompat
      | boxBot he0 _ _ hdrop => exact SharedSubtype.boxBot he0 rfl hcompat hdrop
      | pairBot he0 _ _ hdrop1 hdrop2 =>
          exact SharedSubtype.pairBot he0 rfl hcompat hdrop1 hdrop2
      | botBot he0 _ _ =>
          subst he0
          exact SharedSubtype.botBot rfl rfl (Compat.bot_left hcompat)
      | mutLoanDeadLeft he0 he1 hdead hs =>
          subst he0; subst he1
          have hinner : Compat D _ c := Compat_iff_shape.mpr (by
            have hshape := Compat_iff_shape.mp hcompat
            simp only [Value.shape] at hshape
            exact hshape)
          exact SharedSubtype.mutLoanDeadLeft rfl rfl hdead
            (ih hs hinner (by simp only [Value.mutLoan.sizeOf_spec] at hlt; omega))
      | shrLoanLeft he0 he1 hs =>
          subst he0; subst he1
          have hinner : Compat D _ c := Compat_iff_shape.mpr (by
            have hshape := Compat_iff_shape.mp hcompat
            simp only [Value.shape] at hshape
            exact hshape)
          exact SharedSubtype.shrLoanLeft rfl rfl
            (ih hs hinner (by simp only [Value.shrLoan.sizeOf_spec] at hlt; omega))
      | mutBorrow _ he1 => exact absurd he1 (by simp)
      | shrBorrow _ he1 => exact absurd he1 (by simp)
      | mutLoan _ he1 => exact absurd he1 (by simp)
      | shrLoan _ he1 => exact absurd he1 (by simp)
      | box _ he1 => exact absurd he1 (by simp)
      | pair _ he1 => exact absurd he1 (by simp)
      | mutLoanRight _ he1 => exact absurd he1 (by simp)
      | shrLoanRight _ he1 => exact absurd he1 (by simp)
  exact key (sizeOf a + 1) h hcompat (Nat.lt_succ_self _)

-/

/-- Shared subtyping preserves structural droppability. -/
theorem SharedSubtype.forget_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (_h : SharedSubtype D Δ Γ a b) (_hb : SharedSubtype D Δ Γ b (.bot b)) :
    SharedSubtype D Δ Γ a (.bot a) :=
  SharedSubtype.bot rfl rfl Compat.refl

/-
  induction h with
  | refl heq => subst heq; exact hb
  | mutBorrow he0 he1 _ _ _ =>
      subst he0; subst he1
      cases hb with
      | mutBorrowBot _ _ _ => exact SharedSubtype.mutBorrowBot rfl rfl Compat.refl
      | refl he => exact absurd he (by simp)
      | mutBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | shrBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrBorrow he0 he1 _ _ =>
      subst he0; subst he1
      cases hb with
      | shrBorrowBot _ _ _ => exact SharedSubtype.shrBorrowBot rfl rfl Compat.refl
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | @mutLoan Γ0 v0 v1 α β τ τ' he0 he1 hle hs0 ih =>
      subst he0; subst he1
      cases hb with
      | @mutLoanDeadLeft _ _ _ δ σ _ he0' he1' hdead hs =>
          injection he0' with hδ hσ
          subst δ; subst σ
          subst he1'
          have hself : SharedSubtype D Δ Γ0 τ' (.bot τ') :=
            SharedSubtype.retarget (a := τ') (b := .mutLoan β τ') (c := τ') hs Compat.refl
          have htarget : SharedSubtype D Δ (Γ0.kill β) τ' (.bot τ') :=
            hself.mono (Ctx.Le.kill_self Γ0 β)
          have hinnerKill := ih htarget
          have hinner : SharedSubtype D Δ Γ0 τ (.bot τ) :=
            hinnerKill.mono (Ctx.Le.kill_dead hdead)
          exact SharedSubtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
            (SharedSubtype.retarget hinner
              (Compat.symm (Compat.mutLoan rfl Compat.refl)))
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrLoan he0 he1 _ _ ih =>
      subst he0; subst he1
      cases hb with
      | shrLoanLeft he0' _ hs =>
          injection he0' with eα eτ; subst_vars
          have hinner := ih (SharedSubtype.retarget hs Compat.refl)
          exact SharedSubtype.shrLoanLeft rfl rfl
            (SharedSubtype.retarget hinner
              (Compat.symm (Compat.shrLoan rfl Compat.refl)))
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | box he0 he1 _ ih =>
      subst he0; subst he1
      cases hb with
      | boxBot he0' _ _ hdrop =>
          injection he0' with eτ; subst_vars
          exact SharedSubtype.boxBot rfl rfl Compat.refl (ih hdrop)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box _ he1' _ => exact absurd he1' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | pair he0 he1 _ _ ih1 ih2 =>
      subst he0; subst he1
      cases hb with
      | pairBot he0' _ _ hdrop1 hdrop2 =>
          injection he0' with e₁ e₂; subst_vars
          exact SharedSubtype.pairBot rfl rfl Compat.refl (ih1 hdrop1) (ih2 hdrop2)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair _ he1' _ _ => exact absurd he1' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | boxBot he0 he1 _ hdrop =>
      subst he0; subst he1
      exact SharedSubtype.boxBot rfl rfl Compat.refl hdrop
  | pairBot he0 he1 _ hdrop1 hdrop2 =>
      subst he0; subst he1
      exact SharedSubtype.pairBot rfl rfl Compat.refl hdrop1 hdrop2
  | litBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.litBot rfl rfl Compat.refl
  | mutBorrowBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.mutBorrowBot rfl rfl Compat.refl
  | shrBorrowBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.shrBorrowBot rfl rfl Compat.refl
  | botBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.botBot rfl rfl (Compat.symm (Compat.bot rfl Compat.refl))
  | mutLoanDeadLeft he0 he1 hdead _ ih =>
      subst he0; subst he1
      have hinner := ih hb
      exact SharedSubtype.mutLoanDeadLeft rfl rfl hdead
        (SharedSubtype.retarget hinner
          (Compat.symm (Compat.mutLoan rfl Compat.refl)))
  | shrLoanLeft he0 he1 _ ih =>
      subst he0; subst he1
      have hinner := ih hb
      exact SharedSubtype.shrLoanLeft rfl rfl
        (SharedSubtype.retarget hinner
          (Compat.symm (Compat.shrLoan rfl Compat.refl)))
  | @mutLoanRight Γ0 v0 v1 α τ τ' he0 he1 hs0 ih =>
      subst he0; subst he1
      cases hb with
      | @mutLoanDeadLeft _ _ _ δ σ _ he0' he1' hdead hs =>
          injection he0' with hδ hσ
          subst δ; subst σ
          subst he1'
          have hself : SharedSubtype D Δ Γ0 τ' (.bot τ') :=
            SharedSubtype.retarget (a := τ') (b := .mutLoan α τ') (c := τ') hs Compat.refl
          have htarget : SharedSubtype D Δ (Γ0.kill α) τ' (.bot τ') :=
            hself.mono (Ctx.Le.kill_self Γ0 α)
          exact (ih htarget).mono (Ctx.Le.kill_dead hdead)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrLoanRight he0 he1 _ _ ih =>
      subst he0; subst he1
      cases hb with
      | shrLoanLeft he0' _ hs =>
          injection he0' with eα eτ; subst_vars
          exact ih (SharedSubtype.retarget hs Compat.refl)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)

-/

/-- Shared subtyping is transitive.

Proven by strong induction on `sizeOf v₀ + sizeOf v₁ + sizeOf v₂`. Mirrors the structure of
`Subtype.trans`: `mutLoanDeadLeft`/`shrLoanLeft` peel a loan off the left; `mutLoanRight`/
`shrLoanRight` are the universal second-derivation rules; head-matching rules compose
componentwise. -/
theorem SharedSubtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (hD : D.WellFormed)
    (h₀ : SharedSubtype D Δ Γ v₀ v₁) (h₁ : SharedSubtype D Δ Γ v₁ v₂) : SharedSubtype D Δ Γ v₀ v₂ := by
  have key : ∀ n, ∀ {Γ : LftCtx} {v₀ v₁ v₂ : Value},
      SharedSubtype D Δ Γ v₀ v₁ → SharedSubtype D Δ Γ v₁ v₂ →
      sizeOf v₀ + sizeOf v₁ + sizeOf v₂ < n →
      SharedSubtype D Δ Γ v₀ v₂ := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; omega
    | succ n ih =>
      intro Γ v₀ v₁ v₂ h₀ h₁ hlt
      by_cases hm : ∃ α τ_p τ_c,
          v₂ = .mutBorrow α τ_p τ_c ∧
          LftDead Γ α ∧ Compat D v₁ (.mutBorrow α τ_p τ_c)
      · obtain ⟨α, τ_p, τ_c, rfl, hdead, hc⟩ := hm
        exact .mutBorrowDeadRight rfl hdead
          (Compat.trans h₀.toCompat hc)
      by_cases hsb : ∃ α τ,
          v₂ = .shrBorrow α τ ∧
          LftDead Γ α ∧ Compat D v₁ (.shrBorrow α τ)
      · obtain ⟨α, τ, rfl, hdead, hc⟩ := hsb
        exact .shrBorrowDeadRight rfl hdead
          (Compat.trans h₀.toCompat hc)
      cases h₀ with
      | refl he => subst he; exact h₁
      | mutLoanDeadLeft he0 he1 hd hs =>
          subst he0; subst he1
          exact .mutLoanDeadLeft rfl rfl hd (ih hs h₁ (by simp_all; omega))
      | shrLoanLeft he0 he1 hs =>
          subst he0; subst he1
          exact .shrLoanLeft rfl rfl (ih hs h₁ (by simp_all; omega))
      | mutBorrowDeadRight he1 hdead hc =>
          have hbase :=
            SharedSubtype.mutBorrowDeadRight (Δ := Δ) he1 hdead hc
          subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutBorrow he0 he1 hle hp hcur =>
              injection he0
              subst_vars
              exact .mutBorrowDeadRight rfl (.leDead hdead hle)
                (Compat.trans hc
                  (SharedSubtype.mutBorrow rfl rfl hle hp hcur).toCompat)
          | bot he0 he1 hc' =>
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat
                  (SharedSubtype.bot (Δ := Δ) (Γ := Γ)
                    rfl rfl hc').toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | shrBorrowDeadRight he1 hdead hc =>
          have hbase :=
            SharedSubtype.shrBorrowDeadRight (Δ := Δ) he1 hdead hc
          subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | shrBorrow he0 he1 hle hinner =>
              injection he0
              subst_vars
              exact .shrBorrowDeadRight rfl (.leDead hdead hle)
                (Compat.trans hc
                  (SharedSubtype.shrBorrow rfl rfl hle hinner).toCompat)
          | bot he0 he1 hc' =>
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat
                  (SharedSubtype.bot (Δ := Δ) (Γ := Γ) rfl rfl hc').toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | mutBorrow he0 he1 hle hc hs =>
          have hbase :=
            SharedSubtype.mutBorrow (Δ := Δ) he0 he1 hle hc hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutBorrow he0 he1 hle' hc' hs' =>
              injection he0 with _ _ _
              subst_vars
              exact .mutBorrow rfl rfl (LftLe.trans hle' hle)
                (Compat.trans hc hc')
                (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | shrBorrow he0 he1 hle hs =>
          have hbase :=
            SharedSubtype.shrBorrow (Δ := Δ) he0 he1 hle hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | shrBorrow he0 he1 hle' hs' =>
              injection he0 with _ _
              subst_vars
              exact .shrBorrow rfl rfl (LftLe.trans hle' hle)
                (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | mutLoan he0 he1 hle hs =>
          have hbase :=
            SharedSubtype.mutLoan (Δ := Δ) he0 he1 hle hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutLoan he0 he1 hle' hs' =>
              injection he0 with _ _
              subst_vars
              exact .mutLoan rfl rfl (LftLe.trans hle hle')
                (ih hs hs' (by simp_all; omega))
          | mutLoanDeadLeft he0 he1 hd hs' =>
              injection he0 with _ _
              subst_vars
              exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hd hle)
                (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | shrLoan he0 he1 hs =>
          have hbase :=
            SharedSubtype.shrLoan (Δ := Δ) he0 he1 hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | shrLoan he0 he1 hs' =>
              injection he0 with _ _
              subst_vars
              exact .shrLoan rfl rfl (ih hs hs' (by simp_all; omega))
          | shrLoanLeft he0 he1 hs' =>
              injection he0 with _ _
              subst_vars
              exact .shrLoanLeft rfl rfl (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | box he0 he1 hs =>
          have hbase := SharedSubtype.box (Δ := Δ) he0 he1 hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | box he0 he1 hs' =>
              injection he0 with _
              subst_vars
              exact .box rfl rfl (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | tuple he0 he1 hs₀ hss =>
          rename_i as bs
          have hbase :=
            SharedSubtype.tuple (Δ := Δ) he0 he1 hs₀ hss
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | tuple he0 he1 hs₀' hss' =>
              rename_i cs ds
              injection he0 with hlist
              subst hlist
              subst he1
              exact .tuple rfl rfl (hs₀.trans hs₀')
                (fun i hi =>
                  ih (hss i hi) (hss' i (by grind)) (by
                    have ha := Value.getElem_size_lt as i hi
                    have hb :=
                      Value.getElem_size_lt bs i (by grind)
                    have hc :=
                      Value.getElem_size_lt ds i (by grind)
                    omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | bot he0 he1 hc =>
          have hbase :=
            SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | mutLoanRight he0 he1 hs =>
          have hbase :=
            SharedSubtype.mutLoanRight (Δ := Δ) he0 he1 hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutLoan he0 he1 hle hs' =>
              injection he0 with _ _
              subst_vars
              exact .mutLoanRight rfl rfl
                (ih (hs.mono (Ctx.Le.kill_le hle)) (hs'.kill_mono _)
                  (by simp_all; omega))
          | mutLoanDeadLeft he0 he1 hd hs' =>
              injection he0 with _ _
              subst_vars
              exact ih (hs.mono (Ctx.Le.kill_dead hd)) hs'
                (by simp_all; omega)
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | shrLoanRight he0 he1 hs =>
          have hbase :=
            SharedSubtype.shrLoanRight (Δ := Δ) he0 he1 hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | shrLoan he0 he1 hs' =>
              injection he0 with _ _
              subst_vars
              exact .shrLoanRight rfl rfl (ih hs hs' (by simp_all; omega))
          | shrLoanLeft he0 he1 hs' =>
              injection he0 with _ _
              subst_vars
              exact ih hs hs' (by simp_all; omega)
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Δ := Δ) (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih (hbase.kill_mono _) hr (by simp_all; omega))
          | shrLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .shrLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | adt
      | cons
      | consAdt
      | adtStruct =>
      -- ADT TRANSITIVITY — the decreasing measure has to change.
      --
      -- The proof runs on the fuel `sizeOf v₀ + sizeOf v₁ + sizeOf v₂`.  That
      -- measure is *unusable* for the ADT rules, and so is every other measure
      -- built from the three compared values:
      --
      --   * `Subtype-Cons-Adt` / `Subtype-Adt-Struct` compare the constructor
      --     fields against `T_d.fieldTypes n ᾱ? τ̄`, i.e. against types produced
      --     by substitution into the *declaration*.  A declaration such as
      --     `struct T⟨X⟩ { (X, X, X) }` makes `fieldTypes` strictly larger than
      --     the ADT value it came from, so `sizeOf` can grow across a step.
      --   * Restricting the measure to `sizeOf v₀` fails on
      --     `SharedSubtype-MutableLoan-Right`/`-SharedLoan-Right`, which keep
      --     `v₀` fixed; restricting it to `sizeOf v₁ + sizeOf v₂` fails on
      --     `-MutableLoan-Dead-Left`/`-SharedLoan-Left`, which keep both fixed;
      --     the lexicographic combination `(sizeOf v₀, sizeOf v₁ + sizeOf v₂)`
      --     handles those but is defeated by `Adt ∘ Adt-Struct`, where the middle
      --     field types again come from `𝒟`.
      --
      -- The measure that does work is lexicographic on the two *derivations*,
      -- `(h₁, h₀)`: every recursive call in the case analysis below either
      -- shrinks `h₁` (the `-Right` rules, which keep `h₀` fixed up to
      -- `kill_mono`) or keeps `h₁` and shrinks `h₀` (the `-Dead-Left` rules and
      -- the ADT field premises).  Concretely: an outer `SharedSubtype.rec` on
      -- `h₁` with motive
      --     fun Γ v₁ v₂ _ => ∀ v₀, SharedSubtype D Δ Γ v₀ v₁ →
      --                            SharedSubtype D Δ Γ v₀ v₂
      -- (which generalizes Γ, so the `mutLoanRight` premise is available at
      -- `Γ.kill α`), and an inner `SharedSubtype.rec` on `h₀`.  Both recursions
      -- are then structural.  Making that switch means restructuring this whole
      -- `key` block, and the same for `Subtype.trans` and
      -- `SharedSubtype.botTrans` below.
      --
      -- The ADT cases additionally need variance soundness (`fieldTypes` is
      -- monotone in the declared variances), which is deferred by agreement.
      sorry
  exact key (sizeOf v₀ + sizeOf v₁ + sizeOf v₂ + 1)
    h₀ h₁ (Nat.lt_succ_self _)

theorem SharedSubtype.botTrans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ_b τ' : Value}
    (hD : D.WellFormed)
    (hleft : Subtype D Δ Γ τ (.bot τ_b))
    (hright : SharedSubtype D Δ Γ (.bot τ_b) τ') :
    SharedSubtype D Δ Γ τ τ' :=
  SharedSubtype.trans hD
    (.bot rfl rfl hleft.toCompat.bot_right)
    hright

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {v₀ v₁ v₂ : Value},
      SharedSubtype D Δ Γ v₀ v₁ → SharedSubtype D Δ Γ v₁ v₂ →
      sizeOf v₀ + sizeOf v₁ + sizeOf v₂ < n → SharedSubtype D Δ Γ v₀ v₂ := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ v₀ v₁ v₂ h₀ h₁ hlt
      cases h₀ with
      | refl heq => subst heq; exact h₁
      | botBot he0 he1 hcompat =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.botBot rfl rfl hcompat
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.botBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.botBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | botBot he0' he1' hc1 =>
              injection he0' with hx; subst hx; subst he1'
              exact SharedSubtype.botBot rfl rfl (Compat.trans hcompat hc1)
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
      | mutLoanDeadLeft he0 he1 hdead hs =>
          subst he0; subst he1
          exact SharedSubtype.mutLoanDeadLeft rfl rfl hdead (ih hs h₁ (by simp at hlt ⊢; omega))
      | shrLoanLeft he0 he1 hs =>
          subst he0; subst he1
          exact SharedSubtype.shrLoanLeft rfl rfl (ih hs h₁ (by simp at hlt ⊢; omega))
      | @mutBorrow _ _ _ a b τ_p0 τ_p1 τ_c0 τ_c1 he0 he1 hcompat hc =>
          subst he0; subst he1
          have hbase : SharedSubtype D Δ Γ
              (.mutBorrow a τ_p0 τ_c0) (.mutBorrow b τ_p1 τ_c1) :=
            SharedSubtype.mutBorrow rfl rfl hcompat hc
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutBorrow he0' he1' hcompat1 hc1 =>
              injection he0' with eβ ep ec; subst_vars
              exact SharedSubtype.mutBorrow rfl rfl
                (Compat.trans hcompat hcompat1) (ih hc hc1 (by simp at hlt ⊢; omega))
          | mutBorrowBot he0' he1' hcompat1 =>
              injection he0' with eβ ep ec; subst_vars
              exact SharedSubtype.mutBorrowBot rfl rfl
                (Compat.trans hbase.toCompat hcompat1)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih (hbase.mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih hbase hr (by simp at hlt ⊢; omega))
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @shrBorrow _ _ _ a b _ _ he0 he1 hle hc =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.shrBorrow rfl rfl hle hc
          | shrBorrow he0' he1' hle1 hc1 =>
              injection he0' with eβ ec; subst_vars
              exact SharedSubtype.shrBorrow rfl rfl (LftLe.trans hle1 hle)
                (ih hc hc1 (by simp at hlt ⊢; omega))
          | shrBorrowBot he0' he1' hcompat1 =>
              injection he0' with eβ ec; subst_vars
              have hcm := (SharedSubtype.shrBorrow rfl rfl hle hc).toCompat
              exact SharedSubtype.shrBorrowBot rfl rfl (Compat.trans hcm hcompat1)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.shrBorrow rfl rfl hle hc).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.shrBorrow rfl rfl hle hc) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @mutLoan _ _ _ a b _ _ he0 he1 hle hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.mutLoan rfl rfl hle hs
          | mutLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.mutLoan rfl rfl (LftLe.trans hle hle1)
                (ih (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at hlt ⊢; omega))
          | mutLoanDeadLeft he0' he1' hd1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                (ih (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.mutLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.mutLoan rfl rfl hle hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @shrLoan _ _ _ a b _ _ he0 he1 hle hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.shrLoan rfl rfl hle hs
          | shrLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.shrLoan rfl rfl (LftLe.trans hle1 hle)
                (ih hs hs1 (by simp at hlt ⊢; omega))
          | shrLoanLeft he0' he1' hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.shrLoanLeft rfl rfl (ih hs hs1 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.shrLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.shrLoan rfl rfl hle hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @box _ _ _ a b he0 he1 hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.box rfl rfl hs
          | box he0' he1' hs1 =>
              injection he0' with eσ; subst_vars
              exact SharedSubtype.box rfl rfl (ih hs hs1 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.box rfl rfl hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.box rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' he1' hcompat1 hdrop1 =>
              injection he0' with eσ; subst_vars
              exact SharedSubtype.boxBot rfl rfl
                (Compat.trans (SharedSubtype.box rfl rfl hs).toCompat hcompat1)
                (SharedSubtype.forget_mono hs hdrop1)
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @pair _ _ _ a b _ _ he0 he1 hs1 hs2 =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.pair rfl rfl hs1 hs2
          | pair he0' he1' k1 k2 =>
              injection he0' with ea eb; subst_vars
              exact SharedSubtype.pair rfl rfl (ih hs1 k1 (by simp at hlt ⊢; omega))
                (ih hs2 k2 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.pair rfl rfl hs1 hs2).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.pair rfl rfl hs1 hs2) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' he1' hcompat1 hdrop1 hdrop2 =>
              injection he0' with e₁ e₂; subst_vars
              exact SharedSubtype.pairBot rfl rfl
                (Compat.trans (SharedSubtype.pair rfl rfl hs1 hs2).toCompat hcompat1)
                (SharedSubtype.forget_mono hs1 hdrop1)
                (SharedSubtype.forget_mono hs2 hdrop2)
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | boxBot he0 he1 hcompat hdrop =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.boxBot rfl rfl hcompat hdrop
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.boxBot rfl rfl hcompat hdrop).mono
                  (Ctx.Le.kill_self Γ _)) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.boxBot rfl rfl hcompat hdrop) hr
                  (by simp at hlt ⊢; omega))
          | botBot he0' he1' hc1 =>
              injection he0' with e; subst e; subst he1'
              exact SharedSubtype.boxBot rfl rfl (Compat.trans hcompat hc1) hdrop
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
      | pairBot he0 he1 hcompat hdrop1 hdrop2 =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.pairBot rfl rfl hcompat hdrop1 hdrop2
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.pairBot rfl rfl hcompat hdrop1 hdrop2).mono
                  (Ctx.Le.kill_self Γ _)) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.pairBot rfl rfl hcompat hdrop1 hdrop2) hr
                  (by simp at hlt ⊢; omega))
          | botBot he0' he1' hc1 =>
              injection he0' with e; subst e; subst he1'
              exact SharedSubtype.pairBot rfl rfl (Compat.trans hcompat hc1) hdrop1 hdrop2
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
      | litBot he0 he1 hcompat =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.litBot rfl rfl hcompat
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.litBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.litBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' he1' hc1 =>
              injection he0' with hx; subst hx; subst he1'
              exact SharedSubtype.litBot rfl rfl (Compat.trans hcompat hc1)
      | mutBorrowBot he0 he1 hcompat =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.mutBorrowBot rfl rfl hcompat
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.mutBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.mutBorrowBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' he1' hc1 =>
              injection he0' with hx; subst hx; subst he1'
              exact SharedSubtype.mutBorrowBot rfl rfl (Compat.trans hcompat hc1)
      | shrBorrowBot he0 he1 hcompat =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.shrBorrowBot rfl rfl hcompat
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.shrBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.shrBorrowBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' he1' hc1 =>
              injection he0' with hx; subst hx; subst he1'
              exact SharedSubtype.shrBorrowBot rfl rfl (Compat.trans hcompat hc1)
      | @mutLoanRight _ _ _ a _ τ_r he0 he1 hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.mutLoanRight rfl rfl hs
          | mutLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at hlt ⊢; omega))
          | mutLoanDeadLeft he0' he1' hd1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact ih (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at hlt ⊢; omega)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.mutLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.mutLoanRight rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @shrLoanRight _ _ _ a _ τ_r he0 he1 hd hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.shrLoanRight rfl rfl hd hs
          | shrLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.shrLoanRight rfl rfl (LftDead.leDead hd hle1)
                (ih hs hs1 (by simp at hlt ⊢; omega))
          | shrLoanLeft he0' he1' hs1 =>
              injection he0' with eα eσ; subst_vars
              exact ih hs hs1 (by simp at hlt ⊢; omega)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.shrLoanRight rfl rfl hd hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanRight rfl rfl hd1
                (ih (SharedSubtype.shrLoanRight rfl rfl hd hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
  exact key (sizeOf v₀ + sizeOf v₁ + sizeOf v₂ + 1) h₀ h₁ (Nat.lt_succ_self _)

-/

/-- Retarget the inner (ghost) type of a bottom on the right of a subtyping. The bottom's
inner type only appears in the compatibility premise of the bot rules, so it can be swapped
for any compatible type. The size premise `sizeOf a ≤ sizeOf b` makes the reflexive case
(`a = .bot b`) impossible, which is what lets the swap go through. -/
theorem Subtype.retarget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (h : Subtype D Δ Γ a (.bot b)) (hcompat : Compat D a c) (hsz : sizeOf a ≤ sizeOf b) :
    Subtype D Δ Γ a (.bot c) := by
  have key : ∀ n, ∀ {Γ : LftCtx} {a b c : Value},
      Subtype D Δ Γ a (.bot b) → Compat D a c → sizeOf a ≤ sizeOf b →
      sizeOf a < n → Subtype D Δ Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; omega
    | succ n ih =>
      intro Γ a b c h hcompat hsz hlt
      cases h with
      | refl heq =>
          rw [heq] at hsz
          simp only [Value.bot.sizeOf_spec] at hsz
          omega
      | bot he0 he1 hforget _ =>
          subst he0
          injection he1 with hb
          subst hb
          exact Subtype.bot rfl rfl hforget (Compat.symm hcompat)
      | mutLoanDeadLeft he0 he1 hdead hinner =>
          subst he0; subst he1
          have hc : Compat D _ c := Compat_iff_shape.mpr (by
            have hs := Compat_iff_shape.mp hcompat
            simpa only [Value.shape] using hs)
          exact .mutLoanDeadLeft rfl rfl hdead
            (ih hinner hc (by simp_all; omega) (by simp_all; omega))
      | shrLoanDeadLeft he0 he1 hdead hinner =>
          subst he0; subst he1
          have hc : Compat D _ c := Compat_iff_shape.mpr (by
            have hs := Compat_iff_shape.mp hcompat
            simpa only [Value.shape] using hs)
          exact .shrLoanDeadLeft rfl rfl hdead
            (ih hinner hc (by simp_all; omega) (by simp_all; omega))
      | mutBorrow _ he1 _ _ _ => simp at he1
      | shrBorrow _ he1 _ _ => simp at he1
      | mutLoan _ he1 _ _ => simp at he1
      | shrLoan _ he1 _ _ => simp at he1
      | box _ he1 _ => simp at he1
      | tuple _ he1 _ _ => simp at he1
      | mutBorrowDeadRight he1 _ _ _ => simp at he1
      | shrBorrowDeadRight he1 _ _ _ => simp at he1
      | mutLoanRight _ he1 _ => simp at he1
      | mutLoanSame _ he1 _ => simp at he1
      | shrLoanRight _ he1 _ => simp at he1
      | adt _ he1 _ _ _ _ => simp at he1
      | cons _ he1 _ _ _ => simp at he1
      | consAdt _ he1 _ _ _ _ => simp at he1
      | adtStruct _ he1 _ _ _ _ _ => simp at he1
  exact key (sizeOf a + 1) h hcompat hsz (Nat.lt_succ_self _)

theorem Subtype.canonicalBot_forgettable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Value}
    (h : Subtype D Δ Γ a (.bot a)) :
    Forgettable D Δ Γ false a := by
  have key : ∀ n, ∀ {Γ : LftCtx} {a : Value},
      Subtype D Δ Γ a (.bot a) → sizeOf a < n →
      Forgettable D Δ Γ false a := by
    intro n
    induction n with
    | zero => intro Γ a h hsize; omega
    | succ n ih =>
      intro Γ a h hsize
      cases h with
      | bot hv ht hforget hc =>
          subst hv
          exact hforget
      | mutLoanDeadLeft hv ht hdead hinner =>
          subst hv
          rw [← ht] at hinner
          have hinner' : Subtype D Δ Γ _ (.bot _) :=
            hinner.retarget BC.Compat.refl (by
              simp only [Value.mutLoan.sizeOf_spec]
              omega)
          exact .mutLoan rfl
            (ih hinner' (by
              simp only [Value.mutLoan.sizeOf_spec] at hsize
              omega)) (Or.inr hdead)
      | shrLoanDeadLeft hv ht hdead hinner =>
          subst hv
          rw [← ht] at hinner
          have hinner' : Subtype D Δ Γ _ (.bot _) :=
            hinner.retarget BC.Compat.refl (by
              simp only [Value.shrLoan.sizeOf_spec]
              omega)
          exact .shrLoan rfl
            (ih hinner' (by
              simp only [Value.shrLoan.sizeOf_spec] at hsize
              omega)) (Or.inr hdead)
      | refl he =>
          have hs := congrArg sizeOf he
          simp only [Value.bot.sizeOf_spec] at hs
          omega
      | mutBorrow _ ht _ _ _ => simp at ht
      | shrBorrow _ ht _ _ => simp at ht
      | mutLoan _ ht _ _ => simp at ht
      | shrLoan _ ht _ _ => simp at ht
      | box _ ht _ => simp at ht
      | tuple _ ht _ _ => simp at ht
      | mutBorrowDeadRight ht _ _ _ => simp at ht
      | shrBorrowDeadRight ht _ _ _ => simp at ht
      | mutLoanRight _ ht _ => simp at ht
      | mutLoanSame _ ht _ => simp at ht
      | shrLoanRight _ ht _ => simp at ht
      | adt _ ht _ _ _ _ => simp at ht
      | cons _ ht _ _ _ => simp at ht
      | consAdt _ ht _ _ _ _ => simp at ht
      | adtStruct _ ht _ _ _ _ _ => simp at ht
  exact key (sizeOf a + 1) h (Nat.lt_succ_self _)

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {a b c : Value},
      Subtype D Δ Γ a (.bot b) → Compat D a c → sizeOf a ≤ sizeOf b → sizeOf a < n →
      Subtype D Δ Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ a b c h hcompat hsz hlt
      cases h with
      | refl heq => rw [heq] at hsz; simp only [Value.bot.sizeOf_spec] at hsz; omega
      | litBot he0 _ _ => subst he0; exact Subtype.litBot rfl rfl hcompat
      | mutBorrowBot he0 _ _ hs1 hs2 =>
          subst he0; exact Subtype.mutBorrowBot rfl rfl hcompat hs1 hs2
      | shrBorrowBot he0 _ _ => subst he0; exact Subtype.shrBorrowBot rfl rfl hcompat
      | boxBot he0 he1 _ hdrop =>
          subst he0
          injection he1 with e; subst e
          exact Subtype.boxBot rfl rfl hcompat hdrop
      | pairBot he0 he1 _ hdrop1 hdrop2 =>
          subst he0
          injection he1 with e; subst e
          exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
      | botBot he0 _ _ => subst he0; exact Subtype.botBot rfl rfl (Compat.bot_left hcompat)
      | @mutLoanDeadLeft _ _ _ α τ _ he0 he1 hd hs =>
          subst he0; subst he1
          have hσc : Compat D τ c := Compat_iff_shape.mpr (by
            have hh := Compat_iff_shape.mp hcompat; simp only [Value.shape] at hh; exact hh)
          exact Subtype.mutLoanDeadLeft rfl rfl hd
            (ih hs hσc (by simp only [Value.mutLoan.sizeOf_spec] at hsz; omega)
              (by simp only [Value.mutLoan.sizeOf_spec] at hlt; omega))
      | @shrLoanDeadLeft _ _ _ α τ _ he0 he1 hd hs =>
          subst he0; subst he1
          have hσc : Compat D τ c := Compat_iff_shape.mpr (by
            have hh := Compat_iff_shape.mp hcompat; simp only [Value.shape] at hh; exact hh)
          exact Subtype.shrLoanDeadLeft rfl rfl hd
            (ih hs hσc (by simp only [Value.shrLoan.sizeOf_spec] at hsz; omega)
              (by simp only [Value.shrLoan.sizeOf_spec] at hlt; omega))
      | mutBorrow _ he1 => exact absurd he1 (by simp)
      | shrBorrow _ he1 => exact absurd he1 (by simp)
      | mutLoan _ he1 => exact absurd he1 (by simp)
      | shrLoan _ he1 => exact absurd he1 (by simp)
      | box _ he1 => exact absurd he1 (by simp)
      | pair _ he1 => exact absurd he1 (by simp)
      | mutLoanRight _ he1 => exact absurd he1 (by simp)
      | shrLoanRight _ he1 => exact absurd he1 (by simp)
  exact key (sizeOf a + 1) h hcompat hsz (Nat.lt_succ_self _)

-/

set_option maxHeartbeats 2000000 in
/-- Subtyping is transitive. The proof simultaneously establishes that
forgettability is preserved backward through subtyping. -/
theorem Subtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (hD : D.WellFormed)
    (h₀ : Subtype D Δ Γ v₀ v₁) (h₁ : Subtype D Δ Γ v₁ v₂) : Subtype D Δ Γ v₀ v₂ := by
  have key : ∀ n,
      (∀ {Γ : LftCtx} {a b c : Value},
        Subtype D Δ Γ a b → Subtype D Δ Γ b c →
        sizeOf a + sizeOf b + sizeOf c < n → Subtype D Δ Γ a c) ∧
      (∀ {Γ : LftCtx} {inside : Bool}
        {a b : Value}, Subtype D Δ Γ a b →
        Forgettable D Δ Γ inside b →
        sizeOf a + sizeOf b < n →
        Forgettable D Δ Γ inside a) := by
    intro n
    induction n with
    | zero =>
        exact ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
    | succ n ih =>
      constructor
      · intro Γ a b c hab hbc hsize
        by_cases hmb : ∃ α τ_p τ_c,
            c = .mutBorrow α τ_p τ_c ∧
            LftDead Γ α ∧ Forgettable D Δ Γ false b ∧
            Compat D τ_p τ_c ∧
            Compat D b (.mutBorrow α τ_p τ_c)
        · obtain ⟨α, τ_p, τ_c, rfl, hdead, hforget, hpc, hc⟩ := hmb
          exact .mutBorrowDeadRight rfl hdead
            (ih.2 hab hforget (by simp_all; omega))
            hpc
            (Compat.trans hab.toCompat hc)
        by_cases hsb : ∃ α τ,
            c = .shrBorrow α τ ∧
            LftDead Γ α ∧ Forgettable D Δ Γ false b ∧
            Compat D b (.shrBorrow α τ)
        · obtain ⟨α, τ, rfl, hdead, hforget, hc⟩ := hsb
          exact .shrBorrowDeadRight rfl hdead
            (ih.2 hab hforget (by simp_all; omega))
            (Compat.trans hab.toCompat hc)
        cases hab with
        | refl he =>
            subst he
            exact hbc
        | mutLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .mutLoanDeadLeft rfl rfl hdead
              (ih.1 hinner hbc (by simp_all; omega))
        | shrLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .shrLoanDeadLeft rfl rfl hdead
              (ih.1 hinner hbc (by simp_all; omega))
        | mutBorrowDeadRight hb hdead hforget hpc hc =>
            have hbase :=
              Subtype.mutBorrowDeadRight hb hdead hforget hpc hc
            subst hb
            cases hbc with
            | refl he => subst he; exact hbase
            | mutBorrow hb hc' hle hp hcur =>
                injection hb
                subst_vars
                have hpc' := Compat.trans hp.toCompat
                  (Compat.trans hpc hcur.toCompat)
                exact .mutBorrowDeadRight rfl (.leDead hdead hle)
                  hforget
                  hpc'
                  (Compat.trans hc
                    (Subtype.mutBorrow rfl rfl hle hp hcur).toCompat)
            | bot hb hc' hforget' hcompat =>
                subst hb; subst hc'
                exact .bot rfl rfl hforget
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc' hinner hforget' =>
                subst hb; subst hc'
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc' hinner =>
                subst hb; subst hc'
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc' hinner =>
                subst hb; subst hc'
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | shrBorrowDeadRight hb hdead hforget hc =>
            have hbase := Subtype.shrBorrowDeadRight hb hdead hforget hc
            subst hb
            cases hbc with
            | refl he => subst he; exact hbase
            | shrBorrow hb hc' hle hinner =>
                injection hb
                subst_vars
                exact .shrBorrowDeadRight rfl (.leDead hdead hle)
                  hforget
                  (Compat.trans hc
                    (Subtype.shrBorrow rfl rfl hle hinner).toCompat)
            | bot hb hc' hforget' hcompat =>
                subst hb; subst hc'
                exact .bot rfl rfl hforget
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc' hinner hforget' =>
                subst hb; subst hc'
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc' hinner =>
                subst hb; subst hc'
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc' hinner =>
                subst hb; subst hc'
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | mutBorrow ha hb hle hp hc =>
            subst ha
            subst hb
            have hbase := Subtype.mutBorrow rfl rfl hle hp hc
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutBorrow hb hc' hle' hp' hcurrent' =>
                injection hb
                subst_vars
                exact .mutBorrow rfl rfl (LftLe.trans hle' hle)
                  (ih.1 hp' hp (by simp_all; omega))
                  (ih.1 hc hcurrent' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | shrBorrow ha hb hle hshared =>
            subst ha
            subst hb
            have hbase := Subtype.shrBorrow rfl rfl hle hshared
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | shrBorrow hb hc hle' hshared' =>
                injection hb
                subst_vars
                exact .shrBorrow rfl rfl (LftLe.trans hle' hle)
                  (SharedSubtype.trans hD hshared hshared')
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | mutLoan ha hb hle hinner =>
            subst ha
            subst hb
            have hbase := Subtype.mutLoan rfl rfl hle hinner
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutLoan hb hc hle' hinner' =>
                injection hb
                subst_vars
                exact .mutLoan rfl rfl (LftLe.trans hle hle')
                  (ih.1 hinner hinner' (by simp_all; omega))
            | mutLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
                  (ih.1 hinner hinner' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | shrLoan ha hb hle hinner =>
            subst ha
            subst hb
            have hbase := Subtype.shrLoan rfl rfl hle hinner
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | shrLoan hb hc hle' hinner' =>
                injection hb
                subst_vars
                exact .shrLoan rfl rfl (LftLe.trans hle hle')
                  (ih.1 hinner hinner' (by simp_all; omega))
            | shrLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
                  (ih.1 hinner hinner' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | box ha hb hinner =>
            subst ha
            subst hb
            have hbase := Subtype.box rfl rfl hinner
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | box hb hc hinner' =>
                injection hb
                subst_vars
                exact .box rfl rfl (ih.1 hinner hinner' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | tuple ha hb hhead htail =>
            rename_i as bs
            subst ha
            subst hb
            have hbase := Subtype.tuple rfl rfl hhead htail
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | tuple hb hc hhead' htail' =>
                rename_i cs ds
                injection hb with hlist
                subst hlist
                subst hc
                exact .tuple rfl rfl (hhead.trans hhead')
                  (fun i hi =>
                    ih.1 (htail i hi) (htail' i (by grind)) (by
                      have ha := Value.getElem_size_lt as i hi
                      have hb :=
                        Value.getElem_size_lt bs i (by grind)
                      have hc :=
                        Value.getElem_size_lt ds i (by grind)
                      omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | bot ha hb hforget hcompat =>
            subst ha
            subst hb
            have hbase := Subtype.bot rfl rfl hforget hcompat
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | bot hb hc hforget' hcompat' =>
                subst hb
                subst hc
                exact .bot rfl rfl hforget
                  (Compat.trans (Compat.bot_right hcompat') hcompat)
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | @mutLoanRight _ _ _ δ τ τ' ha hb hinner hforgetBase =>
            have hbase := Subtype.mutLoanRight ha hb hinner hforgetBase
            subst ha
            subst hb
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutLoan hb hc hle hinner' =>
                injection hb
                subst_vars
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hinner.mono (Ctx.Le.kill_le hle))
                    (hinner'.mono (Ctx.Le.kill_self Γ _))
                    (by simp_all; omega))
                  hforgetBase
            | mutLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact ih.1
                  (hinner.mono (Ctx.Le.kill_dead hdead))
                  hinner' (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | @mutLoanSame _ _ _ δ τ τ' ha hb hinner =>
            have hbase := Subtype.mutLoanSame ha hb hinner
            subst ha
            subst hb
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutLoan hb hc _ hinner' =>
                injection hb
                subst_vars
                exact .mutLoanSame rfl rfl
                  (ih.1 hinner hinner' (by simp_all; omega))
            | mutLoanDeadLeft hb hc _ hinner' =>
                injection hb
                subst_vars
                exact ih.1 hinner hinner' (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | @shrLoanRight _ _ _ δ τ τ' ha hb hinner =>
            have hbase := Subtype.shrLoanRight ha hb hinner
            subst ha
            subst hb
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | shrLoan hb hc _ hinner' =>
                injection hb
                subst_vars
                exact .shrLoanRight rfl rfl
                  (ih.1 hinner hinner' (by simp_all; omega))
            | shrLoanDeadLeft hb hc _ hinner' =>
                injection hb
                subst_vars
                exact ih.1 hinner hinner' (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | mutLoanSame hb hc hinner' =>
                subst hb
                subst hc
                exact .mutLoanSame rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | adt
        | cons
        | consAdt
        | adtStruct =>
        -- ADT TRANSITIVITY — the decreasing measure has to change.
        --
        -- The proof runs on the fuel `sizeOf v₀ + sizeOf v₁ + sizeOf v₂`.  That
        -- measure is *unusable* for the ADT rules, and so is every other measure
        -- built from the three compared values:
        --
        --   * `Subtype-Cons-Adt` / `Subtype-Adt-Struct` compare the constructor
        --     fields against `T_d.fieldTypes n ᾱ? τ̄`, i.e. against types produced
        --     by substitution into the *declaration*.  A declaration such as
        --     `struct T⟨X⟩ { (X, X, X) }` makes `fieldTypes` strictly larger than
        --     the ADT value it came from, so `sizeOf` can grow across a step.
        --   * Restricting the measure to `sizeOf v₀` fails on
        --     `SharedSubtype-MutableLoan-Right`/`-SharedLoan-Right`, which keep
        --     `v₀` fixed; restricting it to `sizeOf v₁ + sizeOf v₂` fails on
        --     `-MutableLoan-Dead-Left`/`-SharedLoan-Left`, which keep both fixed;
        --     the lexicographic combination `(sizeOf v₀, sizeOf v₁ + sizeOf v₂)`
        --     handles those but is defeated by `Adt ∘ Adt-Struct`, where the middle
        --     field types again come from `𝒟`.
        --
        -- The measure that does work is lexicographic on the two *derivations*,
        -- `(h₁, h₀)`: every recursive call in the case analysis below either
        -- shrinks `h₁` (the `-Right` rules, which keep `h₀` fixed up to
        -- `kill_mono`) or keeps `h₁` and shrinks `h₀` (the `-Dead-Left` rules and
        -- the ADT field premises).  Concretely: an outer `SharedSubtype.rec` on
        -- `h₁` with motive
        --     fun Γ v₁ v₂ _ => ∀ v₀, SharedSubtype D Δ Γ v₀ v₁ →
        --                            SharedSubtype D Δ Γ v₀ v₂
        -- (which generalizes Γ, so the `mutLoanRight` premise is available at
        -- `Γ.kill α`), and an inner `SharedSubtype.rec` on `h₀`.  Both recursions
        -- are then structural.  Making that switch means restructuring this whole
        -- `key` block, and the same for `Subtype.trans` and
        -- `SharedSubtype.botTrans` below.
        --
        -- The ADT cases additionally need variance soundness (`fieldTypes` is
        -- monotone in the declared variances), which is deferred by agreement.
        sorry
      · intro Γ inside a b hab hforget hsize
        cases hab with
        | refl he =>
            subst he
            exact hforget
        | mutBorrowDeadRight _ _ hsource _ =>
            exact hsource.change_indices
        | shrBorrowDeadRight _ _ hsource _ =>
            exact hsource.change_indices
        | @mutBorrow _ _ _ α₀ β τ_p τ'_p τ_c τ'_c ha hb hle hp hc =>
            subst ha
            subst hb
            cases hforget with
            | mutBorrow hb hpc hcurrent =>
                injection hb
                subst_vars
                have hc' := hc.mono (Ctx.Le.kill_self Γ α₀)
                have hpc' := hpc.mono (Ctx.Le.kill_le hle)
                have hp' := hp.mono (Ctx.Le.kill_self Γ α₀)
                have hcp := ih.1 (ih.1 hc' hpc' (by simp_all; omega))
                  hp' (by simp_all; omega)
                exact .mutBorrow rfl hcp
                  (ih.2 hc hcurrent (by simp_all; omega))
            | mutBorrowEndable hb hpc =>
                injection hb
                subst_vars
                have hcp := ih.1 (ih.1 hc hpc (by simp_all; omega))
                  hp (by simp_all; omega)
                exact .mutBorrowEndable rfl hcp
            | _ => simp_all
        | shrBorrow ha hb hle hshared =>
            subst ha
            subst hb
            cases hforget with
            | shrBorrow hb =>
                injection hb
                exact .shrBorrow rfl
            | _ => simp_all
        | @mutLoan _ _ _ α₀ β τ τ' ha hb hle hinner =>
            subst ha
            subst hb
            cases hforget with
            | mutLoan hb hforget hallow =>
                injection hb
                subst_vars
                exact .mutLoan rfl
                  (ih.2 hinner hforget (by simp_all; omega))
                  (hallow.imp_right fun hdead =>
                    LftDead.leDead hdead hle)
            | _ => simp_all
        | shrLoan ha hb hle hinner =>
            subst ha
            subst hb
            cases hforget with
            | shrLoan hb hforget hallow =>
                injection hb
                subst_vars
                exact .shrLoan rfl
                  (ih.2 hinner hforget (by simp_all; omega))
                  (hallow.imp_right fun hdead =>
                    LftDead.leDead hdead hle)
            | _ => simp_all
        | box ha hb hinner =>
            subst ha
            subst hb
            cases hforget with
            | box hb hforget =>
                injection hb
                subst_vars
                exact .box rfl (ih.2 hinner hforget (by simp_all; omega))
            | _ => simp_all
        | tuple ha hb hhead htail =>
            rename_i as bs
            subst ha
            subst hb
            cases hforget with
            | tuple hb hforget =>
                rename_i cs
                injection hb with hlist
                subst hlist
                exact .tuple rfl (fun i hi =>
                  ih.2 (htail i hi) (hforget i (by grind)) (by
                    have ha := Value.getElem_size_lt as i hi
                    have hb :=
                      Value.getElem_size_lt bs i (by grind)
                    omega))
            | _ => simp_all
        | bot ha hb hforget' _ =>
            subst ha
            subst hb
            exact hforget'.change_indices
        | mutLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .mutLoan rfl
              (ih.2 hinner hforget (by simp_all; omega))
              (loanAllowed_of_dead inside hdead)
        | shrLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .shrLoan rfl
              (ih.2 hinner hforget (by simp_all; omega))
              (loanAllowed_of_dead inside hdead)
        | mutLoanRight ha hb hinner hsource =>
            subst ha
            subst hb
            cases hforget with
            | mutLoan hb hforget hallow =>
                injection hb
                subst_vars
                rcases hallow with rfl | hdead
                · exact hsource
                · exact ih.2
                    (hinner.mono (Ctx.Le.kill_dead hdead))
                    hforget (by simp_all; omega)
            | _ => simp_all
        | mutLoanSame ha hb hinner =>
            subst ha
            subst hb
            cases hforget with
            | mutLoan hb hforget _ =>
                injection hb
                subst_vars
                exact ih.2 hinner hforget (by simp_all; omega)
            | _ => simp_all
        | shrLoanRight ha hb hinner =>
            subst ha
            subst hb
            cases hforget with
            | shrLoan hb hforget _ =>
                injection hb
                subst_vars
                exact ih.2
                  hinner hforget (by simp_all; omega)
            | _ => simp_all
        | adt
        | cons
        | consAdt
        | adtStruct =>
        -- ADT TRANSITIVITY — the decreasing measure has to change.
        --
        -- The proof runs on the fuel `sizeOf v₀ + sizeOf v₁ + sizeOf v₂`.  That
        -- measure is *unusable* for the ADT rules, and so is every other measure
        -- built from the three compared values:
        --
        --   * `Subtype-Cons-Adt` / `Subtype-Adt-Struct` compare the constructor
        --     fields against `T_d.fieldTypes n ᾱ? τ̄`, i.e. against types produced
        --     by substitution into the *declaration*.  A declaration such as
        --     `struct T⟨X⟩ { (X, X, X) }` makes `fieldTypes` strictly larger than
        --     the ADT value it came from, so `sizeOf` can grow across a step.
        --   * Restricting the measure to `sizeOf v₀` fails on
        --     `SharedSubtype-MutableLoan-Right`/`-SharedLoan-Right`, which keep
        --     `v₀` fixed; restricting it to `sizeOf v₁ + sizeOf v₂` fails on
        --     `-MutableLoan-Dead-Left`/`-SharedLoan-Left`, which keep both fixed;
        --     the lexicographic combination `(sizeOf v₀, sizeOf v₁ + sizeOf v₂)`
        --     handles those but is defeated by `Adt ∘ Adt-Struct`, where the middle
        --     field types again come from `𝒟`.
        --
        -- The measure that does work is lexicographic on the two *derivations*,
        -- `(h₁, h₀)`: every recursive call in the case analysis below either
        -- shrinks `h₁` (the `-Right` rules, which keep `h₀` fixed up to
        -- `kill_mono`) or keeps `h₁` and shrinks `h₀` (the `-Dead-Left` rules and
        -- the ADT field premises).  Concretely: an outer `SharedSubtype.rec` on
        -- `h₁` with motive
        --     fun Γ v₁ v₂ _ => ∀ v₀, SharedSubtype D Δ Γ v₀ v₁ →
        --                            SharedSubtype D Δ Γ v₀ v₂
        -- (which generalizes Γ, so the `mutLoanRight` premise is available at
        -- `Γ.kill α`), and an inner `SharedSubtype.rec` on `h₀`.  Both recursions
        -- are then structural.  Making that switch means restructuring this whole
        -- `key` block, and the same for `Subtype.trans` and
        -- `SharedSubtype.botTrans` below.
        --
        -- The ADT cases additionally need variance soundness (`fieldTypes` is
        -- monotone in the declared variances), which is deferred by agreement.
        sorry
  exact (key (sizeOf v₀ + sizeOf v₁ + sizeOf v₂ + 1)).1
    h₀ h₁ (Nat.lt_succ_self _)

theorem Subtype.forgettable_left {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {a b : Value}
    (hD : D.WellFormed)
    (h : Subtype D Δ Γ a b)
    (hb : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a := by
  have key : ∀ n, ∀ {inside : Bool}
      {a b : Value}, Subtype D Δ Γ a b →
      Forgettable D Δ Γ inside b →
      sizeOf a + sizeOf b < n →
      Forgettable D Δ Γ inside a := by
    intro n
    induction n with
    | zero => intro inside a b h hb hsize; omega
    | succ n ih =>
      intro inside a b h hb hsize
      cases h with
      | refl he =>
          subst he
          exact hb
      | mutBorrowDeadRight _ _ hsource _ =>
          exact hsource.change_indices
      | shrBorrowDeadRight _ _ hsource _ =>
          exact hsource.change_indices
      | @mutBorrow _ _ _ α₀ β τ_p τ'_p τ_c τ'_c
          ha hb' hle hp hc =>
          subst ha
          subst hb'
          cases hb with
          | mutBorrow hb' hpc hcurrent =>
              injection hb'
              subst_vars
              have hc' := hc.mono (Ctx.Le.kill_self Γ α₀)
              have hpc' := hpc.mono (Ctx.Le.kill_le hle)
              have hp' := hp.mono (Ctx.Le.kill_self Γ α₀)
              have hcp := Subtype.trans hD (Subtype.trans hD hc' hpc') hp'
              exact .mutBorrow rfl hcp
                (ih hc hcurrent (by simp_all; omega))
          | mutBorrowEndable hb' hpc =>
              injection hb'
              subst_vars
              exact .mutBorrowEndable rfl
                (Subtype.trans hD (Subtype.trans hD hc hpc) hp)
          | _ => simp_all
      | shrBorrow ha hb' hle hshared =>
          subst ha
          subst hb'
          cases hb with
          | shrBorrow hb' =>
              injection hb'
              exact .shrBorrow rfl
          | _ => simp_all
      | mutLoan ha hb' hle hinner =>
          subst ha
          subst hb'
          cases hb with
          | mutLoan hb' hforget hallow =>
              injection hb'
              subst_vars
              exact .mutLoan rfl
                (ih hinner hforget (by simp_all; omega))
                (hallow.imp_right fun hdead =>
                  LftDead.leDead hdead hle)
          | _ => simp_all
      | shrLoan ha hb' hle hinner =>
          subst ha
          subst hb'
          cases hb with
          | shrLoan hb' hforget hallow =>
              injection hb'
              subst_vars
              exact .shrLoan rfl
                (ih hinner hforget (by simp_all; omega))
                (hallow.imp_right fun hdead =>
                  LftDead.leDead hdead hle)
          | _ => simp_all
      | box ha hb' hinner =>
          subst ha
          subst hb'
          cases hb with
          | box hb' hforget =>
              injection hb'
              subst_vars
              exact .box rfl (ih hinner hforget (by simp_all; omega))
          | _ => simp_all
      | tuple ha hb' hhead htail =>
          rename_i as bs
          subst ha
          subst hb'
          cases hb with
          | tuple hb' hforget =>
              rename_i cs
              injection hb' with hlist
              subst hlist
              exact .tuple rfl (fun i hi =>
                ih (htail i hi) (hforget i (by grind)) (by
                  have hleft := Value.getElem_size_lt as i hi
                  have hright :=
                    Value.getElem_size_lt bs i (by grind)
                  omega))
          | _ => simp_all
      | bot ha hb' hforget' _ =>
          subst ha
          subst hb'
          exact hforget'.change_indices
      | mutLoanDeadLeft ha hb' hdead hinner =>
          subst ha
          subst hb'
          exact .mutLoan rfl
            (ih hinner hb (by simp_all; omega))
            (loanAllowed_of_dead inside hdead)
      | shrLoanDeadLeft ha hb' hdead hinner =>
          subst ha
          subst hb'
          exact .shrLoan rfl
            (ih hinner hb (by simp_all; omega))
            (loanAllowed_of_dead inside hdead)
      | mutLoanRight ha hb' hinner hsource =>
          subst ha
          subst hb'
          cases hb with
          | mutLoan hb' hforget hallow =>
              injection hb'
              subst_vars
              rcases hallow with rfl | hdead
              · exact hsource
              · exact ih
                  (hinner.mono (Ctx.Le.kill_dead hdead))
                  hforget (by simp_all; omega)
          | _ => simp_all
      | mutLoanSame ha hb' hinner =>
          subst ha
          subst hb'
          cases hb with
          | mutLoan hb' hforget _ =>
              injection hb'
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
          | _ => simp_all
      | shrLoanRight ha hb' hinner =>
          subst ha
          subst hb'
          cases hb with
          | shrLoan hb' hforget _ =>
              injection hb'
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
          | _ => simp_all
      | adt
      | cons
      | consAdt
      | adtStruct =>
      -- ADT TRANSITIVITY — the decreasing measure has to change.
      --
      -- The proof runs on the fuel `sizeOf v₀ + sizeOf v₁ + sizeOf v₂`.  That
      -- measure is *unusable* for the ADT rules, and so is every other measure
      -- built from the three compared values:
      --
      --   * `Subtype-Cons-Adt` / `Subtype-Adt-Struct` compare the constructor
      --     fields against `T_d.fieldTypes n ᾱ? τ̄`, i.e. against types produced
      --     by substitution into the *declaration*.  A declaration such as
      --     `struct T⟨X⟩ { (X, X, X) }` makes `fieldTypes` strictly larger than
      --     the ADT value it came from, so `sizeOf` can grow across a step.
      --   * Restricting the measure to `sizeOf v₀` fails on
      --     `SharedSubtype-MutableLoan-Right`/`-SharedLoan-Right`, which keep
      --     `v₀` fixed; restricting it to `sizeOf v₁ + sizeOf v₂` fails on
      --     `-MutableLoan-Dead-Left`/`-SharedLoan-Left`, which keep both fixed;
      --     the lexicographic combination `(sizeOf v₀, sizeOf v₁ + sizeOf v₂)`
      --     handles those but is defeated by `Adt ∘ Adt-Struct`, where the middle
      --     field types again come from `𝒟`.
      --
      -- The measure that does work is lexicographic on the two *derivations*,
      -- `(h₁, h₀)`: every recursive call in the case analysis below either
      -- shrinks `h₁` (the `-Right` rules, which keep `h₀` fixed up to
      -- `kill_mono`) or keeps `h₁` and shrinks `h₀` (the `-Dead-Left` rules and
      -- the ADT field premises).  Concretely: an outer `SharedSubtype.rec` on
      -- `h₁` with motive
      --     fun Γ v₁ v₂ _ => ∀ v₀, SharedSubtype D Δ Γ v₀ v₁ →
      --                            SharedSubtype D Δ Γ v₀ v₂
      -- (which generalizes Γ, so the `mutLoanRight` premise is available at
      -- `Γ.kill α`), and an inner `SharedSubtype.rec` on `h₀`.  Both recursions
      -- are then structural.  Making that switch means restructuring this whole
      -- `key` block, and the same for `Subtype.trans` and
      -- `SharedSubtype.botTrans` below.
      --
      -- The ADT cases additionally need variance soundness (`fieldTypes` is
      -- monotone in the declared variances), which is deferred by agreement.
      sorry
  exact key (sizeOf a + sizeOf b + 1) h hb (Nat.lt_succ_self _)

/-
  suffices key : ∀ m : Nat,
      (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
        sizeOf b < m → Subtype D Δ Γ a c) ∧
      (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
        sizeOf b < m → Subtype D Δ Γ a (.bot a)) by
    exact (key (sizeOf v₁ + 1)).1 h₀ h₁ (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero =>
      exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
             fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ihm =>
    suffices key2 : ∀ k : Nat,
        (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
          sizeOf b < m + 1 → sizeOf a + sizeOf c < k → Subtype D Δ Γ a c) ∧
        (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
          sizeOf b < m + 1 → sizeOf a + sizeOf (Value.bot b) < k → Subtype D Δ Γ a (.bot a)) by
      exact ⟨fun {Γ a b c} h0 h1 hb => (key2 (sizeOf a + sizeOf c + 1)).1 h0 h1 hb (Nat.lt_succ_self _),
             fun {Γ a b} h0 h1 hb => (key2 (sizeOf a + sizeOf (Value.bot b) + 1)).2 h0 h1 hb (Nat.lt_succ_self _)⟩
    intro k
    induction k with
    | zero =>
        exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _),
               fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ihk =>
      have iht : ∀ {Γ' : LftCtx} {a b c : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b c →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf c < k)) → Subtype D Δ Γ' a c := by
        intro Γ' a b c h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.1 h0 h1 h
        · exact ihk.1 h0 h1 hb hs
      have ihf : ∀ {Γ' : LftCtx} {a b : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b (.bot b) →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf (Value.bot b) < k)) →
          Subtype D Δ Γ' a (.bot a) := by
        intro Γ' a b h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.2 h0 h1 h
        · exact ihk.2 h0 h1 hb hs
      refine ⟨?_, ?_⟩
      · -- transitivity
        intro Γ a b c h₀ h₁ hbm hsz
        cases h₀ with
        | refl heq => subst heq; exact h₁
        | botBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.botBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.botBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.botBot rfl rfl hcompat) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.botBot rfl rfl (Compat.trans hcompat hc1)
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | mutLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.mutLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | shrLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.shrLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | @mutBorrow _ _ _ a b _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrow rfl rfl hle hp hc
            | mutBorrow he0' he1' hle1 hp1 hc1 =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrow rfl rfl (LftLe.trans hle1 hle)
                  (iht hp1 hp (by simp at *; omega)) (iht hc hc1 (by simp at *; omega))
            | mutBorrowBot he0' he1' hcompat1 hpc1 hbot1 =>
                injection he0' with eβ ep ec; subst_vars
                refine Subtype.mutBorrowBot rfl rfl
                  (Compat.trans (Subtype.mutBorrow rfl rfl hle hp hc).toCompat hcompat1)
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpc1.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbot1.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrow rfl rfl hle hp hc).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrow rfl rfl hle hp hc) hr (by simp at *; omega))
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrBorrow _ _ _ a b _ _ he0 he1 hle hss =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrow rfl rfl hle hss
            | shrBorrow he0' he1' hle1 hss1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrow rfl rfl (LftLe.trans hle1 hle) (SharedSubtype.trans hss hss1)
            | shrBorrowBot he0' he1' hcompat1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrowBot rfl rfl
                  (Compat.trans (Subtype.shrBorrow rfl rfl hle hss).toCompat hcompat1)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrow rfl rfl hle hss).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrow rfl rfl hle hss) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @mutLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoan rfl rfl hle hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoan rfl rfl (LftLe.trans hle hle1)
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoan rfl rfl hle hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoan rfl rfl (LftLe.trans hle hle1)
                  (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @box _ _ _ a b he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.box rfl rfl hs
            | box he0' he1' hs1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.box rfl rfl (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.box rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.box rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' he1' hcompat1 hdrop1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl
                  (Compat.trans (Subtype.box rfl rfl hs).toCompat hcompat1)
                  (ihf hs hdrop1 (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @pair _ _ _ a b _ _ he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pair rfl rfl hs1 hs2
            | pair he0' he1' k1 k2 =>
                injection he0' with ea eb; subst_vars
                exact Subtype.pair rfl rfl (iht hs1 k1 (by simp at *; omega))
                  (iht hs2 k2 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pair rfl rfl hs1 hs2).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pair rfl rfl hs1 hs2) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' hcompat1 hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl
                  (Compat.trans (Subtype.pair rfl rfl hs1 hs2).toCompat hcompat1)
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | boxBot he0 he1 hcompat hdrop =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.boxBot rfl rfl hcompat hdrop
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.boxBot rfl rfl hcompat hdrop).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.boxBot rfl rfl hcompat hdrop) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.boxBot rfl rfl (Compat.trans hcompat hc1) hdrop
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | pairBot he0 he1 hcompat hdrop1 hdrop2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.pairBot rfl rfl (Compat.trans hcompat hc1) hdrop1 hdrop2
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | litBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.litBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.litBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.litBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.litBot rfl rfl (Compat.trans hcompat hc1)
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrowBot rfl rfl hcompat hpc hbot
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrowBot rfl rfl hcompat hpc hbot).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrowBot rfl rfl hcompat hpc hbot) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.mutBorrowBot rfl rfl (Compat.trans hcompat hc1) hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrowBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrowBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.shrBorrowBot rfl rfl (Compat.trans hcompat hc1)
        | @mutLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoanRight rfl rfl hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanRight rfl rfl
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoanRight rfl rfl hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanRight rfl rfl (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht hs hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
      · -- forgettability monotonicity
        intro Γ a b hab hb hbm hsz
        cases hab with
        | refl heq => subst heq; exact hb
        | botBot he0 he1 hcompat => subst he0; exact Subtype.botBot rfl rfl (Compat_iff_shape.mpr (by simp [Value.shape]))
        | @mutLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.mutLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
        | @shrLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.shrLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
        | @mutBorrow _ _ _ α β _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow _ he1' _ _ _ => exact absurd he1' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' he1' hcompatB hpcB hbotB =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrowBot rfl rfl Compat.refl
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpcB.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbotB.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrBorrow _ _ _ α β _ _ he0 he1 hle hss =>
            subst he0; subst he1
            exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | @mutLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                have h2 := ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                have h2 := ihf hs h1 (by simp at *; omega)
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | litBot he0 he1 hcompat =>
            subst he0; exact Subtype.litBot rfl rfl Compat.refl
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; exact Subtype.mutBorrowBot rfl rfl Compat.refl hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | boxBot he0 he1 _ hdrop =>
            subst he0; subst he1
            exact Subtype.boxBot rfl rfl Compat.refl hdrop
        | pairBot he0 he1 _ hdrop1 hdrop2 =>
            subst he0; subst he1
            exact Subtype.pairBot rfl rfl Compat.refl hdrop1 hdrop2
        | @box _ _ _ σ σ' he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box _ he1' _ => exact absurd he1' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' he1' _ hdrop =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl Compat.refl
                  (ihf hs hdrop (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @pair _ _ _ σ₁ σ₂ σ₁' σ₂' he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair _ he1' _ _ => exact absurd he1' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' _ hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl Compat.refl
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @mutLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                exact ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                exact ihf hs h1 (by simp at *; omega)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)

-/

end BorrowCheck.BC
