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
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h
  case fSubtype => intros; trivial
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
    AdtLftEntailed D Γ' T αs :=
  fun c hc => hΓ.lftLe (h c hc)

/-- `AdtLftEntailed` *is* the direct reading: the constraints hold at the
    instantiated arguments themselves.  Kept as a named lemma because it used to
    be the non-trivial `∃`-introduction and many call sites still name it. -/
theorem AdtLftEntailed.of_direct {D : DeclCtx} {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)}
    (h : ∀ c ∈ (D.lookup T).lifetimeConstraints,
      LftLe Γ ((D.lookup T).lftArg αs c.shorter)
        ((D.lookup T).lftArg αs c.longer)) :
    AdtLftEntailed D Γ T αs :=
  h

/- `AdtLftEntailed.ofComp` — "entailment at `ᾱ'?` transports to `ᾱ?` along the
   header's `LftComp` premises" — is **deliberately gone**.  It was exactly the
   content of the existential that `adt_lft_entailed` used to carry, and with the
   simplified definition it is no longer true.  Its former call sites weaken the
   whole `Forgettable` judgement with `Forgettable-Subtype` instead, which is the
   rule that now subsumes it. -/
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
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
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
  case fSubtype =>
      intros; rename_i _ _ ihsub ihf _ hΓ
      exact .subtype (ihsub _ hΓ) (ihf _ hΓ)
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
      intros; rename_i hv hlenα hlenτ hforget hCinside hlft _ ih _ hΓ
      exact .adt hv hlenα hlenτ hforget hCinside (hlft.mono hΓ)
        (fun j hj inside_j hvar => ih j hj inside_j hvar _ hΓ)
  case fCons =>
      intros; rename_i hv hlenα hlenτ hn hlenυ _ ih _ hΓ
      exact .cons hv hlenα hlenτ hn hlenυ (fun k hk => ih k hk _ hΓ)
  case fStruct =>
      intros; rename_i hv hlenα hlenτ hone hτf _ ih _ hΓ
      exact .struct hv hlenα hlenτ hone hτf (fun k hk => ih k hk _ hΓ)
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
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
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
  case fSubtype => intros; trivial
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
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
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
  case fSubtype =>
      intros; rename_i hsub _ _ ihf _ hΓ
      exact .subtype (hsub.mono hΓ) (ihf _ hΓ)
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
      intros; rename_i hv hlenα hlenτ hforget hCinside hlft _ ih _ hΓ
      exact .adt hv hlenα hlenτ hforget hCinside (hlft.mono hΓ)
        (fun j hj inside_j hvar => ih j hj inside_j hvar _ hΓ)
  case fCons =>
      intros; rename_i hv hlenα hlenτ hn hlenυ _ ih _ hΓ
      exact .cons hv hlenα hlenτ hn hlenυ (fun k hk => ih k hk _ hΓ)
  case fStruct =>
      intros; rename_i hv hlenα hlenτ hone hτf _ ih _ hΓ
      exact .struct hv hlenα hlenτ hone hτf (fun k hk => ih k hk _ hΓ)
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
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot rfl
  case refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons
    | consAdt | adtStruct | covariant | contravariant | invariant =>
      intros; trivial
  case fSubtype =>
      intros; rename_i hsub _ _ ihf hins
      exact .subtype hsub (ihf hins)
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
      intros; rename_i hv hlenα hlenτ hforget _ hlft hfields _ _
      exact .adt hv hlenα hlenτ hforget (fun _ => rfl) hlft hfields
  case fCons =>
      intros; rename_i hv hlenα hlenτ hn hlenυ _ ih hins
      exact .cons hv hlenα hlenτ hn hlenυ (fun k hk => ih k hk hins)
  case fStruct =>
      intros; rename_i hv hlenα hlenτ hone hτf _ ih hins
      exact .struct hv hlenα hlenτ hone hτf (fun k hk => ih k hk hins)
  case fBot => intros; rename_i hv _; exact .bot hv

theorem Forgettable.change_indices {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ false v) :
    Forgettable D Δ Γ inside v := by
  cases inside with
  | false => exact h
  | true => exact h.inside_true

theorem loanAllowed_of_dead {Γ : LftCtx}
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

end BorrowCheck.BC
