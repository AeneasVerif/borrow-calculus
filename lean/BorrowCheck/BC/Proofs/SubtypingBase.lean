module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Shapes
public import BorrowCheck.BC.Proofs.SubtypingRec
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

open scoped Classical

/-!
# Properties of BC subtyping

This file proves the "warming up" properties of the BC subtyping judgement:

* `Subtype.toCompat` — subtyping implies compatibility;
* `Subtype.refl'` — subtyping is reflexive;
* `Subtype.adt_arity` and `Subtype.box_right_peel` — inverting a derivation
  whose target has a known shape, which `Subtype-Trans` prevents a single
  rule from deciding.
-/

namespace BorrowCheck.BC

/-- Any variance comparison of a lifetime with itself holds. -/
theorem LftComp.refl_self {Γ : LftCtx} {p : Variance} {α : Option Lifetime} :
    LftComp Γ p α α := by
  cases p
  · exact LftLe.refl
  · exact LftLe.refl
  · exact ⟨LftLe.refl, LftLe.refl⟩

/-- Variance-indexed lifetime comparison is transitive at every variance. -/
theorem LftComp.trans {Γ : LftCtx} {p : Variance} {α β γ : Option Lifetime}
    (h₀ : LftComp Γ p α β) (h₁ : LftComp Γ p β γ) : LftComp Γ p α γ := by
  cases p with
  | covariant => exact LftLe.trans h₁ h₀
  | contravariant => exact LftLe.trans h₀ h₁
  | invariant => exact ⟨LftLe.trans h₀.1 h₁.1, LftLe.trans h₁.2 h₀.2⟩

/-- A variance-indexed comparison follows from having subtyping both ways. -/
theorem SubtypeV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Ty}
    (h : Subtype D Δ Γ ∅ τ τ') (h' : Subtype D Δ Γ ∅ τ' τ) :
    SubtypeV D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

theorem SharedSubtypeV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Ty}
    (h : SharedSubtype D Δ Γ τ τ') (h' : SharedSubtype D Δ Γ τ' τ) :
    SharedSubtypeV D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

/-! ### Reflexivity

`Subtype` has no reflexivity *rule*: the only reflexive rules without premises are
`Subtype-Literal` and `Subtype-Var`, at the leaves. General reflexivity is
recovered here as a theorem, by induction on the type, so the 'refl' spelling
stays available to every downstream proof.

Confining reflexivity to the leaves is what makes derivation *size* a usable
measure. A general reflexivity rule would derive `τ ≤ τ` in one step however
large `τ` is, so two derivations differing only in the types stored inside a
`⊥` could have wildly different sizes. With these rules at the leaves, any such
pair is structurally identical node for node — `Subtype-Bot` never inspects the
stored type beyond `Compat`, which is shape-based. -/

/-- Reflexivity of the variance-indexed judgement, given the underlying one. -/
private theorem SubtypeV.of_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {v : Ty} (h : Subtype D Δ Γ ∅ v v) :
    SubtypeV D Δ Γ q v v := by
  cases q with
  | covariant => exact .covariant h
  | contravariant => exact .contravariant h
  | invariant => exact .invariant h h

/-- Lifetime comparison is reflexive at every variance. -/
theorem LftComp.refl' (Γ : LftCtx) (q : Variance) (a : Option Lifetime) :
    LftComp Γ q a a := by
  cases q with
  | covariant => exact LftLe.refl
  | contravariant => exact LftLe.refl
  | invariant => exact ⟨LftLe.refl, LftLe.refl⟩

/-- **Subtyping is reflexive.**  `Subtype-Refl` is a rule of the judgement, so
    there is nothing to prove. -/
theorem Subtype.refl' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} :
    ∀ v : Ty, Subtype D Δ Γ Α v v :=
  fun _ => .refl

/-- Every element of a value list is structurally smaller than the list itself. -/
theorem Tys.getElem_sizeOf_lt (τs : List Ty) (i : Nat)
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
theorem Ty.getElem_size_lt (τs : List Ty) (i : Nat)
    (hi : i < τs.length) :
    sizeOf τs[i] < sizeOf (Ty.tuple τs) := by
  simpa only [Ty.tuple.sizeOf_spec] using Tys.getElem_sizeOf_lt τs i hi

/-- Two value lists with equal shape lists have the same length. -/
theorem Tys.shape_map_length {τs τs' : List Ty}
    (h : τs.map Ty.shape = τs'.map Ty.shape) : τs.length = τs'.length := by
  simpa using congrArg List.length h

/-- Two value lists with equal shape lists agree pointwise on shapes. -/
theorem Tys.shape_map_getElem {τs τs' : List Ty}
    (h : τs.map Ty.shape = τs'.map Ty.shape) (j : Nat) (hj : j < τs.length)
    (hj' : j < τs'.length) :
    τs[j].shape = τs'[j].shape := by
  have hjm : j < (τs.map Ty.shape).length := by simpa using hj
  have hget := List.getElem_of_eq h hjm
  simpa only [List.getElem_map] using hget

/-- Instantiating a declared type at type arguments of equal shapes yields values of
    equal shapes: `Ty.substDecl` only replaces type variables (whose replacement's
    shape is fixed by the argument list) and rewrites lifetimes, which shapes erase. -/
theorem Ty.shape_substDecl {T_d : TypeDecl}
    {αs αs' : List (Option LftVar)} {τs τs' : List Ty}
    (hτ : τs.map Ty.shape = τs'.map Ty.shape) :
    ∀ τ : Ty,
      (τ.substDecl T_d αs τs).shape = (τ.substDecl T_d αs' τs').shape := by
  intro τ
  revert hτ
  suffices H : ∀ (τ : Ty) (αs αs' : List (Option LftVar)) (τs τs' : List Ty),
      τs.map Ty.shape = τs'.map Ty.shape →
      (τ.substDecl T_d αs τs).shape = (τ.substDecl T_d αs' τs').shape from
    H τ αs αs' τs τs'
  have hmap : ∀ vs : List Ty, (∀ v ∈ vs, ∀ (αs αs' : List (Option LftVar))
        (τs τs' : List Ty), τs.map Ty.shape = τs'.map Ty.shape →
        (v.substDecl T_d αs τs).shape = (v.substDecl T_d αs' τs').shape) →
      ∀ (αs αs' : List (Option LftVar)) (τs τs' : List Ty),
        τs.map Ty.shape = τs'.map Ty.shape →
        (vs.map (Ty.substDecl T_d αs τs)).map Ty.shape
          = (vs.map (Ty.substDecl T_d αs' τs')).map Ty.shape := by
    intro vs ih αs αs' τs τs' hτ
    induction vs with
    | nil => rfl
    | cons v vs ihTail =>
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨ih v (by simp) αs αs' τs τs' hτ,
          ihTail (fun w hw => ih w (by simp [hw]))⟩
  refine Ty.induct ?cLit ?cVar ?cMutBorrow ?cMutLoan ?cShrBorrow ?cShrLoan
    ?cResBorrow ?cResLoan ?cBox ?cTuple ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
        ?cVariants
  case cLit => intro _ _ _ _ _ _; simp only [Ty.substDecl]
  case cVar =>
      intro a αs αs' τs τs' hτ
      simp only [Ty.substDecl, TypeDecl.tyArg]
      cases hidx : T_d.typeVars.findIdx? (fun b => b.name = a) with
      | none => rfl
      | some j =>
          have hlen : τs.length = τs'.length := Tys.shape_map_length hτ
          by_cases hj : j < τs.length
          · have hj' : j < τs'.length := by omega
            simp only [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
              Option.getD_some]
            exact Tys.shape_map_getElem hτ j hj hj'
          · have hj' : ¬ j < τs'.length := by omega
            simp only [List.getElem?_eq_none (by omega : τs.length ≤ j),
              List.getElem?_eq_none (by omega : τs'.length ≤ j)]
  case cTuple =>
      intro vs ih αs αs' τs τs' hτ
      simp only [Ty.substDecl, Ty.shape, Shape.tuple.injEq]
      exact hmap vs ih αs αs' τs τs' hτ
  case cResLoan =>
      intro _ _ _ _ _ _ ihc _ αs αs' τs τs' hτ
      simpa only [Ty.substDecl, Ty.shape] using ihc αs αs' τs τs' hτ
  case cResBorrow =>
      intro _ _ _ _ ihp ihf αs αs' τs τs' hτ
      simp only [Ty.substDecl, Ty.shape, Shape.mutBorrow.injEq]
      exact ⟨ihf αs αs' τs τs' hτ, ihp αs αs' τs τs' hτ⟩
  case cMutBorrow =>
      intro _ _ _ ihp ihc αs αs' τs τs' hτ
      simp only [Ty.substDecl, Ty.shape, Shape.mutBorrow.injEq]
      exact ⟨ihp αs αs' τs τs' hτ, ihc αs αs' τs τs' hτ⟩
  case cShrBorrow =>
      intro _ _ ih αs αs' τs τs' hτ
      simp only [Ty.substDecl, Ty.shape, Shape.shrBorrow.injEq]
      exact ih αs αs' τs τs' hτ
  case cMutLoan =>
      intro _ _ ih αs αs' τs τs' hτ
      simpa only [Ty.substDecl, Ty.shape] using ih αs αs' τs τs' hτ
  case cShrLoan =>
      intro _ _ ih αs αs' τs τs' hτ
      simpa only [Ty.substDecl, Ty.shape] using ih αs αs' τs τs' hτ
  case cBox =>
      intro _ ih αs αs' τs τs' hτ
      simp only [Ty.substDecl, Ty.shape, Shape.box.injEq]
      exact ih αs αs' τs τs' hτ
  case cAdt =>
      intro _ _ vs ih αs αs' τs τs' hτ
      simp only [Ty.substDecl, Ty.shape, Shape.adt.injEq, true_and]
      exact hmap vs ih αs αs' τs τs' hτ
  case cCons =>
      intro _ _ vs ws ihτ _ αs αs' τs τs' hτ
      simp only [Ty.substDecl, Ty.shape, Shape.adt.injEq, true_and]
      exact hmap vs ihτ αs αs' τs τs' hτ
  case cBot =>
      intro _ ih αs αs' τs τs' hτ
      simpa only [Ty.substDecl, Ty.shape] using ih αs αs' τs τs' hτ
  case cFnPtr =>
      intro _ _ vs _ ihs ih αs αs' τs τs' hτ
      have hτ' : (τs.map (Ty.shiftLft 0)).map Ty.shape =
          (τs'.map (Ty.shiftLft 0)).map Ty.shape := by
        simpa only [List.map_map, Function.comp_def, Ty.shape_shiftLft] using hτ
      simp only [Ty.substDecl, Ty.shape, Shape.fnPtr.injEq]
      exact ⟨hmap vs ihs _ _ _ _ hτ', ih _ _ _ _ hτ'⟩
  case cSymbolic => intro _ _ _ _ _ _ _; simp only [Ty.substDecl]
  case cIfThenElse =>
      intro _ _ _ ih₀ _ αs αs' τs τs' hτ
      simpa only [Ty.substDecl, Ty.shape] using ih₀ αs αs' τs τs' hτ
  case cVariants =>
      intro _ vs _ ihτ _ αs αs' τs τs' hτ
      simp only [Ty.substDecl_variants, Ty.shape, Shape.adt.injEq, true_and]
      exact hmap vs ihτ αs αs' τs τs' hτ

/-- `TypeDecl.fieldTypes` is defined independently of the instantiation arguments, and the
    resulting field types have argument-independent shapes (see `Ty.shape_substDecl`). -/
theorem TypeDecl.fieldTypes_shape {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' τf : List Ty}
    (hτ : τs.map Ty.shape = τs'.map Ty.shape)
    (h : T_d.fieldTypes n αs' τs' = τf) :
    (T_d.fieldTypes n αs τs).map Ty.shape = τf.map Ty.shape := by
  subst h
  simp only [TypeDecl.fieldTypes, List.map_map]
  apply List.map_congr_left
  intro τ _
  simp only [Function.comp_apply, Ty.subst_substParams]
  exact Ty.shape_substDecl hτ τ

/-- The ADT identity of a value, seen through ordinary loan wrappers, the
future field of reserved loans, and the first branch of conditionals: the type name
together with the lifetime- and type-argument arities. Constructors obtain their
lifetime arity from the declaration context, since it is not stored in their syntax.

`Subtype-Trans` lets an ADT-to-ADT comparison run through an arbitrary
intermediate value, so the arities cannot be read off a single rule.
This is the invariant that survives the whole derivation instead: whenever the
*target* of a subtyping step has an ADT identity, so does its source, and they
agree (`Subtype.adtArity_target`). -/
def Ty.adtArity (D : DeclCtx) : Ty → Option (String × Nat × Nat)
  | .adt T αs τs => some (T, αs.length, τs.length)
  | .cons T _ τs _ =>
      (D.types.find? (·.name = T)).map fun T_d => (T, T_d.lifetimes.length, τs.length)
  | .mutLoan _ τ => τ.adtArity D
  | .shrLoan _ τ => τ.adtArity D
  | .resLoan _ _ _ _ τ_f => τ_f.adtArity D
  | .ifThenElse _ τ₀ _ => τ₀.adtArity D
  | .variants T τs _ =>
      (D.types.find? (·.name = T)).map fun T_d => (T, T_d.lifetimes.length, τs.length)
  | _ => none

/-- The ADT identity of the target of a subtyping step is inherited by its
source. Every rule either keeps both sides' identities equal, or gives the
target no identity at all — no rule can *create* one, which is what makes the
`Subtype-Trans` case go through. -/
private theorem SubtypeM.adtArity_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} (h : SubtypeM D Δ Γ Α m v₀ v₁)
    {x : String × Nat × Nat}
    (hx : v₁.adtArity D = some x) : v₀.adtArity D = some x := by
  refine SubtypeM.recAll
    (motive_1 := fun _ _ _ v₀ v₁ _ =>
      ∀ x, v₁.adtArity D = some x → v₀.adtArity D = some x)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?sharedShrLoanLeft ?sharedBot
    ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
    ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h x hx
  case literalValue =>
      intro Γ Α _ v₀ v₁ lit he₀ he₁ x hx
      subst v₁
      cases lit with
      | bool b => simp [Literal.Val.toType, Literal.Val.ty, Ty.adtArity] at hx
      | int τ_int n => simp [Literal.Val.toType, Literal.Val.ty, Ty.adtArity] at hx
  case symbolicElim =>
      intros
      subst_vars
      simp [Ty.adtArity] at *
  case symbolicSubtype =>
      intros
      subst_vars
      simp [Ty.adtArity] at *
  case ifThenElse =>
      intros
      rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ x hx
      subst he₀
      subst he₁
      exact ih₀ x hx
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intro _ _ _ _ _ he₀
      subst he₀
      exact fun _ hx => hx
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hlenτ _ _ _ _ _ _ _ _ _ _ _ x hx
      subst he₀; subst he₁
      simpa only [Ty.adtArity, hlenτ] using hx
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ x hx
      subst he₀; subst he₁
      simpa only [Ty.adtArity] using hx
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hlenτ _ _ _ _ _ _ x hx
      subst he₀; subst he₁
      simpa only [Ty.adtArity, hlenτ] using hx
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ _ _ _ _ _ _ _ _ x hx
      subst he₀; subst he₁
      unfold DeclCtx.HasTypeDecl at hd
      simpa only [Ty.adtArity, hd, Option.map_some, List.length_map, hlenα, hlenτ] using hx
  case fVariants => intros; trivial
  case resLoan =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ _ ihf x hx
      subst he₀
      subst he₁
      exact ihf x hx
  case resBorrow =>
      intros
      rename_i he₁ _ _ _ _ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ x hx
      subst he₀
      subst he₁
      exact hx
  case resBorrowActivate =>
      intros
      rename_i he₁ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ _ _ x hx
      subst he₀
      subst he₁
      exact hx
  case resBorrowRight =>
      intros
      rename_i he₁ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case transRule =>
      intro _ _ _ _ _ _ _ _ ih₀ ih₁ x hx
      exact ih₀ x (ih₁ x hx)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Ty.adtArity] at hx ⊢
      exact ih x hx
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Ty.adtArity] at hx ⊢
      exact ih x hx
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Ty.adtArity]
      exact ih x hx
  case box =>
      intro _ _ _ _ _ _ _ _ he₁ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case tuple =>
      intro _ _ _ _ _ _ _ _ he₁ _ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case bot =>
      intro _ _ _ _ _ _ _ _ he₁ _ _ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Ty.adtArity]
      exact ih x hx
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Ty.adtArity]
      exact ih x hx
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih _ x hx
      subst he₀; subst he₁
      simp only [Ty.adtArity] at hx
      exact ih x hx
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ ih x hx
      subst he₀; subst he₁
      simp only [Ty.adtArity] at hx
      exact ih x hx
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ ih x hx
      subst he₀; subst he₁
      simp only [Ty.adtArity] at hx
      exact ih x hx
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hlenα _ hlenτ _ _ x hx
      subst he₀; subst he₁
      simp only [Ty.adtArity, List.length_map] at hx ⊢
      rw [hlenα, hlenτ]
      exact hx
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ _ _ _ _ x hx
      subst he₀; subst he₁
      simpa only [Ty.adtArity, hlenτ] using hx
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ _ _ _ _ _ _ _ _ x hx
      subst he₀; subst he₁
      unfold DeclCtx.HasTypeDecl at hd
      simpa only [Ty.adtArity, hd, Option.map_some, List.length_map, hlenα, hlenτ] using hx
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα _ hlenτ _ _ _ _ _ _ _ x hx
      subst he₀; subst he₁
      unfold DeclCtx.HasTypeDecl at hd
      simpa only [Ty.adtArity, hd, Option.map_some, List.length_map, hlenα, hlenτ] using hx
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x hx
      obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₁
      simp [Ty.adtArity] at hx
  case sharedShrLoanLeft =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ ih x hx
      subst he₀; subst he₁
      exact ih x hx
  case sharedBot =>
      intro _ _ _ _ _ _ _ _ _ he₁ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case sharedMutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case sharedShrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ _ he₁ _ _ x hx
      subst he₁
      simp [Ty.adtArity] at hx
  case sharedMutLoanRight =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ ih x hx
      subst he₀; subst he₁
      exact ih x hx
  case sharedResLoan =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ ihf x hx
      subst he₀
      subst he₁
      exact ihf x hx
  case sharedResLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ x hx
      subst he₀
      subst he₁
      exact hx
  case covariant | contravariant | invariant => intros; trivial
  case fSubtype | fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fResLoan | fResBorrow
    | fAdt | fCons | fStruct | fBot | fFnPtr =>
      intros; trivial

/-- The ADT identity of the target of a subtyping step is inherited by its source. -/
private theorem Subtype.adtArity_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Ty} (h : Subtype D Δ Γ Α v₀ v₁) {x : String × Nat × Nat}
    (hx : v₁.adtArity D = some x) : v₀.adtArity D = some x :=
  SubtypeM.adtArity_target h hx

/-- Inverting an ADT-to-ADT subtyping step: the type name and both argument
    arities are preserved. With `Subtype-Trans` in the judgement the derivation
    may run through arbitrary intermediate values, so this reads the arities off
    the invariant of `Subtype.adtArity_target` instead of off a single rule.
    This is what lets a well-formedness proof transport the declared arity from
    the source of a subtyping step to its target. -/
theorem Subtype.adt_arity {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T T' : String} {αs αs' : List (Option LftVar)}
    {τs τs' : List Ty}
    (h : Subtype D Δ Γ Α (.adt T αs τs) (.adt T' αs' τs')) :
    T = T' ∧ αs.length = αs'.length ∧ τs.length = τs'.length := by
  have hx := h.adtArity_target (x := (T', αs'.length, τs'.length))
    (by simp only [Ty.adtArity])
  simp only [Ty.adtArity, Option.some.injEq, Prod.mk.injEq] at hx
  exact ⟨hx.1, hx.2.1, hx.2.2⟩

private theorem SharedSubtype.adtArity_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Ty} (h : SharedSubtype D Δ Γ v₀ v₁) {x : String × Nat × Nat}
    (hx : v₁.adtArity D = some x) : v₀.adtArity D = some x :=
  SubtypeM.adtArity_target h hx

/-- The `SharedSubtype` analogue of `Subtype.adt_arity`, including transitivity. -/
private theorem SharedSubtype.adt_arity {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T T' : String} {αs αs' : List (Option LftVar)}
    {τs τs' : List Ty}
    (h : SharedSubtype D Δ Γ (.adt T αs τs) (.adt T' αs' τs')) :
    T = T' ∧ αs.length = αs'.length ∧ τs.length = τs'.length := by
  have hx := h.adtArity_target (x := (T', αs'.length, τs'.length)) rfl
  simpa only [Ty.adtArity, Option.some.injEq, Prod.mk.injEq] using hx

/-- A constructor application whose recursive well-formedness holds folds into
    the ADT it belongs to. -/
private theorem Compat.consFoldRec {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {T_d : TypeDecl} {τs υs : List Ty}
    (h : (Ty.cons T n τs υs).WellFormedL D Δ) (hd : D.HasTypeDecl T T_d) :
    Compat D (.cons T n τs υs) (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
  rw [Ty.WellFormedL.cons_iff] at h
  obtain ⟨-, ⟨T_d', hd', hlenτ, hn, hlen, hfields⟩, -⟩ := h
  have heq := hd.unique hd'
  subst T_d'
  refine Compat.consAdtOld (αs' := List.replicate T_d.lifetimes.length none) rfl
    (by simp) hd (by simp) rfl (fun _ _ => .refl) hn rfl hlen.symm ?_ hlenτ.symm
  intro k hk
  exact Compat.symm (hfields k (by omega) hk)

/-- A set of variants whose recursive well-formedness holds folds into the ADT
    it belongs to. -/
private theorem Compat.variantsFoldRec {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {τs : List Ty} {V : List (Option (List Ty))}
    (h : (Ty.variants T τs V).WellFormedL D Δ) (hd : D.HasTypeDecl T T_d) :
    Compat D (.variants T τs V) (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
  rw [Ty.WellFormedL.variants_iff] at h
  obtain ⟨-, ⟨T_d', hd', hlenτ, hV, hlen, hcomp⟩, -⟩ := h
  have heq := hd.unique hd'
  subst T_d'
  exact Compat.variantsAdt (αs' := List.replicate T_d.lifetimes.length none) rfl
    (by simp) hd (by simp) rfl hlenτ.symm (fun _ _ => .refl) hV.symm rfl
    (fun n υs h => (hlen n υs h).symm)
    (fun n υs h k hk hk' => Compat.symm (hcomp n υs h k hk hk'))

private def Ty.outerWrappers : Ty → Nat
  | .mutLoan _ τ => τ.outerWrappers + 1
  | .shrLoan _ τ => τ.outerWrappers + 1
  | .resLoan _ _ τ_c _ _ => τ_c.outerWrappers + 1
  | .resBorrow _ _ _ _ => 1
  | .bot τ => τ.outerWrappers + 1
  | .cons _ _ _ _ => 1
  | .variants _ _ _ => 1
  | .symbolic _ _ => 1
  | .ifThenElse _ τ₀ _ => τ₀.outerWrappers + 1
  | _ => 0

private theorem Tys.shape_getElem_sizeOf_lt (τs : List Ty) (i : Nat)
    (hi : i < τs.length) :
    sizeOf τs[i].shape < 1 + sizeOf (τs.map Ty.shape) := by
  have hmem : τs[i].shape ∈ τs.map Ty.shape :=
    List.mem_map.mpr ⟨τs[i], List.getElem_mem hi, rfl⟩
  have h := List.sizeOf_lt_of_mem hmem
  omega

private theorem Literal.Ty.compat_shape {D : DeclCtx} (ty : Literal.Ty) :
    Compat D (.lit ty) (.lit ty.shape) := by
  cases ty with
  | bool => exact .refl
  | int τ_int => exact .refl
  | val lit => exact .literalValue rfl rfl

/-- Values with the same shape are compatible, provided both are well formed.

Well-formedness is genuinely needed: `Ty.shape` erases the constructor index and the
fields of a constructor application, so two constructor applications of the same ADT
always have the same shape even when their fields disagree. `Ty.WellFormed` pins the
fields down: it requires them to be compatible with the field types the constructor
declares, which is exactly what makes the folded ADT a faithful stand-in for a
constructor application.

For conditionals, well-formedness relates both alternatives by compatibility,
so the first branch's shape suffices to recover compatibility of the second.
Symbol identities and singleton refinements do not affect layout.

Proven by well-founded recursion on combined shape size, then outer-wrapper count: constructor
applications are folded into their ADT with `Compat-Cons-Adt`, outer loans and bottoms
are peeled off the left with the corresponding constructors and off the right via
`Compat-Symm`, and the remaining head-normal values share a head constructor, which the
shape equality pins down. -/
theorem Compat.ofShapeRec {D : DeclCtx} {Δ : TyVarCtx} : ∀ {v₀ v₁ : Ty},
    v₀.WellFormedL D Δ → v₁.WellFormedL D Δ → v₀.Closed → v₁.Closed →
      v₀.shape = v₁.shape → Compat D v₀ v₁
  | .symbolic _ _, _, h₀, h₁, hc₀, hc₁, h =>
      Compat.symbolic rfl (Compat.ofShapeRec (by simp) h₁ trivial hc₁
        (by simpa only [Ty.shape] using h))
  | .ifThenElse _ _ _, _, h₀, h₁, hc₀, hc₁, h => by
      have hw := Ty.WellFormedL.ifThenElse_iff.mp h₀
      have hc := Compat.ofShapeRec hw.2.1 h₁ hc₀.1 hc₁ (by simpa only [Ty.shape] using h)
      exact Compat.ifThenElse rfl hc (hw.1.symm.trans hc)
  | _, .symbolic _ _, h₀, h₁, hc₀, hc₁, h =>
      Compat.symm (Compat.symbolic rfl (Compat.symm
        (Compat.ofShapeRec h₀ (by simp) hc₀ trivial (by simpa only [Ty.shape] using h))))
  | _, .ifThenElse _ _ _, h₀, h₁, hc₀, hc₁, h => by
      have hw := Ty.WellFormedL.ifThenElse_iff.mp h₁
      have hc := Compat.ofShapeRec h₀ hw.2.1 hc₀ hc₁.1 (by simpa only [Ty.shape] using h)
      exact Compat.symm (Compat.ifThenElse rfl hc.symm (hw.1.symm.trans hc.symm))
  -- A constructor application is folded into the ADT it belongs to. Both sides have
  -- the same shape as that ADT, so `h` is reused unchanged.
  | .cons T _ τs _, _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨T_d, hd, -⟩ := (Ty.WellFormedL.cons_iff.mp h₀).2.1
      have hc : (Ty.adt T (List.replicate T_d.lifetimes.length none) τs).Closed :=
        ⟨by simp, hc₀.1⟩
      exact Compat.trans (Compat.consFoldRec h₀ hd)
        (Compat.ofShapeRec (h₀.ofCons hd (by simp)) h₁ hc hc₁
          (by simpa only [Ty.shape] using h))
  | .variants T τs V, _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨T_d, hd, -⟩ := (Ty.WellFormedL.variants_iff.mp h₀).2.1
      have hc : (Ty.adt T (List.replicate T_d.lifetimes.length none) τs).Closed :=
        ⟨by simp, hc₀.1⟩
      exact Compat.trans (Compat.variantsFoldRec h₀ hd)
        (Compat.ofShapeRec (h₀.ofVariants hd (by simp)) h₁ hc hc₁
          (by simpa only [Ty.shape] using h))
  -- Outer loans and bottoms on the left.
  | .mutLoan α _, _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₀.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact Compat.mutLoan rfl
        (Compat.ofShapeRec (Ty.WellFormedL.mutLoan_iff.mp h₀) h₁ hc₀.2 hc₁
          (by simpa only [Ty.shape] using h))
  | .shrLoan α _, _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₀.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact Compat.shrLoan rfl
        (Compat.ofShapeRec (Ty.WellFormedL.shrLoan_iff.mp h₀) h₁ hc₀.2 hc₁
          (by simpa only [Ty.shape] using h))
  | .resLoan α _ _ β _, _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₀.1
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hc₀.2.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact Compat.resLoan rfl
        (Ty.WellFormedL.resLoan_iff.mp h₀).1
        ((Ty.WellFormedL.resLoan_iff.mp h₀).1.symm.trans
          (Ty.WellFormedL.resLoan_iff.mp h₀).2.1)
        (Compat.ofShapeRec (Ty.WellFormedL.resLoan_iff.mp h₀).2.2.2.1 h₁ hc₀.2.2.1 hc₁
          (by simpa only [Ty.shape] using h))
  | .resBorrow α τ_p β τ_f, _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₀.1
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hc₀.2.2.1
      have hw := Ty.WellFormedL.resBorrow_iff.mp h₀
      have hmb : (Ty.mutBorrow (LftVar.ofOpt β') τ_f τ_p).WellFormedL D Δ :=
        Ty.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩
      have hcmb : (Ty.mutBorrow (LftVar.ofOpt β') τ_f τ_p).Closed :=
        ⟨hc₀.2.2.1, hc₀.2.2.2, hc₀.2.1⟩
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt] at *
      exact Compat.resBorrow rfl (Compat.ofShapeRec hmb h₁ hcmb hc₁
        (by simpa only [Ty.shape] using h))
  | .bot _, _, h₀, h₁, hc₀, hc₁, h =>
      Compat.bot rfl
        (Compat.ofShapeRec (Ty.WellFormedL.bot_iff.mp h₀) h₁ hc₀ hc₁
          (by simpa only [Ty.shape] using h))
  -- The same on the right, through `Compat-Symm`.
  | _, .cons T _ τs _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨T_d, hd, -⟩ := (Ty.WellFormedL.cons_iff.mp h₁).2.1
      have hc : (Ty.adt T (List.replicate T_d.lifetimes.length none) τs).Closed :=
        ⟨by simp, hc₁.1⟩
      exact Compat.trans
        (Compat.ofShapeRec h₀ (h₁.ofCons hd (by simp)) hc₀ hc
          (by simpa only [Ty.shape] using h))
        (Compat.symm (Compat.consFoldRec h₁ hd))
  | _, .variants T τs V, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨T_d, hd, -⟩ := (Ty.WellFormedL.variants_iff.mp h₁).2.1
      have hc : (Ty.adt T (List.replicate T_d.lifetimes.length none) τs).Closed :=
        ⟨by simp, hc₁.1⟩
      exact Compat.trans
        (Compat.ofShapeRec h₀ (h₁.ofVariants hd (by simp)) hc₀ hc
          (by simpa only [Ty.shape] using h))
        (Compat.symm (Compat.variantsFoldRec h₁ hd))
  | _, .mutLoan α _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₁.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact Compat.symm (Compat.mutLoan rfl (Compat.symm
        (Compat.ofShapeRec h₀ (Ty.WellFormedL.mutLoan_iff.mp h₁) hc₀ hc₁.2
          (by simpa only [Ty.shape] using h))))
  | _, .shrLoan α _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₁.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact Compat.symm (Compat.shrLoan rfl (Compat.symm
        (Compat.ofShapeRec h₀ (Ty.WellFormedL.shrLoan_iff.mp h₁) hc₀ hc₁.2
          (by simpa only [Ty.shape] using h))))
  | _, .resLoan α _ _ β _, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₁.1
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hc₁.2.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact Compat.symm (Compat.resLoan rfl
        (Ty.WellFormedL.resLoan_iff.mp h₁).1
        ((Ty.WellFormedL.resLoan_iff.mp h₁).1.symm.trans
          (Ty.WellFormedL.resLoan_iff.mp h₁).2.1) (Compat.symm
        (Compat.ofShapeRec h₀ (Ty.WellFormedL.resLoan_iff.mp h₁).2.2.2.1 hc₀ hc₁.2.2.1
          (by simpa only [Ty.shape] using h))))
  | _, .resBorrow α τ_p β τ_f, h₀, h₁, hc₀, hc₁, h => by
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₁.1
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hc₁.2.2.1
      have hw := Ty.WellFormedL.resBorrow_iff.mp h₁
      have hmb : (Ty.mutBorrow (LftVar.ofOpt β') τ_f τ_p).WellFormedL D Δ :=
        Ty.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩
      have hcmb : (Ty.mutBorrow (LftVar.ofOpt β') τ_f τ_p).Closed :=
        ⟨hc₁.2.2.1, hc₁.2.2.2, hc₁.2.1⟩
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt] at *
      exact Compat.symm (Compat.resBorrow rfl (Compat.symm (Compat.ofShapeRec h₀ hmb hc₀ hcmb
        (by simpa only [Ty.shape] using h))))
  | _, .bot _, h₀, h₁, hc₀, hc₁, h =>
      Compat.symm (Compat.bot rfl (Compat.symm
        (Compat.ofShapeRec h₀ (Ty.WellFormedL.bot_iff.mp h₁) hc₀ hc₁
          (by simpa only [Ty.shape] using h))))
  -- Head-normal values: the shape equality forces the same head constructor.
  | .lit l₀, .lit l₁, _, _, _, _, h => by
      simp only [Ty.shape, Shape.lit.injEq] at h
      exact l₀.compat_shape.trans (h ▸ l₁.compat_shape.symm)
  | .var _, .var _, _, _, _, _, h => by
      simp only [Ty.shape, Shape.var.injEq] at h; subst h; exact Compat.reflOld rfl
  | .tuple τs, .tuple τs', h₀, h₁, hc₀, hc₁, h => by
      simp only [Ty.shape, Shape.tuple.injEq] at h
      have hlen : τs.length = τs'.length := by simpa using congrArg List.length h
      rw [Ty.WellFormedL.tuple_iff] at h₀ h₁
      have hc₀' := Tys.LC_iff.mp hc₀
      have hc₁' := Tys.LC_iff.mp hc₁
      refine Compat.tuple rfl rfl hlen (fun i hi => ?_)
      have hget := List.getElem_of_eq h (by simpa using hi)
      have hsz₀ := Tys.shape_getElem_sizeOf_lt τs i hi
      have hsz₁ := Tys.shape_getElem_sizeOf_lt τs' i (by omega)
      exact Compat.ofShapeRec (h₀ τs[i] (List.getElem_mem hi))
        (h₁ τs'[i] (List.getElem_mem (by omega)))
        (hc₀' τs[i] (List.getElem_mem hi)) (hc₁' τs'[i] (List.getElem_mem (by omega)))
        (by simpa only [List.getElem_map] using hget)
  | .mutBorrow α _ _, .mutBorrow β _ _, h₀, h₁, hc₀, hc₁, h => by
      simp only [Ty.shape, Shape.mutBorrow.injEq] at h
      rw [Ty.WellFormedL.mutBorrow_iff] at h₀ h₁
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₀.1
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hc₁.1
      have hp := Compat.ofShapeRec h₀.2.1 h₁.2.1 hc₀.2.1 hc₁.2.1 h.1
      have hc := Compat.ofShapeRec h₀.2.2 h₁.2.2 hc₀.2.2 hc₁.2.2 h.2
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact Compat.mutBorrow rfl rfl hp hc
  | .shrBorrow α _, .shrBorrow β _, h₀, h₁, hc₀, hc₁, h => by
      simp only [Ty.shape, Shape.shrBorrow.injEq] at h
      rw [Ty.WellFormedL.shrBorrow_iff] at h₀ h₁
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hc₀.1
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hc₁.1
      have hc := Compat.ofShapeRec h₀ h₁ hc₀.2 hc₁.2 h
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact Compat.shrBorrow rfl rfl hc
  | .box _, .box _, h₀, h₁, hc₀, hc₁, h => by
      simp only [Ty.shape, Shape.box.injEq] at h
      rw [Ty.WellFormedL.box_iff] at h₀ h₁
      exact Compat.box rfl rfl (Compat.ofShapeRec h₀ h₁ hc₀ hc₁ h)
  | .adt _ αs τs, .adt _ αs' τs', h₀, h₁, hc₀, hc₁, h => by
      simp only [Ty.shape, Shape.adt.injEq] at h
      obtain ⟨hT, hτs⟩ := h
      subst hT
      have hlen : τs.length = τs'.length := by simpa using congrArg List.length hτs
      rw [Ty.WellFormedL.adt_iff] at h₀ h₁
      obtain ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩ := h₀
      obtain ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf'⟩ := h₁
      have heq : T_d = T_d' := hd.unique hd'
      subst T_d'
      have hτc₀ := Tys.LC_iff.mp hc₀.2
      have hτc₁ := Tys.LC_iff.mp hc₁.2
      have hfree : ∀ {αs : List (Option LftVar)}, (∀ α ∈ αs, LftVar.ClosedIn [] α) →
          αs = (αs.map LftVar.toFree?).map LftVar.ofOpt := by
        intro αs hαs
        rw [List.map_map]
        conv_lhs => rw [← List.map_id αs]
        exact List.map_congr_left fun α hαm =>
          (LftVar.ofOpt_toFree?_of_closed (hαs α hαm)).symm
      rw [hfree hc₀.1, hfree hc₁.1]
      refine Compat.adt rfl rfl ?_ hlen (fun j hj => ?_)
      · simp only [List.length_map]
        rw [← hlenα, ← hlenα']
      · have hget := List.getElem_of_eq hτs (by simpa using hj)
        have hsz₀ := Tys.shape_getElem_sizeOf_lt τs j hj
        have hsz₁ := Tys.shape_getElem_sizeOf_lt τs' j (by omega)
        exact Compat.ofShapeRec (hwf τs[j] (List.getElem_mem hj))
          (hwf' τs'[j] (List.getElem_mem (by omega)))
          (hτc₀ τs[j] (List.getElem_mem hj)) (hτc₁ τs'[j] (List.getElem_mem (by omega)))
          (by simpa only [List.getElem_map] using hget)
  | .fnPtr n _ τs τ, .fnPtr n' _ τs' τ', h₀, h₁, hc₀, hc₁, h => by
      simp only [Ty.shape, Shape.fnPtr.injEq] at h
      obtain ⟨hτs, hτ⟩ := h
      have hlen : τs.length = τs'.length := by simpa using congrArg List.length hτs
      rw [Ty.WellFormedL.fnPtr_iff] at h₀ h₁
      obtain ⟨γs, hγs, hC, hτs₀, hτ₀⟩ := h₀
      obtain ⟨γs', hγs', hC', hτs₁, hτ₁⟩ := h₁
      have hlen₀ : (γs.map some).length = n := by simp [hγs]
      have hlen₁ : (γs'.map some).length = n' := by simp [hγs']
      have hτc₀ := Tys.LC_iff.mp hc₀.2.1
      have hτc₁ := Tys.LC_iff.mp hc₁.2.1
      refine Compat.fnPtr rfl rfl hγs hγs' hlen hC hC' (fun k hk => ?_)
        (Compat.ofShapeRec hτ₀ hτ₁ (Ty.LC_openLft hlen₀ τ [] hc₀.2.2)
          (Ty.LC_openLft hlen₁ τ' [] hc₁.2.2) (by simpa only [Ty.shape_openBody] using hτ))
      have hget := List.getElem_of_eq hτs (by simpa using hk)
      have hsz₀ := Tys.shape_getElem_sizeOf_lt τs k hk
      have hsz₁ := Tys.shape_getElem_sizeOf_lt τs' k (by omega)
      exact Compat.ofShapeRec (hτs₀ τs[k] (List.getElem_mem hk))
        (hτs₁ τs'[k] (List.getElem_mem (by omega)))
        (Ty.LC_openLft hlen₀ _ [] (hτc₀ τs[k] (List.getElem_mem hk)))
        (Ty.LC_openLft hlen₁ _ [] (hτc₁ τs'[k] (List.getElem_mem (by omega))))
        (by simpa only [List.getElem_map, Ty.shape_openBody] using hget)
  -- Mismatched head constructors are ruled out by the shape equality.
  | .lit _, .var _, _, _, _, _, h => by simp [Ty.shape] at h
  | .fnPtr _ _ _ _, .lit _, _, _, _, _, h => by simp [Ty.shape] at h
  | .lit _, .fnPtr _ _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .fnPtr _ _ _ _, .var _, _, _, _, _, h => by simp [Ty.shape] at h
  | .var _, .fnPtr _ _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .fnPtr _ _ _ _, .tuple _, _, _, _, _, h => by simp [Ty.shape] at h
  | .tuple _, .fnPtr _ _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .fnPtr _ _ _ _, .mutBorrow _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .mutBorrow _ _ _, .fnPtr _ _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .fnPtr _ _ _ _, .shrBorrow _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .shrBorrow _ _, .fnPtr _ _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .fnPtr _ _ _ _, .box _, _, _, _, _, h => by simp [Ty.shape] at h
  | .box _, .fnPtr _ _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .fnPtr _ _ _ _, .adt _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .adt _ _ _, .fnPtr _ _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .lit _, .tuple _, _, _, _, _, h => by simp [Ty.shape] at h
  | .lit _, .mutBorrow _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .lit _, .shrBorrow _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .lit _, .box _, _, _, _, _, h => by simp [Ty.shape] at h
  | .lit _, .adt _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .var _, .lit _, _, _, _, _, h => by simp [Ty.shape] at h
  | .var _, .tuple _, _, _, _, _, h => by simp [Ty.shape] at h
  | .var _, .mutBorrow _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .var _, .shrBorrow _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .var _, .box _, _, _, _, _, h => by simp [Ty.shape] at h
  | .var _, .adt _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .tuple _, .lit _, _, _, _, _, h => by simp [Ty.shape] at h
  | .tuple _, .var _, _, _, _, _, h => by simp [Ty.shape] at h
  | .tuple _, .mutBorrow _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .tuple _, .shrBorrow _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .tuple _, .box _, _, _, _, _, h => by simp [Ty.shape] at h
  | .tuple _, .adt _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .mutBorrow _ _ _, .lit _, _, _, _, _, h => by simp [Ty.shape] at h
  | .mutBorrow _ _ _, .var _, _, _, _, _, h => by simp [Ty.shape] at h
  | .mutBorrow _ _ _, .tuple _, _, _, _, _, h => by simp [Ty.shape] at h
  | .mutBorrow _ _ _, .shrBorrow _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .mutBorrow _ _ _, .box _, _, _, _, _, h => by simp [Ty.shape] at h
  | .mutBorrow _ _ _, .adt _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .shrBorrow _ _, .lit _, _, _, _, _, h => by simp [Ty.shape] at h
  | .shrBorrow _ _, .var _, _, _, _, _, h => by simp [Ty.shape] at h
  | .shrBorrow _ _, .tuple _, _, _, _, _, h => by simp [Ty.shape] at h
  | .shrBorrow _ _, .mutBorrow _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .shrBorrow _ _, .box _, _, _, _, _, h => by simp [Ty.shape] at h
  | .shrBorrow _ _, .adt _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .box _, .lit _, _, _, _, _, h => by simp [Ty.shape] at h
  | .box _, .var _, _, _, _, _, h => by simp [Ty.shape] at h
  | .box _, .tuple _, _, _, _, _, h => by simp [Ty.shape] at h
  | .box _, .mutBorrow _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .box _, .shrBorrow _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .box _, .adt _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .adt _ _ _, .lit _, _, _, _, _, h => by simp [Ty.shape] at h
  | .adt _ _ _, .var _, _, _, _, _, h => by simp [Ty.shape] at h
  | .adt _ _ _, .tuple _, _, _, _, _, h => by simp [Ty.shape] at h
  | .adt _ _ _, .mutBorrow _ _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .adt _ _ _, .shrBorrow _ _, _, _, _, _, h => by simp [Ty.shape] at h
  | .adt _ _ _, .box _, _, _, _, _, h => by simp [Ty.shape] at h
  termination_by v₀ v₁ =>
    (sizeOf v₀.shape + sizeOf v₁.shape, v₀.outerWrappers + v₁.outerWrappers)
  decreasing_by
    all_goals
      remove_invImage_assumptions
      simp only [Ty.shape, Ty.outerWrappers, Shape.tuple.sizeOf_spec,
        Shape.box.sizeOf_spec, Shape.adt.sizeOf_spec, Shape.mutBorrow.sizeOf_spec,
        Shape.shrBorrow.sizeOf_spec, Shape.fnPtr.sizeOf_spec, Ty.shape_openBody]
      first
        | apply Prod.Lex.left; omega
        | apply Prod.Lex.right; omega

/-- Values with the same shape are compatible, provided both are well formed
    (`Compat.ofShapeRec`; local closure plays no role). -/
theorem Compat.ofShape {D : DeclCtx} {Δ : TyVarCtx} {v₀ v₁ : Ty}
    (h₀ : v₀.WellFormed D Δ) (h₁ : v₁.WellFormed D Δ) (h : v₀.shape = v₁.shape) :
    Compat D v₀ v₁ :=
  Compat.ofShapeRec h₀.toL h₁.toL h₀.closed h₁.closed h

/-- Compatibility is equivalent to having the same shape, for well-formed values. -/
theorem Compat_iff_shape {D : DeclCtx} {Δ : TyVarCtx} {v₀ v₁ : Ty}
    (h₀ : v₀.WellFormed D Δ) (h₁ : v₁.WellFormed D Δ) :
    Compat D v₀ v₁ ↔ v₀.shape = v₁.shape :=
  ⟨Compat.toShape, Compat.ofShape h₀ h₁⟩

/-- Compatibility is reflexive. -/
private theorem Compat.refl' {D : DeclCtx} (v : Ty) : Compat D v v := Compat.reflOld rfl

/-- The inner type of a bottom is compatible with anything the bottom is compatible with. -/
theorem Compat.bot_left {D : DeclCtx} {τ τ' : Ty} (h : Compat D (.bot τ) τ') : Compat D τ τ' :=
  Compat.trans (Compat.symm (Compat.bot rfl (Compat.reflOld rfl))) h

theorem Compat.bot_right {D : DeclCtx} {τ τ' : Ty} (h : Compat D τ' (.bot τ)) : Compat D τ' τ :=
  Compat.symm (Compat.bot_left (Compat.symm h))

/-- The inner type of a mutable loan is compatible with anything the loan is
    compatible with. -/
theorem Compat.mutLoan_left {D : DeclCtx} {α : Option Lifetime} {τ τ' : Ty}
    (h : Compat D (.mutLoan α τ) τ') : Compat D τ τ' :=
  Compat.trans (Compat.symm (Compat.mutLoan rfl (Compat.reflOld rfl))) h

/-- The inner type of a shared loan is compatible with anything the loan is
    compatible with. -/
private theorem Compat.shrLoan_left {D : DeclCtx} {α : Option Lifetime} {τ τ' : Ty}
    (h : Compat D (.shrLoan α τ) τ') : Compat D τ τ' :=
  Compat.trans (Compat.symm (Compat.shrLoan rfl (Compat.reflOld rfl))) h

/-- Subtyping preserves shapes, in both modes. -/
theorem SubtypeM.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {v₀ v₁ : Ty} (h : SubtypeM D Δ Γ Α m v₀ v₁) :
    v₀.shape = v₁.shape := by
  refine SubtypeM.recAll
    (motive_1 := fun _ _ _ v₀ v₁ _ => v₀.shape = v₁.shape)
    (motive_2 := fun _ _ _ τ τ' _ => τ.shape = τ'.shape)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
    ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
        ?variantsCons ?variantsAdt
    ?sharedShrLoanLeft ?sharedBot
    ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
    ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h
  case literalValue =>
      intros
      exact (Compat.literalValue (D := D) (by assumption) (by assumption)).toShape
  case symbolicElim =>
      intros
      subst_vars
      simp only [Ty.shape]
  case symbolicSubtype =>
      intros
      rename_i he₀ he₁ _ h ih
      subst he₀
      subst he₁
      simpa only [Ty.shape] using ih
  case ifThenElse =>
      intros
      rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀
      subst he₁
      simpa only [Ty.shape] using ih₀
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intros; rename_i he₀; subst he₀; rfl
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hlenτ _ hτs _ _ _ _ _ _ _ _ _
      subst he₀; subst he₁
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hτs j (by simpa using hj)).toShape
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _
      subst he₀; subst he₁
      simp only [Ty.shape]
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hlenτ hτs _ _ _ _ _
      subst he₀; subst he₁
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hτs j (by simpa using hj)).toShape
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hlenτ _ hτs _ _ _ _ _ _
      subst he₀; subst he₁
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hτs j (by simpa using hj)).toShape
  case fVariants => intros; trivial
  case resLoan =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ ihc _
      subst he₀
      subst he₁
      simpa only [Ty.shape] using ihc
  case resBorrow =>
      intros
      rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀
      subst he₁
      simp only [Ty.shape, ihp, ihf]
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ hcf _ _
      subst he₀; subst he₁
      simpa only [Ty.shape] using hcf.toShape
  case resBorrowActivate =>
      intros
      rename_i he₀ he₁ _ _
      subst he₀
      subst he₁
      simp only [Ty.shape]
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ _ hcf
      subst he₀
      subst he₁
      simpa only [Ty.shape] using hcf.toShape.symm
  case resBorrowRight =>
      intros
      rename_i he₀ he₁
      subst he₀
      subst he₁
      simp only [Ty.shape]
  case transRule =>
      intros; rename_i ih₀ ih₁
      exact ih₀.trans ih₁
  case mutBorrow =>
      intros; rename_i he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      simp only [Ty.shape, ihp, ihc]
  case shrBorrow =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      simp only [Ty.shape, ih]
  case mutLoan =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Ty.shape] using ih
  case shrLoan =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Ty.shape] using ih
  case shrLoanSubsumed =>
      intros; rename_i he0 he1 _ _ _ _ ih
      subst he0; subst he1
      simpa only [Ty.shape] using ih
  case box =>
      intros; rename_i he0 he1 _ ih
      subst he0; subst he1
      simp only [Ty.shape, ih]
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Ty.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using ih i (by simpa using hi)
  case bot =>
      intros; rename_i he0 he1 _ hc _ _
      subst he0; subst he1
      simpa only [Ty.shape] using hc.toShape.symm
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ _ ih
      subst he0; subst he1
      simpa only [Ty.shape] using ih
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ _ ih
      subst he0; subst he1
      simpa only [Ty.shape] using ih
  case mutLoanRightForget =>
      intros; rename_i he0 he1 _ _ _ ih _
      subst he0; subst he1
      simpa only [Ty.shape] using ih
  case mutLoanRight =>
      intros; rename_i he0 he1 _ ih
      subst he0; subst he1
      simpa only [Ty.shape] using ih
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih
      subst he0; subst he1
      simpa only [Ty.shape] using ih
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ hc _
      subst he0; subst he1
      exact hc.toShape
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ hc _
      subst he0; subst he1
      exact hc.toShape
  case adt =>
      intros; rename_i he0 he1 _ _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj)
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs _ _ _
      subst he0; subst he1
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  case consAdt =>
      intros; rename_i he0 he1 _ _ hlenτ hargs _ _ _ _ _ _ _
      subst he0; subst he1
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  case adtStruct =>
      intros; rename_i he0 he1 _ _ _ hlenτ hargs _ _ _ _ _ _
      subst he0; subst he1
      simp only [Ty.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  case covariant => intros; rename_i ih; exact ih
  case contravariant => intros; rename_i ih; exact ih.symm
  case invariant => intros; rename_i ih _; exact ih
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he0 he1 hlen _ _ _ _ _ _ _ _ _ _ _ ihs' ih'
      have hs0 := congrArg Ty.shape he0
      have hs1 := congrArg Ty.shape he1
      rw [Ty.shape_mapOptLifetimes] at hs0 hs1
      rw [hs0, hs1]
      simp only [Ty.shape_openBody] at ihs' ih'
      simp only [Ty.shape, Shape.fnPtr.injEq, ih', and_true]
      apply List.ext_getElem
      · simpa using hlen
      · intro k hk hk'
        simpa only [List.getElem_map] using (ihs' k (by simpa using hk)).symm
  case fFnPtr => intros; trivial
  case sharedResLoan =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ ihc _
      subst he₀
      subst he₁
      simpa only [Ty.shape] using ihc
  case sharedResLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ hcf
      subst he₀; subst he₁
      simpa only [Ty.shape] using hcf.toShape
  case sharedBot =>
      intro _ _ _ _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      simpa only [Ty.shape] using hc.toShape
  case sharedMutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ hc
      subst he0; subst he1
      exact hc.toShape
  case sharedShrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ hc
      subst he0; subst he1
      exact hc.toShape
  case sharedShrLoanLeft =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Ty.shape] using ih
  case sharedMutLoanRight =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Ty.shape] using ih

/-- Shared subtyping preserves shapes: if `Γ ⊢ v₀ ≤ˢ v₁` then `v₀` and `v₁` have the
same shape. Unlike `SharedSubtype.toCompat` this needs no well-formedness, because
shapes are `𝒟`-free. -/
theorem SharedSubtype.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty}
    (h : SharedSubtype D Δ Γ v₀ v₁) : v₀.shape = v₁.shape :=
  SubtypeM.toShape h

/-- Subtyping preserves shapes: if `Γ ⊢ v₀ ≤ v₁` then `v₀` and `v₁` have the same
shape. Unlike `Subtype.toCompat` this needs no well-formedness, because shapes are
`𝒟`-free. -/
theorem Subtype.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) : v₀.shape = v₁.shape :=
  SubtypeM.toShape h


/-! ### Lifetime context lemmas (infrastructure for transitivity) -/

@[simp] theorem LftCtx.kill_constraints_filtered (Γ : LftCtx)
    (γ : Option Lifetime) :
    (Γ.killOpt γ).constraints =
      match γ with
      | some γ => Γ.constraints.filter (fun c => ¬ (
          LftLe Γ (some c.shorter) (some γ) ∨
          LftLe Γ (some c.longer) (some γ)))
      | _ => Γ.constraints := by
  rcases γ with _ | γ
  · rfl
  · ext c; simp [LftCtx.killOpt, LftCtx.kill]

theorem LftCtx.kill_constraints_subset (Γ : LftCtx) (γ : Option Lifetime) :
    (Γ.killOpt γ).constraints ⊆ Γ.constraints := by
  rcases γ with _ | γ
  · exact Finset.Subset.rfl
  · exact fun c hc => (Finset.mem_filter.mp hc).1

theorem LftCtx.kill_constraints_ne_of_mem {Γ : LftCtx} {c : LftConstraint}
    (hc : c ∈ Γ.constraints) :
    (Γ.killOpt (some c.longer)).constraints ≠ Γ.constraints := by
  intro heq
  have hk : c ∈ (Γ.killOpt (some c.longer)).constraints := heq.symm ▸ hc
  exact (Finset.mem_filter.mp hk).2
    ⟨c.longer, Finset.mem_singleton_self c.longer, Or.inr (.refl)⟩

/-- A dead lifetime is smaller than every lifetime. -/
private theorem LftDead.le {Γ : LftCtx} {a : Option Lifetime}
    (h : LftDead Γ a) (b : Option Lifetime) :
    LftLe Γ a b :=
  LftLe.deadLe h

/-- `LftLe` is preserved by killing an optional lifetime. -/
theorem LftLe.kill_mono {Γ : LftCtx}
    {a b : Option Lifetime} (γ : Option Lifetime)
    (h : LftLe Γ a b) : LftLe (Γ.killOpt γ) a b := by
  rcases γ with _ | γ
  · exact h
  · exact h.killSet_mono {γ}

/-- `LftDead` is preserved by killing an optional lifetime. -/
theorem LftDead.kill_mono {Γ : LftCtx}
    {a : Option Lifetime} (γ : Option Lifetime)
    (h : LftDead Γ a) : LftDead (Γ.killOpt γ) a := by
  rcases γ with _ | γ
  · exact h
  · exact h.killSet_mono {γ}

/-! ### Context weakening

`Ctx.Le Γ Δ` holds when `Δ` *derives* every stored constraint of `Γ` and turns every
non-live lifetime of `Γ` into a dead lifetime of `Δ`. This is enough to preserve all
lifetime orderings and dead-lifetime judgements, and hence all subtyping derivations,
into a context in which strictly more lifetimes are dead.

The first component is stated as derivability rather than as the inclusion
`Γ.constraints ⊆ Δ.constraints`, because `Reorg-Equiv` replaces a lifetime
context by an equivalent one, which may drop a stored constraint that stays
derivable. Inclusion is the common special case, packaged as
`Ctx.Le.of_subset`. -/

/-- `Δ` is a weakening of `Γ` (`doc/Proofs/llbca.typ`, § Self-referential values, *Weakening*). -/
@[typst "jlftctxweak" [true, true]]
def Ctx.Le (Γ Γ' : LftCtx) : Prop :=
  (∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer)) ∧
    (∀ x, ¬ LftLive Γ x → LftDead Γ' (some x))

/-- Keeping every stored constraint verbatim is a weakening. -/
theorem Ctx.Le.of_subset {Γ Γ' : LftCtx}
    (hconstraints : Γ.constraints ⊆ Γ'.constraints)
    (hdead : ∀ x, ¬ LftLive Γ x → LftDead Γ' (some x)) :
    Ctx.Le Γ Γ' :=
  ⟨fun _ hc => LftLe.assum (hconstraints hc), hdead⟩

/-- Two contexts that include each other are weakenings of one another. This is
    what `Reorg-Equiv` provides: `Γ'` derives every stored constraint of `Γ`,
    and a lifetime that is not live in `Γ` is not live in `Γ'` either, since
    `Γ' ≤ Γ` keeps no extra live lifetime. -/
theorem Ctx.Le.of_lftCtxLe {Γ Γ' : LftCtx}
    (hle : LftCtx.Le Γ Γ') (hge : LftCtx.Le Γ' Γ) :
    Ctx.Le Γ Γ' :=
  ⟨fun _ hc => hle.2.2 _ _ (LftLe.assum hc),
    fun x hx => LftDead.dead rfl (fun hlive => hx (hge.1 x hlive))⟩

/-- Weakening preserves lifetime orderings. -/
theorem Ctx.Le.lftLe {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    {a b : Option Lifetime} (hle : LftLe Γ a b) :
    LftLe Γ' a b := by
  induction hle with
  | refl heq => exact .reflOld heq
  | assum hc => exact h.1 _ hc
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      cases hd with
      | dead hdeq hnot =>
          cases hdeq
          exact .deadLe (h.2 _ hnot)
      | emptyDead hdeq =>
          cases hdeq
          exact .deadLe (.emptyDead rfl)

/-- Weakening preserves dead lifetimes. -/
theorem Ctx.Le.lftDead {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    {a : Option Lifetime} (hd : LftDead Γ a) :
    LftDead Γ' a := by
  cases hd with
  | dead hdeq hnot =>
      cases hdeq
      exact h.2 _ hnot
  | emptyDead hdeq =>
      cases hdeq
      exact (.emptyDead rfl)

/-- Weakening the context moves every member of the filter into the weakened
    filter, unless it became dead. -/
theorem LftSet.filterLe_ctxLe {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ LftSet.filterLe Γ μ Α, β ∈ LftSet.filterLe Γ' μ Α ∨ LftDead Γ' β := by
  intro β hβ
  obtain ⟨hl, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  by_cases hv : LftLiveOpt Γ' β
  · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, h.lftLe hle, γ, hγ, h.lftLe hβγ⟩)
  · exact Or.inr (LftDead.of_not_liveNonempty hv)

/-- Variance-indexed lifetime comparison is preserved by context weakening. -/
theorem LftComp.mono {Γ Γ' : LftCtx} {p : Variance} {α β : Option Lifetime}
    (hΓΓ' : Ctx.Le Γ Γ') (h : LftComp Γ p α β) : LftComp Γ' p α β := by
  cases p with
  | covariant => exact hΓΓ'.lftLe h
  | contravariant => exact hΓΓ'.lftLe h
  | invariant => exact ⟨hΓΓ'.lftLe h.1, hΓΓ'.lftLe h.2⟩

/-- Weakening preserves entailment of an ADT's declared lifetime constraints. -/
theorem AdtLftForgettable.mono {D : DeclCtx} {Γ Γ' : LftCtx} {T : String}
    {αs : List (Option Lifetime)}
    (h : AdtLftForgettable D Γ T αs) (hΓ : Ctx.Le Γ Γ') :
    AdtLftForgettable D Γ' T αs := by
  obtain ⟨T_d, hd, hcons⟩ := h
  exact ⟨T_d, hd, fun c hc => hΓ.lftLe (hcons c hc)⟩

/-- Introduction form of `AdtLftForgettable` from a known declaration. -/
theorem AdtLftForgettable.of_direct {D : DeclCtx} {Γ : LftCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)}
    (hd : D.HasTypeDecl T T_d)
    (h : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter)
        (T_d.lftArg αs c.longer)) :
    AdtLftForgettable D Γ T αs :=
  ⟨T_d, hd, by simpa only [TypeDecl.substParams_lft] using h⟩

theorem Ctx.Le.trans {Γ Γ' Γ'' : LftCtx}
    (hΓΓ' : Ctx.Le Γ Γ') (hΓ'Γ'' : Ctx.Le Γ' Γ'') :
    Ctx.Le Γ Γ'' := by
  refine ⟨fun c hc => hΓ'Γ''.lftLe (hΓΓ'.1 c hc), ?_⟩
  intro α hdead
  exact hΓ'Γ''.lftDead (hΓΓ'.2 α hdead)

theorem Ctx.Le.refl (Γ : LftCtx) : Ctx.Le Γ Γ := by
  refine Ctx.Le.of_subset Finset.Subset.rfl ?_
  intro α hdead
  exact .dead rfl hdead

/-- Killing a lifetime is a weakening. -/
theorem Ctx.Le.kill_self (Γ : LftCtx) (γ : Option Lifetime) :
    Ctx.Le Γ (Γ.killOpt γ) :=
  ⟨fun c hc => (LftLe.assum (α := c.shorter) hc).kill_mono γ,
    fun x hnot => (LftDead.dead (α := x) rfl hnot).kill_mono γ⟩

/-- Weakening is preserved by killing the same lifetime on both sides. -/
theorem Ctx.Le.kill {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    (γ : Option Lifetime) :
    Ctx.Le (Γ.killOpt γ) (Γ'.killOpt γ) := by
  rcases γ with _ | γ
  · exact h
  · refine ⟨fun c hc => (Ctx.Le.kill_self Γ' (some γ)).lftLe
      (h.1 c (Finset.mem_filter.mp hc).1), ?_⟩
    intro x hlive
    by_cases hx : LftLe Γ (some x) (some γ)
    · exact .leDead (LftDead.killed Γ' (some γ))
        ((h.lftLe hx).kill_mono (some γ))
    · have hdead : ¬ LftLive Γ x :=
        fun hlv => hlive (LftLive.kill_some_iff.mpr ⟨hlv, hx⟩)
      exact (h.2 x hdead).kill_mono (some γ)

/-- Killing a set of lifetimes is a context weakening. -/
theorem Ctx.Le.killSet_self (Γ : LftCtx)
    (Alpha : Finset Lifetime) :
    Ctx.Le Γ (Γ.kill Alpha) :=
  ⟨fun c hc => (LftLe.assum (α := c.shorter) hc).killSet_mono Alpha,
    fun x hnot => (LftDead.dead (α := x) rfl hnot).killSet_mono Alpha⟩


/-! ### Changing the enclosing shared-loan set `Α`

`Α` records the lifetimes of the target-side shared loans enclosing the current
position. It is only ever threaded, extended by `insert`, reset to `∅`, or
tested *positively* by `Subtype-SharedLoan-Subsumed`; no rule tests it
negatively. So it may be replaced by any set that still supplies every lifetime
the derivation actually consumed — and a lifetime that is dead need not be
supplied at all, because `Subtype-SharedLoan-Subsumed` at a dead `β?` is
subsumed by `Subtype-SharedLoan-Dead-Left`. -/

/-- The side condition for retargeting `Α` to `Α'`: every lifetime of `Α` is
    dead or below a lifetime of `Α'`. -/
def LftSet.Retarget (Γ : LftCtx) (Α Α' : LftSet) : Prop :=
  ∀ β ∈ Α, LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ

theorem LftSet.Retarget.insert {Γ : LftCtx} {Α Α' : LftSet}
    (h : LftSet.Retarget Γ Α Α') (β : Option Lifetime) :
    LftSet.Retarget Γ (insert β Α) (insert β Α') := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · exact Or.inr ⟨γ, Finset.mem_insert_self _ _, LftLe.refl⟩
  · rcases h γ hγ with hdead | ⟨δ, hδ, hle⟩
    · exact Or.inl hdead
    · exact Or.inr ⟨δ, Finset.mem_insert_of_mem hδ, hle⟩

theorem LftSet.Retarget.filterLe {Γ : LftCtx} {Α Α' : LftSet}
    (h : LftSet.Retarget Γ Α Α') (μ : Option Lifetime) :
    LftSet.Retarget Γ (LftSet.filterLe Γ μ Α) (LftSet.filterLe Γ μ Α') := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hdead | ⟨δ, hδ, hγδ⟩
  · exact Or.inl (hdead.leDead hβγ)
  · exact Or.inr ⟨β, LftSet.mem_filterLe.mpr ⟨hv, hle, δ, hδ, hβγ.trans hγδ⟩,
      LftLe.refl⟩

theorem LftSet.Retarget.kill {Γ : LftCtx} {Α Α' : LftSet}
    (h : LftSet.Retarget Γ Α Α') (α : Option Lifetime) :
    LftSet.Retarget (Γ.killOpt α) Α Α' := by
  intro β hβ
  rcases h β hβ with hdead | ⟨γ, hγ, hle⟩
  · exact Or.inl (hdead.kill_mono α)
  · exact Or.inr ⟨γ, hγ, hle.kill_mono α⟩

theorem LftSet.Retarget.of_mem_or_dead {Γ : LftCtx} {Α Α' : LftSet}
    (h : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β) : LftSet.Retarget Γ Α Α' := by
  intro β hβ
  rcases h β hβ with hmem | hdead
  · exact Or.inr ⟨β, hmem, LftLe.refl⟩
  · exact Or.inl hdead

/-- **Retargeting the enclosing shared-loan set**, for subtyping (in every mode)
    and forgettability at once. `Α` is consumed positively by
    `Subtype-SharedLoan-Subsumed` and by the third disjunct of
    `Forgettable-SharedLoan`; a lifetime of `Α` that is dead in `Γ` is covered
    by `Subtype-SharedLoan-Dead-Left` and by the second disjunct of
    `Forgettable-SharedLoan`, and one below a lifetime of `Α'` by transitivity. -/
theorem subtypeBlock_change_alpha {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
      (h : SubtypeM D Δ Γ Α m v₀ v₁),
      (fun Γ Α m v₀ v₁ _ =>
        ∀ Α' : LftSet, LftSet.Retarget Γ Α Α' → SubtypeM D Δ Γ Α' m v₀ v₁) Γ Α m v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ =>
        ∀ Α' : LftSet, LftSet.Retarget Γ Α Α' → Forgettable D Δ Γ Α' inside v) Γ Α inside v h) := by
  refine ⟨@SubtypeM.recAll D Δ
      (fun Γ Α m v₀ v₁ _ =>
        ∀ Α' : LftSet, LftSet.Retarget Γ Α Α' → SubtypeM D Δ Γ Α' m v₀ v₁)
      (fun _ _ _ _ _ _ => True)
      (fun Γ Α inside v _ =>
        ∀ Α' : LftSet, LftSet.Retarget Γ Α Α' → Forgettable D Δ Γ Α' inside v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
      ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants,
    @Forgettable.recAll D Δ
      (fun Γ Α m v₀ v₁ _ =>
        ∀ Α' : LftSet, LftSet.Retarget Γ Α Α' → SubtypeM D Δ Γ Α' m v₀ v₁)
      (fun _ _ _ _ _ _ => True)
      (fun Γ Α inside v _ =>
        ∀ Α' : LftSet, LftSet.Retarget Γ Α Α' → Forgettable D Δ Γ Α' inside v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
      ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants⟩
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim =>
      intros; rename_i he₀ he₁ hne _ _
      exact .symbolicElim he₀ he₁ hne
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hne _ ih Α'' hΑ''
      exact .symbolicSubtype he₀ he₁ hne (ih Α'' hΑ'')
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ Α'' hΑ''
      exact .ifThenElse he₀ he₁ (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case refl => intros; rename_i he₀ _ _; exact .reflOld he₀
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf Α'' hΑ''
      exact .resLoan he₀ he₁ hα hβ hp (ihc _ (hΑ''.filterLe _)) (ihf Α'' hΑ'')
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf ihp _ Α'' hΑ''
      exact .resBorrow he₀ he₁ hα hβ (ihp _ (hΑ''.filterLe _)) hf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hne hd hcf hf _ _ _
      exact .resLoanActivate he₀ he₁ hne hd hcf hf
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hne hd _ _
      exact .resBorrowActivate he₀ he₁ hne hd
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hne hd hpc hcf _ _
      exact .resLoanDeadRight he₀ he₁ hne hd hpc hcf
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case transRule =>
      intros; rename_i ih₀ ih₁ Α'' hΑ''
      exact SubtypeM.trans (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case mutBorrow =>
      intros; rename_i he₀ he₁ hge hp _ _ ihc Α'' hΑ''
      exact .mutBorrow he₀ he₁ hge hp (ihc _ (hΑ''.filterLe _))
  case shrBorrow =>
      intros; rename_i he₀ he₁ hge hss _ _ _
      exact .shrBorrow he₀ he₁ hge hss
  case mutLoan =>
      intros; rename_i he₀ he₁ hle _ ih Α'' hΑ''
      exact .mutLoan he₀ he₁ hle (ih Α'' hΑ'')
  case shrLoan =>
      intro _ _ _ _ _ _ β _ _ he₀ he₁ hle _ ih Α'' hΑ''
      exact .shrLoanOld he₀ he₁ hle (ih (insert β Α'') (hΑ''.insert β))
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hmem hle _ ih Α'' hΑ''
      rcases hΑ'' _ hmem with hdead | ⟨γ, hγ, hle'⟩
      · exact .shrLoanDeadLeftOld he₀ he₁ hne (LftDead.leDead hdead hle) (ih Α'' hΑ'')
      · exact .shrLoanSubsumedOld he₀ he₁ hne hγ (hle.trans hle') (ih Α'' hΑ'')
  case box =>
      intros; rename_i he₀ he₁ _ ih Α'' hΑ''
      exact .box he₀ he₁ (ih Α'' hΑ'')
  case tuple =>
      intros; rename_i he₀ he₁ hlen _ ih Α'' hΑ''
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi Α'' hΑ'')
  case bot =>
      intros; rename_i he₀ he₁ _ hcompat hbot ih Α'' hΑ''
      exact .botOld he₀ he₁ (ih Α'' hΑ'') hcompat hbot
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hne hdead _ ih Α'' hΑ''
      exact .mutLoanDeadLeftOld he₀ he₁ hne hdead (ih Α'' hΑ'')
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ hne hdead _ ih Α'' hΑ''
      exact .shrLoanDeadLeftOld he₀ he₁ hne hdead (ih Α'' hΑ'')
  case mutLoanRightForget =>
      intro _ _ _ _ _ α _ _ he₀ he₁ hne _ _ ih ihf Α'' hΑ''
      exact .mutLoanRightForgetOld he₀ he₁ hne (ih Α'' (hΑ''.kill α)) (ihf Α'' hΑ'')
  case mutLoanRight =>
      intros; rename_i he₀ he₁ _ ih Α'' hΑ''
      exact .mutLoanRightOld he₀ he₁ (ih Α'' hΑ'')
  case shrLoanRight =>
      intro _ _ _ _ _ α _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .shrLoanRightOld he₀ he₁ (ih (insert α Α'') (hΑ''.insert α))
  case mutBorrowDeadRight =>
      intros; rename_i he₀ he₁ hne hdead _ hpc hc ih Α'' hΑ''
      exact .mutBorrowDeadRightOld he₀ he₁ hne hdead (ih Α'' hΑ'') hpc hc
  case shrBorrowDeadRight =>
      intros; rename_i he₀ he₁ hne hdead _ hc ih Α'' hΑ''
      exact .shrBorrowDeadRightOld he₀ he₁ hne hdead (ih Α'' hΑ'') hc
  case adt =>
      intros; rename_i he₀ he₁ hd hlenα hlft hlenτ hargs _ _ _
      exact .adtOld he₀ he₁ hd hlenα hlft hlenτ hargs
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hargs hlenυ _ ihυ Α'' hΑ''
      exact .cons he₀ he₁ hlenτ hargs hlenυ (fun k hk => ihυ k hk Α'' hΑ'')
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ harity hex Α'' hΑ''
      exact .consAdtOld he₀ he₁ hd hlenα hlenτ hargs hn hfields hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'') harity hex
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ harity hex Α'' hΑ''
      exact .adtStructOld he₀ he₁ hd hlenα hone hlenτ hargs hfields hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'') harity hex
  case fnPtr =>
      intros
      rename_i hγ hΓfb he₀ he₁ hlen hfr hC' hΓ' hδ hΓ''' hιlen hιlive hC hsat hs h _ _ _ _
      exact .fnPtrOld hγ hΓfb he₀ he₁ hlen hfr hC' hΓ' hδ hΓ''' hιlen hιlive hC hsat hs h
  case sharedShrLoanLeft =>
      intros; rename_i hsh he₀ he₁ _ ih Α'' hΑ''
      exact .sharedShrLoanLeftOld hsh he₀ he₁ (ih Α'' hΑ'')
  case sharedBot =>
      intros; rename_i hsh he₀ he₁ hcompat _ _
      exact .sharedBotOld hsh he₀ he₁ hcompat
  case sharedMutBorrowDeadRight =>
      intros; rename_i hsh he₀ he₁ hdead hc _ _
      exact .sharedMutBorrowDeadRightOld hsh he₀ he₁ hdead hc
  case sharedShrBorrowDeadRight =>
      intros; rename_i hsh he₀ he₁ hdead hc _ _
      exact .sharedShrBorrowDeadRightOld hsh he₀ he₁ hdead hc
  case sharedMutLoanRight =>
      intro _ _ _ _ _ α _ _ hsh he₀ he₁ _ ih Α'' hΑ''
      exact .sharedMutLoanRightOld hsh he₀ he₁ (ih Α'' (hΑ''.kill α))
  case sharedResLoan =>
      intros; rename_i hsh he₀ he₁ hα hβ hp _ _ ihc ihf Α'' hΑ''
      exact .sharedResLoan hsh he₀ he₁ hα hβ hp (ihc _ (hΑ''.filterLe _)) (ihf Α'' hΑ'')
  case sharedResLoanActivate =>
      intros; rename_i hsh he₀ he₁ hd hpc hcf _ _
      exact .sharedResLoanActivate hsh he₀ he₁ hd hpc hcf
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype =>
      intros; rename_i _ _ ihs ihf Α'' hΑ''
      exact .subtype (ihs Α'' hΑ'') (ihf Α'' hΑ'')
  case fVar => intros; rename_i hv hconstraint _ _; exact .var hv hconstraint
  case fBox =>
      intros; rename_i hv _ ih Α'' hΑ''
      exact .box hv (ih Α'' hΑ'')
  case fTuple =>
      intros; rename_i hv _ ih Α'' hΑ''
      exact .tuple hv (fun i hi => ih i hi Α'' hΑ'')
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fMutBorrow =>
      intros; rename_i hv hsub _ _ ih Α'' hΑ''
      exact .mutBorrow hv hsub (ih _ (hΑ''.filterLe _))
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih Α'' hΑ''
      exact .mutLoan hv (ih Α'' hΑ'') hallow
  case fShrLoan =>
      intro _ _ _ _ β _ hv _ hallow ih Α'' hΑ''
      refine .shrLoanOld hv (ih (insert β Α'') (hΑ''.insert β)) ?_
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl hdead)
      · rcases hΑ'' γ hγ with hdead | ⟨δ, hδ, hle'⟩
        · exact Or.inr (Or.inl (LftDead.leDead hdead hle))
        · exact Or.inr (Or.inr ⟨δ, hδ, LftLe.trans hle hle'⟩)
  case fResBorrow =>
      intros; rename_i hv _ ih Α'' hΑ''
      exact .resBorrow hv (ih Α'' hΑ'')
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf Α'' hΑ''
      exact .resLoan hv (ihc Α'' hΑ'') (ihf Α'' hΑ'')
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft hfields _ _ _
      exact .adt hv hd hlenα hlenτ hlft hfields
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih Α'' hΑ''
      exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Α'' hΑ'')
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih hex Α'' hΑ''
      exact .structOld hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Α'' hΑ'') hex
  case fBot => intros; rename_i hv _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _; exact .fnPtr hv
  case fSymbolic => intros; rename_i hv _ _; exact .symbolic hv
  case fIfThenElse =>
      intros; rename_i hv _ _ ih₀ ih₁ Α'' hΑ''
      exact .ifThenElse hv (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hlenτ harity hτs hV hV' hnone hlenυ _ hσ hlen
        hcomp
        ih Α'' hΑ''
      exact .variants he₀ he₁ hT hlenτ harity hτs hV hV' hnone hlenυ
        (fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk' Α'' hΑ'') hσ hlen hcomp
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hV hn hnone Α'' hΑ''
      exact .consVariants he₀ he₁ hT hV hn hnone
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hV hlenτ hτs hn hnone hlenυ _ ih Α'' hΑ''
      exact .variantsCons he₀ he₁ hT hV hlenτ hτs hn hnone hlenυ (fun k hk => ih k hk Α'' hΑ'')
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hα hlenτ harity hτs hV hex hσ hlen _ ih Α'' hΑ''
      exact .variantsAdt he₀ he₁ hT hα hlenτ harity hτs hV hex hσ hlen
        (fun n υs h k hk hk' => ih n υs h k hk hk' Α'' hΑ'')
  case fVariants =>
      intro _ _ _ _ _ _ _ _ he hT hτ hV hlen _ ih Α'' hΑ''
      exact .variants he hT hτ hV hlen fun n υs h k hk => ih n υs h k hk Α'' hΑ''

/-- **Retargeting the enclosing shared-loan set of a forgettability
    derivation** (`subtypeBlock_change_alpha`). -/
theorem Forgettable.change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) :
    Forgettable D Δ Γ Α' inside v :=
  subtypeBlock_change_alpha.2 h Α' hΑ

/-- **Weakening in `Α`** for forgettability: enlarging the set of enclosing
    target-side shared loans can only add derivations. -/
theorem Forgettable.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ Γ Α inside v) (hsub : Α ⊆ Α') :
    Forgettable D Δ Γ Α' inside v :=
  h.change_alpha (fun β hβ => Or.inr ⟨β, hsub hβ, LftLe.refl⟩)

/-- The side condition of `Forgettable-SharedLoan` survives enlarging the
    enclosing set. -/
theorem LftSet.allowed_insert {Γ : LftCtx} {Α : LftSet} {ins : Bool}
    {x β : Option Lifetime} (h : ins = true ∨ LftDead Γ x ∨ ∃ γ ∈ Α, LftLe Γ x γ) :
    ins = true ∨ LftDead Γ x ∨ ∃ γ ∈ insert β Α, LftLe Γ x γ :=
  h.imp_right (Or.imp_right fun ⟨γ, hγ, hle⟩ => ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩)

/-- The lifetime that `Forgettable-SharedLoan` adds to the enclosing set can be
    removed again when it is dead or below a lifetime of the new set. -/
theorem Forgettable.change_alpha_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime}
    (h : Forgettable D Δ Γ (insert β Α) inside v)
    (hβ : LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) (hsub : Α ⊆ Α') :
    Forgettable D Δ Γ Α' inside v :=
  h.change_alpha (fun b hb => by
    rcases Finset.mem_insert.mp hb with hbeq | hbΑ
    · subst hbeq
      exact hβ
    · exact Or.inr ⟨b, hsub hbΑ, LftLe.refl⟩)

/-- A forgettability derivation with no enclosing shared loan is a derivation at
    any `Α`. -/
theorem Forgettable.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ Γ ∅ inside v) :
    Forgettable D Δ Γ Α inside v :=
  h.mono_alpha (Finset.empty_subset Α)

/-- A forgettability derivation all of whose enclosing shared loans are dead
    collapses to a derivation at `∅`. -/
theorem Forgettable.to_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ Γ Α inside v) (hdead : ∀ β ∈ Α, LftDead Γ β) :
    Forgettable D Δ Γ ∅ inside v :=
  h.change_alpha (fun β hβ => Or.inl (hdead β hβ))

/-- Inside an indirection a lifetime can be removed from the index: the value
    is a subtype of a shared loan at that lifetime (Subtype-SharedLoan-Right),
    which is forgettable there. -/
theorem Forgettable.erase_alpha_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {β : Option Lifetime} {v : Ty}
    (h : Forgettable D Δ Γ (insert β Α) true v) :
    Forgettable D Δ Γ Α true v :=
  .subtype (.shrLoanRightOld rfl rfl (.refl)) (.shrLoanOld rfl h (.inl rfl))

/-- Inside an indirection the index is inert. -/
theorem Forgettable.change_alpha_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v : Ty}
    (h : Forgettable D Δ Γ Α true v) :
    Forgettable D Δ Γ Α' true v := by
  have hempty : ∀ S : LftSet, Forgettable D Δ Γ S true v → Forgettable D Δ Γ ∅ true v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact id
    | insert β S hβ ih => exact fun hS => ih hS.erase_alpha_inside
  exact (hempty Α h).of_empty_alpha

/-- `Forgettable.change_alpha`, with the index ignored inside an indirection. -/
theorem Forgettable.change_alpha_of_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) :
    Forgettable D Δ Γ Α' inside v := by
  cases inside with
  | true => exact h.change_alpha_inside
  | false =>
      refine h.change_alpha (fun β hβ => ?_)
      rcases hΑ β hβ with hfalse | hβ'
      · cases hfalse
      · exact hβ'

/-- **Retargeting the enclosing shared-loan set.** `Α` may be replaced by `Α'`
    as soon as every lifetime of `Α` is either kept in `Α'` or dead in `Γ`. -/
theorem SubtypeM.change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁)
    (hΑ : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β) :
    SubtypeM D Δ Γ Α' m v₀ v₁ :=
  subtypeBlock_change_alpha.1 h Α' (LftSet.Retarget.of_mem_or_dead hΑ)

/-- Enlarging the enclosing shared-loan set, in every mode. -/
theorem SubtypeM.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) (hΑ : Α ⊆ Α') : SubtypeM D Δ Γ Α' m v₀ v₁ :=
  h.change_alpha (fun _ hβ => .inl (hΑ hβ))

/-- Reading an induction hypothesis of a restricted recursor at a mode index that is not a
    constructor (`adt_mode(T_d, j, m)`), once the index is known to be `shared`. -/
theorem SubtypeMode.casesOn_of_eq_shared {Q : SubtypeMode → Prop} {M : SubtypeMode} {x : Q M}
    {pr : Q .regular → Prop} {ps : Q .shared → Prop} {pf : Q .fnptr → Prop}
    (h : SubtypeMode.casesOn (motive := fun a => Q a → Prop) M pr ps pf x) (hM : M = .shared) :
    ps (hM ▸ x) := by
  subst hM
  exact h

/-- `SubtypeMode.casesOn_of_eq_shared`, at the regular index. -/
theorem SubtypeMode.casesOn_of_eq_regular {Q : SubtypeMode → Prop} {M : SubtypeMode} {x : Q M}
    {pr : Q .regular → Prop} {ps : Q .shared → Prop} {pf : Q .fnptr → Prop}
    (h : SubtypeMode.casesOn (motive := fun a => Q a → Prop) M pr ps pf x) (hM : M = .regular) :
    pr (hM ▸ x) := by
  subst hM
  exact h

/-- Transforming an induction hypothesis of a split recursor at a mode index that is not a
    constructor (`adt_mode(T_d, j, m)`), branch by branch. -/
theorem SubtypeMode.casesOn_map {Q Q' : SubtypeMode → Prop} {M : SubtypeMode} {x : Q M} {y : Q' M}
    {pr : Q .regular → Prop} {ps : Q .shared → Prop} {pf : Q .fnptr → Prop}
    {pr' : Q' .regular → Prop} {ps' : Q' .shared → Prop} {pf' : Q' .fnptr → Prop}
    (h : SubtypeMode.casesOn (motive := fun a => Q a → Prop) M pr ps pf x)
    (hr : ∀ x y, pr x → pr' y) (hs : ∀ x y, ps x → ps' y) (hf : ∀ x y, pf x → pf' y) :
    SubtypeMode.casesOn (motive := fun a => Q' a → Prop) M pr' ps' pf' y := by
  cases M with
  | regular => exact hr x y h
  | shared => exact hs x y h
  | fnptr => exact hf x y h

/-- Eliminating an induction hypothesis of a split recursor at a mode index that is not a
    constructor, known not to be `shared` (`adt_mode(T_d, j, m)` for `m ≠ shared`). -/
theorem SubtypeMode.casesOn_imp_ne_shared {Q : SubtypeMode → Prop} {M : SubtypeMode} {x : Q M}
    {pr : Q .regular → Prop} {ps : Q .shared → Prop} {pf : Q .fnptr → Prop} {R : Prop}
    (h : SubtypeMode.casesOn (motive := fun a => Q a → Prop) M pr ps pf x)
    (hM : M ≠ .shared) (hr : ∀ x, pr x → R) (hf : ∀ x, pf x → R) : R := by
  cases M with
  | regular => exact hr x h
  | shared => exact absurd rfl hM
  | fnptr => exact hf x h

/-- `adt_mode(T_d, j, m)` is never `shared` when `m` is not. -/
theorem TypeDecl.adtMode_ne_shared (T_d : TypeDecl) (j : Nat) {m : SubtypeMode}
    (hm : m ≠ .shared) : T_d.adtMode j m ≠ .shared := by
  unfold TypeDecl.adtMode
  split
  · exact nofun
  · exact hm

/-- In the `fnptr` mode the enclosing shared-loan set is irrelevant: the only rule
    reading it, Subtype-SharedLoan-Subsumed, is not available there. -/
theorem SubtypeM.fnptr_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α .fnptr v₀ v₁) (Α' : LftSet) :
    SubtypeM D Δ Γ Α' .fnptr v₀ v₁ := by
  refine SubtypeM.recAll
    (motive_1 := fun Γ _ m v₀ v₁ _ =>
      m = .fnptr → ∀ Α' : LftSet, SubtypeM D Δ Γ Α' m v₀ v₁)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?sharedShrLoanLeft ?sharedBot
    ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
    ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h rfl Α'
  case refl => intros; rename_i he₀ _ _; exact .reflOld he₀
  case transRule =>
      intros; rename_i ih₀ ih₁ hm Α''
      exact SubtypeM.trans (ih₀ hm Α'') (ih₁ hm Α'')
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
      intros; rename_i he₀ he₁ hge hp _ _ ihc hm Α''
      exact .mutBorrow he₀ he₁ hge hp (ihc hm _)
  case shrBorrow =>
      intros; rename_i he₀ he₁ hge hss _ _ _
      exact .shrBorrow he₀ he₁ hge hss
  case mutLoan =>
      intros; rename_i he₀ he₁ hle _ ih hm Α''
      exact .mutLoan he₀ he₁ hle (ih hm Α'')
  case shrLoan =>
      intros; rename_i he₀ he₁ hle _ ih hm Α''
      exact .shrLoan he₀ he₁ hle (ih hm _)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf ihp _ hm Α''
      exact .resBorrow he₀ he₁ hα hβ (ihp hm _) hf
  case resBorrowActivate =>
      intros; rename_i hne _ hm _
      exact absurd hm hne
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf hm Α''
      exact .resLoan he₀ he₁ hα hβ hp (ihc hm _) (ihf hm Α'')
  case resLoanActivate =>
      intros; rename_i hne _ _ _ _ hm _
      exact absurd hm hne
  case resLoanDeadRight =>
      intros; rename_i hne _ _ _ hm _
      exact absurd hm hne
  case shrLoanSubsumed =>
      intros; rename_i hne _ _ _ _ hm _
      exact absurd hm hne
  case box =>
      intros; rename_i he₀ he₁ _ ih hm Α''
      exact .box he₀ he₁ (ih hm Α'')
  case tuple =>
      intros; rename_i he₀ he₁ hlen _ ih hm Α''
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi hm Α'')
  case bot =>
      intros; rename_i he₀ he₁ _ hcompat hbot _ hm Α''
      obtain ⟨τ'', hτ⟩ := hbot hm
      exact .botOld he₀ he₁ (.bot hτ) hcompat hbot
  case mutLoanDeadLeft =>
      intros; rename_i hne _ _ _ hm _
      exact absurd hm hne
  case shrLoanDeadLeft =>
      intros; rename_i hne _ _ _ hm _
      exact absurd hm hne
  case mutLoanRightForget =>
      intros; rename_i hne _ _ _ _ hm _
      exact absurd hm hne
  case mutLoanRight =>
      intros; rename_i he₀ he₁ _ ih hm Α''
      exact .mutLoanRightOld he₀ he₁ (ih hm Α'')
  case shrLoanRight =>
      intros; rename_i he₀ he₁ _ ih hm Α''
      exact .shrLoanRightOld he₀ he₁ (ih hm _)
  case mutBorrowDeadRight =>
      intros; rename_i hne _ _ _ _ _ hm _
      exact absurd hm hne
  case shrBorrowDeadRight =>
      intros; rename_i hne _ _ _ _ hm _
      exact absurd hm hne
  case adt =>
      intros; rename_i he₀ he₁ hd hlenα hlft hlenτ hargs _ _ _
      exact .adtOld he₀ he₁ hd hlenα hlft hlenτ hargs
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hargs hlenυ _ ihυ hm Α''
      exact .cons he₀ he₁ hlenτ hargs hlenυ (fun k hk => ihυ k hk hm Α'')
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ harity hex hm Α''
      exact .consAdtOld he₀ he₁ hd hlenα hlenτ hargs hn hfields hlenυ
        (fun k hk => ihυ k hk hm Α'') harity hex
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ harity hex hm Α''
      exact .adtStructOld he₀ he₁ hd hlenα hone hlenτ hargs hfields hlenυ
        (fun k hk => ihυ k hk hm Α'') harity hex
  case fnPtr =>
      intros
      rename_i hγ hΓfb he₀ he₁ hlen hfr hC' hΓ' hδ hΓ''' hιlen hιlive hC hsat hs h _ _ _ _
      exact .fnPtrOld hγ hΓfb he₀ he₁ hlen hfr hC' hΓ' hδ hΓ''' hιlen hιlive hC hsat hs h
  case symbolicElim =>
      intros; rename_i hne hm _
      exact absurd hm hne
  case symbolicSubtype =>
      intros; rename_i hne _ _ hm _
      exact absurd hm hne
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hm Α''
      exact .ifThenElse he₀ he₁ (ih₀ hm Α'') (ih₁ hm Α'')
  case sharedShrLoanLeft =>
      intros; rename_i hsh _ _ _ _ hm _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedBot =>
      intros; rename_i hsh _ _ _ hm _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutBorrowDeadRight =>
      intros; rename_i hsh _ _ _ _ hm _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedShrBorrowDeadRight =>
      intros; rename_i hsh _ _ _ _ hm _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
      intros; rename_i hsh _ _ _ _ hm _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoan =>
      intros; rename_i hsh _ _ _ _ _ _ _ _ _ hm _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
      intros; rename_i hsh _ _ _ _ _ hm _
      exact absurd (hsh.symm.trans hm) (by decide)
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hlenτ harity hτs hV hV' hnone hlenυ _ hσ hlen
        hcomp
        ih hm Α''
      exact .variants he₀ he₁ hT hlenτ harity hτs hV hV' hnone hlenυ
        (fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk' hm Α'') hσ hlen hcomp
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hV hn hnone hm Α''
      exact .consVariants he₀ he₁ hT hV hn hnone
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hV hlenτ hτs hn hnone hlenυ _ ih hm Α''
      exact .variantsCons he₀ he₁ hT hV hlenτ hτs hn hnone hlenυ (fun k hk => ih k hk hm Α'')
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hα hlenτ harity hτs hV hex hσ hlen _ ih hm Α''
      exact .variantsAdt he₀ he₁ hT hα hlenτ harity hτs hV hex hσ hlen
        (fun n υs h k hk hk' => ih n υs h k hk hk' hm Α'')
  case fVariants => intros; trivial

/-- **Retargeting the enclosing shared-loan set** of a regular subtyping derivation. -/
theorem Subtype.change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁)
    (hΑ : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β) :
    Subtype D Δ Γ Α' v₀ v₁ :=
  SubtypeM.change_alpha h hΑ

/-- After killing `α`, every member of a filter below `α` is dead, so a
    derivation at that filter is one at `∅`. -/
theorem Subtype.kill_filterLe {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {α : Option Lifetime} {Α : LftSet} {v₀ v₁ : Ty}
    (hle : ∀ {β}, LftLe Γ₀ β α → LftLe Γ β α)
    (h : Subtype D Δ (Γ.killOpt α) (LftSet.filterLe Γ₀ α Α) v₀ v₁) :
    Subtype D Δ (Γ.killOpt α) ∅ v₀ v₁ :=
  h.change_alpha fun _ hβ => Or.inr (LftDead.of_le_kill
    ((hle (LftSet.le_of_mem_filterLe hβ)).kill_mono α))

/-- Opening a binder preserves weakening, for lifetimes fresh in the weaker
    context. -/
theorem Ctx.Le.extend {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ') {βs : List Lifetime}
    (hfresh : ∀ β ∈ βs, β ∉ Γ.live) (C : List LftOptConstraint) :
    Ctx.Le (Γ.extend βs C) (Γ'.extend βs C) :=
  LftCtx.extend_le h.1 h.2 hfresh

/-! ### The `fnptr` mode -/

@[simp] theorem SubtypeMode.share_fnptr : SubtypeMode.share .fnptr = .fnptr := rfl

@[simp] theorem TypeDecl.adtMode_fnptr (T_d : TypeDecl) (j : Nat) :
    T_d.adtMode j .fnptr = .fnptr := by
  unfold TypeDecl.adtMode
  split
  · rfl
  · rfl

/-- The order of the subtyping modes, `fnptr ≤ regular ≤ shared`: a derivation in a mode
    is one in every larger mode (`SubtypeM.mode_mono`). Proof-only. -/
def SubtypeMode.Le : SubtypeMode → SubtypeMode → Prop
  | .fnptr, _ => True
  | .regular, .regular => True
  | .regular, .shared => True
  | .shared, .shared => True
  | .regular, .fnptr => False
  | .shared, .fnptr => False
  | .shared, .regular => False

theorem SubtypeMode.Le.share : {m₀ m : SubtypeMode} → m₀.Le m → m₀.share.Le m.share
  | .fnptr, _, _ => trivial
  | .regular, .regular, _ => trivial
  | .regular, .shared, _ => trivial
  | .shared, .shared, _ => trivial

theorem SubtypeMode.Le.adtMode (T_d : TypeDecl) (j : Nat) {m₀ m : SubtypeMode}
    (h : m₀.Le m) : (T_d.adtMode j m₀).Le (T_d.adtMode j m) := by
  unfold TypeDecl.adtMode
  by_cases hc : T_d.varIsCall j = true
  · rw [ite_eq_left hc, ite_eq_left hc]; trivial
  · rw [ite_eq_right hc, ite_eq_right hc]; exact h

theorem SubtypeMode.Le.ne_fnptr : {m₀ m : SubtypeMode} → m₀.Le m → m₀ ≠ .fnptr → m ≠ .fnptr
  | .fnptr, _, _, h => absurd rfl h
  | .regular, .regular, _, _ => nofun
  | .regular, .shared, _, _ => nofun
  | .shared, .shared, _, _ => nofun

theorem SubtypeMode.Le.eq_fnptr : {m₀ m : SubtypeMode} → m₀.Le m → m = .fnptr → m₀ = .fnptr
  | .fnptr, _, _, _ => rfl
  | .regular, .regular, _, h => nomatch h
  | .regular, .shared, _, h => nomatch h
  | .shared, .shared, _, h => nomatch h

theorem SubtypeMode.Le.eq_shared : {m₀ m : SubtypeMode} → m₀.Le m → m₀ = .shared → m = .shared
  | .shared, .shared, _, _ => rfl

/-- **Mode monotonicity**, in particular `fnptr ⊆ m` and `regular ⊆ shared`: the larger
    modes only allow more rules and relax Subtype-Bot, and the modes of the premises grow
    with the mode of the conclusion. -/
theorem subtypeBlock_mode_mono {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {Α : LftSet} {m₀ : SubtypeMode} {τ τ' : Ty}
      (h : SubtypeM D Δ Γ Α m₀ τ τ'),
      (fun Γ Α m₀ τ τ' _ => ∀ m, m₀.Le m → SubtypeM D Δ Γ Α m τ τ') Γ Α m₀ τ τ' h) := by
  refine @SubtypeM.recAll D Δ
      (fun Γ Α m₀ τ τ' _ => ∀ m, m₀.Le m → SubtypeM D Δ Γ Α m τ τ')
      (fun Γ m₀ p τ τ' _ => ∀ m, m₀.Le m → SubtypeMV D Δ Γ m p τ τ')
      (fun _ _ _ _ _ => True)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants
  case refl => intros; rename_i he _ _; exact .reflOld he
  case transRule =>
      intros; rename_i ih₀ ih₁ m hm
      exact SubtypeM.trans (ih₀ m hm) (ih₁ m hm)
  case literalValue => intros; rename_i he₀ he₁ _ _; exact .literalValue he₀ he₁
  case mutBorrow =>
      intros; rename_i he₀ he₁ hge _ _ ihp ihc m hm
      exact .mutBorrow he₀ he₁ hge (ihp m hm) (ihc m hm)
  case shrBorrow =>
      intros; rename_i he₀ he₁ hge _ ih m hm
      exact .shrBorrow he₀ he₁ hge (ih m.share hm.share)
  case mutLoan =>
      intros; rename_i he₀ he₁ hle _ ih m hm
      exact .mutLoan he₀ he₁ hle (ih m hm)
  case shrLoan =>
      intros; rename_i he₀ he₁ hle _ ih m hm
      exact .shrLoanOld he₀ he₁ hle (ih m hm)
  case resBorrow =>
      intros; rename_i he₀ he₁ h₁ h₂ _ _ ihp ihf m hm
      exact .resBorrow he₀ he₁ h₁ h₂ (ihp m hm) (ihf m hm)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hne hd m hm
      exact .resBorrowActivate he₀ he₁ (hm.ne_fnptr hne) hd
  case resBorrowRight => intros; rename_i he₀ he₁ _ _; exact .resBorrowRight he₀ he₁
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf m hm
      exact .resLoan he₀ he₁ hα hβ (ihp m hm) (ihc m hm) (ihf m hm)
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hne hd hc hf _ m hm
      exact .resLoanActivate he₀ he₁ (hm.ne_fnptr hne) hd hc hf
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hne hd hpc hcf m hm
      exact .resLoanDeadRight he₀ he₁ (hm.ne_fnptr hne) hd hpc hcf
  case shrLoanSubsumed =>
      intros; rename_i he₀ he₁ hne hmem hle _ ih m hm
      exact .shrLoanSubsumedOld he₀ he₁ (hm.ne_fnptr hne) hmem hle (ih m hm)
  case box =>
      intros; rename_i he₀ he₁ _ ih m hm
      exact .box he₀ he₁ (ih m hm)
  case tuple =>
      intros; rename_i he₀ he₁ hlen _ ih m hm
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi m hm)
  case bot =>
      intros; rename_i he₀ he₁ hf hc hbot _ m hm
      exact .botOld he₀ he₁ hf hc (fun he => hbot (hm.eq_fnptr he))
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hne hd _ ih m hm
      exact .mutLoanDeadLeftOld he₀ he₁ (hm.ne_fnptr hne) hd (ih m hm)
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ hne hd _ ih m hm
      exact .shrLoanDeadLeftOld he₀ he₁ (hm.ne_fnptr hne) hd (ih m hm)
  case mutLoanRightForget =>
      intros; rename_i he₀ he₁ hne _ hf ih _ m hm
      exact .mutLoanRightForgetOld he₀ he₁ (hm.ne_fnptr hne) (ih m hm) hf
  case mutLoanRight =>
      intros; rename_i he₀ he₁ _ ih m hm
      exact .mutLoanRightOld he₀ he₁ (ih m hm)
  case shrLoanRight =>
      intros; rename_i he₀ he₁ _ ih m hm
      exact .shrLoanRightOld he₀ he₁ (ih m hm)
  case mutBorrowDeadRight =>
      intros; rename_i he₀ he₁ hne hd hf hpc hc _ m hm
      exact .mutBorrowDeadRightOld he₀ he₁ (hm.ne_fnptr hne) hd hf hpc hc
  case shrBorrowDeadRight =>
      intros; rename_i he₀ he₁ hne hd hf hc _ m hm
      exact .shrBorrowDeadRightOld he₀ he₁ (hm.ne_fnptr hne) hd hf hc
  case adt =>
      intro _ _ _ _ _ _ T_d _ _ _ _ he₀ he₁ hd hlenα hlft hlenτ _ ih m hm
      exact .adtOld he₀ he₁ hd hlenα hlft hlenτ
        (fun j hj => ih j hj (T_d.adtMode j m) (hm.adtMode T_d j))
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hargs hlenυ _ ih m hm
      exact .cons he₀ he₁ hlenτ hargs hlenυ (fun k hk => ih k hk m hm)
  case consAdt =>
      intros; rename_i he₀ he₁ hd hα hlenτ hargs hn hf hlenυ _ ih harity hex m hm
      exact .consAdtOld he₀ he₁ hd hα hlenτ hargs hn hf hlenυ (fun k hk => ih k hk m hm) harity hex
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hα hone hlenτ hargs hf hlenυ _ ih harity hex m hm
      exact .adtStructOld he₀ he₁ hd hα hone hlenτ hargs hf hlenυ (fun k hk => ih k hk m hm) harity hex
  case fnPtr =>
      intros
      rename_i hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat hargs hret _ _ _ _
      exact .fnPtrOld hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat hargs hret
  case symbolicElim =>
      intros; rename_i he₀ he₁ hne m hm
      exact .symbolicElim he₀ he₁ (hm.ne_fnptr hne)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hne _ ih m hm
      exact .symbolicSubtype he₀ he₁ (hm.ne_fnptr hne) (ih m hm)
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ m hm
      exact .ifThenElse he₀ he₁ (ih₀ m hm) (ih₁ m hm)
  case sharedShrLoanLeft =>
      intros; rename_i hsh he₀ he₁ h _ m hm
      exact .sharedShrLoanLeftOld (hm.eq_shared hsh) he₀ he₁ h
  case sharedBot =>
      intros; rename_i hsh he₀ he₁ hc m hm
      exact .sharedBotOld (hm.eq_shared hsh) he₀ he₁ hc
  case sharedMutBorrowDeadRight =>
      intros; rename_i hsh he₀ he₁ hd hc m hm
      exact .sharedMutBorrowDeadRightOld (hm.eq_shared hsh) he₀ he₁ hd hc
  case sharedShrBorrowDeadRight =>
      intros; rename_i hsh he₀ he₁ hd hc m hm
      exact .sharedShrBorrowDeadRightOld (hm.eq_shared hsh) he₀ he₁ hd hc
  case sharedMutLoanRight =>
      intros; rename_i hsh he₀ he₁ h _ m hm
      exact .sharedMutLoanRightOld (hm.eq_shared hsh) he₀ he₁ h
  case sharedResLoan =>
      intros; rename_i hsh he₀ he₁ hα hβ hp hc hf _ _ m hm
      exact .sharedResLoan (hm.eq_shared hsh) he₀ he₁ hα hβ hp hc hf
  case sharedResLoanActivate =>
      intros; rename_i hsh he₀ he₁ hd hpc hcf m hm
      exact .sharedResLoanActivate (hm.eq_shared hsh) he₀ he₁ hd hpc hcf
  case covariant => intros; rename_i ih m hm; exact .covariant (ih m hm)
  case contravariant => intros; rename_i ih m hm; exact .contravariant (ih m hm)
  case invariant => intros; rename_i ih ih' m hm; exact .invariant (ih m hm) (ih' m hm)
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hlenτ harity hτs hV hV' hnone hlenυ _ hσ hlen
        hcomp
        ih m hm
      exact .variants he₀ he₁ hT hlenτ harity hτs hV hV' hnone hlenυ
        (fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk' m hm) hσ hlen hcomp
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hV hn hnone m hm
      exact .consVariants he₀ he₁ hT hV hn hnone
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hV hlenτ hτs hn hnone hlenυ _ ih m hm
      exact .variantsCons he₀ he₁ hT hV hlenτ hτs hn hnone hlenυ (fun k hk => ih k hk m hm)
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hα hlenτ harity hτs hV hex hσ hlen _ ih m hm
      exact .variantsAdt he₀ he₁ hT hα hlenτ harity hτs hV hex hσ hlen
        (fun n υs h k hk hk' => ih n υs h k hk hk' m hm)
  case fVariants => intros; trivial

/-- A derivation in a mode is one in every larger mode. -/
theorem SubtypeM.mode_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m₀ m : SubtypeMode} {τ τ' : Ty} (h : SubtypeM D Δ Γ Α m₀ τ τ') (hm : m₀.Le m) :
    SubtypeM D Δ Γ Α m τ τ' :=
  subtypeBlock_mode_mono h m hm

/-- A derivation in the `fnptr` mode is one in every mode. -/
theorem SubtypeM.fnptr_toMode {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Ty} (h : SubtypeM D Δ Γ Α .fnptr τ τ') (m : SubtypeMode) :
    SubtypeM D Δ Γ Α m τ τ' :=
  h.mode_mono trivial

/-- A derivation in the `fnptr` mode is a regular one. -/
theorem SubtypeM.fnptr_toRegular {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Ty} (h : SubtypeM D Δ Γ Α .fnptr τ τ') : Subtype D Δ Γ Α τ τ' :=
  h.fnptr_toMode .regular

/-- A derivation in the `fnptr` mode is a shared one. -/
theorem SubtypeM.fnptr_toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Ty} (h : SubtypeM D Δ Γ ∅ .fnptr τ τ') : SharedSubtype D Δ Γ τ τ' :=
  h.fnptr_toMode .shared

end BorrowCheck.BC

end
