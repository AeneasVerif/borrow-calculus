module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.BC.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Shapes
public import BorrowCheck.BC.Proofs.SubtypingRec
public import BorrowCheck.Tactics.Termination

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
theorem LftComp.refl_self {Γ : LftCtx} {p : Variance} {α : Option LftVar} :
    LftComp Γ p α α := by
  cases p
  · exact LftLe.refl rfl
  · exact LftLe.refl rfl
  · exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩

/-- Variance-indexed lifetime comparison is transitive at every variance. -/
theorem LftComp.trans {Γ : LftCtx} {p : Variance} {α β γ : Option LftVar}
    (h₀ : LftComp Γ p α β) (h₁ : LftComp Γ p β γ) : LftComp Γ p α γ := by
  cases p with
  | covariant => exact LftLe.trans h₁ h₀
  | contravariant => exact LftLe.trans h₀ h₁
  | invariant => exact ⟨LftLe.trans h₀.1 h₁.1, LftLe.trans h₁.2 h₀.2⟩

/-- A variance-indexed comparison follows from having subtyping both ways. -/
theorem SubtypeV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : Subtype D Δ Γ ∅ τ τ') (h' : Subtype D Δ Γ ∅ τ' τ) :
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
    (resLoan : ∀ α τ_p τ_c β τ_f,
      motive τ_p → motive τ_c → motive τ_f → motive (.resLoan α τ_p τ_c β τ_f))
    (resBorrow : ∀ α τ_p β τ_f,
      motive τ_p → motive τ_f → motive (.resBorrow α τ_p β τ_f))
    (box : ∀ τ, motive τ → motive (.box τ))
    (adt : ∀ T αs τs, (∀ τ ∈ τs, motive τ) → motive (.adt T αs τs))
    (cons : ∀ T n τs υs, (∀ τ ∈ τs, motive τ) → (∀ υ ∈ υs, motive υ) →
      motive (.cons T n τs υs))
    (bot : ∀ τ, motive τ → motive (.bot τ))
    (fnPtr : ∀ n C τs τ, (∀ τ' ∈ τs, motive τ') → motive τ → motive (.fnPtr n C τs τ))
    (symbolic : ∀ s l, motive (.symbolic s l))
    (ifThenElse : ∀ s τ₀ τ₁,
      motive τ₀ → motive τ₁ → motive (.ifThenElse s τ₀ τ₁)) :
    ∀ τ, motive τ :=
  Value.rec
    (motive_2 := fun τs => ∀ τ ∈ τs, motive τ)
    lit var tuple mutBorrow shrBorrow mutLoan shrLoan resBorrow resLoan box
    (fun T αs τs ih => adt T αs τs ih)
    (fun T n τs υs ihτ ihυ => cons T n τs υs ihτ ihυ)
    bot (fun n C τs τ ihs ih => fnPtr n C τs τ ihs ih) symbolic ifThenElse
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

/-! ### Reflexivity

`Subtype` has no reflexivity *rule*: the only reflexive axioms are
`Subtype-Literal` and `Subtype-Var`, at the leaves. General reflexivity is
recovered here as a theorem, by induction on the type, so the 'refl' spelling
stays available to every downstream proof.

Confining reflexivity to the leaves is what makes derivation *size* a usable
measure. A general reflexivity axiom would derive `τ ≤ τ` in one step however
large `τ` is, so two derivations differing only in the types stored inside a
`⊥` could have wildly different sizes. With the axioms at the leaves, any such
pair is structurally identical node for node — `Subtype-Bot` never inspects the
stored type beyond `Compat`, which is shape-based. -/

/-- Reflexivity of the variance-indexed judgement, given the underlying one. -/
private theorem SubtypeV.of_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {v : Value} (h : Subtype D Δ Γ ∅ v v) :
    SubtypeV D Δ Γ q v v := by
  cases q with
  | covariant => exact .covariant h
  | contravariant => exact .contravariant h
  | invariant => exact .invariant h h

/-- Lifetime comparison is reflexive at every variance. -/
theorem LftComp.refl' (Γ : LftCtx) (q : Variance) (a : Option LftVar) :
    LftComp Γ q a a := by
  cases q with
  | covariant => exact LftLe.refl rfl
  | contravariant => exact LftLe.refl rfl
  | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩

/-- **Subtyping is reflexive.**  `Subtype-Refl` is a rule of the judgement, so
    there is nothing to prove; the leaf-by-leaf expansion lives in
    `SubtypeH.reflH`, where the derivation's *size* matters. -/
theorem Subtype.refl' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} :
    ∀ v : Value, Subtype D Δ Γ Α v v :=
  fun _ => .refl rfl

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
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hτ : τs.map Value.shape = τs'.map Value.shape) :
    ∀ τ : Value,
      (τ.substDecl T_d αs τs).shape = (τ.substDecl T_d αs' τs').shape := by
  intro τ
  revert hτ
  suffices H : ∀ (τ : Value) (αs αs' : List (Option LftVar)) (τs τs' : List Value),
      τs.map Value.shape = τs'.map Value.shape →
      (τ.substDecl T_d αs τs).shape = (τ.substDecl T_d αs' τs').shape from
    H τ αs αs' τs τs'
  have hmap : ∀ vs : List Value, (∀ v ∈ vs, ∀ (αs αs' : List (Option LftVar))
        (τs τs' : List Value), τs.map Value.shape = τs'.map Value.shape →
        (v.substDecl T_d αs τs).shape = (v.substDecl T_d αs' τs').shape) →
      ∀ (αs αs' : List (Option LftVar)) (τs τs' : List Value),
        τs.map Value.shape = τs'.map Value.shape →
        (vs.map (Value.substDecl T_d αs τs)).map Value.shape
          = (vs.map (Value.substDecl T_d αs' τs')).map Value.shape := by
    intro vs ih αs αs' τs τs' hτ
    induction vs with
    | nil => rfl
    | cons v vs ihTail =>
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨ih v (by simp) αs αs' τs τs' hτ,
          ihTail (fun w hw => ih w (by simp [hw]))⟩
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit => intro _ _ _ _ _ _; simp only [Value.substDecl]
  case cVar =>
      intro a αs αs' τs τs' hτ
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
      intro vs ih αs αs' τs τs' hτ
      simp only [Value.substDecl, Value.shape, Shape.tuple.injEq]
      exact hmap vs ih αs αs' τs τs' hτ
  case cResLoan =>
      intro _ _ _ _ _ _ ihc _ αs αs' τs τs' hτ
      simpa only [Value.substDecl, Value.shape] using ihc αs αs' τs τs' hτ
  case cResBorrow =>
      intro _ _ _ _ ihp ihf αs αs' τs τs' hτ
      simp only [Value.substDecl, Value.shape, Shape.mutBorrow.injEq]
      exact ⟨ihf αs αs' τs τs' hτ, ihp αs αs' τs τs' hτ⟩
  case cMutBorrow =>
      intro _ _ _ ihp ihc αs αs' τs τs' hτ
      simp only [Value.substDecl, Value.shape, Shape.mutBorrow.injEq]
      exact ⟨ihp αs αs' τs τs' hτ, ihc αs αs' τs τs' hτ⟩
  case cShrBorrow =>
      intro _ _ ih αs αs' τs τs' hτ
      simp only [Value.substDecl, Value.shape, Shape.shrBorrow.injEq]
      exact ih αs αs' τs τs' hτ
  case cMutLoan =>
      intro _ _ ih αs αs' τs τs' hτ
      simpa only [Value.substDecl, Value.shape] using ih αs αs' τs τs' hτ
  case cShrLoan =>
      intro _ _ ih αs αs' τs τs' hτ
      simpa only [Value.substDecl, Value.shape] using ih αs αs' τs τs' hτ
  case cBox =>
      intro _ ih αs αs' τs τs' hτ
      simp only [Value.substDecl, Value.shape, Shape.box.injEq]
      exact ih αs αs' τs τs' hτ
  case cAdt =>
      intro _ _ vs ih αs αs' τs τs' hτ
      simp only [Value.substDecl, Value.shape, Shape.adt.injEq, true_and]
      exact hmap vs ih αs αs' τs τs' hτ
  case cCons =>
      intro _ _ vs ws ihτ _ αs αs' τs τs' hτ
      simp only [Value.substDecl, Value.shape, Shape.adt.injEq, true_and]
      exact hmap vs ihτ αs αs' τs τs' hτ
  case cBot =>
      intro _ ih αs αs' τs τs' hτ
      simpa only [Value.substDecl, Value.shape] using ih αs αs' τs τs' hτ
  case cFnPtr =>
      intro _ _ vs _ ihs ih αs αs' τs τs' hτ
      have hτ' : (τs.map (Value.shiftLft 0)).map Value.shape =
          (τs'.map (Value.shiftLft 0)).map Value.shape := by
        simpa only [List.map_map, Function.comp_def, Value.shape_shiftLft] using hτ
      simp only [Value.substDecl, Value.shape, Shape.fnPtr.injEq]
      exact ⟨hmap vs ihs _ _ _ _ hτ', ih _ _ _ _ hτ'⟩
  case cSymbolic => intro _ _ _ _ _ _ _; simp only [Value.substDecl]
  case cIfThenElse =>
      intro _ _ _ ih₀ _ αs αs' τs τs' hτ
      simpa only [Value.substDecl, Value.shape] using ih₀ αs αs' τs τs' hτ

/-- `TypeDecl.fieldTypes` is defined independently of the instantiation arguments, and the
    resulting field types have argument-independent shapes (see `Value.shape_substDecl`). -/
theorem TypeDecl.fieldTypes_shape {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option LftVar)} {τs τs' τf : List Value}
    (hτ : τs.map Value.shape = τs'.map Value.shape)
    (h : T_d.fieldTypes n αs' τs' = τf) :
    (T_d.fieldTypes n αs τs).map Value.shape = τf.map Value.shape := by
  subst h
  simp only [TypeDecl.fieldTypes, List.map_map]
  apply List.map_congr_left
  intro τ _
  exact Value.shape_substDecl hτ τ

/-- The ADT identity of a value, seen through ordinary loan wrappers, the
future field of reserved loans, and the first branch of conditionals: the type name
together with the lifetime- and type-argument arities. Constructors obtain their
lifetime arity from the declaration context, since it is not stored in their syntax.

`Subtype-Trans` lets an ADT-to-ADT comparison run through an arbitrary
intermediate value, so the arities cannot be read off a single rule.
This is the invariant that survives the whole derivation instead: whenever the
*target* of a subtyping step has an ADT identity, so does its source, and they
agree (`Subtype.adtArity_target`). -/
def Value.adtArity (D : DeclCtx) : Value → Option (String × Nat × Nat)
  | .adt T αs τs => some (T, αs.length, τs.length)
  | .cons T _ τs _ => (D.types T).map fun T_d => (T, T_d.lifetimes.length, τs.length)
  | .mutLoan _ τ => τ.adtArity D
  | .shrLoan _ τ => τ.adtArity D
  | .resLoan _ _ _ _ τ_f => τ_f.adtArity D
  | .ifThenElse _ τ₀ _ => τ₀.adtArity D
  | _ => none

/-- The ADT identity of the target of a subtyping step is inherited by its
source. Every rule either keeps both sides' identities equal, or gives the
target no identity at all — no rule can *create* one, which is what makes the
`Subtype-Trans` case go through. -/
private theorem Subtype.adtArity_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁) {x : String × Nat × Nat}
    (hx : v₁.adtArity D = some x) : v₀.adtArity D = some x := by
  refine Subtype.recSub
    (motive_1 := fun _ _ v₀ v₁ _ =>
      ∀ x, v₁.adtArity D = some x → v₀.adtArity D = some x)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h x hx
  case literalValue =>
      intro Γ Α v₀ v₁ lit he₀ he₁ x hx
      subst v₁
      cases lit with
      | bool b => simp [Literal.Val.toType, Literal.Val.ty, Value.adtArity] at hx
      | u32 n => simp [Literal.Val.toType, Literal.Val.ty, Value.adtArity] at hx
      | i32 n => simp [Literal.Val.toType, Literal.Val.ty, Value.adtArity] at hx
  case symbolicElim =>
      intros
      subst_vars
      simp [Value.adtArity] at *
  case symbolicSubtype =>
      intros
      subst_vars
      simp [Value.adtArity] at *
  case ifThenElse =>
      intros
      rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ x hx
      subst he₀
      subst he₁
      exact ih₀ x hx
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intro _ _ _ _ he₀
      subst he₀
      exact fun _ hx => hx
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
      simp [Value.adtArity] at hx
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ x hx
      subst he₀
      subst he₁
      exact hx
  case resBorrowActivate =>
      intros
      rename_i he₁ _ x hx
      subst he₁
      simp [Value.adtArity] at hx
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ _ x hx
      subst he₀
      subst he₁
      exact hx
  case resBorrowRight =>
      intros
      rename_i he₁ x hx
      subst he₁
      simp [Value.adtArity] at hx
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁ x hx
      exact ih₀ x (ih₁ x hx)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ x hx
      subst he₁
      simp [Value.adtArity] at hx
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he₁ _ _ x hx
      subst he₁
      simp [Value.adtArity] at hx
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Value.adtArity] at hx ⊢
      exact ih x hx
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Value.adtArity] at hx ⊢
      exact ih x hx
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Value.adtArity]
      exact ih x hx
  case box =>
      intro _ _ _ _ _ _ _ he₁ _ _ x hx
      subst he₁
      simp [Value.adtArity] at hx
  case tuple =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ x hx
      subst he₁
      simp [Value.adtArity] at hx
  case bot =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ x hx
      subst he₁
      simp [Value.adtArity] at hx
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Value.adtArity]
      exact ih x hx
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ _ ih x hx
      subst he₀; subst he₁
      simp only [Value.adtArity]
      exact ih x hx
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ _ ih _ x hx
      subst he₀; subst he₁
      simp only [Value.adtArity] at hx
      exact ih x hx
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih x hx
      subst he₀; subst he₁
      simp only [Value.adtArity] at hx
      exact ih x hx
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih x hx
      subst he₀; subst he₁
      simp only [Value.adtArity] at hx
      exact ih x hx
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hlenα _ hlenτ _ _ x hx
      subst he₀; subst he₁
      simp only [Value.adtArity] at hx ⊢
      rw [hlenα, hlenτ]
      exact hx
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ _ _ _ _ x hx
      subst he₀; subst he₁
      simpa only [Value.adtArity, hlenτ] using hx
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ _ _ _ _ _ _ x hx
      subst he₀; subst he₁
      unfold DeclCtx.HasTypeDecl at hd
      simpa only [Value.adtArity, hd, Option.map_some, hlenα, hlenτ] using hx
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα _ hlenτ _ _ _ _ _ x hx
      subst he₀; subst he₁
      unfold DeclCtx.HasTypeDecl at hd
      simpa only [Value.adtArity, hd, Option.map_some, hlenα, hlenτ] using hx
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ x hx
      subst he₁
      simp [Value.adtArity] at hx
  case covariant | contravariant | invariant => intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fResLoan | fResBorrow
    | fAdt | fCons | fStruct | fBot | fFnPtr =>
      intros; trivial

/-- Inverting an ADT-to-ADT subtyping step: the type name and both argument
    arities are preserved. With `Subtype-Trans` in the judgement the derivation
    may run through arbitrary intermediate values, so this reads the arities off
    the invariant of `Subtype.adtArity_target` instead of off a single rule.
    This is what lets a well-formedness proof transport the declared arity from
    the source of a subtyping step to its target. -/
theorem Subtype.adt_arity {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T T' : String} {αs αs' : List (Option LftVar)}
    {τs τs' : List Value}
    (h : Subtype D Δ Γ Α (.adt T αs τs) (.adt T' αs' τs')) :
    T = T' ∧ αs.length = αs'.length ∧ τs.length = τs'.length := by
  have hx := h.adtArity_target (x := (T', αs'.length, τs'.length))
    (by simp only [Value.adtArity])
  simp only [Value.adtArity, Option.some.injEq, Prod.mk.injEq] at hx
  exact ⟨hx.1, hx.2.1, hx.2.2⟩

private theorem SharedSubtype.adtArity_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) {x : String × Nat × Nat}
    (hx : v₁.adtArity D = some x) : v₀.adtArity D = some x := by
  revert x
  apply SharedSubtype.recShared (t := h)
    (motive_1 := fun _ v₀ v₁ _ =>
      ∀ x, v₁.adtArity D = some x → v₀.adtArity D = some x)
    (motive_2 := fun _ _ _ _ _ => True)
  case literalValue =>
    intro Γ v₀ v₁ lit he₀ he₁ x hx
    subst v₁
    cases lit with
    | bool b => simp [Literal.Val.toType, Literal.Val.ty, Value.adtArity] at hx
    | u32 n => simp [Literal.Val.toType, Literal.Val.ty, Value.adtArity] at hx
    | i32 n => simp [Literal.Val.toType, Literal.Val.ty, Value.adtArity] at hx
  case symbolicElim =>
    intros
    subst_vars
    simp [Value.adtArity] at *
  case symbolicSubtype =>
    intros
    subst_vars
    simp [Value.adtArity] at *
  case ifThenElse =>
    intros
    rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ x hx
    subst he₀
    subst he₁
    exact ih₀ x hx
  case resLoan =>
    intros
    rename_i he₀ he₁ _ _ _ _ _ _ ihf x hx
    subst he₀
    subst he₁
    exact ihf x hx
  case resBorrow =>
    intros
    rename_i he₁ _ _ _ _ _ _ x hx
    subst he₁
    simp [Value.adtArity] at hx
  case resLoanActivate =>
    intros
    rename_i he₀ he₁ _ _ _ x hx
    subst he₀
    subst he₁
    exact hx
  case resBorrowActivate =>
    intros
    rename_i he₁ _ x hx
    subst he₁
    simp [Value.adtArity] at hx
  case resLoanDeadRight =>
    intros
    rename_i he₀ he₁ _ _ _ x hx
    subst he₀
    subst he₁
    exact hx
  case resBorrowRight =>
    intros
    rename_i he₁ x hx
    subst he₁
    simp [Value.adtArity] at hx
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ x hx
    subst he₁
    simp [Value.adtArity] at hx
  case refl =>
    intro _ _ _ he x hx
    subst he
    exact hx
  case transRule =>
    intro _ _ _ _ _ _ ih₀ ih₁ x hx
    exact ih₀ x (ih₁ x hx)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ x hx
    subst he₁
    simp [Value.adtArity] at hx
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ he₁ _ _ _ x hx
    subst he₁
    simp [Value.adtArity] at hx
  case mutLoan =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ ih x hx
    subst he₀
    subst he₁
    exact ih x hx
  case shrLoan =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih x hx
    subst he₀
    subst he₁
    exact ih x hx
  case box =>
    intro _ _ _ _ _ _ he₁ _ _ x hx
    subst he₁
    simp [Value.adtArity] at hx
  case tuple =>
    intro _ _ _ _ _ _ he₁ _ _ _ x hx
    subst he₁
    simp [Value.adtArity] at hx
  case bot =>
    intro _ _ _ _ _ _ he₁ _ x hx
    subst he₁
    simp [Value.adtArity] at hx
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ ih x hx
    subst he₀
    subst he₁
    exact ih x hx
  case shrLoanLeft =>
    intro _ _ _ _ _ _ he₀ he₁ _ ih x hx
    subst he₀
    subst he₁
    exact ih x hx
  case mutLoanRight =>
    intro _ _ _ _ _ _ he₀ he₁ _ ih x hx
    subst he₀
    subst he₁
    exact ih x hx
  case shrLoanRight =>
    intro _ _ _ _ _ _ he₀ he₁ _ ih x hx
    subst he₀
    subst he₁
    exact ih x hx
  case adt =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ hlenα _ hlenτ _ _ x hx
    subst he₀
    subst he₁
    simpa only [Value.adtArity, hlenα, hlenτ] using hx
  case cons =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ _ _ _ _ x hx
    subst he₀
    subst he₁
    simpa only [Value.adtArity, hlenτ] using hx
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ _ _ _ _ _ _ x hx
    subst he₀
    subst he₁
    unfold DeclCtx.HasTypeDecl at hd
    simpa only [Value.adtArity, hd, Option.map_some, hlenα, hlenτ] using hx
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα _ hlenτ _ _ _ _ _ x hx
    subst he₀
    subst he₁
    unfold DeclCtx.HasTypeDecl at hd
    simpa only [Value.adtArity, hd, Option.map_some, hlenα, hlenτ] using hx
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- The `SharedSubtype` analogue of `Subtype.adt_arity`, including transitivity. -/
private theorem SharedSubtype.adt_arity {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T T' : String} {αs αs' : List (Option LftVar)}
    {τs τs' : List Value}
    (h : SharedSubtype D Δ Γ (.adt T αs τs) (.adt T' αs' τs')) :
    T = T' ∧ αs.length = αs'.length ∧ τs.length = τs'.length := by
  have hx := h.adtArity_target (x := (T', αs'.length, τs'.length)) rfl
  simpa only [Value.adtArity, Option.some.injEq, Prod.mk.injEq] using hx

/-- A constructor application whose recursive well-formedness holds folds into
    the ADT it belongs to. -/
private theorem Compat.consFoldRec {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {T_d : TypeDecl} {τs υs : List Value}
    (h : (Value.cons T n τs υs).WellFormedRec D Δ) (hd : D.HasTypeDecl T T_d) :
    Compat D (.cons T n τs υs) (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
  rw [Value.WellFormedRec.cons_iff] at h
  obtain ⟨-, ⟨T_d', hd', hlenτ, hn, hlen, hfields⟩, -⟩ := h
  have heq := hd.unique hd'
  subst T_d'
  refine Compat.consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl)
    hn rfl hlen.symm ?_
  intro k hk
  exact Compat.symm (hfields k (by omega) hk)

private def Value.outerWrappers : Value → Nat
  | .mutLoan _ τ => τ.outerWrappers + 1
  | .shrLoan _ τ => τ.outerWrappers + 1
  | .resLoan _ _ τ_c _ _ => τ_c.outerWrappers + 1
  | .resBorrow _ _ _ _ => 1
  | .bot τ => τ.outerWrappers + 1
  | .cons _ _ _ _ => 1
  | .symbolic _ _ => 1
  | .ifThenElse _ τ₀ _ => τ₀.outerWrappers + 1
  | _ => 0

private theorem Values.shape_getElem_sizeOf_lt (τs : List Value) (i : Nat)
    (hi : i < τs.length) :
    sizeOf τs[i].shape < 1 + sizeOf (τs.map Value.shape) := by
  have hmem : τs[i].shape ∈ τs.map Value.shape :=
    List.mem_map.mpr ⟨τs[i], List.getElem_mem hi, rfl⟩
  have h := List.sizeOf_lt_of_mem hmem
  omega

private theorem Literal.Ty.compat_shape {D : DeclCtx} (ty : Literal.Ty) :
    Compat D (.lit ty) (.lit ty.shape) := by
  cases ty with
  | bool => exact .refl rfl
  | u32 => exact .refl rfl
  | i32 => exact .refl rfl
  | val lit => exact .literalValue rfl rfl

/-- Values with the same shape are compatible, provided both are well formed.

Well-formedness is genuinely needed: `Value.shape` erases the constructor index and the
fields of a constructor application, so two constructor applications of the same ADT
always have the same shape even when their fields disagree. `Value.WellFormed` pins the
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
theorem Compat.ofShapeRec {D : DeclCtx} {Δ : TyVarCtx} : ∀ {v₀ v₁ : Value},
    v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ → v₀.shape = v₁.shape → Compat D v₀ v₁
  | .symbolic _ _, _, h₀, h₁, h =>
      Compat.symbolic rfl (Compat.ofShapeRec (by simp) h₁
        (by simpa only [Value.shape] using h))
  | .ifThenElse _ _ _, _, h₀, h₁, h => by
      have hw := Value.WellFormedRec.ifThenElse_iff.mp h₀
      have hc := Compat.ofShapeRec hw.2.1 h₁ (by simpa only [Value.shape] using h)
      exact Compat.ifThenElse rfl hc (hw.1.symm.trans hc)
  | _, .symbolic _ _, h₀, h₁, h =>
      Compat.symm (Compat.symbolic rfl (Compat.symm
        (Compat.ofShapeRec h₀ (by simp) (by simpa only [Value.shape] using h))))
  | _, .ifThenElse _ _ _, h₀, h₁, h => by
      have hw := Value.WellFormedRec.ifThenElse_iff.mp h₁
      have hc := Compat.ofShapeRec h₀ hw.2.1 (by simpa only [Value.shape] using h)
      exact Compat.symm (Compat.ifThenElse rfl hc.symm (hw.1.symm.trans hc.symm))
  -- A constructor application is folded into the ADT it belongs to. Both sides have
  -- the same shape as that ADT, so `h` is reused unchanged.
  | .cons _ _ _ _, _, h₀, h₁, h => by
      obtain ⟨T_d, hd, -⟩ := (Value.WellFormedRec.cons_iff.mp h₀).2.1
      exact Compat.trans (Compat.consFoldRec h₀ hd)
        (Compat.ofShapeRec (h₀.ofCons hd (by simp)) h₁ (by simpa only [Value.shape] using h))
  -- Outer loans and bottoms on the left.
  | .mutLoan _ _, _, h₀, h₁, h =>
      Compat.mutLoan rfl
        (Compat.ofShapeRec (Value.WellFormedRec.mutLoan_iff.mp h₀) h₁
          (by simpa only [Value.shape] using h))
  | .shrLoan _ _, _, h₀, h₁, h =>
      Compat.shrLoan rfl
        (Compat.ofShapeRec (Value.WellFormedRec.shrLoan_iff.mp h₀) h₁
          (by simpa only [Value.shape] using h))
  | .resLoan _ _ _ _ _, _, h₀, h₁, h =>
      Compat.resLoan rfl
        (Value.WellFormedRec.resLoan_iff.mp h₀).1
        ((Value.WellFormedRec.resLoan_iff.mp h₀).1.symm.trans
          (Value.WellFormedRec.resLoan_iff.mp h₀).2.1)
        (Compat.ofShapeRec (Value.WellFormedRec.resLoan_iff.mp h₀).2.2.2.1 h₁
          (by simpa only [Value.shape] using h))
  | .resBorrow _ τ_p β τ_f, _, h₀, h₁, h => by
      have hw := Value.WellFormedRec.resBorrow_iff.mp h₀
      have hmb : (Value.mutBorrow β τ_f τ_p).WellFormedRec D Δ :=
        Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩
      exact Compat.resBorrow rfl (Compat.ofShapeRec hmb h₁
        (by simpa only [Value.shape] using h))
  | .bot _, _, h₀, h₁, h =>
      Compat.bot rfl
        (Compat.ofShapeRec (Value.WellFormedRec.bot_iff.mp h₀) h₁
          (by simpa only [Value.shape] using h))
  -- The same on the right, through `Compat-Symm`.
  | _, .cons _ _ _ _, h₀, h₁, h => by
      obtain ⟨T_d, hd, -⟩ := (Value.WellFormedRec.cons_iff.mp h₁).2.1
      exact Compat.trans
        (Compat.ofShapeRec h₀ (h₁.ofCons hd (by simp)) (by simpa only [Value.shape] using h))
        (Compat.symm (Compat.consFoldRec h₁ hd))
  | _, .mutLoan _ _, h₀, h₁, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm
        (Compat.ofShapeRec h₀ (Value.WellFormedRec.mutLoan_iff.mp h₁)
          (by simpa only [Value.shape] using h))))
  | _, .shrLoan _ _, h₀, h₁, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm
        (Compat.ofShapeRec h₀ (Value.WellFormedRec.shrLoan_iff.mp h₁)
          (by simpa only [Value.shape] using h))))
  | _, .resLoan _ _ _ _ _, h₀, h₁, h =>
      Compat.symm (Compat.resLoan rfl
        (Value.WellFormedRec.resLoan_iff.mp h₁).1
        ((Value.WellFormedRec.resLoan_iff.mp h₁).1.symm.trans
          (Value.WellFormedRec.resLoan_iff.mp h₁).2.1) (Compat.symm
        (Compat.ofShapeRec h₀ (Value.WellFormedRec.resLoan_iff.mp h₁).2.2.2.1
          (by simpa only [Value.shape] using h))))
  | _, .resBorrow _ τ_p β τ_f, h₀, h₁, h => by
      have hw := Value.WellFormedRec.resBorrow_iff.mp h₁
      have hmb : (Value.mutBorrow β τ_f τ_p).WellFormedRec D Δ :=
        Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩
      exact Compat.symm (Compat.resBorrow rfl (Compat.symm (Compat.ofShapeRec h₀ hmb
        (by simpa only [Value.shape] using h))))
  | _, .bot _, h₀, h₁, h =>
      Compat.symm (Compat.bot rfl (Compat.symm
        (Compat.ofShapeRec h₀ (Value.WellFormedRec.bot_iff.mp h₁)
          (by simpa only [Value.shape] using h))))
  -- Head-normal values: the shape equality forces the same head constructor.
  | .lit l₀, .lit l₁, _, _, h => by
      simp only [Value.shape, Shape.lit.injEq] at h
      exact l₀.compat_shape.trans (h ▸ l₁.compat_shape.symm)
  | .var _, .var _, _, _, h => by
      simp only [Value.shape, Shape.var.injEq] at h; subst h; exact Compat.refl rfl
  | .tuple τs, .tuple τs', h₀, h₁, h => by
      simp only [Value.shape, Shape.tuple.injEq] at h
      have hlen : τs.length = τs'.length := by simpa using congrArg List.length h
      rw [Value.WellFormedRec.tuple_iff] at h₀ h₁
      refine Compat.tuple rfl rfl hlen (fun i hi => ?_)
      have hget := List.getElem_of_eq h (by simpa using hi)
      have hsz₀ := Values.shape_getElem_sizeOf_lt τs i hi
      have hsz₁ := Values.shape_getElem_sizeOf_lt τs' i (by omega)
      exact Compat.ofShapeRec (h₀ τs[i] (List.getElem_mem hi))
        (h₁ τs'[i] (List.getElem_mem (by omega)))
        (by simpa only [List.getElem_map] using hget)
  | .mutBorrow _ _ _, .mutBorrow _ _ _, h₀, h₁, h => by
      simp only [Value.shape, Shape.mutBorrow.injEq] at h
      rw [Value.WellFormedRec.mutBorrow_iff] at h₀ h₁
      exact Compat.mutBorrow rfl rfl
        (Compat.ofShapeRec h₀.2.1 h₁.2.1 h.1) (Compat.ofShapeRec h₀.2.2 h₁.2.2 h.2)
  | .shrBorrow _ _, .shrBorrow _ _, h₀, h₁, h => by
      simp only [Value.shape, Shape.shrBorrow.injEq] at h
      rw [Value.WellFormedRec.shrBorrow_iff] at h₀ h₁
      exact Compat.shrBorrow rfl rfl (Compat.ofShapeRec h₀ h₁ h)
  | .box _, .box _, h₀, h₁, h => by
      simp only [Value.shape, Shape.box.injEq] at h
      rw [Value.WellFormedRec.box_iff] at h₀ h₁
      exact Compat.box rfl rfl (Compat.ofShapeRec h₀ h₁ h)
  | .adt _ αs τs, .adt _ αs' τs', h₀, h₁, h => by
      simp only [Value.shape, Shape.adt.injEq] at h
      obtain ⟨hT, hτs⟩ := h
      subst hT
      have hlen : τs.length = τs'.length := by simpa using congrArg List.length hτs
      rw [Value.WellFormedRec.adt_iff] at h₀ h₁
      obtain ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩ := h₀
      obtain ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf'⟩ := h₁
      have heq : T_d = T_d' := hd.unique hd'
      subst T_d'
      refine Compat.adt rfl rfl ?_ hlen (fun j hj => ?_)
      · rw [← hlenα, ← hlenα']
      · have hget := List.getElem_of_eq hτs (by simpa using hj)
        have hsz₀ := Values.shape_getElem_sizeOf_lt τs j hj
        have hsz₁ := Values.shape_getElem_sizeOf_lt τs' j (by omega)
        exact Compat.ofShapeRec (hwf τs[j] (List.getElem_mem hj))
          (hwf' τs'[j] (List.getElem_mem (by omega)))
          (by simpa only [List.getElem_map] using hget)
  | .fnPtr _ _ τs τ, .fnPtr _ _ τs' τ', h₀, h₁, h => by
      simp only [Value.shape, Shape.fnPtr.injEq] at h
      obtain ⟨hτs, hτ⟩ := h
      have hlen : τs.length = τs'.length := by simpa using congrArg List.length hτs
      rw [Value.WellFormedRec.fnPtr_iff] at h₀ h₁
      refine Compat.fnPtr rfl rfl hlen (fun k hk => ?_) (Compat.ofShapeRec h₀.2 h₁.2 hτ)
      have hget := List.getElem_of_eq hτs (by simpa using hk)
      have hsz₀ := Values.shape_getElem_sizeOf_lt τs k hk
      have hsz₁ := Values.shape_getElem_sizeOf_lt τs' k (by omega)
      exact Compat.ofShapeRec (h₀.1 τs[k] (List.getElem_mem hk))
        (h₁.1 τs'[k] (List.getElem_mem (by omega)))
        (by simpa only [List.getElem_map] using hget)
  -- Mismatched head constructors are ruled out by the shape equality.
  | .lit _, .var _, _, _, h => by simp [Value.shape] at h
  | .fnPtr _ _ _ _, .lit _, _, _, h => by simp [Value.shape] at h
  | .lit _, .fnPtr _ _ _ _, _, _, h => by simp [Value.shape] at h
  | .fnPtr _ _ _ _, .var _, _, _, h => by simp [Value.shape] at h
  | .var _, .fnPtr _ _ _ _, _, _, h => by simp [Value.shape] at h
  | .fnPtr _ _ _ _, .tuple _, _, _, h => by simp [Value.shape] at h
  | .tuple _, .fnPtr _ _ _ _, _, _, h => by simp [Value.shape] at h
  | .fnPtr _ _ _ _, .mutBorrow _ _ _, _, _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .fnPtr _ _ _ _, _, _, h => by simp [Value.shape] at h
  | .fnPtr _ _ _ _, .shrBorrow _ _, _, _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .fnPtr _ _ _ _, _, _, h => by simp [Value.shape] at h
  | .fnPtr _ _ _ _, .box _, _, _, h => by simp [Value.shape] at h
  | .box _, .fnPtr _ _ _ _, _, _, h => by simp [Value.shape] at h
  | .fnPtr _ _ _ _, .adt _ _ _, _, _, h => by simp [Value.shape] at h
  | .adt _ _ _, .fnPtr _ _ _ _, _, _, h => by simp [Value.shape] at h
  | .lit _, .tuple _, _, _, h => by simp [Value.shape] at h
  | .lit _, .mutBorrow _ _ _, _, _, h => by simp [Value.shape] at h
  | .lit _, .shrBorrow _ _, _, _, h => by simp [Value.shape] at h
  | .lit _, .box _, _, _, h => by simp [Value.shape] at h
  | .lit _, .adt _ _ _, _, _, h => by simp [Value.shape] at h
  | .var _, .lit _, _, _, h => by simp [Value.shape] at h
  | .var _, .tuple _, _, _, h => by simp [Value.shape] at h
  | .var _, .mutBorrow _ _ _, _, _, h => by simp [Value.shape] at h
  | .var _, .shrBorrow _ _, _, _, h => by simp [Value.shape] at h
  | .var _, .box _, _, _, h => by simp [Value.shape] at h
  | .var _, .adt _ _ _, _, _, h => by simp [Value.shape] at h
  | .tuple _, .lit _, _, _, h => by simp [Value.shape] at h
  | .tuple _, .var _, _, _, h => by simp [Value.shape] at h
  | .tuple _, .mutBorrow _ _ _, _, _, h => by simp [Value.shape] at h
  | .tuple _, .shrBorrow _ _, _, _, h => by simp [Value.shape] at h
  | .tuple _, .box _, _, _, h => by simp [Value.shape] at h
  | .tuple _, .adt _ _ _, _, _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .lit _, _, _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .var _, _, _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .tuple _, _, _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .shrBorrow _ _, _, _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .box _, _, _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .adt _ _ _, _, _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .lit _, _, _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .var _, _, _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .tuple _, _, _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .mutBorrow _ _ _, _, _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .box _, _, _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .adt _ _ _, _, _, h => by simp [Value.shape] at h
  | .box _, .lit _, _, _, h => by simp [Value.shape] at h
  | .box _, .var _, _, _, h => by simp [Value.shape] at h
  | .box _, .tuple _, _, _, h => by simp [Value.shape] at h
  | .box _, .mutBorrow _ _ _, _, _, h => by simp [Value.shape] at h
  | .box _, .shrBorrow _ _, _, _, h => by simp [Value.shape] at h
  | .box _, .adt _ _ _, _, _, h => by simp [Value.shape] at h
  | .adt _ _ _, .lit _, _, _, h => by simp [Value.shape] at h
  | .adt _ _ _, .var _, _, _, h => by simp [Value.shape] at h
  | .adt _ _ _, .tuple _, _, _, h => by simp [Value.shape] at h
  | .adt _ _ _, .mutBorrow _ _ _, _, _, h => by simp [Value.shape] at h
  | .adt _ _ _, .shrBorrow _ _, _, _, h => by simp [Value.shape] at h
  | .adt _ _ _, .box _, _, _, h => by simp [Value.shape] at h
  termination_by v₀ v₁ =>
    (sizeOf v₀.shape + sizeOf v₁.shape, v₀.outerWrappers + v₁.outerWrappers)
  decreasing_by
    all_goals
      remove_invImage_assumptions
      simp only [Value.shape, Value.outerWrappers, Shape.tuple.sizeOf_spec,
        Shape.box.sizeOf_spec, Shape.adt.sizeOf_spec, Shape.mutBorrow.sizeOf_spec,
        Shape.shrBorrow.sizeOf_spec, Shape.fnPtr.sizeOf_spec]
      first
        | apply Prod.Lex.left; omega
        | apply Prod.Lex.right; omega

/-- Values with the same shape are compatible, provided both are well formed
    (`Compat.ofShapeRec`; local closure plays no role). -/
theorem Compat.ofShape {D : DeclCtx} {Δ : TyVarCtx} {v₀ v₁ : Value}
    (h₀ : v₀.WellFormed D Δ) (h₁ : v₁.WellFormed D Δ) (h : v₀.shape = v₁.shape) :
    Compat D v₀ v₁ :=
  Compat.ofShapeRec h₀.toRec h₁.toRec h

/-- Compatibility is equivalent to having the same shape, for well-formed values. -/
private theorem Compat_iff_shape {D : DeclCtx} {Δ : TyVarCtx} {v₀ v₁ : Value}
    (h₀ : v₀.WellFormed D Δ) (h₁ : v₁.WellFormed D Δ) :
    Compat D v₀ v₁ ↔ v₀.shape = v₁.shape :=
  ⟨Compat.toShape, Compat.ofShape h₀ h₁⟩

/-- Compatibility is reflexive. -/
private theorem Compat.refl' {D : DeclCtx} (v : Value) : Compat D v v := Compat.refl rfl

/-- The inner type of a bottom is compatible with anything the bottom is compatible with. -/
private theorem Compat.bot_left {D : DeclCtx} {τ τ' : Value} (h : Compat D (.bot τ) τ') : Compat D τ τ' :=
  Compat.trans (Compat.symm (Compat.bot rfl (Compat.refl rfl))) h

theorem Compat.bot_right {D : DeclCtx} {τ τ' : Value} (h : Compat D τ' (.bot τ)) : Compat D τ' τ :=
  Compat.symm (Compat.bot_left (Compat.symm h))

/-- The inner type of a mutable loan is compatible with anything the loan is
    compatible with. -/
theorem Compat.mutLoan_left {D : DeclCtx} {α : Option LftVar} {τ τ' : Value}
    (h : Compat D (.mutLoan α τ) τ') : Compat D τ τ' :=
  Compat.trans (Compat.symm (Compat.mutLoan rfl (Compat.refl rfl))) h

/-- The inner type of a shared loan is compatible with anything the loan is
    compatible with. -/
private theorem Compat.shrLoan_left {D : DeclCtx} {α : Option LftVar} {τ τ' : Value}
    (h : Compat D (.shrLoan α τ) τ') : Compat D τ τ' :=
  Compat.trans (Compat.symm (Compat.shrLoan rfl (Compat.refl rfl))) h

/-- Shared subtyping and subtyping preserve shapes (proven together: the two
    judgements are mutually defined). -/
private theorem subtypeBlock_toShape {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value}, SharedSubtype D Δ Γ v₀ v₁ → v₀.shape = v₁.shape) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}, Subtype D Δ Γ Α v₀ v₁ →
      v₀.shape = v₁.shape) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.shape = v₁.shape) (fun _ _ τ τ' _ => τ.shape = τ'.shape)
      (fun _ _ v₀ v₁ _ => v₀.shape = v₁.shape) (fun _ _ τ τ' _ => τ.shape = τ'.shape)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.shape = v₁.shape) (fun _ _ τ τ' _ => τ.shape = τ'.shape)
      (fun _ _ v₀ v₁ _ => v₀.shape = v₁.shape) (fun _ _ τ τ' _ => τ.shape = τ'.shape)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue =>
      intros
      exact (Compat.literalValue (D := D) (by assumption) (by assumption)).toShape
  case sSymbolicElim =>
      intros
      subst_vars
      simp only [Value.shape]
  case sSymbolicSubtype =>
      intros
      rename_i he₀ he₁ h ih
      subst he₀
      subst he₁
      simpa only [Value.shape] using ih
  case sIfThenElse =>
      intros
      rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀
      subst he₁
      simpa only [Value.shape] using ih₀
  case sRefl => intro _ _ _ heq; subst heq; rfl
  case sResLoan =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ ihc _
      subst he₀
      subst he₁
      simpa only [Value.shape] using ihc
  case sResBorrow =>
      intros
      rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀
      subst he₁
      simp only [Value.shape, ihp, ihf]
  case sResLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ hcf
      subst he₀; subst he₁
      simpa only [Value.shape] using hcf.toShape
  case sResBorrowActivate =>
      intros
      rename_i he₀ he₁ _
      subst he₀
      subst he₁
      simp only [Value.shape]
  case sResLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ hcf
      subst he₀
      subst he₁
      simpa only [Value.shape] using hcf.toShape.symm
  case sResBorrowRight =>
      intros
      rename_i he₀ he₁
      subst he₀
      subst he₁
      simp only [Value.shape]
  case sTransRule =>
      intro _ _ _ _ _ _ ih₀ ih₁
      exact ih₀.trans ih₁
  case sMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      simp only [Value.shape, ihp, ihc]
  case sShrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      simp only [Value.shape, ih]
  case sMutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case sShrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case sBox =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      simp only [Value.shape, ih]
  case sTuple =>
      intro _ _ _ _ _ he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Value.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using ih i (by simpa using hi)
  case sBot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      simpa only [Value.shape] using hc.toShape
  case sMutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.shape] using ih
  case sShrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.shape] using ih
  case sMutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.shape] using ih
  case sShrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.shape] using ih
  case sAdt =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ hlenτ _ ihs
      subst he0; subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using ihs j (by simpa using hj)
  case sCons =>
      intros; rename_i he0 he1 hlenτ hargs _ _ _
      subst he0; subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  case sConsAdt =>
      intros; rename_i he0 he1 _ _ hlenτ hargs _ _ _ _ _
      subst he0; subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  case sAdtStruct =>
      intros; rename_i he0 he1 _ _ _ hlenτ hargs _ _ _ _
      subst he0; subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  case sCovariant => intro _ _ _ _ ih; exact ih
  case sContravariant => intro _ _ _ _ ih; exact ih.symm
  case sInvariant => intro _ _ _ _ _ ih _; exact ih
  case sFnPtr =>
      intro _ _ _ n' _ _ _ _ _ _ he0 he1 hlen L _ _ _ ihs ih
      subst he0; subst he1
      obtain ⟨βs, hlenβ, hnd, hfresh⟩ := Lifetime.exists_fresh_list L n'
      have ihs' := ihs βs hlenβ hnd hfresh
      have ih' := ih βs hlenβ hnd hfresh
      simp only [Value.shape_openBody] at ihs' ih'
      simp only [Value.shape, Shape.fnPtr.injEq, ih', and_true]
      apply List.ext_getElem
      · simpa using hlen
      · intro k hk hk'
        simpa only [List.getElem_map] using (ihs' k (by simpa using hk)).symm
  case literalValue =>
      intros
      exact (Compat.literalValue (D := D) (by assumption) (by assumption)).toShape
  case symbolicElim =>
      intros
      subst_vars
      simp only [Value.shape]
  case symbolicSubtype =>
      intros
      rename_i he₀ he₁ h ih
      subst he₀
      subst he₁
      simpa only [Value.shape] using ih
  case ifThenElse =>
      intros
      rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀
      subst he₁
      simpa only [Value.shape] using ih₀
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intros; rename_i he₀; subst he₀; rfl
  case resLoan =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ ihc _
      subst he₀
      subst he₁
      simpa only [Value.shape] using ihc
  case resBorrow =>
      intros
      rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀
      subst he₁
      simp only [Value.shape, ihp, ihf]
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ hcf _ _
      subst he₀; subst he₁
      simpa only [Value.shape] using hcf.toShape
  case resBorrowActivate =>
      intros
      rename_i he₀ he₁ _
      subst he₀
      subst he₁
      simp only [Value.shape]
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ hcf
      subst he₀
      subst he₁
      simpa only [Value.shape] using hcf.toShape.symm
  case resBorrowRight =>
      intros
      rename_i he₀ he₁
      subst he₀
      subst he₁
      simp only [Value.shape]
  case transRule =>
      intros; rename_i ih₀ ih₁
      exact ih₀.trans ih₁
  case mutBorrow =>
      intros; rename_i he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      simp only [Value.shape, ihp, ihc]
  case shrBorrow =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      simp only [Value.shape, ih]
  case mutLoan =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case shrLoan =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case shrLoanSubsumed =>
      intros; rename_i he0 he1 _ _ _ ih
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case box =>
      intros; rename_i he0 he1 _ ih
      subst he0; subst he1
      simp only [Value.shape, ih]
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Value.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using ih i (by simpa using hi)
  case bot =>
      intros; rename_i he0 he1 _ hc _
      subst he0; subst he1
      simpa only [Value.shape] using hc.toShape.symm
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case mutLoanRight =>
      intros; rename_i he0 he1 _ _ ih _
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih
      subst he0; subst he1
      simpa only [Value.shape] using ih
  case adt =>
      intros; rename_i he0 he1 _ _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj)
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs _ _ _
      subst he0; subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  case consAdt =>
      intros; rename_i he0 he1 _ _ hlenτ hargs _ _ _ _ _
      subst he0; subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  case adtStruct =>
      intros; rename_i he0 he1 _ _ _ hlenτ hargs _ _ _ _
      subst he0; subst he1
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ
      · intro j hj hj'
        simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  case covariant => intros; rename_i ih; exact ih
  case contravariant => intros; rename_i ih; exact ih.symm
  case invariant => intros; rename_i ih _; exact ih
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
      intro _ _ _ _ n' _ _ _ _ _ _ he0 he1 hlen L _ _ _ ihs ih
      subst he0; subst he1
      obtain ⟨βs, hlenβ, hnd, hfresh⟩ := Lifetime.exists_fresh_list L n'
      have ihs' := ihs βs hlenβ hnd hfresh
      have ih' := ih βs hlenβ hnd hfresh
      simp only [Value.shape_openBody] at ihs' ih'
      simp only [Value.shape, Shape.fnPtr.injEq, ih', and_true]
      apply List.ext_getElem
      · simpa using hlen
      · intro k hk hk'
        simpa only [List.getElem_map] using (ihs' k (by simpa using hk)).symm
  case fFnPtr => intros; trivial

/-- Shared subtyping preserves shapes: if `Γ ⊢ v₀ ≤ˢ v₁` then `v₀` and `v₁` have the
same shape. Unlike `SharedSubtype.toCompat` this needs no well-formedness, because
shapes are `𝒟`-free. -/
theorem SharedSubtype.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) : v₀.shape = v₁.shape :=
  subtypeBlock_toShape.1 h

/-- Subtyping preserves shapes: if `Γ ⊢ v₀ ≤ v₁` then `v₀` and `v₁` have the same
shape. Unlike `Subtype.toCompat` this needs no well-formedness, because shapes are
`𝒟`-free. -/
theorem Subtype.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) : v₀.shape = v₁.shape :=
  subtypeBlock_toShape.2 h


/-! ### Lifetime context lemmas (infrastructure for transitivity) -/

@[simp] theorem LftCtx.kill_constraints_filtered (Γ : LftCtx)
    (γ : Option LftVar) :
    (Γ.kill γ).constraints =
      match γ with
      | some (.free γ) => Γ.constraints.filter (fun c => ¬ (
          LftLe Γ (some (.free c.shorter)) (some (.free γ)) ∨
          LftLe Γ (some (.free c.longer)) (some (.free γ))))
      | _ => Γ.constraints := by
  rcases γ with _ | ⟨γ⟩ | b
  · rfl
  · ext c; simp [LftCtx.kill, LftCtx.killSet]
  · rfl

theorem LftCtx.kill_constraints_subset (Γ : LftCtx) (γ : Option LftVar) :
    (Γ.kill γ).constraints ⊆ Γ.constraints := by
  rcases γ with _ | ⟨γ⟩ | b
  · exact Finset.Subset.rfl
  · exact fun c hc => (Finset.mem_filter.mp hc).1
  · exact Finset.Subset.rfl

theorem LftCtx.kill_constraints_ne_of_mem {Γ : LftCtx} {c : LftConstraint}
    (hc : c ∈ Γ.constraints) :
    (Γ.kill (some (.free c.longer))).constraints ≠ Γ.constraints := by
  intro heq
  have hk : c ∈ (Γ.kill (some (.free c.longer))).constraints := heq.symm ▸ hc
  exact (Finset.mem_filter.mp hk).2
    ⟨c.longer, Finset.mem_singleton_self c.longer, Or.inr (.refl rfl)⟩

/-- A dead lifetime is smaller than every lifetime. -/
private theorem LftDead.le {Γ : LftCtx} {a : Option LftVar}
    (h : LftDead Γ a) (b : Option LftVar) :
    LftLe Γ a b :=
  LftLe.deadLe h

/-- `LftLe` is preserved by killing an optional lifetime. -/
theorem LftLe.kill_mono {Γ : LftCtx}
    {a b : Option LftVar} (γ : Option LftVar)
    (h : LftLe Γ a b) : LftLe (Γ.kill γ) a b := by
  rcases γ with _ | ⟨γ⟩ | b
  · exact h
  · exact h.killSet_mono {γ}
  · exact h

/-- `LftDead` is preserved by killing an optional lifetime. -/
theorem LftDead.kill_mono {Γ : LftCtx}
    {a : Option LftVar} (γ : Option LftVar)
    (h : LftDead Γ a) : LftDead (Γ.kill γ) a := by
  rcases γ with _ | ⟨γ⟩ | b
  · exact h
  · exact h.killSet_mono {γ}
  · exact h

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

/-- `Δ` is a weakening of `Γ`. -/
def Ctx.Le (Γ Γ' : LftCtx) : Prop :=
  (∀ c ∈ Γ.constraints, LftLe Γ' (some (.free c.shorter)) (some (.free c.longer))) ∧
    (∀ x, ¬ LftLive Γ x → LftDead Γ' (some (.free x)))

/-- Keeping every stored constraint verbatim is a weakening. -/
theorem Ctx.Le.of_subset {Γ Γ' : LftCtx}
    (hconstraints : Γ.constraints ⊆ Γ'.constraints)
    (hdead : ∀ x, ¬ LftLive Γ x → LftDead Γ' (some (.free x))) :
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
    fun x hx => LftDead.mem (fun hlive => hx (hge.1 x hlive))⟩

/-- Weakening preserves lifetime orderings. -/
theorem Ctx.Le.lftLe {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    {a b : Option LftVar} (hle : LftLe Γ a b) :
    LftLe Γ' a b := by
  induction hle with
  | refl heq => exact .refl heq
  | assum hc => exact h.1 _ hc
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      cases hd with
      | mem hnot => exact .deadLe (h.2 _ hnot)
      | empty => exact .deadLe .empty

/-- Weakening preserves dead lifetimes. -/
theorem Ctx.Le.lftDead {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    {a : Option LftVar} (hd : LftDead Γ a) :
    LftDead Γ' a := by
  cases hd with
  | mem hnot => exact h.2 _ hnot
  | empty => exact .empty

/-- Weakening the context moves every member of the filter into the weakened
    filter, unless it became dead. -/
theorem LftSet.filterLe_ctxLe {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    {μ : Option LftVar} {Α : LftSet} :
    ∀ β ∈ LftSet.filterLe Γ μ Α, β ∈ LftSet.filterLe Γ' μ Α ∨ LftDead Γ' β := by
  intro β hβ
  obtain ⟨hl, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  by_cases hv : LftLiveNonempty Γ' β
  · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, h.lftLe hle, γ, hγ, h.lftLe hβγ⟩)
  · exact Or.inr (LftDead.of_not_liveNonempty (LftLiveNonempty.ne_bound hl) hv)

/-- Variance-indexed lifetime comparison is preserved by context weakening. -/
theorem LftComp.mono {Γ Γ' : LftCtx} {p : Variance} {α β : Option LftVar}
    (hΓΓ' : Ctx.Le Γ Γ') (h : LftComp Γ p α β) : LftComp Γ' p α β := by
  cases p with
  | covariant => exact hΓΓ'.lftLe h
  | contravariant => exact hΓΓ'.lftLe h
  | invariant => exact ⟨hΓΓ'.lftLe h.1, hΓΓ'.lftLe h.2⟩

/-- Weakening preserves entailment of an ADT's declared lifetime constraints. -/
private theorem AdtLftForgettable.mono {D : DeclCtx} {Γ Γ' : LftCtx} {T : String}
    {αs : List (Option LftVar)}
    (h : AdtLftForgettable D Γ T αs) (hΓ : Ctx.Le Γ Γ') :
    AdtLftForgettable D Γ' T αs := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hcons⟩ := h
  exact ⟨T_d, hd, αs', hlen, fun i hi => (hcomp i hi).mono hΓ,
    fun c hc => hΓ.lftLe (hcons c hc)⟩

/-- The direct reading — the constraints hold at the instantiated arguments
    themselves — is the special case where the witness is the argument list. -/
private theorem AdtLftForgettable.of_direct {D : DeclCtx} {Γ : LftCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option LftVar)}
    (hd : D.HasTypeDecl T T_d)
    (h : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter)
        (T_d.lftArg αs c.longer)) :
    AdtLftForgettable D Γ T αs :=
  ⟨T_d, hd, αs, rfl, fun _ _ => LftComp.refl_self, h⟩

/-- **`AdtLftForgettable` is stable under subtyping of the ADT header.** Since
    `LftComp` is transitive at each variance, an entailment at the target
    arguments transports to the source ones by composing with the header's
    comparisons — the witness is reused unchanged. This is what makes
    `Forgettable-Adt` closed under left-subtyping. -/
theorem AdtLftForgettable.ofComp {D : DeclCtx} {Γ : LftCtx} {T : String}
    {T_d : TypeDecl}
    {αs αs' : List (Option LftVar)}
    (hd : D.HasTypeDecl T T_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (T_d.lftVariance i) αs[i] (αs'[i]'(by omega)))
    (h : AdtLftForgettable D Γ T αs') :
    AdtLftForgettable D Γ T αs := by
  obtain ⟨T_d', hd', αs'', hlen, hcomp, hcons⟩ := h
  have heq : T_d = T_d' := hd.unique hd'
  subst T_d'
  exact ⟨T_d, hd, αs'', by omega,
    fun i hi => (hα i hi).trans (hcomp i (by omega)), hcons⟩

theorem Ctx.Le.trans {Γ Γ' Γ'' : LftCtx}
    (hΓΓ' : Ctx.Le Γ Γ') (hΓ'Γ'' : Ctx.Le Γ' Γ'') :
    Ctx.Le Γ Γ'' := by
  refine ⟨fun c hc => hΓ'Γ''.lftLe (hΓΓ'.1 c hc), ?_⟩
  intro α hdead
  exact hΓ'Γ''.lftDead (hΓΓ'.2 α hdead)
theorem Ctx.Le.refl (Γ : LftCtx) : Ctx.Le Γ Γ := by
  refine Ctx.Le.of_subset Finset.Subset.rfl ?_
  intro α hdead
  exact .mem hdead

/-- Killing a lifetime is a weakening. -/
theorem Ctx.Le.kill_self (Γ : LftCtx) (γ : Option LftVar) :
    Ctx.Le Γ (Γ.kill γ) :=
  ⟨fun c hc => (LftLe.assum (α := c.shorter) hc).kill_mono γ,
    fun x hnot => (LftDead.mem (α := x) hnot).kill_mono γ⟩

/-- Weakening is preserved by killing the same lifetime on both sides. -/
theorem Ctx.Le.kill {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    (γ : Option LftVar) :
    Ctx.Le (Γ.kill γ) (Γ'.kill γ) := by
  rcases γ with _ | ⟨γ⟩ | b
  · exact h
  · refine ⟨fun c hc => (Ctx.Le.kill_self Γ' (some (.free γ))).lftLe
      (h.1 c (Finset.mem_filter.mp hc).1), ?_⟩
    intro x hlive
    by_cases hx : LftLe Γ (some (.free x)) (some (.free γ))
    · exact .leDead (LftDead.killed Γ' (some γ))
        ((h.lftLe hx).kill_mono (some (.free γ)))
    · have hdead : ¬ LftLive Γ x :=
        fun hlv => hlive (LftLive.kill_some_iff.mpr ⟨hlv, hx⟩)
      exact (h.2 x hdead).kill_mono (some (.free γ))
  · exact h

/-- Killing a set of lifetimes is a context weakening. -/
theorem Ctx.Le.killSet_self (Γ : LftCtx)
    (Alpha : Finset Lifetime) :
    Ctx.Le Γ (Γ.killSet Alpha) :=
  ⟨fun c hc => (LftLe.assum (α := c.shorter) hc).killSet_mono Alpha,
    fun x hnot => (LftDead.mem (α := x) hnot).killSet_mono Alpha⟩


/-! ### Changing the enclosing shared-loan set `Α`

`Α` records the lifetimes of the target-side shared loans enclosing the current
position. It is only ever threaded, extended by `insert`, reset to `∅`, or
tested *positively* by `Subtype-SharedLoan-Subsumed`; no rule tests it
negatively. So it may be replaced by any set that still supplies every lifetime
the derivation actually consumed — and a lifetime that is dead need not be
supplied at all, because `Subtype-SharedLoan-Subsumed` at a dead `β?` is
subsumed by `Subtype-SharedLoan-Dead-Left`. -/

/-- **Retargeting the enclosing shared-loan set of a forgettability
    derivation.** `Α` is consumed in exactly one place — the third disjunct of
    `Forgettable-SharedLoan` — and each of the three cases of `hΑ` maps onto one
    of that rule's three disjuncts: `inside = true` onto the first, a dead `γ`
    above `β?` onto the second (dead lifetimes are downward closed), and a `γ`
    below some `δ ∈ Α'` onto the third (by transitivity).

    Unlike `Subtype.change_alpha`, this single statement also subsumes the
    upward-relaxation direction of `Subtype.relax_alpha`.

    The `inside = true` case is sound because no rule changes `inside` while
    threading `Α`: the only two rules that rebind `inside`,
    `Forgettable-MutableBorrow` and `Forgettable-Adt`, simultaneously reset `Α`
    to `∅`, so `inside` is constant along every `Α`-inheriting path. -/
theorem Forgettable.change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) :
    Forgettable D Δ Γ Α' inside v := by
  refine Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside v _ =>
      ∀ Α' : LftSet,
        (∀ β ∈ Α, inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) →
        Forgettable D Δ Γ Α' inside v)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h Α' hΑ
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv h₀ h₁ ih₀ ih₁ Α'' hΑ''
      exact .ifThenElse hv (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case refl => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case resLoanActivate => intros; trivial
  case resBorrowActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case resBorrowRight => intros; trivial
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf Α'' hΑ''
      exact .resLoan hv (ihc Α'' hΑ'') (ihf Α'' hΑ'')
  case fResBorrow =>
      intros; rename_i hv _ ih Α'' hΑ''
      exact .resBorrow hv (ih Α'' hΑ'')
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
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
  case fVar => intros; rename_i hv hconstraint _ _; exact .var hv hconstraint
  case fBox =>
      intros; rename_i hv _ ih Α'' _
      exact .box hv (ih Α'' (fun _ _ => Or.inl rfl))
  case fTuple =>
      intros; rename_i hv _ ih Α'' hΑ''
      exact .tuple hv (fun i hi => ih i hi Α'' hΑ'')
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fMutBorrow =>
      -- both premises are already at `∅`, so they are reused as they stand
      intros; rename_i hv hsub hinner _ _ _ _
      exact .mutBorrow hv hsub hinner
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fMutLoan =>
      -- `Forgettable-MutableLoan` does not consult `Α`
      intros; rename_i hv _ hallow ih Α'' hΑ''
      exact .mutLoan hv (ih Α'' hΑ'') hallow
  case fShrLoan =>
      intros; rename_i hv _ hallow ih Α'' hΑ''
      refine .shrLoan hv (ih Α'' hΑ'') ?_
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl hdead)
      · rcases hΑ'' γ hγ with hins | hdead | ⟨δ, hδ, hle'⟩
        · exact Or.inl hins
        · exact Or.inr (Or.inl (LftDead.leDead hdead hle))
        · exact Or.inr (Or.inr ⟨δ, hδ, LftLe.trans hle hle'⟩)
  case fAdt =>
      -- the clause premises are at `∅`, so they too are reused unchanged
      intros; rename_i hv hd hlenα hlenτ hlft hfields _ _ _
      exact .adt hv hd hlenα hlenτ hlft hfields
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih Α'' hΑ''
      exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Α'' hΑ'')
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Α'' hΑ''
      exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Α'' hΑ'')
  case fBot => intros; rename_i hv _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _; exact .fnPtr hv
  case fnPtr => intros; trivial

/-- **Weakening in `Α`** for forgettability: enlarging the set of enclosing
    target-side shared loans can only add derivations. -/
theorem Forgettable.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hsub : Α ⊆ Α') :
    Forgettable D Δ Γ Α' inside v :=
  h.change_alpha (fun β hβ => Or.inr (Or.inr ⟨β, hsub hβ, LftLe.refl rfl⟩))

/-- A forgettability derivation with no enclosing shared loan is a derivation at
    any `Α`. -/
theorem Forgettable.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ ∅ inside v) :
    Forgettable D Δ Γ Α inside v :=
  h.mono_alpha (Finset.empty_subset Α)

/-- A forgettability derivation all of whose enclosing shared loans are dead
    collapses to a derivation at `∅`: the third disjunct of
    `Forgettable-SharedLoan` at a dead lifetime is already covered by its
    second. -/
theorem Forgettable.to_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hdead : ∀ β ∈ Α, LftDead Γ β) :
    Forgettable D Δ Γ ∅ inside v :=
  h.change_alpha (fun β hβ => Or.inr (Or.inl (hdead β hβ)))

/-- Inside a mutable borrow the index is **inert**: the first disjunct of
    `Forgettable-SharedLoan` always fires, so `Α` may be replaced by anything. -/
theorem Forgettable.change_alpha_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v : Value}
    (h : Forgettable D Δ Γ Α true v) :
    Forgettable D Δ Γ Α' true v :=
  h.change_alpha (fun _ _ => Or.inl rfl)

/-- The side condition of `Subtype.change_alpha` entails the one of
    `Forgettable.change_alpha`: a kept lifetime is below itself. -/
private theorem Forgettable.alpha_of_mem_or_dead {Γ : LftCtx} {Α' : LftSet}
    {inside : Bool} {β : Option LftVar}
    (h : β ∈ Α' ∨ LftDead Γ β) :
    inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ :=
  match h with
  | Or.inl hmem => Or.inr (Or.inr ⟨β, hmem, LftLe.refl rfl⟩)
  | Or.inr hdead => Or.inr (Or.inl hdead)

/-- **Retargeting the enclosing shared-loan set.** `Α` may be replaced by `Α'`
    as soon as every lifetime of `Α` is either kept in `Α'` or dead in `Γ`. -/
theorem Subtype.change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁)
    (hΑ : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β) :
    Subtype D Δ Γ Α' v₀ v₁ := by
  refine Subtype.recSub
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ Α' : LftSet, (∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β) → Subtype D Δ Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h Α' hΑ
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih Α'' hΑ''
      exact .symbolicSubtype he₀ he₁ (ih Α'' hΑ'')
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Α'' hΑ''
      exact .ifThenElse he₀ he₁ (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl => intros; rename_i he₀ _ _; exact .refl he₀
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf Α'' hΑ''
      exact .resLoan he₀ he₁ hα hβ hp (ihc _ (LftSet.filterLe_change hΑ''))
        (ihf Α'' hΑ'')
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf ihp _ Α'' hΑ''
      exact .resBorrow he₀ he₁ hα hβ (ihp _ (LftSet.filterLe_change hΑ'')) hf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf _ _ _
      exact .resLoanActivate he₀ he₁ hd hcf hf
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ _
      exact .resBorrowActivate he₀ he₁ hd
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf _ _
      exact .resLoanDeadRight he₀ he₁ hd hpc hcf
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case transRule =>
      intros; rename_i ih₀ ih₁ Α'' hΑ''
      exact .transRule (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case mutBorrow =>
      intros; rename_i he₀ he₁ hge hp _ _ ihc Α'' hΑ''
      exact .mutBorrow he₀ he₁ hge hp (ihc _ (LftSet.filterLe_change hΑ''))
  case shrBorrow =>
      intros; rename_i he₀ he₁ hge hss _ _
      exact .shrBorrow he₀ he₁ hge hss
  case mutLoan =>
      intros; rename_i he₀ he₁ hle _ ih Α'' hΑ''
      exact .mutLoan he₀ he₁ hle (ih Α'' hΑ'')
  case shrLoan =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hle _ ih Α'' hΑ''
      refine .shrLoan he₀ he₁ hle (ih (insert β Α'') ?_)
      intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact Or.inl (Finset.mem_insert_self _ _)
      · rcases hΑ'' γ hγ with hmem | hdead
        · exact Or.inl (Finset.mem_insert_of_mem hmem)
        · exact Or.inr hdead
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih Α'' hΑ''
      rcases hΑ'' _ hmem with hmem' | hdead
      · exact .shrLoanSubsumed he₀ he₁ hmem' hle (ih Α'' hΑ'')
      · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hdead hle) (ih Α'' hΑ'')
  case box =>
      intros; rename_i he₀ he₁ _ ih Α'' hΑ''
      exact .box he₀ he₁ (ih Α'' hΑ'')
  case tuple =>
      intros; rename_i he₀ he₁ hlen _ ih Α'' hΑ''
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi Α'' hΑ'')
  case bot =>
      intros; rename_i he₀ he₁ hforget hcompat _ Α'' hΑ''
      exact .bot he₀ he₁
        (hforget.change_alpha (fun β hβ => Forgettable.alpha_of_mem_or_dead (hΑ'' β hβ))) hcompat
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hdead _ ih Α'' hΑ''
      exact .mutLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ hdead _ ih Α'' hΑ''
      exact .shrLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case mutLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ hforget ih _ Α'' hΑ''
      refine .mutLoanRight he₀ he₁ (ih Α'' ?_) hforget.change_alpha_inside
      intro γ hγ
      rcases hΑ'' γ hγ with hmem | hdead
      · exact Or.inl hmem
      · exact Or.inr (hdead.kill_mono α)
  case mutLoanSame =>
      intros; rename_i he₀ he₁ _ ih Α'' hΑ''
      exact .mutLoanSame he₀ he₁ (ih Α'' hΑ'')
  case shrLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ ih Α'' hΑ''
      refine .shrLoanRight he₀ he₁ (ih (insert α Α'') ?_)
      intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact Or.inl (Finset.mem_insert_self _ _)
      · rcases hΑ'' γ hγ with hmem | hdead
        · exact Or.inl (Finset.mem_insert_of_mem hmem)
        · exact Or.inr hdead
  case adt =>
      intros; rename_i he₀ he₁ hd hlenα hlft hlenτ hargs _ _ _
      exact .adt he₀ he₁ hd hlenα hlft hlenτ hargs
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hargs hlenυ _ ihυ Α'' hΑ''
      exact .cons he₀ he₁ hlenτ hargs hlenυ (fun k hk => ihυ k hk Α'' hΑ'')
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ Α'' hΑ''
      exact .consAdt he₀ he₁ hd hlenα hlenτ hargs hn hfields hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ Α'' hΑ''
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hargs hfields hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fnPtr =>
      intros; rename_i he₀ he₁ hlen L hsat hs h _ _ _ _
      exact .fnPtr he₀ he₁ hlen L hsat hs h
  case fFnPtr => intros; trivial

/-- After killing `α`, every member of a filter below `α` is dead, so a
    derivation at that filter is one at `∅`. -/
theorem Subtype.kill_filterLe {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {α : Option LftVar} {Α : LftSet} {v₀ v₁ : Value}
    (hle : ∀ {β}, LftLe Γ₀ β α → LftLe Γ β α)
    (h : Subtype D Δ (Γ.kill α) (LftSet.filterLe Γ₀ α Α) v₀ v₁) :
    Subtype D Δ (Γ.kill α) ∅ v₀ v₁ :=
  h.change_alpha fun _ hβ => Or.inr (LftDead.of_le_kill
    (LftLiveNonempty.ne_bound (LftSet.mem_filterLe.mp hβ).1)
    ((hle (LftSet.le_of_mem_filterLe hβ)).kill_mono α))

/-- Opening a binder preserves weakening, for lifetimes fresh in the weaker
    context. -/
theorem Ctx.Le.extend {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ') {βs : List Lifetime}
    (hfresh : ∀ β ∈ βs, β ∉ Γ.live) (C : List LftVarConstraint) :
    Ctx.Le (Γ.extend βs C) (Γ'.extend βs C) :=
  LftCtx.extend_le h.1 h.2 hfresh

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_mono {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtype D Δ Γ' v₀ v₁) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → Subtype D Δ Γ' Α v₀ v₁) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtype D Δ Γ' v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtypeV D Δ Γ' p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → Subtype D Δ Γ' Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeV D Δ Γ' p τ τ')
      (fun Γ Α inside v _ =>
      ∀ Γ', Ctx.Le Γ Γ' → Forgettable D Δ Γ' Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtype D Δ Γ' v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtypeV D Δ Γ' p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → Subtype D Δ Γ' Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeV D Δ Γ' p τ τ')
      (fun Γ Α inside v _ =>
      ∀ Γ', Ctx.Le Γ Γ' → Forgettable D Δ Γ' Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue => intros; exact .literalValue (by assumption) (by assumption)
  case sSymbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ h ih Γ' hΓ
      exact .symbolicSubtype he₀ he₁ (ih Γ' hΓ)
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse he₀ he₁ (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case sRefl => intros; rename_i heq _ hle; exact SharedSubtype.refl heq
  case sResLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf _ hΓ
      exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) hp (ihc _ hΓ) (ihf _ hΓ)
  case sResBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf _ hΓ
      exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp _ hΓ) (ihf _ hΓ)
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf _ hΓ
      exact .resLoanActivate he₀ he₁ (hΓ.lftDead hd) hpc hcf
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ hΓ
      exact .resBorrowActivate he₀ he₁ (hΓ.lftDead hd)
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf _ hΓ
      exact .resLoanDeadRight he₀ he₁ (hΓ.lftDead hd) hpc hcf
  case sResBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case sTransRule =>
      intros; rename_i ih₀ ih₁ _ hΓ
      exact .transRule (ih₀ _ hΓ) (ih₁ _ hΓ)
  case sMutBorrow =>
      intros; rename_i he0 he1 hle _ _ ihp ihc _ hΓ
      exact SharedSubtype.mutBorrow he0 he1 (hΓ.lftLe hle) (ihp _ hΓ) (ihc _ hΓ)
  case sShrBorrow =>
      intros; rename_i he0 he1 hlt _ ih _ hΓ
      exact SharedSubtype.shrBorrow he0 he1 (hΓ.lftLe hlt) (ih _ hΓ)
  case sMutLoan =>
      intros; rename_i he0 he1 hlt _ ih _ hΓ
      exact SharedSubtype.mutLoan he0 he1 (hΓ.lftLe hlt) (ih _ hΓ)
  case sShrLoan =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.shrLoan he0 he1 (ih _ hΓ)
  case sBox =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.box he0 he1 (ih _ hΓ)
  case sTuple =>
      intros; rename_i he0 he1 hlen _ ih _ hΓ
      exact SharedSubtype.tuple he0 he1 hlen (fun i hi => ih i hi _ hΓ)
  case sBot =>
      intros; rename_i he0 he1 hcompat _ _
      exact SharedSubtype.bot he0 he1 hcompat
  case sMutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih _ hΓ
      exact SharedSubtype.mutLoanDeadLeft he0 he1 (hΓ.lftDead hdead) (ih _ hΓ)
  case sShrLoanLeft =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.shrLoanLeft he0 he1 (ih _ hΓ)
  case sMutLoanRight =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.mutLoanRight he0 he1 (ih _ (hΓ.kill _))
  case sShrLoanRight =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.shrLoanRight he0 he1 (ih _ hΓ)
  case sAdt =>
      intros
      rename_i he0 he1 hd hlenα hlft hlenτ _ ihs _ hΓ
      exact SharedSubtype.adt he0 he1 hd hlenα
        (fun i hi => LftComp.mono hΓ (hlft i hi))
        hlenτ (fun j hj => ihs j hj _ hΓ)
  case sCons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ _ hΓ
      exact SharedSubtype.cons he0 he1 hlenτ hargs hlenυ (fun k hk => ihυ k hk _ hΓ)
  case sConsAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ _ hΓ
      exact SharedSubtype.consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case sAdtStruct =>
      intros
      rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ _ hΓ
      exact SharedSubtype.adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case sCovariant => intros; rename_i _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case sContravariant => intros; rename_i _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case sInvariant =>
      intros; rename_i _ _ ih ih' _ hΓ
      exact .invariant (ih _ hΓ) (ih' _ hΓ)
  case sFnPtr =>
      intro Γ _ _ _ _ _ _ _ _ _ he0 he1 hlen L hsat _ _ ihargs ihret Γ' hΓ
      have hext : ∀ βs : List Lifetime, (∀ β ∈ βs, β ∉ L ∪ Γ.live) →
          (∀ β ∈ βs, β ∉ L) ∧
            ∀ C₀, Ctx.Le (Γ.extend βs C₀) (Γ'.extend βs C₀) :=
        fun βs hβ => ⟨fun β hb hL => hβ β hb (Finset.mem_union_left _ hL),
          fun C₀ => hΓ.extend (fun β hb hl => hβ β hb (Finset.mem_union_right _ hl)) C₀⟩
      refine SharedSubtype.fnPtr he0 he1 hlen (L ∪ Γ.live)
        (fun βs hl hnd hβ c hc =>
          ((hext βs hβ).2 _).lftLe (hsat βs hl hnd (hext βs hβ).1 c hc))
        (fun βs hl hnd hβ k hk => ihargs βs hl hnd (hext βs hβ).1 k hk _ ((hext βs hβ).2 _))
        (fun βs hl hnd hβ => ihret βs hl hnd (hext βs hβ).1 _ ((hext βs hβ).2 _))
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih Γ' hΓ
      exact .symbolicSubtype he₀ he₁ (ih Γ' hΓ)
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse he₀ he₁ (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse hv (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case refl => intros; rename_i he₀ _ _; exact .refl he₀
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf _ hΓ
      exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        (ihp _ hΓ) ((ihc _ hΓ).change_alpha (LftSet.filterLe_ctxLe hΓ)) (ihf _ hΓ)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf _ hΓ
      exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        ((ihp _ hΓ).change_alpha (LftSet.filterLe_ctxLe hΓ)) (ihf _ hΓ)
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf _ ih _ hΓ
      exact .resLoanActivate he₀ he₁ (hΓ.lftDead hd) hcf (ih _ hΓ)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ hΓ
      exact .resBorrowActivate he₀ he₁ (hΓ.lftDead hd)
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf _ hΓ
      exact .resLoanDeadRight he₀ he₁ (hΓ.lftDead hd) hpc hcf
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf _ hΓ
      exact .resLoan hv (ihc _ hΓ) (ihf _ hΓ)
  case fResBorrow =>
      intros; rename_i hv _ ih _ hΓ
      exact .resBorrow hv (ih _ hΓ)
  case transRule =>
      intros; rename_i ih₀ ih₁ _ hΓ
      exact .transRule (ih₀ _ hΓ) (ih₁ _ hΓ)
  case mutBorrow =>
      intros; rename_i he0 he1 hle _ _ ihp ihc _ hΓ
      exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp _ hΓ)
        ((ihc _ hΓ).change_alpha (LftSet.filterLe_ctxLe hΓ))
  case shrBorrow =>
      intros; rename_i he0 he1 hle _ ihs _ hΓ
      exact .shrBorrow he0 he1 (hΓ.lftLe hle) (ihs _ hΓ)
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih _ hΓ
      exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoan =>
      intros; rename_i he0 he1 hle _ ih _ hΓ
      exact .shrLoan he0 he1 (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoanSubsumed =>
      intros; rename_i he0 he1 hmem hle _ ih _ hΓ
      exact .shrLoanSubsumed he0 he1 hmem (hΓ.lftLe hle) (ih _ hΓ)
  case box =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact .box he0 he1 (ih _ hΓ)
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih _ hΓ
      exact .tuple he0 he1 hlen (fun i hi => ih i hi _ hΓ)
  case bot =>
      intros; rename_i he0 he1 _ hcompat ih _ hΓ
      exact .bot he0 he1 (ih _ hΓ) hcompat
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
      rename_i he0 he1 hd hlenα hlft hlenτ _ ih _ hΓ
      exact .adt he0 he1 hd hlenα
        (fun i hi => LftComp.mono hΓ (hlft i hi))
        hlenτ (fun j hj => ih j hj _ hΓ)
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ _ hΓ
      exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ihυ k hk _ hΓ)
  case consAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ _ hΓ
      exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStruct =>
      intros
      rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ _ hΓ
      exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case covariant => intros; rename_i _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case contravariant => intros; rename_i _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case invariant =>
      intros; rename_i _ _ ih ih' _ hΓ
      exact .invariant (ih _ hΓ) (ih' _ hΓ)
  case fVar => intros; rename_i hv hconstraint _ _; exact .var hv hconstraint
  case fBox => intros; rename_i hv _ ih _ hΓ; exact .box hv (ih _ hΓ)
  case fTuple =>
      intros; rename_i hv _ ih _ hΓ
      exact .tuple hv (fun i hi => ih i hi _ hΓ)
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fMutBorrow =>
      intros; rename_i hv _ _ ihs ihc _ hΓ
      exact .mutBorrow hv (ihs _ (hΓ.kill _)) (ihc _ hΓ)
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      exact .mutLoan hv (ih _ hΓ) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      refine .shrLoan hv (ih _ hΓ) (hallow.imp_right ?_)
      rintro (hdead | ⟨γ, hγ, hle⟩)
      · exact Or.inl (hΓ.lftDead hdead)
      · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle⟩
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft _ ih _ hΓ
      exact .adt hv hd hlenα hlenτ (hlft.mono hΓ)
        (fun j hj hvar => ih j hj hvar _ hΓ)
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih _ hΓ
      exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk _ hΓ)
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih _ hΓ
      exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk _ hΓ)
  case fBot => intros; rename_i hv _ _; exact .bot hv
  case fnPtr =>
      intro Γ _ _ _ _ _ _ _ _ _ _ he0 he1 hlen L hsat _ _ ihargs ihret Γ' hΓ
      have hext : ∀ βs : List Lifetime, (∀ β ∈ βs, β ∉ L ∪ Γ.live) →
          (∀ β ∈ βs, β ∉ L) ∧
            ∀ C₀, Ctx.Le (Γ.extend βs C₀) (Γ'.extend βs C₀) :=
        fun βs hβ => ⟨fun β hb hL => hβ β hb (Finset.mem_union_left _ hL),
          fun C₀ => hΓ.extend (fun β hb hl => hβ β hb (Finset.mem_union_right _ hl)) C₀⟩
      refine Subtype.fnPtr he0 he1 hlen (L ∪ Γ.live)
        (fun βs hl hnd hβ c hc =>
          ((hext βs hβ).2 _).lftLe (hsat βs hl hnd (hext βs hβ).1 c hc))
        (fun βs hl hnd hβ k hk => ihargs βs hl hnd (hext βs hβ).1 k hk _ ((hext βs hβ).2 _))
        (fun βs hl hnd hβ => ihret βs hl hnd (hext βs hβ).1 _ ((hext βs hβ).2 _))
  case fFnPtr => intros; exact .fnPtr (by assumption)

/-- Shared subtyping is preserved by context weakening. -/
theorem SharedSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v₀ v₁ : Value}
    (hΓΓ' : Ctx.Le Γ Γ') (h : SharedSubtype D Δ Γ v₀ v₁) : SharedSubtype D Δ Γ' v₀ v₁ := by
  exact subtypeBlock_mono.1 h Γ' hΓΓ'

/-- Subtyping is preserved by context weakening. -/
theorem Subtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (hΓΓ' : Ctx.Le Γ Γ') (h : Subtype D Δ Γ Α v₀ v₁) : Subtype D Δ Γ' Α v₀ v₁ := by
  exact subtypeBlock_mono.2 h Γ' hΓΓ'

theorem SharedSubtype.kill_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (α : Option LftVar)
    (h : SharedSubtype D Δ Γ v₀ v₁) :
    SharedSubtype D Δ (Γ.kill α) v₀ v₁ :=
  h.mono (Ctx.Le.kill_self Γ α)

private theorem SharedSubtype.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (Alpha : Finset Lifetime)
    (h : SharedSubtype D Δ Γ v₀ v₁) :
    SharedSubtype D Δ (Γ.killSet Alpha) v₀ v₁ :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)


/-- Forgettability is preserved by context weakening. -/
theorem Forgettable.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {inside : Bool} {v : Value}
    (hΓΓ' : Ctx.Le Γ Γ') (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v := by
  refine Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside v _ =>
      ∀ Γ', Ctx.Le Γ Γ' → Forgettable D Δ Γ' Α inside v)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h Γ' hΓΓ'
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse hv (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case refl => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case resLoanActivate => intros; trivial
  case resBorrowActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case resBorrowRight => intros; trivial
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf _ hΓ
      exact .resLoan hv (ihc _ hΓ) (ihf _ hΓ)
  case fResBorrow =>
      intros; rename_i hv _ ih _ hΓ
      exact .resBorrow hv (ih _ hΓ)
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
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
  case fVar => intros; rename_i hv hconstraint _ _; exact .var hv hconstraint
  case fBox => intros; rename_i hv _ ih _ hΓ; exact .box hv (ih _ hΓ)
  case fTuple =>
      intros; rename_i hv _ ih _ hΓ
      exact .tuple hv (fun i hi => ih i hi _ hΓ)
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fMutBorrow =>
      intros; rename_i hv hsub _ _ ihc _ hΓ
      exact .mutBorrow hv (hsub.mono (hΓ.kill _)) (ihc _ hΓ)
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      exact .mutLoan hv (ih _ hΓ) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      refine .shrLoan hv (ih _ hΓ) (hallow.imp_right ?_)
      rintro (hdead | ⟨γ, hγ, hle⟩)
      · exact Or.inl (hΓ.lftDead hdead)
      · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle⟩
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft _ ih _ hΓ
      exact .adt hv hd hlenα hlenτ (hlft.mono hΓ)
        (fun j hj hvar => ih j hj hvar _ hΓ)
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih _ hΓ
      exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk _ hΓ)
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih _ hΓ
      exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk _ hΓ)
  case fBot => intros; rename_i hv _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _; exact .fnPtr hv
  case fnPtr => intros; trivial

theorem Subtype.kill_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (α : Option LftVar)
    (h : Subtype D Δ Γ Α v₀ v₁) :
    Subtype D Δ (Γ.kill α) Α v₀ v₁ :=
  h.mono (Ctx.Le.kill_self Γ α)

private theorem Subtype.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (Alpha : Finset Lifetime)
    (h : Subtype D Δ Γ Α v₀ v₁) :
    Subtype D Δ (Γ.killSet Alpha) Α v₀ v₁ :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)

/-- **Weakening in `Α`.** Enlarging the set of enclosing target-side shared
    loans can only add derivations. -/
theorem Subtype.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (hsub : Α ⊆ Α') :
    Subtype D Δ Γ Α' v₀ v₁ :=
  h.change_alpha (fun _ hβ => Or.inl (hsub hβ))

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem Subtype.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ ∅ v₀ v₁) :
    Subtype D Δ Γ Α v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- A derivation all of whose enclosing shared loans are dead collapses to a
    derivation at `∅`: `Subtype-SharedLoan-Subsumed` at a dead lifetime is
    already covered by `Subtype-SharedLoan-Dead-Left`. -/
theorem Subtype.to_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (hdead : ∀ β ∈ Α, LftDead Γ β) :
    Subtype D Δ Γ ∅ v₀ v₁ :=
  h.change_alpha (fun β hβ => Or.inr (hdead β hβ))

/-- **Relaxing the enclosing shared-loan set upwards.** Every lifetime of `Α`
    may be replaced by a longer one. `Α` is only ever tested *positively*, by
    `Subtype-SharedLoan-Subsumed`, whose premise `α? ≤ β?` composes with
    `β? ≤ β'?`; no rule tests it negatively.

    This is what lets the header transport rebuild `Subtype-SharedLoan` and
    `Subtype-SharedLoan-Right` once the *target*-side loan lifetime has moved
    from `σ(ℓ)` to `σ'(ℓ)`: the induction hypothesis sits at the old lifetime,
    the rebuilt rule needs the new one, and the header's own `LftComp` premise
    relates the two. -/
theorem Subtype.relax_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁)
    (hΑ : ∀ β ∈ Α, ∃ β' ∈ Α', LftLe Γ β β') :
    Subtype D Δ Γ Α' v₀ v₁ := by
  refine Subtype.recSub
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ Α' : LftSet, (∀ β ∈ Α, ∃ β' ∈ Α', LftLe Γ β β') → Subtype D Δ Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h Α' hΑ
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih Α'' hΑ''
      exact .symbolicSubtype he₀ he₁ (ih Α'' hΑ'')
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Α'' hΑ''
      exact .ifThenElse he₀ he₁ (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl => intros; rename_i he₀ _ _; exact .refl he₀
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf Α'' hΑ''
      exact .resLoan he₀ he₁ hα hβ hp (ihc _ (LftSet.filterLe_relax hΑ''))
        (ihf Α'' hΑ'')
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf ihp _ Α'' hΑ''
      exact .resBorrow he₀ he₁ hα hβ (ihp _ (LftSet.filterLe_relax hΑ'')) hf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf _ _ _
      exact .resLoanActivate he₀ he₁ hd hcf hf
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ _
      exact .resBorrowActivate he₀ he₁ hd
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf _ _
      exact .resLoanDeadRight he₀ he₁ hd hpc hcf
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case transRule =>
      intros; rename_i ih₀ ih₁ Α'' hΑ''
      exact .transRule (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case mutBorrow =>
      intros; rename_i he₀ he₁ hge hp _ _ ihc Α'' hΑ''
      exact .mutBorrow he₀ he₁ hge hp (ihc _ (LftSet.filterLe_relax hΑ''))
  case shrBorrow =>
      intros; rename_i he₀ he₁ hge hss _ _
      exact .shrBorrow he₀ he₁ hge hss
  case mutLoan =>
      intros; rename_i he₀ he₁ hle _ ih Α'' hΑ''
      exact .mutLoan he₀ he₁ hle (ih Α'' hΑ'')
  case shrLoan =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hle _ ih Α'' hΑ''
      refine .shrLoan he₀ he₁ hle (ih (insert β Α'') ?_)
      intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩
      · obtain ⟨γ', hmem, hle'⟩ := hΑ'' γ hγ
        exact ⟨γ', Finset.mem_insert_of_mem hmem, hle'⟩
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih Α'' hΑ''
      obtain ⟨β', hmem', hle'⟩ := hΑ'' _ hmem
      exact .shrLoanSubsumed he₀ he₁ hmem' (LftLe.trans hle hle') (ih Α'' hΑ'')
  case box =>
      intros; rename_i he₀ he₁ _ ih Α'' hΑ''
      exact .box he₀ he₁ (ih Α'' hΑ'')
  case tuple =>
      intros; rename_i he₀ he₁ hlen _ ih Α'' hΑ''
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi Α'' hΑ'')
  case bot =>
      intros; rename_i he₀ he₁ hforget hcompat _ Α'' hΑ''
      exact .bot he₀ he₁
        (hforget.change_alpha (fun β hβ => Or.inr (Or.inr (hΑ'' β hβ)))) hcompat
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hdead _ ih Α'' hΑ''
      exact .mutLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ hdead _ ih Α'' hΑ''
      exact .shrLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case mutLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ hforget ih _ Α'' hΑ''
      refine .mutLoanRight he₀ he₁ (ih Α'' ?_) hforget.change_alpha_inside
      intro γ hγ
      obtain ⟨γ', hmem, hle'⟩ := hΑ'' γ hγ
      exact ⟨γ', hmem, hle'.kill_mono α⟩
  case mutLoanSame =>
      intros; rename_i he₀ he₁ _ ih Α'' hΑ''
      exact .mutLoanSame he₀ he₁ (ih Α'' hΑ'')
  case shrLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ ih Α'' hΑ''
      refine .shrLoanRight he₀ he₁ (ih (insert α Α'') ?_)
      intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩
      · obtain ⟨γ', hmem, hle'⟩ := hΑ'' γ hγ
        exact ⟨γ', Finset.mem_insert_of_mem hmem, hle'⟩
  case adt =>
      intros; rename_i he₀ he₁ hd hlenα hlft hlenτ hargs _ _ _
      exact .adt he₀ he₁ hd hlenα hlft hlenτ hargs
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hargs hlenυ _ ihυ Α'' hΑ''
      exact .cons he₀ he₁ hlenτ hargs hlenυ (fun k hk => ihυ k hk Α'' hΑ'')
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ Α'' hΑ''
      exact .consAdt he₀ he₁ hd hlenα hlenτ hargs hn hfields hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ Α'' hΑ''
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hargs hfields hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fnPtr =>
      intros; rename_i he₀ he₁ hlen L hsat hs h _ _ _ _
      exact .fnPtr he₀ he₁ hlen L hsat hs h
  case fFnPtr => intros; trivial

/-- Moving the innermost element of the index up the lifetime order: exactly
    what `Subtype-SharedLoan` and `Subtype-SharedLoan-Right` need once the
    target-side loan lifetime has been transported. -/
theorem Subtype.relax_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β β' : Option LftVar} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ (insert β Α) v₀ v₁) (hle : LftLe Γ β β') :
    Subtype D Δ Γ (insert β' Α) v₀ v₁ :=
  h.relax_alpha (fun γ hγ => by
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · exact ⟨β', Finset.mem_insert_self _ _, hle⟩
    · exact ⟨γ, Finset.mem_insert_of_mem hγ, LftLe.refl rfl⟩)

/-- **Retargeting the enclosing shared-loan set of a BC subtyping derivation.**
    The union of `BC.Subtype.change_alpha` and `Subtype.relax_alpha`, in the
    shape of `BC.AlphaRetarget`: a lifetime of `Α` that some lifetime of `Α'`
    subsumes is first kept, then relaxed upwards, while a dead one is dropped
    outright. The split is the filter of `Α` on subsumption by `Α'`.

    This is the `Subtype` counterpart of `AlphaRetarget` in
    `BC/Proofs/TransFree.lean`, which is defined downstream of this module. -/
theorem Subtype.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {τ₀ τ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁)
    (hΑ : ∀ β ∈ Α, LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) :
    Subtype D Δ Γ Α' τ₀ τ₁ := by
  classical
  refine Subtype.relax_alpha
    (h.change_alpha (Α' := Α.filter (fun β => ∃ γ ∈ Α', LftLe Γ β γ)) ?_) ?_
  · intro β hβ
    rcases hΑ β hβ with hdead | hrelax
    · exact Or.inr hdead
    · exact Or.inl (Finset.mem_filter.mpr ⟨hβ, hrelax⟩)
  · intro β hβ
    exact (Finset.mem_filter.mp hβ).2

private theorem Forgettable.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Value}
    (Alpha : Finset Lifetime)
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (Γ.killSet Alpha) Α inside v :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)

/-- A value forgettable outside a mutable borrow or box remains forgettable
    inside one, where live loans are permitted.

    The recursion is on the *derivation* rather than on `sizeOf v`, because
    `Forgettable-Struct`'s premise is about `field_types`, which a recursive
    declaration can make strictly larger than the value it came from. -/
theorem Forgettable.inside_true {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v : Value}
    (h : Forgettable D Δ Γ Α false v) :
    Forgettable D Δ Γ Α true v := by
  refine Forgettable.recSub (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside v _ =>
      inside = false → Forgettable D Δ Γ Α true v)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse rfl
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv h₀ h₁ ih₀ ih₁ hins
      exact .ifThenElse hv (ih₀ hins) (ih₁ hins)
  case refl | transRule | mutBorrow | shrBorrow | mutLoan | shrLoan
    | resLoan | resBorrow | resLoanActivate | resBorrowActivate
    | resLoanDeadRight | resBorrowRight
    | shrLoanSubsumed | box
    | tuple | bot
    | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons
    | consAdt | adtStruct | covariant | contravariant | invariant =>
      intros; trivial
  case fResLoan =>
      intros; rename_i hv _ _ ihf ihc hins
      exact .resLoan hv (ihf hins) (ihc hins)
  case fResBorrow =>
      intros; rename_i hv _ ih hins
      exact .resBorrow hv (ih hins)
  case fVar =>
      intros; rename_i hv hconstraint _
      exact .var hv hconstraint
  case fBox =>
      intros; rename_i hv hinner _ _
      exact .box hv hinner
  case fTuple =>
      intros; rename_i hv _ ih hins
      exact .tuple hv (fun i hi => ih i hi hins)
  case fLit => intros; rename_i hv _; exact .lit hv
  case fMutBorrow =>
      -- the premises are already at `inside = true`, so they are reused as they
      -- stand: `Forgettable-MutableBorrow` concludes at any level
      intros; rename_i hv hsub hinner _ _ _
      exact .mutBorrow hv hsub hinner
  case fShrBorrow => intros; rename_i hv _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ _ ih hins
      exact .mutLoan hv (ih hins) (Or.inl rfl)
  case fShrLoan =>
      intros; rename_i hv _ _ ih hins
      exact .shrLoan hv (ih hins) (Or.inl rfl)
  case fAdt =>
      -- The selected parameter premises are outside-only and reused unchanged.
      intros; rename_i hv hd hlenα hlenτ hlft hfields _ _
      exact .adt hv hd hlenα hlenτ hlft hfields
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih hins
      exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk hins)
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih hins
      exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk hins)
  case fBot => intros; rename_i hv _; exact .bot hv
  case fFnPtr => intros; rename_i hv _; exact .fnPtr hv
  case fnPtr => intros; trivial

theorem Forgettable.change_indices {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α false v) :
    Forgettable D Δ Γ Α inside v := by
  cases inside with
  | false => exact h
  | true => exact h.inside_true

/-- Forgettability at a *smaller* ambient `inside` flag implies forgettability
at a larger one. Selected ADT argument constraints remain outside-only. -/
theorem Forgettable.mono_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside inside' : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hle : inside = true → inside' = true) :
    Forgettable D Δ Γ Α inside' v := by
  cases inside with
  | false => exact h.change_indices
  | true => rw [hle rfl]; exact h

theorem loanAllowed_of_dead {Γ : LftCtx}
    {β : Option LftVar} (inside : Bool)
    (hdead : LftDead Γ β) :
    inside = true ∨ LftDead Γ β := by
  cases inside with
  | false => exact Or.inr hdead
  | true => exact Or.inl rfl

/-- Killing an already-dead lifetime is a weakening in the reverse direction: the killed
context is below the original (they have the same dead lifetimes). -/
theorem Ctx.Le.kill_dead {Γ : LftCtx} {β : Option LftVar}
    (h : LftDead Γ β) :
    Ctx.Le (Γ.kill β) Γ := by
  rw [LftCtx.kill_eq_of_dead h]
  exact Ctx.Le.refl Γ

/-- Killing a longer optional lifetime is a weakening of killing a shorter one
    that outlives it. -/
theorem Ctx.Le.kill_le {Γ : LftCtx}
    {α β : Option LftVar} (h : LftLe Γ β α) :
    Ctx.Le (Γ.kill β) (Γ.kill α) := by
  rcases β with _ | ⟨β⟩ | b
  · exact Ctx.Le.kill_self Γ α
  · rcases α with _ | ⟨α⟩ | a
    · exact Ctx.Le.kill_dead
        (LftDead.leDead LftDead.empty h)
    · refine ⟨fun c hc => (LftLe.assum (α := c.shorter)
          (Finset.mem_filter.mp hc).1).kill_mono (some (.free α)),
        fun x hlive => ?_⟩
      by_cases hx : LftLe Γ (some (.free x)) (some (.free β))
      · exact LftDead.leDead (LftDead.killed Γ (some α))
          ((LftLe.trans hx h).kill_mono (some (.free α)))
      · have hdead : ¬ LftLive Γ x :=
          fun hlv => hlive (LftLive.kill_some_iff.mpr ⟨hlv, hx⟩)
        exact (LftDead.mem hdead).kill_mono (some (.free α))
    · have hdead : LftDead Γ (some (.free β)) :=
        LftDead.of_not_liveNonempty (fun _ hb => by cases hb)
          (fun hlv => hlv.not_le_bound h)
      exact Ctx.Le.kill_dead hdead
  · exact Ctx.Le.kill_self Γ α

/-- Retarget the ghost type of a bottom on the right of shared subtyping. -/
private theorem SharedSubtype.retarget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a c : Value}
    (hcompat : Compat D a c) :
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
private theorem SharedSubtype.forget_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Value} :
    SharedSubtype D Δ Γ a (.bot a) :=
  SharedSubtype.bot rfl rfl (Compat.refl rfl)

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
            SharedSubtype.retarget (a := τ') (c := τ') Compat.refl
          have htarget : SharedSubtype D Δ (Γ0.kill β) τ' (.bot τ') :=
            hself.mono (Ctx.Le.kill_self Γ0 β)
          have hinnerKill := ih htarget
          have hinner : SharedSubtype D Δ Γ0 τ (.bot τ) :=
            hinnerKill.mono (Ctx.Le.kill_dead hdead)
          exact SharedSubtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
            (SharedSubtype.retarget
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
          have hinner := ih (SharedSubtype.retarget Compat.refl)
          exact SharedSubtype.shrLoanLeft rfl rfl
            (SharedSubtype.retarget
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
        (SharedSubtype.retarget
          (Compat.symm (Compat.mutLoan rfl Compat.refl)))
  | shrLoanLeft he0 he1 _ ih =>
      subst he0; subst he1
      have hinner := ih hb
      exact SharedSubtype.shrLoanLeft rfl rfl
        (SharedSubtype.retarget
          (Compat.symm (Compat.shrLoan rfl Compat.refl)))
  | @mutLoanRight Γ0 v0 v1 α τ τ' he0 he1 hs0 ih =>
      subst he0; subst he1
      cases hb with
      | @mutLoanDeadLeft _ _ _ δ σ _ he0' he1' hdead hs =>
          injection he0' with hδ hσ
          subst δ; subst σ
          subst he1'
          have hself : SharedSubtype D Δ Γ0 τ' (.bot τ') :=
            SharedSubtype.retarget (a := τ') (c := τ') Compat.refl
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
          exact ih (SharedSubtype.retarget Compat.refl)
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

/-! ### Observing boxed shapes through dead loans and conditionals

`Subtype-Trans` lets a derivation run through arbitrary intermediate values, so a
target of a given shape does not pin down the shape of the source by a single
rule. What survives is: the source admits that shape under the proof-only
logical observer `DeadLoanPeel`. `Subtype.box_right_peel` is the
resulting inversion principle for a boxed target — the transitivity-stable
alternative to a bare `cases` on the derivation. It currently has no callers
outside this module. -/

/-- A proof-only logical shape observer that peels dead mutable/shared loans,
    follows a reserved loan's future when its future-loan lifetime is dead, and
    observes either conditional alternative. Reservation lifetimes are not
    constrained: subtyping may shorten them before activation.

    Conditional observation is not operational branch selection or, by itself,
    a subtyping derivation. It records a possible shape in either alternative,
    without asserting that execution takes that branch. -/
inductive DeadLoanPeel (Γ : LftCtx) : Value → Value → Prop where
  | refl : ∀ {v w : Value}, v = w → DeadLoanPeel Γ v w
  | mutLoan : ∀ {v u w : Value} {α : Option LftVar},
      v = .mutLoan α u → LftDead Γ α → DeadLoanPeel Γ u w → DeadLoanPeel Γ v w
  | shrLoan : ∀ {v u w : Value} {α : Option LftVar},
      v = .shrLoan α u → LftDead Γ α → DeadLoanPeel Γ u w → DeadLoanPeel Γ v w
  | resLoan : ∀ {v w τ_p τ_c τ_f : Value} {α β : Option LftVar},
      v = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ β → DeadLoanPeel Γ τ_f w → DeadLoanPeel Γ v w
  | ifThenElseLeft : ∀ {v w τ₀ τ₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ → DeadLoanPeel Γ τ₀ w → DeadLoanPeel Γ v w
  | ifThenElseRight : ∀ {v w τ₀ τ₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ → DeadLoanPeel Γ τ₁ w → DeadLoanPeel Γ v w

/-- A value that is neither a loan nor a conditional is observed only as itself. -/
private theorem DeadLoanPeel.eq_of_not_loan {Γ : LftCtx} {v w : Value}
    (h : DeadLoanPeel Γ v w)
    (hm : ∀ α u, v ≠ .mutLoan α u) (hs : ∀ α u, v ≠ .shrLoan α u)
    (hr : ∀ α τ_p τ_c β τ_f, v ≠ .resLoan α τ_p τ_c β τ_f)
    (hc : ∀ s τ₀ τ₁, v ≠ .ifThenElse s τ₀ τ₁) : v = w := by
  cases h with
  | refl he => exact he
  | mutLoan he _ _ => exact absurd he (hm _ _)
  | shrLoan he _ _ => exact absurd he (hs _ _)
  | resLoan he _ _ => exact absurd he (hr _ _ _ _ _)
  | ifThenElseLeft he _ => exact absurd he (hc _ _ _)
  | ifThenElseRight he _ => exact absurd he (hc _ _ _)

/-- **Inverting a subtyping step whose target peels to a box.**

The source admits a boxed observation too, and the two contents are related.
Conditional congruence follows the target observation's matching alternative. The statement
is generalized over a weakening `Ctx.Le Γ Γ'` so that `Subtype-MutableLoan-Right`,
whose premise lives at `Γ.kill α`, can re-enter at the ambient context.

The induction additionally carries the hypothesis that every lifetime of the
enclosing shared-loan set `Α` is dead: `Subtype-SharedLoan` and
`Subtype-SharedLoan-Right` only ever extend `Α` with the lifetime of a *target*
shared loan the peel has just stripped, and stripping it required it to be dead.
The hypothesis is what makes the `Subtype-SharedLoan-Subsumed` case go through,
and it is vacuous at the `Α = ∅` of the statement. -/
private theorem Subtype.box_right_peel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ ∅ v₀ v₁) :
    ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' → ∀ {τ : Value}, DeadLoanPeel Γ' v₁ (.box τ) →
      ∃ σ, DeadLoanPeel Γ' v₀ (.box σ) ∧ Subtype D Δ Γ' ∅ σ τ := by
  intro Γ' hΓΓ' τ hpeel₀
  have hempty : ∀ β ∈ (∅ : LftSet), LftDead Γ' β := by simp
  refine Subtype.recSub
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' → (∀ β ∈ Α, LftDead Γ' β) →
        ∀ {τ : Value}, DeadLoanPeel Γ' v₁ (.box τ) →
          ∃ σ, DeadLoanPeel Γ' v₀ (.box σ) ∧ Subtype D Δ Γ' ∅ σ τ)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h hΓΓ' hempty hpeel₀
  case literalValue =>
      intros
      rename_i he₀ he₁ Γ' hΓ hdeadΑ τ hpeel
      subst he₁
      have he := hpeel.eq_of_not_loan (by simp [Literal.Val.toType])
        (by simp [Literal.Val.toType]) (by simp [Literal.Val.toType])
        (by simp [Literal.Val.toType])
      simp [Literal.Val.toType] at he
  case symbolicElim =>
      intros
      rename_i he₀ he₁ Γ' hΓ hdeadΑ τ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case symbolicSubtype =>
      intros
      rename_i he₀ he₁ h ih Γ' hΓ hdeadΑ τ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case ifThenElse =>
      intros
      rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Γ' hΓ hdeadΑ τ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | ifThenElseLeft he hrest =>
          injection he
          subst_vars
          obtain ⟨σ, hp, hs⟩ := ih₀ hΓ hdeadΑ hrest
          exact ⟨σ, .ifThenElseLeft rfl hp, hs⟩
      | ifThenElseRight he hrest =>
          injection he
          subst_vars
          obtain ⟨σ, hp, hs⟩ := ih₁ hΓ hdeadΑ hrest
          exact ⟨σ, .ifThenElseRight rfl hp, hs⟩
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intro _ _ _ _ he₀ _ _ _ _ hpeel
      subst he₀
      exact ⟨_, hpeel, .refl rfl⟩
  case resLoan =>
      intros
      rename_i he₀ he₁ _ hβ _ _ _ _ _ ihf _ hΓ hdeadΑ _ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he hd hrest =>
          injection he
          subst_vars
          obtain ⟨σ, hp, hs⟩ := ihf hΓ hdeadΑ hrest
          exact ⟨σ, .resLoan rfl (LftDead.leDead hd (hΓ.lftLe hβ)) hp, hs⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case resBorrow =>
      intros
      rename_i he₁ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ _ _ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he hd hrest =>
          injection he
          subst_vars
          exact ⟨_, .resLoan rfl hd hrest, .refl rfl⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case resBorrowActivate =>
      intros
      rename_i he₁ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ _ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he hd hrest =>
          injection he
          subst_vars
          exact ⟨_, .mutLoan rfl hd hrest, .refl rfl⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case resBorrowRight =>
      intros
      rename_i he₁ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁ _ hΓ hdeadΑ _ hpeel
      obtain ⟨σ₁, hpeel₁, hs₁⟩ := ih₁ hΓ hdeadΑ hpeel
      obtain ⟨σ₀, hpeel₀, hs₀⟩ := ih₀ hΓ hdeadΑ hpeel₁
      exact ⟨σ₀, hpeel₀, .transRule hs₀ hs₁⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he hdead hrest =>
          injection he with hlft hu
          subst hlft; subst hu
          obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hrest
          exact ⟨σ, .mutLoan rfl (LftDead.leDead hdead (hΓ.lftLe hle)) hpeel₀, hs⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case shrLoan =>
      intro _ Α _ _ _ β _ _ he₀ he₁ hle _ ih Γ'' hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | shrLoan he hdead hrest =>
          injection he with hlft hu
          subst hlft; subst hu
          have hdeadβ : ∀ γ ∈ insert β Α, LftDead Γ'' γ := by
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact hdead
            · exact hdeadΑ γ hγ
          obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadβ hrest
          exact ⟨σ, .shrLoan rfl (LftDead.leDead hdead (hΓ.lftLe hle)) hpeel₀, hs⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hpeel
      refine ⟨σ, .shrLoan rfl ?_ hpeel₀, hs⟩
      exact LftDead.leDead (hdeadΑ _ hmem) (hΓ.lftLe hle)
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ hs _ _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      have he := hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)
      injection he with hτ
      subst hτ
      exact ⟨_, .refl rfl, (hs.mono hΓ).to_empty_alpha hdeadΑ⟩
  case tuple =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case bot =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hpeel
      exact ⟨σ, .mutLoan rfl (hΓ.lftDead hdead) hpeel₀, hs⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hpeel
      exact ⟨σ, .shrLoan rfl (hΓ.lftDead hdead) hpeel₀, hs⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ _ ih _ _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he hdead hrest =>
          injection he with hlft hu
          subst hlft; subst hu
          exact ih ((hΓ.kill _).trans (Ctx.Le.kill_dead hdead)) hdeadΑ hrest
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he _ hrest =>
          injection he with hlft hu
          subst hlft; subst hu
          exact ih hΓ hdeadΑ hrest
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case shrLoanRight =>
      intro _ Α _ _ α _ _ he₀ he₁ _ ih Γ'' hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | shrLoan he hdead hrest =>
          injection he with hlft hu
          subst hlft; subst hu
          have hdeadα : ∀ γ ∈ insert α Α, LftDead Γ'' γ := by
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact hdead
            · exact hdeadΑ γ hγ
          exact ih hΓ hdeadα hrest
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case adt =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case cons =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case consAdt =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case adtStruct =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case fnPtr =>
      intros
      rename_i he₁ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case covariant | contravariant | invariant => intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fResLoan | fResBorrow
    | fAdt | fCons | fStruct | fBot | fFnPtr =>
      intros; trivial

end BorrowCheck.BC

end
