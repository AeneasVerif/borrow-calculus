module

public import BorrowCheck.BC.Proofs.ReplaceBot
public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.Declarations

@[expose] public section

/-! # The `⊥` shape of a BC type survives lifetime renaming (proof layer)

Round 19, `reports/bc3-w1-r19.md` (prepared for the Unfold/reveal half of P3's rename case;
its rename use was removed in round 20, `reports/bc3-w1-r20.md` §4). Round 21: the skeleton
keeps conditional types, and serves `BC.Value.StructAtI` (P3's structural paths, F2, defined
here) across a change of the lifetime arguments (`BC.TypeDecl.fieldTypes_structAtI_lfts`, the
header change of an outer LOWER). `BC.Value.botShape τ` keeps only the structural nodes of `τ`
(box, tuple, constructor fields, mutable-borrow content) and its `⊥`s. It erases lifetimes,
layout annotations and every other node. A structural path reaches a `⊥` in `τ` iff it reaches
one in `botShape τ` (`BC.Value.StructAt.botShape`, `BC.Value.StructAt.of_botShape`). The shape is
invariant under `mapOptLifetimesNoLayout` (`renameBC`) and under the lifetime and type arguments
of a declaration's instantiation, up to their shapes (`BC.Value.botShape_substDecl`). Hence a
`⊥` along a structural path of a field typing survives renaming the folded value's header
(`BC.TypeDecl.fieldTypes_botShape_rename`). -/

namespace BorrowCheck.BC

/-- The `⊥` skeleton of a BC type: the structural nodes and the `⊥`s, nothing else. -/
def Value.botShape : Value → Value
  | .box τ => .box τ.botShape
  | .tuple τs => .tuple (τs.map Value.botShape)
  | .cons T n _ υs => .cons T n [] (υs.map Value.botShape)
  | .mutBorrow _ _ τ_c => .mutBorrow none (.var "") τ_c.botShape
  | .bot _ => .bot (.var "")
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.botShape τ₁.botShape
  | _ => .var ""

/-- A structural path reaching a `⊥` reaches one in the skeleton. -/
theorem Value.StructAt.botShape {τ : Value} {P : PathElems} {A : Value}
    (h : Value.StructAt τ P (.bot A)) : Value.StructAt τ.botShape P (.bot (.var "")) := by
  generalize hm : Value.bot A = m at h
  induction h with
  | nil =>
      subst hm
      simp only [Value.botShape]
      exact .nil
  | box _ ih =>
      simp only [Value.botShape]
      exact .box (ih hm)
  | tuple hget _ ih =>
      simp only [Value.botShape]
      exact .tuple (by rw [List.getElem?_map, hget]; rfl) (ih hm)
  | cons hget _ ih =>
      simp only [Value.botShape]
      exact .cons (by rw [List.getElem?_map, hget]; rfl) (ih hm)
  | mutBorrow _ ih =>
      simp only [Value.botShape]
      exact .mutBorrow (ih hm)

/-- A structural path reaching a `⊥` in the skeleton reaches one in the type. -/
theorem Value.StructAt.of_botShape {σ : Value} {P : PathElems} {B : Value}
    (h : Value.StructAt σ P (.bot B)) :
    ∀ {τ : Value}, τ.botShape = σ → ∃ A, Value.StructAt τ P (.bot A) := by
  generalize hm : Value.bot B = m at h
  induction h with
  | nil =>
      subst hm
      intro τ hτ
      cases τ with
      | bot A => exact ⟨A, .nil⟩
      | box | tuple | cons | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ
  | box _ ih =>
      intro τ hτ
      cases τ with
      | box τ₁ =>
          simp only [Value.botShape, Value.box.injEq] at hτ
          obtain ⟨A, hA⟩ := ih hm hτ
          exact ⟨A, .box hA⟩
      | bot | tuple | cons | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ
  | tuple hget _ ih =>
      intro τ hτ
      cases τ with
      | tuple τs =>
          simp only [Value.botShape, Value.tuple.injEq] at hτ
          subst hτ
          rw [List.getElem?_map] at hget
          obtain ⟨τ₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨A, hA⟩ := ih hm rfl
          exact ⟨A, .tuple h₁ hA⟩
      | bot | box | cons | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ
  | cons hget _ ih =>
      intro τ hτ
      cases τ with
      | cons T n τs υs =>
          simp only [Value.botShape, Value.cons.injEq] at hτ
          obtain ⟨rfl, rfl, -, rfl⟩ := hτ
          rw [List.getElem?_map] at hget
          obtain ⟨υ, h₁, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨A, hA⟩ := ih hm rfl
          exact ⟨A, .cons h₁ hA⟩
      | bot | box | tuple | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ
  | mutBorrow _ ih =>
      intro τ hτ
      cases τ with
      | mutBorrow α p c =>
          simp only [Value.botShape, Value.mutBorrow.injEq] at hτ
          obtain ⟨A, hA⟩ := ih hm hτ.2.2
          exact ⟨A, .mutBorrow hA⟩
      | bot | box | tuple | cons | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ

/-- `renameBC`'s map keeps the skeleton. -/
theorem Value.botShape_mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime)
    (τ : Value) : (τ.mapOptLifetimesNoLayout g).botShape = τ.botShape := by
  apply Value.rec
    (motive_1 := fun τ => (τ.mapOptLifetimesNoLayout g).botShape = τ.botShape)
    (motive_2 := fun vs =>
      (vs.map (Value.mapOptLifetimesNoLayout g)).map Value.botShape = vs.map Value.botShape)
    (t := τ)
  case tuple =>
    intro vs ih
    simp only [Value.mapOptLifetimesNoLayout, Value.botShape, List.map_map] at ih ⊢
    rw [ih]
  case cons =>
    intro T n τs υs _ ih
    simp only [Value.mapOptLifetimesNoLayout, Value.botShape, List.map_map] at ih ⊢
    rw [ih]
  case box =>
    intro τ ih
    simp only [Value.mapOptLifetimesNoLayout, Value.botShape, ih]
  case mutBorrow =>
    intro α p c _ ih
    simp only [Value.mapOptLifetimesNoLayout, Value.botShape, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.mapOptLifetimesNoLayout, Value.botShape, ih₀, ih₁]
  case lit | var | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | adt | bot | fnPtr
    | symbolic =>
    intros
    simp only [Value.mapOptLifetimesNoLayout, Value.botShape]
  case nil => rfl
  case cons =>
    intro v vs ih ihs
    simp only [List.map_cons]
    rw [ih, ihs]

/-- The skeleton of an instantiated declared type depends on the type arguments only through
    their skeletons, and not on the lifetime arguments. -/
theorem Value.botShape_substDecl (T_d : TypeDecl) (τ : Value) :
    ∀ (l₁ l₂ : List (Option LftVar)) (τs₁ τs₂ : List Value),
      (∀ a, ((T_d.tyArg τs₁ a).getD (.var a)).botShape =
        ((T_d.tyArg τs₂ a).getD (.var a)).botShape) →
      (τ.substDecl T_d l₁ τs₁).botShape = (τ.substDecl T_d l₂ τs₂).botShape := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (l₁ l₂ : List (Option LftVar)) (τs₁ τs₂ : List Value),
      (∀ a, ((T_d.tyArg τs₁ a).getD (.var a)).botShape =
        ((T_d.tyArg τs₂ a).getD (.var a)).botShape) →
      (τ.substDecl T_d l₁ τs₁).botShape = (τ.substDecl T_d l₂ τs₂).botShape)
    (motive_2 := fun vs => ∀ (l₁ l₂ : List (Option LftVar)) (τs₁ τs₂ : List Value),
      (∀ a, ((T_d.tyArg τs₁ a).getD (.var a)).botShape =
        ((T_d.tyArg τs₂ a).getD (.var a)).botShape) →
      (vs.map (Value.substDecl T_d l₁ τs₁)).map Value.botShape =
        (vs.map (Value.substDecl T_d l₂ τs₂)).map Value.botShape)
    (t := τ)
  case var =>
    intro a l₁ l₂ τs₁ τs₂ h
    simpa only [Value.substDecl] using h a
  case tuple =>
    intro vs ih l₁ l₂ τs₁ τs₂ h
    simp only [Value.substDecl, Value.botShape]
    rw [ih l₁ l₂ τs₁ τs₂ h]
  case mutBorrow =>
    intro α p c _ ihc l₁ l₂ τs₁ τs₂ h
    simp only [Value.substDecl, Value.botShape]
    rw [ihc l₁ l₂ τs₁ τs₂ h]
  case box =>
    intro τ ih l₁ l₂ τs₁ τs₂ h
    simp only [Value.substDecl, Value.botShape]
    rw [ih l₁ l₂ τs₁ τs₂ h]
  case cons =>
    intro T n τs υs _ ih l₁ l₂ τs₁ τs₂ h
    simp only [Value.substDecl, Value.botShape]
    rw [ih l₁ l₂ τs₁ τs₂ h]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ l₁ l₂ τs₁ τs₂ h
    simp only [Value.substDecl, Value.botShape]
    rw [ih₀ l₁ l₂ τs₁ τs₂ h, ih₁ l₁ l₂ τs₁ τs₂ h]
  case lit | symbolic | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | adt | bot | fnPtr =>
    intros
    simp only [Value.substDecl, Value.botShape]
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs l₁ l₂ τs₁ τs₂ h
    simp only [List.map_cons]
    rw [ih l₁ l₂ τs₁ τs₂ h, ihs l₁ l₂ τs₁ τs₂ h]

/-- A type argument looked up in mapped arguments is the mapped one. -/
theorem TypeDecl.tyArg_map (T_d : TypeDecl) (τs : List Value) (f : Value → Value) (a : String) :
    T_d.tyArg (τs.map f) a = (T_d.tyArg τs a).map f := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => rfl
  | some j => exact List.getElem?_map

/-- **The `⊥` skeleton of a constructor's field types survives renaming the header**: renaming
    the lifetime arguments and mapping the type arguments by `mapOptLifetimesNoLayout` (`renameBC`)
    keeps it. -/
theorem TypeDecl.fieldTypes_botShape_rename (T_d : TypeDecl) (n : Nat)
    (αs αs' : List (Option Lifetime)) (τs : List Value) (γs γs' : List (Option Lifetime))
    (g : Option Lifetime → Option Lifetime) :
    (T_d.fieldTypes n αs' (τs.map (Value.mapOptLifetimesNoLayout g)) γs').map Value.botShape =
      (T_d.fieldTypes n αs τs γs).map Value.botShape := by
  unfold TypeDecl.fieldTypes
  simp only [List.map_map]
  refine List.map_congr_left fun τ _ => ?_
  simp only [Function.comp_apply]
  refine Value.botShape_substDecl (T_d.ctorBinders n) τ _ _ _ _ fun a => ?_
  rw [TypeDecl.tyArg_map]
  cases (T_d.ctorBinders n).tyArg τs a with
  | none => rfl
  | some τ₀ => exact Value.botShape_mapOptLifetimesNoLayout g τ₀

/-- The skeleton of the field types also survives a `substLifetimes` of the arguments. -/
theorem Value.botShape_substLifetimes (σ : Lifetime → Lifetime) (τ : Value) :
    (τ.substLifetimes σ).botShape = τ.botShape := by
  apply Value.rec
    (motive_1 := fun τ => (τ.substLifetimes σ).botShape = τ.botShape)
    (motive_2 := fun vs =>
      (vs.map (Value.substLifetimes σ)).map Value.botShape = vs.map Value.botShape)
    (t := τ)
  case tuple =>
    intro vs ih
    simp only [Value.substLifetimes, Value.botShape, List.map_map] at ih ⊢
    rw [ih]
  case cons =>
    intro T n τs υs _ ih
    simp only [Value.substLifetimes, Value.botShape, List.map_map] at ih ⊢
    rw [ih]
  case box =>
    intro τ ih
    simp only [Value.substLifetimes, Value.botShape, ih]
  case mutBorrow =>
    intro α p c _ ih
    simp only [Value.substLifetimes, Value.botShape, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.substLifetimes, Value.botShape, ih₀, ih₁]
  case lit | var | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | adt | bot | fnPtr
    | symbolic =>
    intros
    simp only [Value.substLifetimes, Value.botShape]
  case nil => rfl
  case cons =>
    intro v vs ih ihs
    simp only [List.map_cons]
    rw [ih, ihs]


/-- Proof-only (round 20, F2): `BC.Value.StructAt` that may also enter either branch of a
    conditional type without consuming a path step. -/
inductive Value.StructAtI : Value → PathElems → Value → Prop
  | nil {τ : Value} : Value.StructAtI τ [] τ
  | box {τ u : Value} {P : PathElems} :
      Value.StructAtI τ P u → Value.StructAtI (.box τ) (.deref :: P) u
  | tuple {τs : List Value} {i : Nat} {τ u : Value} {P : PathElems} :
      τs[i]? = some τ → Value.StructAtI τ P u → Value.StructAtI (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Value} {k : Nat} {υ u : Value} {P : PathElems} :
      υs[k]? = some υ → Value.StructAtI υ P u →
      Value.StructAtI (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Value} {P : PathElems} :
      Value.StructAtI τ_c P u → Value.StructAtI (.mutBorrow α τ_p τ_c) (.deref :: P) u
  | ite₀ {s : SymbolId} {τ₀ τ₁ u : Value} {P : PathElems} :
      Value.StructAtI τ₀ P u → Value.StructAtI (.ifThenElse s τ₀ τ₁) P u
  | ite₁ {s : SymbolId} {τ₀ τ₁ u : Value} {P : PathElems} :
      Value.StructAtI τ₁ P u → Value.StructAtI (.ifThenElse s τ₀ τ₁) P u

theorem Value.StructAt.toI {τ u : Value} {P : PathElems} (h : Value.StructAt τ P u) :
    Value.StructAtI τ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hi _ ih => exact .tuple hi ih
  | cons hk _ ih => exact .cons hk ih
  | mutBorrow _ ih => exact .mutBorrow ih


/-- A conditional structural path reaching a `⊥` reaches one in the skeleton. -/
theorem Value.StructAtI.botShape {τ : Value} {P : PathElems} {A : Value}
    (h : Value.StructAtI τ P (.bot A)) : Value.StructAtI τ.botShape P (.bot (.var "")) := by
  generalize hm : Value.bot A = m at h
  induction h with
  | nil =>
      subst hm
      simp only [Value.botShape]
      exact .nil
  | box _ ih =>
      simp only [Value.botShape]
      exact .box (ih hm)
  | tuple hget _ ih =>
      simp only [Value.botShape]
      exact .tuple (by rw [List.getElem?_map, hget]; rfl) (ih hm)
  | cons hget _ ih =>
      simp only [Value.botShape]
      exact .cons (by rw [List.getElem?_map, hget]; rfl) (ih hm)
  | mutBorrow _ ih =>
      simp only [Value.botShape]
      exact .mutBorrow (ih hm)
  | ite₀ _ ih =>
      simp only [Value.botShape]
      exact .ite₀ (ih hm)
  | ite₁ _ ih =>
      simp only [Value.botShape]
      exact .ite₁ (ih hm)

/-- A conditional structural path reaching a `⊥` in the skeleton reaches one in the type. -/
theorem Value.StructAtI.of_botShape {σ : Value} {P : PathElems} {B : Value}
    (h : Value.StructAtI σ P (.bot B)) :
    ∀ {τ : Value}, τ.botShape = σ → ∃ A, Value.StructAtI τ P (.bot A) := by
  generalize hm : Value.bot B = m at h
  induction h with
  | nil =>
      subst hm
      intro τ hτ
      cases τ with
      | bot A => exact ⟨A, .nil⟩
      | box | tuple | cons | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ
  | box _ ih =>
      intro τ hτ
      cases τ with
      | box τ₁ =>
          simp only [Value.botShape, Value.box.injEq] at hτ
          obtain ⟨A, hA⟩ := ih hm hτ
          exact ⟨A, .box hA⟩
      | bot | tuple | cons | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ
  | tuple hget _ ih =>
      intro τ hτ
      cases τ with
      | tuple τs =>
          simp only [Value.botShape, Value.tuple.injEq] at hτ
          subst hτ
          rw [List.getElem?_map] at hget
          obtain ⟨τ₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨A, hA⟩ := ih hm rfl
          exact ⟨A, .tuple h₁ hA⟩
      | bot | box | cons | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ
  | cons hget _ ih =>
      intro τ hτ
      cases τ with
      | cons T n τs υs =>
          simp only [Value.botShape, Value.cons.injEq] at hτ
          obtain ⟨rfl, rfl, -, rfl⟩ := hτ
          rw [List.getElem?_map] at hget
          obtain ⟨υ, h₁, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨A, hA⟩ := ih hm rfl
          exact ⟨A, .cons h₁ hA⟩
      | bot | box | tuple | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ
  | mutBorrow _ ih =>
      intro τ hτ
      cases τ with
      | mutBorrow α p c =>
          simp only [Value.botShape, Value.mutBorrow.injEq] at hτ
          obtain ⟨A, hA⟩ := ih hm hτ.2.2
          exact ⟨A, .mutBorrow hA⟩
      | bot | box | tuple | cons | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow
      | resLoan | adt | fnPtr | symbolic | ifThenElse => simp [Value.botShape] at hτ
  | ite₀ _ ih =>
      intro τ hτ
      cases τ with
      | ifThenElse s τ₀ τ₁ =>
          simp only [Value.botShape, Value.ifThenElse.injEq] at hτ
          obtain ⟨A, hA⟩ := ih hm hτ.2.1
          exact ⟨A, .ite₀ hA⟩
      | bot | box | tuple | cons | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan
      | resBorrow | resLoan | adt | fnPtr | symbolic => simp [Value.botShape] at hτ
  | ite₁ _ ih =>
      intro τ hτ
      cases τ with
      | ifThenElse s τ₀ τ₁ =>
          simp only [Value.botShape, Value.ifThenElse.injEq] at hτ
          obtain ⟨A, hA⟩ := ih hm hτ.2.2
          exact ⟨A, .ite₁ hA⟩
      | bot | box | tuple | cons | mutBorrow | lit | var | mutLoan | shrBorrow | shrLoan
      | resBorrow | resLoan | adt | fnPtr | symbolic => simp [Value.botShape] at hτ

/-- **The `⊥` skeleton of a constructor's field types does not depend on the lifetime
    arguments** (round 21: the header change of an outer LOWER). -/
theorem TypeDecl.fieldTypes_botShape_lfts (T_d : TypeDecl) (n : Nat)
    (αs αs' : List (Option Lifetime)) (τs : List Value) (γs γs' : List (Option Lifetime)) :
    (T_d.fieldTypes n αs' τs γs').map Value.botShape =
      (T_d.fieldTypes n αs τs γs).map Value.botShape := by
  unfold TypeDecl.fieldTypes
  simp only [List.map_map]
  refine List.map_congr_left fun τ _ => ?_
  simp only [Function.comp_apply]
  exact Value.botShape_substDecl (T_d.ctorBinders n) τ _ _ _ _ fun _ => rfl

/-- A `⊥` along a conditional structural path of a field type survives changing the lifetime
    arguments of the instantiation. -/
theorem TypeDecl.fieldTypes_structAtI_lfts {T_d : TypeDecl} {n k : Nat}
    {αs αs' : List (Option Lifetime)} {τs : List Value} {γs γs' : List (Option Lifetime)}
    {P : PathElems} {A : Value}
    (hk' : k < (T_d.fieldTypes n αs' τs γs').length)
    (hk : k < (T_d.fieldTypes n αs τs γs).length)
    (h : Value.StructAtI (T_d.fieldTypes n αs' τs γs')[k] P (.bot A)) :
    ∃ A', Value.StructAtI (T_d.fieldTypes n αs τs γs)[k] P (.bot A') := by
  have he := congrArg (fun l => l[k]?) (TypeDecl.fieldTypes_botShape_lfts T_d n αs αs' τs γs γs')
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk,
    Option.map_some, Option.some.injEq] at he
  exact Value.StructAtI.of_botShape (he ▸ h.botShape) rfl

/-- Mapping the skeleton over two pointwise-equal-skeleton lists. -/
theorem List.map_botShape_eq_tu {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (h₁ : i < τs.length) (h₂ : i < τs'.length), τs'[i].botShape = τs[i].botShape) :
    τs'.map Value.botShape = τs.map Value.botShape :=
  List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by
    simp only [List.getElem_map]
    exact h i (by simpa using h₂) (by simpa using h₁)

/-- **Ending lifetimes keeps the `⊥` skeleton of a type** (round 22: the metadata End of an
    outer folded value's type arguments). -/
theorem Value.EndLifetimes.botShape_eq {D : DeclCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : Value.EndLifetimes D Γ τ τ') : τ'.botShape = τ.botShape := by
  induction h with
  | lit h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | var h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | tuple h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      simp only [Value.botShape]
      rw [List.map_botShape_eq_tu hlen fun i h₁ _ => ih i h₁]
  | adt h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | cons h₁ h₂ _ _ hlen _ ih =>
      subst h₁ h₂
      simp only [Value.botShape]
      rw [List.map_botShape_eq_tu hlen fun i h₁ _ => ih i h₁]
  | mutBorrowDead h₁ h₂ _ _ _ _ ihc =>
      subst h₁ h₂
      simp only [Value.botShape]
      rw [ihc]
  | mutBorrowLive h₁ h₂ _ _ _ _ ihc =>
      subst h₁ h₂
      simp only [Value.botShape]
      rw [ihc]
  | shrBorrowDead h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | shrBorrowLive h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | mutLoanDead h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | mutLoanLive h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | shrLoanDead h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | shrLoanLive h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | resBorrow h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | resLoan h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      simp only [Value.botShape]
      rw [ih]
  | bot h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | fnPtr h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | symbolic h₁ h₂ => subst h₁ h₂; simp [Value.botShape]
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      simp only [Value.botShape]
      rw [ih₀, ih₁]

/-- **A `⊥` along a conditional structural path of a field type survives ending the lifetimes of
    the instantiation** (round 22, the metadata End of an outer folded value): the lifetime
    arguments change freely (`TypeDecl.fieldTypes_botShape_lfts`) and the type arguments by
    `End`, which keeps their skeletons (`Value.EndLifetimes.botShape_eq`). -/
theorem TypeDecl.fieldTypes_structAtI_end {D : DeclCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {n k : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {γs γs' : List (Option Lifetime)} {P : PathElems} {A : Value}
    (hlen : τs.length = τs'.length)
    (hall : ∀ i (h₁ : i < τs.length) (h₂ : i < τs'.length), Value.EndLifetimes D Γ τs[i] τs'[i])
    (hk' : k < (T_d.fieldTypes n αs' τs' γs').length)
    (hk : k < (T_d.fieldTypes n αs τs γs).length)
    (h : Value.StructAtI (T_d.fieldTypes n αs' τs' γs')[k] P (.bot A)) :
    ∃ A', Value.StructAtI (T_d.fieldTypes n αs τs γs)[k] P (.bot A') := by
  have hmap : (T_d.fieldTypes n αs' τs' γs').map Value.botShape =
      (T_d.fieldTypes n αs τs γs).map Value.botShape := by
    unfold TypeDecl.fieldTypes
    simp only [List.map_map]
    refine List.map_congr_left fun τ _ => ?_
    simp only [Function.comp_apply]
    refine Value.botShape_substDecl (T_d.ctorBinders n) τ _ _ _ _ fun a => ?_
    unfold TypeDecl.tyArg
    cases (T_d.ctorBinders n).typeVars.findIdx? (fun b => b.name = a) with
    | none => rfl
    | some j =>
        dsimp only
        by_cases hj : j < τs.length
        · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hlen ▸ hj)]
          exact Value.EndLifetimes.botShape_eq (hall j hj (hlen ▸ hj))
        · have h₁ : τs.length ≤ j := Nat.le_of_not_lt hj
          have h₂ : τs'.length ≤ j := hlen ▸ h₁
          rw [List.getElem?_eq_none h₁, List.getElem?_eq_none h₂]
  have he := congrArg (fun l => l[k]?) hmap
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk,
    Option.map_some, Option.some.injEq] at he
  exact Value.StructAtI.of_botShape (he ▸ h.botShape) rfl

end BorrowCheck.BC

end
