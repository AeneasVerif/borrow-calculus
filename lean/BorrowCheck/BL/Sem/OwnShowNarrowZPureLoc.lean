module

public import BorrowCheck.BL.Sem.NomLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc
public import BorrowCheck.BL.Spec.FromBCShared

@[expose] public noncomputable section

/-! Narrowing a declared type at a path of tuple fields, constructor fields and boxes to the constructor of the tag
    found there, for a code whose nodes on the path are reached through addresses only; firmness up to lenders. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead dead_mono)

/-- A step inside a value: a tuple field, a field of a constructor node, a box, or the content of a loan. -/
inductive SStep where
  | tup (i : Nat)
  | con (n j : Nat)
  | box
  | loan

theorem forall₂_set_of {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} {i : Nat} {b : β}
    (h : List.Forall₂ R l₁ l₂) (hi : i < l₁.length) (hab : R l₁[i] b) : List.Forall₂ R l₁ (l₂.set i b) := by
  have := forall₂_set hab (i := i) h
  rwa [List.set_getElem_self] at this

variable [Adts] {D : DeclCtx} [AdtsDecls D] {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
  {ι : Interp CAtom} {W : Type} [Worlds W CAtom]

/-- The constructor type of tag `n` of `T⟨αs, τs⟩`. -/
abbrev ctorTy (T_d : TypeDecl) (T : String) (αs : List (Option Lifetime)) (τs : List Ty) (n : Nat) : Ty :=
  .cons T n τs ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs)))

theorem instAlts_mem {n : Nat} {xs : List (Share CAtom BCK Shape)} (h : (n, xs) ∈ instAlts ι T_d αs τs) :
    n < T_d.constructors.length ∧ shareIn ι (ctorTy T_d T αs τs n) = .con (.adt T (τs.map ι.shapeOf)) n xs := by
  unfold instAlts at h
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  simp only [List.length_mapIdx] at hi
  simp only [List.getElem_mapIdx, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hc : T_d.ctor i = T_d.constructors[i] := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hi]
  refine ⟨hi, ?_⟩
  rw [shareIn_cons, hc, List.map_map]
  rfl

end BorrowCheck.BL

