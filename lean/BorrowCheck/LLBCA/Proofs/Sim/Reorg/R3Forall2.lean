module

public import Mathlib.Data.List.Forall2

/-!
# Pointwise access to `List.Forall₂`

Proof-only helpers shared by the retargeting proofs (`Reorg/RetargetOne.lean`, `Reorg/RevealFit.lean`,
`Call/Framing/LayoutRestore.lean`, `Call/Framing/LayoutRestoreKill.lean`) and the lifetime-ending
proofs (`Reorg/EndLifetimes/Finish.lean`, `Reorg/EndLifetimes/Core/FksExit.lean`).
-/

@[expose] public section

/-- The elements at the same index of two lists related by `List.Forall₂` are related. -/
theorem List.Forall₂.rel_of_getElem? {A B : Type} {R : A → B → Prop} :
    ∀ {xs : List A} {ys : List B}, List.Forall₂ R xs ys →
      ∀ {i : Nat} {x : A} {y : B}, xs[i]? = some x → ys[i]? = some y → R x y
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons hh _, 0, _, _, hx, hy => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy
      exact hh
  | _, _, .cons _ ht, i + 1, _, _, hx, hy => by
      simp only [List.getElem?_cons_succ] at hx hy
      exact List.Forall₂.rel_of_getElem? ht hx hy

/-- An element of the right list of a `List.Forall₂` is related to the element at the same index
    of the left list. -/
theorem List.Forall₂.exists_of_getElem?_right {A B : Type} {R : A → B → Prop} :
    ∀ {xs : List A} {ys : List B}, List.Forall₂ R xs ys →
      ∀ {i : Nat} {y : B}, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hh _, 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, hh⟩
  | _, _, .cons _ ht, i + 1, _, h => by
      simp only [List.getElem?_cons_succ] at h ⊢
      exact List.Forall₂.exists_of_getElem?_right ht h

/-- An element of the left list of a `List.Forall₂` is related to the element at the same index
    of the right list. -/
theorem List.Forall₂.exists_of_getElem?_left {A B : Type} {R : A → B → Prop} :
    ∀ {xs : List A} {ys : List B}, List.Forall₂ R xs ys →
      ∀ {i : Nat} {x : A}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hh _, 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, hh⟩
  | _, _, .cons _ ht, i + 1, _, h => by
      simp only [List.getElem?_cons_succ] at h ⊢
      exact List.Forall₂.exists_of_getElem?_left ht h

/-- The optional elements at the same index of two lists related by `List.Forall₂` are related. -/
theorem List.Forall₂.getElem?_rel {A B : Type} {R : A → B → Prop} :
    ∀ {xs : List A} {ys : List B}, List.Forall₂ R xs ys → ∀ i : Nat, Option.Rel R xs[i]? ys[i]?
  | _, _, .nil, _ => by simp
  | _, _, .cons h _, 0 => by simpa using Option.Rel.some h
  | _, _, .cons _ t, i + 1 => by simpa using List.Forall₂.getElem?_rel t i

end
