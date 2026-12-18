/-
  BorrowCheck.BC.Termination — termination measure for the predicates that open
  function-pointer binders

  Several predicates of the reference (`doc/BC/04-lifetimes.typ`,
  `doc/BC/13-well-formed.typ`,
  `doc/BC/17-strong-reorg.typ`, `doc/Proofs/llbca.typ`) recurse on
  `open(βs, τ)` when they go inside a function pointer, which is not a structural
  subterm. They are defined by well-founded recursion on `Ty.size`, a size
  which ignores the contents of the lifetimes (every lifetime slot counts for
  one), so that opening a binder preserves it.

  This module is the only definition-support module allowed to contain
  theorems: the termination proofs of the definitions need them.
-/
module

public import BorrowCheck.BC.Ty

@[expose] public section

namespace BorrowCheck.BC

mutual
/-- The size of a type, ignoring the contents of its lifetimes. -/
def Ty.size : Ty → Nat
  | .lit _ => 1
  | .var _ => 1
  | .tuple τs => 1 + Tys.size τs
  | .mutBorrow _ τ_p τ_c => 2 + τ_p.size + τ_c.size
  | .shrBorrow _ τ => 2 + τ.size
  | .mutLoan _ τ => 2 + τ.size
  | .shrLoan _ τ => 2 + τ.size
  | .resBorrow _ τ_p _ τ_f => 3 + τ_p.size + τ_f.size
  | .resLoan _ τ_p τ_c _ τ_f => 3 + τ_p.size + τ_c.size + τ_f.size
  | .box τ => 1 + τ.size
  | .adt _ _ τs => 1 + Tys.size τs
  | .cons _ _ τs υs => 1 + Tys.size τs + Tys.size υs
  | .bot τ => 1 + τ.size
  | .fnPtr _ _ τs τ => 1 + Tys.size τs + τ.size
  | .symbolic _ _ => 1
  | .ifThenElse _ τ₀ τ₁ => 1 + τ₀.size + τ₁.size
  | .variants _ τs V => 1 + Tys.size τs + Variants.size V

/-- The size of a list of types (every cell counts for one, so that the size of
    a list is larger than the size of each of its elements). -/
def Tys.size : List Ty → Nat
  | [] => 0
  | τ :: τs => 1 + τ.size + Tys.size τs

/-- The size of a set of variants (every cell counts for one). -/
def Variants.size : List (Option (List Ty)) → Nat
  | [] => 0
  | υs? :: V => 1 + OptTys.size υs? + Variants.size V

/-- The size of optional field types. -/
def OptTys.size : Option (List Ty) → Nat
  | none => 0
  | some υs => 1 + Tys.size υs
end

mutual
theorem Ty.size_openLft (k : Nat) (βs : List (Option Lifetime)) :
    ∀ τ : Ty, (τ.open βs k).size = τ.size
  | .lit _ => by simp [Ty.open, Ty.size]
  | .var _ => by simp [Ty.open, Ty.size]
  | .tuple τs => by
      simp only [Ty.open, Ty.size, Tys.size_map_openLft k βs τs]
  | .mutBorrow _ τ_p τ_c => by
      simp only [Ty.open, Ty.size, Ty.size_openLft k βs τ_p,
        Ty.size_openLft k βs τ_c]
  | .shrBorrow _ τ => by simp only [Ty.open, Ty.size, Ty.size_openLft k βs τ]
  | .mutLoan _ τ => by simp only [Ty.open, Ty.size, Ty.size_openLft k βs τ]
  | .shrLoan _ τ => by simp only [Ty.open, Ty.size, Ty.size_openLft k βs τ]
  | .resBorrow _ τ_p _ τ_f => by
      simp only [Ty.open, Ty.size, Ty.size_openLft k βs τ_p,
        Ty.size_openLft k βs τ_f]
  | .resLoan _ τ_p τ_c _ τ_f => by
      simp only [Ty.open, Ty.size, Ty.size_openLft k βs τ_p,
        Ty.size_openLft k βs τ_c, Ty.size_openLft k βs τ_f]
  | .box τ => by simp only [Ty.open, Ty.size, Ty.size_openLft k βs τ]
  | .adt _ _ τs => by
      simp only [Ty.open, Ty.size, Tys.size_map_openLft k βs τs]
  | .cons _ _ τs υs => by
      simp only [Ty.open, Ty.size, Tys.size_map_openLft k βs τs,
        Tys.size_map_openLft k βs υs]
  | .bot τ => by simp only [Ty.open, Ty.size, Ty.size_openLft k βs τ]
  | .fnPtr _ _ τs τ => by
      simp only [Ty.open, Ty.size, Tys.size_map_openLft (k + 1) βs τs,
        Ty.size_openLft (k + 1) βs τ]
  | .symbolic _ _ => by simp [Ty.open, Ty.size]
  | .ifThenElse _ τ₀ τ₁ => by
      simp only [Ty.open, Ty.size, Ty.size_openLft k βs τ₀,
        Ty.size_openLft k βs τ₁]
  | .variants _ τs V => by
      have hV := Variants.size_map_openLft k βs V
      simp only [Ty.open] at hV
      simp only [Ty.open, Ty.size, Tys.size_map_openLft k βs τs, hV]

theorem Tys.size_map_openLft (k : Nat) (βs : List (Option Lifetime)) :
    ∀ τs : List Ty, Tys.size (τs.map (Ty.open βs k)) = Tys.size τs
  | [] => by simp [Tys.size]
  | τ :: τs => by
      simp only [List.map_cons, Tys.size, Ty.size_openLft k βs τ,
        Tys.size_map_openLft k βs τs]

/-- Opening a binder preserves the size of a set of variants (stated through
    `Ty.open` on a set of variants, so as to share its `match`). -/
theorem Variants.size_map_openLft (k : Nat) (βs : List (Option Lifetime)) :
    ∀ V : List (Option (List Ty)),
      (match Ty.open βs k (.variants "" [] V) with
        | .variants _ _ V' => Variants.size V' = Variants.size V
        | _ => True)
  | [] => by simp [Ty.open, Variants.size]
  | υs? :: V => by
      have hV := Variants.size_map_openLft k βs V
      have hυs := OptTys.size_openLft k βs υs?
      simp only [Ty.open, List.map_cons, List.map_nil, Variants.size] at hV hυs ⊢
      rw [hυs, hV]

/-- Opening a binder preserves the size of optional field types. -/
theorem OptTys.size_openLft (k : Nat) (βs : List (Option Lifetime)) :
    ∀ υs? : Option (List Ty),
      (match Ty.open βs k (.variants "" [] [υs?]) with
        | .variants _ _ [υs?'] => OptTys.size υs?' = OptTys.size υs?
        | _ => True)
  | none => by simp [Ty.open, OptTys.size]
  | some υs => by
      simp only [Ty.open, List.map_cons, List.map_nil, OptTys.size,
        Tys.size_map_openLft k βs υs]
end

/-- Opening a binder preserves the size. -/
@[simp]
theorem Ty.size_openBody (βs : List (Option Lifetime)) (τ : Ty) :
    (τ.open βs).size = τ.size :=
  Ty.size_openLft 0 βs τ

/-- Opening a binder preserves the size of a list of types. -/
@[simp]
theorem Tys.size_map_openBody (βs : List (Option Lifetime)) (τs : List Ty) :
    Tys.size (τs.map (·.open βs)) = Tys.size τs :=
  Tys.size_map_openLft 0 βs τs

/-- An element of a list is smaller than the list. -/
theorem Tys.size_lt_of_mem {τ : Ty} :
    ∀ {τs : List Ty}, τ ∈ τs → τ.size < Tys.size τs
  | [], h => by simp at h
  | τ' :: τs, h => by
      simp only [Tys.size]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := Tys.size_lt_of_mem h
        omega

/-- An element of a list is smaller than the list. -/
theorem Tys.size_getElem_lt {τs : List Ty} {i : Nat} (hi : i < τs.length) :
    τs[i].size < Tys.size τs :=
  Tys.size_lt_of_mem (List.getElem_mem hi)

/-- The field types of a variant are smaller than the set of variants. -/
theorem Variants.size_lt_of_mem {υs : List Ty} :
    ∀ {V : List (Option (List Ty))}, some υs ∈ V → Tys.size υs < Variants.size V
  | [], h => by simp at h
  | υs? :: V, h => by
      simp only [Variants.size]
      rcases List.mem_cons.mp h with h | h
      · subst h
        simp only [OptTys.size]
        omega
      · have := Variants.size_lt_of_mem h
        omega

/-- `decreasing_by` tactic for the definitions by well-founded recursion on
    `Ty.size` / `Tys.size` (including the recursion into the field types of a
    set of variants). -/
macro "value_size_decreasing" : tactic =>
  `(tactic| (
    all_goals
      simp only [Ty.size, Tys.size, Ty.size_openBody,
        Tys.size_map_openBody] at *
    all_goals
      first
        | omega
        | (have := Tys.size_lt_of_mem (by assumption); omega)
        | (have := Tys.size_getElem_lt (by assumption); omega)
        | (have := Tys.size_lt_of_mem (List.getElem_mem (by assumption)); omega)
        | (have := Variants.size_lt_of_mem (by assumption)
           have := Tys.size_lt_of_mem (by assumption)
           omega)))

end BorrowCheck.BC

end
