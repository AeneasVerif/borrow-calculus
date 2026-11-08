/-
  BorrowCheck.BC.Proofs.TyVars — the type variables of a type (`Ty.typeVars`)
  contain those of its components.
-/
module

public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Proofs.Subtyping

@[expose] public section

namespace BorrowCheck.BC

theorem foldl_union_mem {τs : List Ty} {f : Ty → Finset String}
    {acc : Finset String} {x : String} :
    x ∈ τs.foldl (fun acc τ => acc ∪ f τ) acc ↔ x ∈ acc ∨ ∃ τ ∈ τs, x ∈ f τ := by
  induction τs generalizing acc with
  | nil => simp
  | cons τ τs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨τ', hτ', h⟩)
        · exact .inl h
        · exact .inr ⟨τ, .inl rfl, h⟩
        · exact .inr ⟨τ', .inr hτ', h⟩
      · rintro (h | ⟨τ', (rfl | hτ'), h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr ⟨τ', hτ', h⟩

theorem foldl_union_sub {τs : List Ty} {f : Ty → Finset String} {τ : Ty}
    (hτ : τ ∈ τs) : f τ ⊆ τs.foldl (fun acc τ => acc ∪ f τ) ∅ := by
  intro x hx
  exact foldl_union_mem.mpr (.inr ⟨τ, hτ, hx⟩)

theorem Ty.typeVars_tuple_sub {τs : List Ty} {τ : Ty} (hτ : τ ∈ τs) :
    τ.typeVars ⊆ (Ty.tuple τs).typeVars := by
  simp only [Ty.typeVars]
  exact foldl_union_sub hτ

theorem Ty.typeVars_adt_sub {T : String} {αs : List (Option LftVar)}
    {τs : List Ty} {τ : Ty} (hτ : τ ∈ τs) :
    τ.typeVars ⊆ (Ty.adt T αs τs).typeVars := by
  simp only [Ty.typeVars]
  exact foldl_union_sub hτ

theorem Ty.typeVars_cons_sub {T : String} {n : Nat} {τs υs : List Ty}
    {υ : Ty} (hυ : υ ∈ υs) :
    υ.typeVars ⊆ (Ty.cons T n τs υs).typeVars := by
  simp only [Ty.typeVars]
  exact foldl_union_sub hυ

theorem Ty.typeVars_fnPtr_in_sub {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ τ' : Ty}
    (hτ' : τ' ∈ τs) :
    τ'.typeVars ⊆ (Ty.fnPtr n C τs τ).typeVars := by
  simp only [Ty.typeVars]
  exact (foldl_union_sub hτ').trans Finset.subset_union_left

theorem Ty.typeVars_fnPtr_out_sub {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
    τ.typeVars ⊆ (Ty.fnPtr n C τs τ).typeVars := by
  simp only [Ty.typeVars]
  exact Finset.subset_union_right

end BorrowCheck.BC
end
