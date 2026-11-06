/-
  BorrowCheck.BC.Proofs.TyVars — the type variables of a type (`Value.tyvars`)
  contain those of its components.
-/
module

public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Proofs.Subtyping

@[expose] public section

namespace BorrowCheck.BC

theorem foldl_union_mem {τs : List Value} {f : Value → Finset String}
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

theorem foldl_union_sub {τs : List Value} {f : Value → Finset String} {τ : Value}
    (hτ : τ ∈ τs) : f τ ⊆ τs.foldl (fun acc τ => acc ∪ f τ) ∅ := by
  intro x hx
  exact foldl_union_mem.mpr (.inr ⟨τ, hτ, hx⟩)

theorem Value.tyvars_tuple_sub {τs : List Value} {τ : Value} (hτ : τ ∈ τs) :
    τ.tyvars ⊆ (Value.tuple τs).tyvars := by
  simp only [Value.tyvars]
  exact foldl_union_sub hτ

theorem Value.tyvars_adt_sub {T : String} {αs : List (Option LftVar)}
    {τs : List Value} {τ : Value} (hτ : τ ∈ τs) :
    τ.tyvars ⊆ (Value.adt T αs τs).tyvars := by
  simp only [Value.tyvars]
  exact foldl_union_sub hτ

theorem Value.tyvars_cons_sub {T : String} {n : Nat} {τs υs : List Value}
    {υ : Value} (hυ : υ ∈ υs) :
    υ.tyvars ⊆ (Value.cons T n τs υs).tyvars := by
  simp only [Value.tyvars]
  exact foldl_union_sub hυ

theorem Value.tyvars_fnPtr_in_sub {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ τ' : Value}
    (hτ' : τ' ∈ τs) :
    τ'.tyvars ⊆ (Value.fnPtr n C τs τ).tyvars := by
  simp only [Value.tyvars]
  exact (foldl_union_sub hτ').trans Finset.subset_union_left

theorem Value.tyvars_fnPtr_out_sub {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value} :
    τ.tyvars ⊆ (Value.fnPtr n C τs τ).tyvars := by
  simp only [Value.tyvars]
  exact Finset.subset_union_right

end BorrowCheck.BC
end
