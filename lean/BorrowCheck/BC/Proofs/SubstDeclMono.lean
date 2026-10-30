module

public import BorrowCheck.BC.Proofs.SubstDeclSyntax

@[expose] public section

/-!
# Instantiation is monotone in the lifetimes of its arguments

If every lifetime argument and every type argument of a first instantiation has its lifetimes
among those of the corresponding argument of a second one, the instantiated declared type has
its lifetimes among those of the second instantiation (`Value.substDecl_lifetimes_mono`). Used
for the field types of an ADT whose arguments are ended (`TypeDecl.fieldTypes_lifetimes_mono`).
-/

namespace BorrowCheck.BC

/-- Pointwise inclusion of the free lifetimes of two lifetime-argument lists. -/
def LftArgsLe (αs₁ αs₂ : List (Option LftVar)) : Prop :=
  αs₁.length = αs₂.length ∧
    ∀ i (h₁ : i < αs₁.length) (h₂ : i < αs₂.length),
      LftVar.freeLifetimes αs₁[i] ⊆ LftVar.freeLifetimes αs₂[i]

/-- Pointwise inclusion of the lifetimes of two type-argument lists. -/
def TyArgsLe (τs₁ τs₂ : List Value) : Prop :=
  τs₁.length = τs₂.length ∧
    ∀ j (h₁ : j < τs₁.length) (h₂ : j < τs₂.length), τs₁[j].lifetimes ⊆ τs₂[j].lifetimes

private theorem LftArgsLe.shift {αs₁ αs₂ : List (Option LftVar)} (h : LftArgsLe αs₁ αs₂)
    (c : Nat) :
    LftArgsLe (αs₁.map (·.map (LftVar.shift c))) (αs₂.map (·.map (LftVar.shift c))) := by
  refine ⟨by simp [h.1], fun i h₁ h₂ => ?_⟩
  simp only [List.getElem_map, LftVar.freeLifetimes_map_shift]
  exact h.2 i (by simpa using h₁) (by simpa using h₂)

private theorem TyArgsLe.shift {τs₁ τs₂ : List Value} (h : TyArgsLe τs₁ τs₂) (c : Nat) :
    TyArgsLe (τs₁.map (Value.shiftLft c)) (τs₂.map (Value.shiftLft c)) := by
  refine ⟨by simp [h.1], fun j h₁ h₂ => ?_⟩
  simp only [List.getElem_map, Value.lifetimes_shiftLft]
  exact h.2 j (by simpa using h₁) (by simpa using h₂)

private theorem TypeDecl.substLftVar_mono {T_d : TypeDecl} {αs₁ αs₂ : List (Option LftVar)}
    (h : LftArgsLe αs₁ αs₂) (a : Option LftVar) :
    LftVar.freeLifetimes (T_d.substLftVar αs₁ a) ⊆
      LftVar.freeLifetimes (T_d.substLftVar αs₂ a) := by
  rcases a with _ | ⟨β⟩ | b
  · exact Finset.Subset.refl _
  · simp only [TypeDecl.substLftVar, TypeDecl.lftArg]
    split
    · rename_i i _
      by_cases hi : i < αs₁.length
      · have hi₂ : i < αs₂.length := h.1 ▸ hi
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₂]
        exact h.2 i hi hi₂
      · rw [List.getElem?_eq_none (by omega)]
        simp [LftVar.freeLifetimes, LftVar.toFree?]
    · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _

private theorem TypeDecl.substConstraints_mono {T_d : TypeDecl}
    {αs₁ αs₂ : List (Option LftVar)} (h : LftArgsLe αs₁ αs₂) (C : List LftVarConstraint) :
    LftVarConstraint.lifetimes (T_d.substConstraints αs₁ C) ⊆
      LftVarConstraint.lifetimes (T_d.substConstraints αs₂ C) := by
  intro b hb
  obtain ⟨c, hc, hbc⟩ := LftVarConstraint.mem_lifetimes_iff.mp hb
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  refine LftVarConstraint.mem_lifetimes_iff.mpr
    ⟨⟨T_d.substLftVar αs₂ c₀.shorter, T_d.substLftVar αs₂ c₀.longer⟩,
      List.mem_map.mpr ⟨c₀, hc₀, rfl⟩, ?_⟩
  rcases hbc with hbc | hbc
  · exact Or.inl (TypeDecl.substLftVar_mono h _ hbc)
  · exact Or.inr (TypeDecl.substLftVar_mono h _ hbc)

private theorem Values.foldl_lifetimes_mono {vs : List Value} {f g : Value → Value}
    (h : ∀ w ∈ vs, (f w).lifetimes ⊆ (g w).lifetimes) :
    (vs.map f).foldl (fun (acc : Finset Lifetime) (τ : Value) => acc ∪ τ.lifetimes) ∅ ⊆
      (vs.map g).foldl (fun (acc : Finset Lifetime) (τ : Value) => acc ∪ τ.lifetimes) ∅ := by
  intro b hb
  rcases Values.mem_foldl_lifetimes_iff.mp hb with hb | ⟨v, hv, hbv⟩
  · simp at hb
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact Values.mem_foldl_lifetimes_iff.mpr
      (Or.inr ⟨g w, List.mem_map.mpr ⟨w, hw, rfl⟩, h w hw hbv⟩)

private theorem Value.substDecl_lifetimes_mono_aux {T_d : TypeDecl} (τ : Value) :
    ∀ (αs₁ αs₂ : List (Option LftVar)) (τs₁ τs₂ : List Value),
      LftArgsLe αs₁ αs₂ → TyArgsLe τs₁ τs₂ →
      (τ.substDecl T_d αs₁ τs₁).lifetimes ⊆ (τ.substDecl T_d αs₂ τs₂).lifetimes := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (αs₁ αs₂ : List (Option LftVar)) (τs₁ τs₂ : List Value),
      LftArgsLe αs₁ αs₂ → TyArgsLe τs₁ τs₂ →
      (τ.substDecl T_d αs₁ τs₁).lifetimes ⊆ (τ.substDecl T_d αs₂ τs₂).lifetimes)
    (motive_2 := fun vs => ∀ (αs₁ αs₂ : List (Option LftVar)) (τs₁ τs₂ : List Value),
      LftArgsLe αs₁ αs₂ → TyArgsLe τs₁ τs₂ →
      ∀ w ∈ vs, (w.substDecl T_d αs₁ τs₁).lifetimes ⊆ (w.substDecl T_d αs₂ τs₂).lifetimes)
    (t := τ)
  case lit =>
    intro _ _ _ _ _ _ _
    simp only [Value.substDecl]
    exact Finset.Subset.refl _
  case symbolic =>
    intro _ _ _ _ _ _ _ _
    simp only [Value.substDecl]
    exact Finset.Subset.refl _
  case bot =>
    intro _ _ _ _ _ _ _ _
    simp only [Value.substDecl, Value.lifetimes]
    exact Finset.Subset.refl _
  case var =>
    intro a αs₁ αs₂ τs₁ τs₂ _ hτ
    simp only [Value.substDecl, TypeDecl.tyArg]
    split
    · rename_i j _
      by_cases hj : j < τs₁.length
      · have hj₂ : j < τs₂.length := hτ.1 ▸ hj
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj₂]
        exact hτ.2 j hj hj₂
      · have hj₂ : ¬ j < τs₂.length := hτ.1 ▸ hj
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · exact Finset.Subset.refl _
  case tuple =>
    intro vs ih αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact Values.foldl_lifetimes_mono (ih αs₁ αs₂ τs₁ τs₂ hα hτ)
  case mutBorrow =>
    intro a τ_p τ_c ihp ihc αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union
      (TypeDecl.substLftVar_mono hα a) (ihp αs₁ αs₂ τs₁ τs₂ hα hτ))
      (ihc αs₁ αs₂ τs₁ τs₂ hα hτ)
  case shrBorrow =>
    intro a τ ih αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact Finset.union_subset_union (TypeDecl.substLftVar_mono hα a)
      (ih αs₁ αs₂ τs₁ τs₂ hα hτ)
  case mutLoan =>
    intro a τ ih αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact Finset.union_subset_union (TypeDecl.substLftVar_mono hα a)
      (ih αs₁ αs₂ τs₁ τs₂ hα hτ)
  case shrLoan =>
    intro a τ ih αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact Finset.union_subset_union (TypeDecl.substLftVar_mono hα a)
      (ih αs₁ αs₂ τs₁ τs₂ hα hτ)
  case box =>
    intro τ ih αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact ih αs₁ αs₂ τs₁ τs₂ hα hτ
  case resBorrow =>
    intro a τ_p b τ_f ihp ihf αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
      (TypeDecl.substLftVar_mono hα a) (ihp αs₁ αs₂ τs₁ τs₂ hα hτ))
      (TypeDecl.substLftVar_mono hα b)) (ihf αs₁ αs₂ τs₁ τs₂ hα hτ)
  case resLoan =>
    intro a τ_p τ_c b τ_f ihp ihc ihf αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
      (Finset.union_subset_union (TypeDecl.substLftVar_mono hα a)
        (ihp αs₁ αs₂ τs₁ τs₂ hα hτ)) (ihc αs₁ αs₂ τs₁ τs₂ hα hτ))
      (TypeDecl.substLftVar_mono hα b)) (ihf αs₁ αs₂ τs₁ τs₂ hα hτ)
  case adt =>
    intro T as vs ih αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    refine Finset.union_subset_union ?_ (Values.foldl_lifetimes_mono (ih αs₁ αs₂ τs₁ τs₂ hα hτ))
    intro b hb
    simp only [List.mem_toFinset, List.mem_flatMap] at hb ⊢
    obtain ⟨x, hx, hbx⟩ := hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hb' : b ∈ LftVar.freeLifetimes (T_d.substLftVar αs₁ a) := by
      simpa [LftVar.freeLifetimes] using hbx
    have hb'' := TypeDecl.substLftVar_mono hα a hb'
    exact ⟨T_d.substLftVar αs₂ a, List.mem_map.mpr ⟨a, ha, rfl⟩,
      by simpa [LftVar.freeLifetimes] using hb''⟩
  case cons =>
    intro T n vs υs _ ihυ αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact Values.foldl_lifetimes_mono (ihυ αs₁ αs₂ τs₁ τs₂ hα hτ)
  case fnPtr =>
    intro n C vs τ ihs ih αs₁ αs₂ τs₁ τs₂ hα hτ
    have hα' := hα.shift 0
    have hτ' := hτ.shift 0
    simp only [Value.substDecl, Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union
      (TypeDecl.substConstraints_mono hα' C) (Values.foldl_lifetimes_mono (ihs _ _ _ _ hα' hτ')))
      (ih _ _ _ _ hα' hτ')
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ αs₁ αs₂ τs₁ τs₂ hα hτ
    simp only [Value.substDecl, Value.lifetimes]
    exact Finset.union_subset_union (ih₀ αs₁ αs₂ τs₁ τs₂ hα hτ) (ih₁ αs₁ αs₂ τs₁ τs₂ hα hτ)
  case nil =>
    intro _ _ _ _ _ _ w hw
    simp at hw
  case cons =>
    intro τ τs ih ihs αs₁ αs₂ τs₁ τs₂ hα hτ w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih αs₁ αs₂ τs₁ τs₂ hα hτ
    · exact ihs αs₁ αs₂ τs₁ τs₂ hα hτ w hw

/-- **Instantiation is monotone in the lifetimes of its arguments.** -/
theorem Value.substDecl_lifetimes_mono {T_d : TypeDecl} {αs₁ αs₂ : List (Option LftVar)}
    {τs₁ τs₂ : List Value} (hα : LftArgsLe αs₁ αs₂) (hτ : TyArgsLe τs₁ τs₂) (τ : Value) :
    (τ.substDecl T_d αs₁ τs₁).lifetimes ⊆ (τ.substDecl T_d αs₂ τs₂).lifetimes :=
  Value.substDecl_lifetimes_mono_aux τ αs₁ αs₂ τs₁ τs₂ hα hτ

/-- **The field types are monotone in the lifetimes of the arguments**: with lifetime
    arguments each empty or equal to the corresponding one, and type arguments whose lifetimes
    are among those of the corresponding ones, every field type has its lifetimes among those
    of the corresponding field type. -/
theorem TypeDecl.fieldTypes_lifetimes_mono {T_d : TypeDecl} {n : Nat}
    {αs₁ αs₂ γs : List (Option Lifetime)} {τs₁ τs₂ : List Value}
    (hlenα : αs₁.length = αs₂.length)
    (hα : ∀ i (h₁ : i < αs₁.length) (h₂ : i < αs₂.length), αs₁[i] = αs₂[i] ∨ αs₁[i] = none)
    (hτ : TyArgsLe τs₁ τs₂) (k : Nat) (hk₁ : k < (T_d.fieldTypes n αs₁ τs₁ γs).length)
    (hk₂ : k < (T_d.fieldTypes n αs₂ τs₂ γs).length) :
    (T_d.fieldTypes n αs₁ τs₁ γs)[k].lifetimes ⊆ (T_d.fieldTypes n αs₂ τs₂ γs)[k].lifetimes := by
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  refine Value.substDecl_lifetimes_mono ⟨by simp, fun i h₁ h₂ => ?_⟩ hτ _
  simp only [List.getElem_map]
  simp only [List.length_map, List.length_append, List.length_mapIdx] at h₁
  by_cases hi : i < T_d.lifetimes.length
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_append_left (by simpa using hi)]
    simp only [List.getElem_mapIdx]
    by_cases hi₁ : i < αs₁.length
    · have hi₂ : i < αs₂.length := hlenα ▸ hi₁
      rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂]
      rcases hα i hi₁ hi₂ with he | he
      · simp only [Option.getD_some, he, subset_refl]
      · simp only [Option.getD_some, he]
        intro b hb
        simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hb
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [List.getElem_append_right (by simpa using hi), List.getElem_append_right (by simpa using hi)]
    simp only [List.length_mapIdx]
    exact Finset.Subset.refl _

end BorrowCheck.BC
