module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem toBC_set_eq {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (heq : new.toBC = old.toBC) :
    (vs.set i new).map Value.toBC = vs.map Value.toBC := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  by_cases hji : j = i
  · subst j
    simp only [List.getElem_map, List.getElem_set_self,
      (List.getElem?_eq_some_iff.mp hget).2, heq]
  · simp [Ne.symm hji]

/-- Replacing a physical subvalue by an equal BC image preserves the complete
    image, including under opaque retained nodes and hidden loans. -/
theorem Write.toBC_congr {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (heq : new.toBC = old.toBC) : target.toBC = source.toBC := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact heq
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      simp only [Value.toBC, hb]
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases vis with
      | false => simpa only [Value.toBC] using hb
      | true => simp only [Value.toBC, hb]
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]
          | true => simp only [Value.toBC]
      | true => simp only [Value.toBC, hb]
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      simp only [Value.toBC, toBC_set_eq hget hb]
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]
          | some αs => simp only [Value.toBC]
      | true => simp only [Value.toBC, toBC_set_eq hget hb]


private theorem mem_foldl_lifetimes {l : List BC.Value} {acc : Finset Lifetime} {x : Lifetime} :
    x ∈ l.foldl (fun a τ => a ∪ τ.lifetimes) acc ↔ x ∈ acc ∨ ∃ τ ∈ l, x ∈ τ.lifetimes := by
  induction l generalizing acc with
  | nil => simp
  | cons τ l ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨σ, hσ, hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨τ, Or.inl rfl, h⟩
        · exact Or.inr ⟨σ, Or.inr hσ, hx⟩
      · rintro (h | ⟨σ, rfl | hσ, hx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨σ, hσ, hx⟩

private theorem set_toBC_lifetimes {vs : List Value} {i : Nat} {old new : Value}
    {S : Finset Lifetime} (hget : vs[i]? = some old)
    (hnew : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∪ S) {x : Lifetime}
    (hx : ∃ τ ∈ (vs.set i new).map Value.toBC, x ∈ τ.lifetimes) :
    (∃ τ ∈ vs.map Value.toBC, x ∈ τ.lifetimes) ∨ x ∈ S := by
  obtain ⟨τ, hτ, hxτ⟩ := hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
  rcases List.mem_or_eq_of_mem_set hw with hw | rfl
  · exact Or.inl ⟨_, List.mem_map_of_mem hw, hxτ⟩
  · rcases Finset.mem_union.mp (hnew hxτ) with h | h
    · exact Or.inl ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hget), h⟩
    · exact Or.inr h

/-- Writing a value adds to the BC image of the target only the lifetimes of the written
    value's BC image. -/
theorem Write.toBC_lifetimes_subset {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old) :
    target.toBC.lifetimes ⊆ source.toBC.lifetimes ∪ new.toBC.lifetimes := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      exact Finset.subset_union_right
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
      exact Finset.subset_union_left
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl)
      intro x hx
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      grind
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl)
      intro x hx
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          grind
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.lifetimes,
            Finset.mem_union] at hx ⊢
          grind
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl)
      cases vis with
      | false => simpa only [Value.toBC] using hb
      | true =>
          intro x hx
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          grind
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl)
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact Finset.subset_union_left
          | true =>
              simp only [Value.toBC]
              exact Finset.subset_union_left
      | true =>
          intro x hx
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          grind
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact Finset.subset_union_left
      | true =>
          simp only [Value.toBC]
          exact Finset.subset_union_left
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
      intro x hx
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rw [List.foldl_map, ← List.foldl_map (g := fun a τ => a ∪ τ.lifetimes) (f := Value.toBC),
        mem_foldl_lifetimes] at hx
      rcases hx with hx | hx
      · simp at hx
      · rcases set_toBC_lifetimes hget hb hx with h | h
        · left
          rw [List.foldl_map, ← List.foldl_map (g := fun a τ => a ∪ τ.lifetimes)
            (f := Value.toBC), mem_foldl_lifetimes]
          exact Or.inr h
        · exact Or.inr h
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
      cases cons with
      | false =>
          cases αs with
          | none =>
              simp only [Value.toBC]
              exact Finset.subset_union_left
          | some αs =>
              simp only [Value.toBC]
              exact Finset.subset_union_left
      | true =>
          intro x hx
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          rw [List.foldl_map, ← List.foldl_map (g := fun a τ => a ∪ τ.lifetimes)
            (f := Value.toBC), mem_foldl_lifetimes] at hx
          rcases hx with hx | hx
          · simp at hx
          · rcases set_toBC_lifetimes hget hb hx with h | h
            · left
              rw [List.foldl_map, ← List.foldl_map (g := fun a τ => a ∪ τ.lifetimes)
                (f := Value.toBC), mem_foldl_lifetimes]
              exact Or.inr h
            · exact Or.inr h

private theorem set_toBC_lifetimes_of {vs : List Value} {i : Nat} {old new : Value}
    {S : Finset Lifetime} (hget : vs[i]? = some old)
    (hnew : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∪ S) {x : Lifetime}
    (hx : ∃ τ ∈ (vs.set i new).map Value.toBC, x ∈ τ.lifetimes) :
    (∃ τ ∈ vs.map Value.toBC, x ∈ τ.lifetimes) ∨ x ∈ S := by
  obtain ⟨τ, hτ, hxτ⟩ := hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
  rcases List.mem_or_eq_of_mem_set hw with hw | rfl
  · exact Or.inl ⟨_, List.mem_map_of_mem hw, hxτ⟩
  · rcases Finset.mem_union.mp (hnew hxτ) with h | h
    · exact Or.inl ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hget), h⟩
    · exact Or.inr h

/-- Writing a value whose BC image only adds the lifetimes `S` to the BC image of the
    overwritten value adds at most `S` to the BC image of the target. -/
theorem Write.toBC_lifetimes_subset_of {source target old new : Value} {P : PathElems}
    {S : Finset Lifetime} (hwrite : Write source P new target) (hread : Read source P old)
    (hnew : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∪ S) :
    target.toBC.lifetimes ⊆ source.toBC.lifetimes ∪ S := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      rw [hread.det (.base rfl rfl)] at hnew
      exact hnew
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
      exact Finset.subset_union_left
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hnew
      intro x hx
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      grind
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hnew
      intro x hx
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          grind
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.lifetimes,
            Finset.mem_union] at hx ⊢
          grind
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hnew
      cases vis with
      | false => simpa only [Value.toBC] using hb
      | true =>
          intro x hx
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          grind
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hnew
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact Finset.subset_union_left
          | true =>
              simp only [Value.toBC]
              exact Finset.subset_union_left
      | true =>
          intro x hx
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          grind
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact Finset.subset_union_left
      | true =>
          simp only [Value.toBC]
          exact Finset.subset_union_left
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hnew
      intro x hx
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rw [List.foldl_map, ← List.foldl_map (g := fun a τ => a ∪ τ.lifetimes) (f := Value.toBC),
        mem_foldl_lifetimes] at hx
      rcases hx with hx | hx
      · simp at hx
      · rcases set_toBC_lifetimes_of hget hb hx with h | h
        · left
          rw [List.foldl_map, ← List.foldl_map (g := fun a τ => a ∪ τ.lifetimes)
            (f := Value.toBC), mem_foldl_lifetimes]
          exact Or.inr h
        · exact Or.inr h
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hnew
      cases cons with
      | false =>
          cases αs with
          | none =>
              simp only [Value.toBC]
              exact Finset.subset_union_left
          | some αs =>
              simp only [Value.toBC]
              exact Finset.subset_union_left
      | true =>
          intro x hx
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          rw [List.foldl_map, ← List.foldl_map (g := fun a τ => a ∪ τ.lifetimes)
            (f := Value.toBC), mem_foldl_lifetimes] at hx
          rcases hx with hx | hx
          · simp at hx
          · rcases set_toBC_lifetimes_of hget hb hx with h | h
            · left
              rw [List.foldl_map, ← List.foldl_map (g := fun a τ => a ∪ τ.lifetimes)
                (f := Value.toBC), mem_foldl_lifetimes]
              exact Or.inr h
            · exact Or.inr h

/-- A give-back either preserves an endpoint or transfers it from the ended
borrow's current value to the restored value at the loan. -/
inductive Env.GivenBack (π_b π_l source target : Path) : Prop where
  | same : target = source → Env.GivenBack π_b π_l source target
  | moved : ∀ {Q Q' : PathElems},
      source = π_b ++ (.deref :: Q) →
      target = π_l ++ Q' →
      PathElems.branches Q' = PathElems.branches Q →
      Env.GivenBack π_b π_l source target

theorem Write.read_cases {source new target r : Value} {P R : PathElems}
    (hwrite : Write source P new target) (hread : Read target R r) :
    (PathElems.Disjoint P R ∧ Read source R r) ∨
    (∃ S, R = P ++ S ∧ Read new S r) ∨
    (∃ S, P = R ++ S ∧ S ≠ [] ∧
      ∃ old, Read source R old ∧ Write old S new r) := by
  rcases Classical.em (P <+: R) with hprefix | hprefix
  · obtain ⟨S, rfl⟩ := hprefix
    right
    left
    refine ⟨S, rfl, ?_⟩
    obtain ⟨mid, hmid, hrest⟩ := hread.split
    have hmidEq : mid = new := Read.det hmid (Write.readback hwrite)
    subst mid
    exact hrest
  · rcases Classical.em (R <+: P) with hprefix' | hprefix'
    · obtain ⟨S, rfl⟩ := hprefix'
      have hS : S ≠ [] := by
        rintro rfl
        exact hprefix (by simp)
      right
      right
      obtain ⟨old, out, hreadOld, hwriteOld, hwriteOuter⟩ := Write.split hwrite
      refine ⟨S, rfl, hS, old, hreadOld, ?_⟩
      have hreadBack : Read target R out := Write.readback hwriteOuter
      have heq := Read.det hread hreadBack
      subst out
      exact hwriteOld
    · exact Or.inl ⟨⟨hprefix, hprefix'⟩,
        (Write.read_disjoint_value hwrite ⟨hprefix, hprefix'⟩).mp hread⟩

theorem EnvWrite.read_cases {Ω Ω' : Env} {p q : Path} {new r : Value}
    (hwrite : EnvWrite Ω p new Ω') (hread : EnvRead Ω' q r) :
    (Path.Disjoint p q ∧ EnvRead Ω q r) ∨
    (∃ S, q = p ++ S ∧ Read new S r) ∨
    (∃ S, p = q ++ S ∧ S ≠ [] ∧
      ∃ old, EnvRead Ω q old ∧ Write old S new r) := by
  cases hwrite with
  | @base source target hlook hwriteValue hΩ =>
      subst Ω'
      cases hread with
      | @base root hlook' hreadValue =>
          by_cases hpos : p.pos = q.pos
          · have hroot : root = target := by
              rw [← hpos] at hlook'
              exact Option.some.inj (hlook'.symm.trans (Env.lookup_update_self hlook))
            subst root
            rcases hwriteValue.read_cases hreadValue with
              ⟨hdisj, hsource⟩ | ⟨S, hq, hnew⟩ | ⟨S, hp, hS, old, hold, hwriteOld⟩
            · exact Or.inl ⟨⟨fun hp => hdisj.1 hp.2, fun hp => hdisj.2 hp.2⟩,
                EnvRead.base (by rw [← hpos]; exact hlook) hsource⟩
            · exact Or.inr (Or.inl ⟨S, by
                cases p; cases q; cases hpos; cases hq; rfl, hnew⟩)
            · exact Or.inr (Or.inr ⟨S, by
                cases p; cases q; cases hpos; cases hp; rfl,
                hS, old, EnvRead.base (by rw [← hpos]; exact hlook) hold, hwriteOld⟩)
          · have hsourceLook : Ω.lookup q.pos = some root := by
              rw [Env.lookup_update_ne hpos] at hlook'
              exact hlook'
            exact Or.inl ⟨Path.disjoint_of_pos_ne hpos, EnvRead.base hsourceLook hreadValue⟩

end BorrowCheck.LLBCA

end
