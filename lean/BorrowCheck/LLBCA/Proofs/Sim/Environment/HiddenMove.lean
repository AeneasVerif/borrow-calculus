/- `hidden_wf` when a value is moved out of a place (Op-Move, Eval-Free) or swapped with the
   head anonymous binding (Eval-Assign, the destination write of a call return). -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenConsAnon
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.MutablePaths

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem lifetimes_toBC_set_subset_union {vs : List Value} {i : Nat} {old new : Value}
    {X : Finset Lifetime} (hget : vs[i]? = some old)
    (h : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∪ X) (acc : Finset Lifetime) :
    ((vs.set i new).map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) acc ⊆
      (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) acc ∪ X := by
  intro x hx
  rcases BC.Values.mem_foldl_lifetimes_iff.mp hx with hx | ⟨τ, hτ, hxτ⟩
  · exact Finset.mem_union_left _ (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inl hx))
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hτ
    rcases List.mem_or_eq_of_mem_set ha with ha | rfl
    · exact Finset.mem_union_left _
        (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨a.toBC, List.mem_map_of_mem ha, hxτ⟩))
    · rcases Finset.mem_union.mp (h hxτ) with h' | h'
      · exact Finset.mem_union_left _ (BC.Values.mem_foldl_lifetimes_iff.mpr
          (Or.inr ⟨old.toBC, List.mem_map_of_mem (List.mem_of_getElem? hget), h'⟩))
      · exact Finset.mem_union_right _ h'

/-- Union helper: `A ∪ B ⊆ A ∪ C ∪ X` when `B ⊆ C ∪ X`. -/
private theorem union_subset_union_right_union {A B C X : Finset Lifetime}
    (h : B ⊆ C ∪ X) : A ∪ B ⊆ A ∪ C ∪ X := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  · rcases Finset.mem_union.mp (h hx) with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
    · exact Finset.mem_union_right _ h'

/-- Replacing a physical subvalue by one whose BC image mentions at most the lifetimes of the
    replaced one and of `X` adds at most `X` to the lifetimes of the complete BC image
    (`Write.toBC_lifetimes_subset` is the case `X = ∅`). -/
theorem Write.toBC_lifetimes_subset_union {source target old new : Value} {P : PathElems}
    {X : Finset Lifetime} (hwrite : Write source P new target) (hread : Read source P old)
    (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∪ X) :
    target.toBC.lifetimes ⊆ source.toBC.lifetimes ∪ X := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact hsub
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
      exact Finset.subset_union_left
  | ghost hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC] using ih (hread.after_child rfl) hsub
  | derefBox hv hP hout hinner ih =>
      subst_vars
      simpa only [Value.toBC, BC.Value.lifetimes] using ih (hread.after_child rfl) hsub
  | derefMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub
      simp only [Value.toBC, BC.Value.lifetimes]
      exact union_subset_union_right_union hb
  | @ifThenElse source new target inner inner' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub
      cases b with
      | false =>
          simp only [Value.toBC, BC.Value.lifetimes, Bool.false_eq_true, if_false]
          exact union_subset_union_right_union hb
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes, if_true]
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_union.mp (hb hx) with h' | h'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ h')
            · exact Finset.mem_union_right _ h'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub
      cases vis with
      | false => simpa only [Value.toBC] using hb
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          exact union_subset_union_right_union hb
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hsub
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
          simp only [Value.toBC, BC.Value.lifetimes]
          intro x hx
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with (((hx | hx) | hx) | hx) | hx
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
          · rcases Finset.mem_union.mp (hb hx) with h' | h'
            · exact Or.inl (Or.inl (Or.inl (Or.inr h')))
            · exact Or.inr h'
          · exact Or.inl (Or.inl (Or.inr hx))
          · exact Or.inl (Or.inr hx)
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
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hsub
      simp only [Value.toBC, BC.Value.lifetimes]
      exact lifetimes_toBC_set_subset_union hget hb ∅
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hsub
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
          simp only [Value.toBC, BC.Value.lifetimes]
          exact lifetimes_toBC_set_subset_union hget hb ∅

private theorem mem_foldl_hiddenAdt {x : Lifetime} :
    ∀ (l : List (Binder × Value)) (acc : Finset Lifetime),
      x ∈ l.foldl (fun acc bv => acc ∪ bv.2.hiddenAdt) acc →
        x ∈ acc ∨ ∃ bv ∈ l, x ∈ bv.2.hiddenAdt
  | [], _, hx => Or.inl hx
  | bv :: l, acc, hx => by
      rcases mem_foldl_hiddenAdt l _ hx with hx | ⟨bv', hm, hx⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨bv, List.mem_cons_self, hx⟩
      · exact Or.inr ⟨bv', List.mem_cons_of_mem _ hm, hx⟩

/-- A hidden lifetime of an environment is a hidden lifetime of one of its bindings. -/
theorem Env.mem_hiddenAdt {Ω : Env} {x : Lifetime} (hx : x ∈ Ω.hiddenAdt) :
    ∃ i v, Ω.lookup i = some v ∧ x ∈ v.hiddenAdt := by
  rcases mem_foldl_hiddenAdt Ω.bindings ∅ hx with hx | ⟨bv, hm, hx⟩
  · exact absurd hx (Finset.notMem_empty _)
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨i, bv.2, by simp only [Env.lookup, hi, Option.map_some], hx⟩


private theorem mem_foldl_hiddenAdt_values {x : Lifetime} :
    ∀ (l : List Value) (acc : Finset Lifetime),
      x ∈ l.foldl (fun acc v => acc ∪ v.hiddenAdt) acc →
        x ∈ acc ∨ ∃ v ∈ l, x ∈ v.hiddenAdt
  | [], _, hx => Or.inl hx
  | v :: l, acc, hx => by
      rcases mem_foldl_hiddenAdt_values l _ hx with hx | ⟨v', hm, hx⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨v, List.mem_cons_self, hx⟩
      · exact Or.inr ⟨v', List.mem_cons_of_mem _ hm, hx⟩

private theorem mem_foldl_hiddenAdt_values_of_mem {x : Lifetime} {v : Value} (hx : x ∈ v.hiddenAdt) :
    ∀ (l : List Value) (acc : Finset Lifetime), v ∈ l →
      x ∈ l.foldl (fun acc v => acc ∪ v.hiddenAdt) acc
  | [], _, hm => absurd hm List.not_mem_nil
  | w :: l, acc, hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · simp only [List.foldl_cons]
        exact foldl_hiddenAdt_mono l (Finset.mem_union_right _ hx)
      · exact mem_foldl_hiddenAdt_values_of_mem hx l _ hm
where
  foldl_hiddenAdt_mono : ∀ (l : List Value) {acc : Finset Lifetime},
      x ∈ acc → x ∈ l.foldl (fun acc v => acc ∪ v.hiddenAdt) acc
    | [], _, h => h
    | _ :: l, _, h => foldl_hiddenAdt_mono l (Finset.mem_union_left _ h)

private theorem hiddenAdt_set_subset_union {vs : List Value} {i : Nat} {old new w : Value}
    (hget : vs[i]? = some old) (h : new.hiddenAdt ⊆ old.hiddenAdt ∪ w.hiddenAdt) :
    (vs.set i new).foldl (fun acc v => acc ∪ v.hiddenAdt) ∅ ⊆
      vs.foldl (fun acc v => acc ∪ v.hiddenAdt) ∅ ∪ w.hiddenAdt := by
  intro x hx
  rcases mem_foldl_hiddenAdt_values _ _ hx with h0 | ⟨v, hv, hxv⟩
  · exact absurd h0 (Finset.notMem_empty _)
  · rcases List.mem_or_eq_of_mem_set hv with hv' | heq
    · exact Finset.mem_union_left _ (mem_foldl_hiddenAdt_values_of_mem hxv _ _ hv')
    · subst heq
      rcases Finset.mem_union.mp (h hxv) with h1 | h1
      · exact Finset.mem_union_left _
          (mem_foldl_hiddenAdt_values_of_mem h1 _ _ (List.mem_of_getElem? hget))
      · exact Finset.mem_union_right _ h1

/-- Writing a subvalue adds to the hidden lifetimes of a value at most those of the written
    value. -/
theorem Write.hiddenAdt_subset_union {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old) :
    target.hiddenAdt ⊆ source.hiddenAdt ∪ new.hiddenAdt := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      exact Finset.subset_union_right
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | ghost hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | resLoan hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl)
      simpa only [Value.hiddenAdt] using hb
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
      simp only [Value.hiddenAdt]
      exact hiddenAdt_set_subset_union hget hb
  | fieldAdt hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
      simp only [Value.hiddenAdt]
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp (hiddenAdt_set_subset_union hget hb hx) with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)


private theorem mem_foldl_retained {x : Lifetime} :
    ∀ (l : List Value) (acc : Multiset Lifetime),
      x ∈ l.foldl (fun acc v => acc + v.retained) acc ↔ x ∈ acc ∨ ∃ v ∈ l, x ∈ v.retained
  | [], acc => by simp
  | v :: l, acc => by
      rw [List.foldl_cons, mem_foldl_retained l, Multiset.mem_add]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

private theorem mem_foldl_retained_set {x : Lifetime} {vs : List Value} {i : Nat}
    {c c' new : Value} (hget : vs[i]? = some c)
    (ih : x ∈ c'.retained → x ∈ c.retained ∨ x ∈ new.retained)
    (hx : x ∈ (vs.set i c').foldl (fun acc v => acc + v.retained) 0) :
    x ∈ vs.foldl (fun acc v => acc + v.retained) 0 ∨ x ∈ new.retained := by
  rcases (mem_foldl_retained _ _).mp hx with hx | ⟨w, hw, hxw⟩
  · simp at hx
  · rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact Or.inl ((mem_foldl_retained _ _).mpr (Or.inr ⟨w, hw, hxw⟩))
    · rcases ih hxw with hxc | hxn
      · exact Or.inl ((mem_foldl_retained _ _).mpr
          (Or.inr ⟨c, List.mem_of_getElem? hget, hxc⟩))
      · exact Or.inr hxn

/-- A retained lifetime of the result of a write is retained in the source or in the written
    value. -/
theorem Write.mem_retained {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old) {x : Lifetime}
    (hx : x ∈ target.retained) : x ∈ source.retained ∨ x ∈ new.retained := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      exact Or.inr hx
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | resLoan hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih =>
      subst_vars
      simp only [Value.retained] at hx ⊢
      exact ih (hread.after_child rfl) hx
  | activatedResLoan hv hP hout hinner ih
  | ghost hv hP hout hinner ih =>
      subst_vars
      simp only [Value.retained, Multiset.mem_add] at hx ⊢
      rcases hx with hx | hx
      · rcases ih (hread.after_child rfl) hx with hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
      · exact Or.inl (Or.inr hx)
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      simp only [Value.retained] at hx ⊢
      exact mem_foldl_retained_set hget
        (ih (hread.after_child (by simpa [Value.childAt] using hget))) hx
  | fieldAdt hv hget hP hout hinner ih =>
      subst_vars
      simp only [Value.retained] at hx ⊢
      exact mem_foldl_retained_set hget
        (ih (hread.after_child (by simpa [Value.childAt] using hget))) hx

/-- A hidden lifetime of the result of a write is hidden in the source or in the written
    value. -/
theorem Write.mem_hiddenOf {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old) {x : Lifetime}
    (hx : x ∈ target.hiddenOf) : x ∈ source.hiddenOf ∨ x ∈ new.hiddenOf := by
  simp only [Value.hiddenOf, Multiset.mem_add, Finset.mem_val] at hx ⊢
  rcases hx with hx | hx
  · rcases Finset.mem_union.mp (hwrite.hiddenAdt_subset_union hread hx) with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hx)
  · rcases hwrite.mem_retained hread hx with hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (Or.inr hx)

/-- A write below an ADT value keeps its header and hidden list. -/
theorem Write.adt_target_inv {old new : Value} {S : PathElems} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime}
    (h : Write old S new (.adt T n cons αs? τs vs ηs)) (hS : S ≠ []) :
    ∃ vs₀, old = .adt T n cons αs? τs vs₀ ηs := by
  cases h with
  | base hP _ => exact (hS hP).elim
  | var _ _ hout _ => cases hout
  | derefBox _ _ hout _ => cases hout
  | derefMutBorrow _ _ hout _ => cases hout
  | cyclicMutBorrow _ _ hout _ => cases hout
  | virtualMutLoan _ _ hout _ => cases hout
  | fakeMutLoan _ _ hout _ => cases hout
  | bot _ _ hout _ => cases hout
  | shrLoan _ _ hout _ => cases hout
  | activatedResBorrow _ _ hout _ => cases hout
  | resLoan _ _ hout _ => cases hout
  | activatedResLoan _ _ hout _ => cases hout
  | ghost _ _ hout _ => cases hout
  | cyclicResLoan _ _ hout _ => cases hout
  | fieldTuple _ _ _ hout _ => cases hout
  | fieldAdt hv _ _ hout _ =>
      cases hout
      exact ⟨_, hv⟩
  | ifThenElse _ _ hout _ => cases hout

/-- **Moving a value out of a place keeps `hidden_wf`.** The value `w` held by the head
    anonymous binding is written at the path `π` of `Ω`, and the subvalue `u` (at `Q` below `π`)
    of the overwritten value is pushed as the new head anonymous binding. Every ADT value of
    the result is one of the source, with the same header and hidden list, at a path from which
    its path in the result is recovered; the written root mentions only the BC lifetimes of the
    source root and of `w`. Op-Move and Eval-Free are the case `w = ⊥`. -/
theorem HiddenWf.swap {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {Q : PathElems}
    {old u w : Value}
    (ho : EnvRead Ω π old) (hu : Read old Q u) (hw : EnvWrite Ω π w Ω')
    (hwl : w.toBC.lifetimes ∩ Γ.hidden = ∅)
    (h : HiddenWf D Γ (Env.consAnon w Ω)) :
    HiddenWf D Γ (Env.consAnon u Ω') := by
  classical
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed⟩ := h
  let g : Path → Path := fun σ =>
    match σ with
    | ⟨0, S⟩ => ⟨π.pos + 1, π.projs ++ S⟩
    | ⟨k + 1, R⟩ =>
        if k = π.pos ∧ π.projs ++ Q <+: R then ⟨0, R.drop (π.projs ++ Q).length⟩
        else ⟨k + 1, R⟩
  have back : ∀ {π' : Path} {T n cons αs? τs vs ηs},
      EnvRead (Env.consAnon u Ω') π' (.adt T n cons αs? τs vs ηs) →
        ∃ σ vs₀, EnvRead (Env.consAnon w Ω) σ (.adt T n cons αs? τs vs₀ ηs) ∧ g σ = π' := by
    intro π' T n cons αs? τs vs ηs hr
    obtain ⟨pos, R⟩ := π'
    cases pos with
    | zero =>
        have hr₀ := consAnon_envRead_zero.mp hr
        refine ⟨⟨π.pos + 1, π.projs ++ Q ++ R⟩, vs, ?_, ?_⟩
        · apply consAnon_envRead_succ.mpr
          have ho' : EnvRead Ω ⟨π.pos, π.projs⟩ old := ho
          simpa only [List.append_assoc] using ho'.append (hu.append hr₀)
        · simp [g]
    | succ j =>
        have hr₁ := consAnon_envRead_succ.mp hr
        rcases hw.read_cases hr₁ with ⟨hd, hr₀⟩ | ⟨S, hq, hrS⟩ | ⟨S, hq, hS, old', hro, hwo⟩
        · refine ⟨⟨j + 1, R⟩, vs, consAnon_envRead_succ.mpr hr₀, ?_⟩
          have hn : ¬ (j = π.pos ∧ π.projs ++ Q <+: R) := by
            rintro ⟨rfl, hp⟩
            exact hd.1 ⟨rfl, (List.prefix_append _ _).trans hp⟩
          simp only [g, hn, if_false]
        · refine ⟨⟨0, S⟩, vs, consAnon_envRead_zero.mpr hrS, ?_⟩
          have hpos : j = π.pos := congrArg Path.pos hq
          have hprojs : R = π.projs ++ S := congrArg Path.projs hq
          subst hpos hprojs
          rfl
        · obtain ⟨vs₀, rfl⟩ := hwo.adt_target_inv hS
          refine ⟨⟨j + 1, R⟩, vs₀, consAnon_envRead_succ.mpr hro, ?_⟩
          have hpos : π.pos = j := congrArg Path.pos hq
          have hprojs : π.projs = R ++ S := congrArg Path.projs hq
          have hn : ¬ (j = π.pos ∧ π.projs ++ Q <+: R) := by
            rintro ⟨-, hp⟩
            have hl := hp.length_le
            rw [hprojs] at hl
            simp only [List.length_append] at hl
            have : S.length ≠ 0 := fun h0 => hS (List.length_eq_zero_iff.mp h0)
            omega
          simp only [g, hn, if_false]
  refine ⟨fun π' T n cons αs? τs vs ηs hr => ?_, ⟨fun π' T n cons αs? τs vs ηs hr => ?_,
    fun π' π'' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_⟩
  case refine_1 =>
    obtain ⟨σ, vs₀, hr₀, -⟩ := back hr
    exact hdecl σ T n cons αs? τs vs₀ ηs hr₀
  case refine_2 =>
    obtain ⟨σ, vs₀, hr₀, -⟩ := back hr
    exact hnodup σ T n cons αs? τs vs₀ ηs hr₀
  case refine_3 =>
    obtain ⟨σ, vs₀, hr₀, hg⟩ := back hr
    obtain ⟨σ', vs₀', hr₀', hg'⟩ := back hr'
    refine hdisj σ σ' T T' n n' cons cons' αs? αs'? τs τs' vs₀ vs₀' ηs ηs' hr₀ hr₀' ?_
    intro hσ
    apply hne
    rw [← hg, ← hg', hσ]
  case refine_4 =>
    cases hw with
    | base hl hW hΩ' =>
        subst hΩ'
        obtain ⟨root, hlr, hro⟩ : ∃ root, Ω.lookup π.pos = some root ∧ Read root π.projs old := by
          cases ho with
          | base hl' hr' => exact ⟨_, hl', hr'⟩
        obtain rfl := Option.some.inj (hl.symm.trans hlr)
        rw [Env.hiddenOf_toFinset_consAnon] at hsub
        have hΩ : ∀ j v, Ω.lookup j = some v → v.hiddenOf.toFinset ⊆ Γ.hidden :=
          Env.hiddenOf_toFinset_subset_iff.mp (Finset.union_subset_right hsub)
        rw [Env.hiddenOf_toFinset_consAnon]
        refine Finset.union_subset (fun x hx => ?_)
          (Env.hiddenOf_toFinset_subset_iff.mpr (fun j v hl' => ?_))
        · exact hΩ _ _ hl (Multiset.mem_toFinset.mpr (Multiset.mem_of_le
            (hu.hiddenOf_le.trans hro.hiddenOf_le) (Multiset.mem_toFinset.mp hx)))
        · by_cases hj : j = π.pos
          · subst hj
            rw [Env.lookup_update_self hl] at hl'
            cases hl'
            intro x hx
            rcases hW.mem_hiddenOf hro (Multiset.mem_toFinset.mp hx) with hx' | hx'
            · exact hΩ _ _ hl (Multiset.mem_toFinset.mpr hx')
            · exact Finset.union_subset_left hsub (Multiset.mem_toFinset.mpr hx')
          · rw [Env.lookup_update_ne (Ne.symm hj)] at hl'
            exact hΩ _ _ hl'
  case refine_5 =>
    cases hw with
    | base hl hW hΩ' =>
        subst hΩ'
        obtain ⟨root, hlr, hro⟩ : ∃ root, Ω.lookup π.pos = some root ∧ Read root π.projs old := by
          cases ho with
          | base hl' hr' => exact ⟨_, hl', hr'⟩
        obtain rfl := Option.some.inj (hl.symm.trans hlr)
        have hnamed' : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
            v.toBC.lifetimes ∩ Γ.hidden = ∅ := fun x v hm =>
          hnamed x v (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm)
        intro x v hm
        rw [Env.bindings_consAnon, List.mem_cons] at hm
        rcases hm with hm | hm
        · cases hm
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
          obtain ⟨⟨b, r⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hl
          simp only at heq
          subst heq
          rw [Env.bindings_update Ω π.pos _ hget] at hj
          by_cases hji : j = π.pos
          · subst hji
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hj
            cases hj
            have h0 := hnamed' x _ (List.mem_of_getElem? hget)
            apply Finset.eq_empty_of_forall_notMem
            intro a ha
            obtain ⟨ha, hah⟩ := Finset.mem_inter.mp ha
            rcases Finset.mem_union.mp (hW.toBC_lifetimes_subset_union hro
                (X := w.toBC.lifetimes) Finset.subset_union_right ha) with ha | ha
            · exact Finset.notMem_empty a (h0 ▸ Finset.mem_inter.mpr ⟨ha, hah⟩)
            · exact Finset.notMem_empty a (hwl ▸ Finset.mem_inter.mpr ⟨ha, hah⟩)
          · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
            exact hnamed' x v (List.mem_of_getElem? hj)


/-- An empty bottom contains no ADT value. -/
theorem Read.botNone_not_adt {τ : BC.Value} :
    ∀ P T n cons αs? τs vs ηs, ¬ Read (.bot none τ) P (.adt T n cons αs? τs vs ηs) := by
  intro P T n cons αs? τs vs ηs h
  cases h with
  | base _ he => cases he
  | var he0 _ _ => simp at he0
  | derefBox he0 _ _ => simp at he0
  | derefMutBorrow he0 _ _ => simp at he0
  | cyclicMutBorrow he0 _ _ => simp at he0
  | virtualMutLoan he0 _ _ => simp at he0
  | fakeMutLoan he0 _ _ => simp at he0
  | bot he0 _ _ => simp at he0
  | shrLoan he0 _ _ => simp at he0
  | fieldTuple he0 _ _ _ => simp at he0
  | fieldAdt he0 _ _ _ => simp at he0
  | resLoan he0 | activatedResLoan he0 | ghost he0 | activatedResBorrow he0 | cyclicResLoan he0 => cases he0
  | ifThenElse he0 => cases he0

/-- **Moving a value out of a place keeps `hidden_wf`** (Op-Move, Eval-Free): an empty bottom is
    written at `π` and the subvalue at `Q` below `π` is pushed as an anonymous binding. -/
theorem HiddenWf.moveOut {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env} {π : Path}
    {Q : PathElems} {old u : Value} {τ : BC.Value}
    (ho : EnvRead Ω π old) (hu : Read old Q u) (hw : EnvWrite Ω π (.bot none τ) Ω')
    (h : HiddenWf D Γ Ω) : HiddenWf D Γ (Env.consAnon u Ω') :=
  HiddenWf.swap ho hu hw (by simp [Value.toBC, BC.Value.lifetimes])
    (h.consAnon Read.botNone_not_adt (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]))


/-- A mutable read never crosses a shared loan: no strict prefix of its path reads one. -/
theorem MutRead.not_shrLoan_above {v v' : Value} {P : PathElems} (h : MutRead v P v') :
    ∀ {A S : PathElems} {r : Value}, P = A ++ S → S ≠ [] → Read v A r →
      ∀ vis ℓ ρ w, r ≠ .shrLoan vis ℓ ρ w := by
  induction h with
  | base hP _ =>
      intro A S r hAS hS _
      subst hP
      exact (hS (List.append_eq_nil_iff.mp hAS.symm).2).elim
  | derefBox hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          intro vis ℓ ρ w he
          cases he
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | derefMutBorrow hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          intro vis ℓ ρ w he
          cases he
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | fakeMutLoan hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          intro vis ℓ ρ w he
          cases he
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | ghost hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          intro vis ℓ ρ w he
          cases he
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | resLoan hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          intro vis ℓ ρ w he
          cases he
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | virtualBottom hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          intro vis ℓ ρ w he
          cases he
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | fieldTuple hv hg hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          intro vis ℓ ρ w he
          cases he
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child (by simpa [Value.childAt] using hg))
  | fieldAdt hv hg hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          intro vis ℓ ρ w he
          cases he
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child (by simpa [Value.childAt] using hg))

theorem MutRead.not_jump_above {v v' : Value} {P : PathElems} (h : MutRead v P v') :
    ∀ {A S : PathElems} {r : Value}, P = A ++ S → S ≠ [] → Read v A r →
      (∀ ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w, r ≠ .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c w) ∧
      (∀ vis ℓ Α β₀ β τ_f τs w, r ≠ .cyclicResLoan vis ℓ Α β₀ β τ_f τs w) := by
  induction h with
  | base hP _ =>
      intro A S r hAS hS _
      subst hP
      exact (hS (List.append_eq_nil_iff.mp hAS.symm).2).elim
  | derefBox hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          exact ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => by cases he⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | derefMutBorrow hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          exact ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => by cases he⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | fakeMutLoan hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          exact ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => by cases he⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | ghost hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          exact ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => by cases he⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | resLoan hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          exact ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => by cases he⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | virtualBottom hv hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          exact ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => by cases he⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child rfl)
  | fieldTuple hv hg hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          exact ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => by cases he⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child (by simpa [Value.childAt] using hg))
  | fieldAdt hv hg hP _ ih =>
      intro A S r hAS hS hr
      subst hv hP
      cases A with
      | nil =>
          rw [hr.det (.base rfl rfl)]
          exact ⟨fun _ _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ he => by cases he⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAS
          obtain ⟨rfl, hQ⟩ := hAS
          exact ih hQ hS (hr.after_child (by simpa [Value.childAt] using hg))

/-- Forwarding the values of a shape `X` through a swap at a mutable place: those of the
    overwritten value lie below `Q` (and are pushed with `u`), and no value of shape `X` lies
    strictly above the place. -/
theorem EnvWrite.swap_fwd {Ω Ω' : Env} {π : Path} {Q : PathElems} {root old u w : Value}
    (X : Value → Prop)
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old) (hu : Read old Q u)
    (hQ : ∀ S x, Read old S x → X x → ∃ S', S = Q ++ S')
    (hab : ∀ {A S : PathElems} {r : Value}, π.projs = A ++ S → S ≠ [] → Read root A r → ¬ X r)
    (hw : EnvWrite Ω π w Ω') :
    ∀ {π_l : Path} {x : Value}, EnvRead (Env.consAnon w Ω) π_l x → X x →
      ∃ π_l', EnvRead (Env.consAnon u Ω') π_l' x := by
  classical
  have hro : Read root π.projs old := hmr.toRead
  intro π_l x hr hX
  obtain ⟨pos, R⟩ := π_l
  cases pos with
  | zero =>
      have hr₀ := consAnon_envRead_zero.mp hr
      have hw' : EnvWrite Ω ⟨π.pos, π.projs⟩ w Ω' := hw
      exact ⟨⟨π.pos + 1, π.projs ++ R⟩, consAnon_envRead_succ.mpr (hw'.read_append.mpr hr₀)⟩
  | succ j =>
      have hr₁ := consAnon_envRead_succ.mp hr
      by_cases hpre : π.IsPrefix ⟨j, R⟩
      · obtain ⟨hpos, S, hS⟩ := hpre
        simp only at hpos hS
        subst hpos hS
        obtain ⟨root', hl', hrd⟩ : ∃ root', Ω.lookup π.pos = some root' ∧
            Read root' (π.projs ++ S) x := by
          cases hr₁ with
          | base hl₀ hr₀ => exact ⟨_, hl₀, hr₀⟩
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        obtain ⟨m, hm, hmS⟩ := hrd.split
        obtain rfl := hm.det hro
        obtain ⟨S', rfl⟩ := hQ S x hmS hX
        obtain ⟨m', hm', hmS'⟩ := hmS.split
        obtain rfl := hm'.det hu
        exact ⟨⟨0, S'⟩, consAnon_envRead_zero.mpr hmS'⟩
      · by_cases hpre' : (⟨j, R⟩ : Path).IsPrefix π
        · obtain ⟨hpos, S, hS⟩ := hpre'
          simp only at hpos hS
          have hSne : S ≠ [] := by
            rintro rfl
            apply hpre
            exact ⟨hpos.symm, by rw [← hS, List.append_nil]⟩
          obtain ⟨root', hl', hrd⟩ : ∃ root', Ω.lookup j = some root' ∧
              Read root' R x := by
            cases hr₁ with
            | base hl₀ hr₀ => exact ⟨_, hl₀, hr₀⟩
          rw [hpos, hl] at hl'
          obtain rfl := Option.some.inj hl'
          exact (hab hS.symm hSne hrd hX).elim
        · exact ⟨⟨j + 1, R⟩, consAnon_envRead_succ.mpr
            ((hw.read_disjoint ⟨hpre, hpre'⟩).mpr hr₁)⟩

/-- A binding position resolved by `Env.findVarPos` is not anonymous. -/
theorem Env.binder_ne_anon_of_findVarPos {Ω : Env} {x : String} {i : Nat}
    (hfind : Ω.findVarPos x = some i) :
    ∀ {b : Binder} {w : Value}, Ω.bindings[i]? = some (b, w) → b ≠ .anon := by
  intro b w hget hb
  have := Env.binder_of_findVarPos hfind hget
  rw [hb] at this
  cases this

/-- Updating a binding which is not anonymous keeps every anonymous binding. -/
theorem Env.anon_mem_update {Ω : Env} {i : Nat} {v v₀ : Value}
    (hnamed : ∀ {b : Binder} {w : Value}, Ω.bindings[i]? = some (b, w) → b ≠ .anon)
    (hm : (.anon, v₀) ∈ Ω.bindings) : (.anon, v₀) ∈ (Ω.update i v).bindings := by
  cases hget : Ω.bindings[i]? with
  | none => rwa [Env.bindings_update_of_none Ω i v hget]
  | some p =>
      obtain ⟨b, w⟩ := p
      rw [Env.bindings_update Ω i v hget]
      obtain ⟨j, hj, hjget⟩ := List.getElem_of_mem hm
      have hji : j ≠ i := by
        rintro rfl
        have h' : Ω.bindings[j]? = some (.anon, v₀) := by
          rw [List.getElem?_eq_getElem hj, hjget]
        rw [hget] at h'
        exact hnamed hget (Prod.mk.inj (Option.some.inj h')).1
      exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by
        rw [List.getElem_set_ne (Ne.symm hji)]; exact hjget⟩

/-- **Moving a value out of a mutable place keeps `hidden_constraints_valid`.** The value `w`
    of the head anonymous binding is written at `π` (reached by a mutable read, which crosses
    no shared loan), and the subvalue `u` at `Q` below the overwritten value, which contains all
    its shared loans, is pushed. Every shared loan of the source is read in the result with the
    same contents (in `w` at its new place, in `u`, or untouched). -/
theorem HiddenConstraintsValid.swap {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {Q : PathElems}
    {root old u w : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old) (hu : Read old Q u)
    (hQ : ∀ S vis ℓ ρ v_l, Read old S (.shrLoan vis ℓ ρ v_l) → ∃ S', S = Q ++ S')
    (hQb : ∀ S ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c,
      Read old S (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) → ∃ S', S = Q ++ S')
    (hQr : ∀ S vis ℓ Α β₀ β τ_f τs v_c,
      Read old S (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) → ∃ S', S = Q ++ S')
    (hw : EnvWrite Ω π w Ω')
    (hnamed : ∀ {b : Binder} {x : Value}, Ω.bindings[π.pos]? = some (b, x) → b ≠ .anon)
    (hhead : ∀ «λ» : Lifetime, (∃ P r, Read w P r ∧ r.HiddenRootHead) →
      HiddenRoot Γ (Env.consAnon u Ω') «λ» w)
    (h : HiddenConstraintsValid Γ (Env.consAnon w Ω)) :
    HiddenConstraintsValid Γ (Env.consAnon u Ω') := by
  refine h.of_roots (fun _ _ hroot hrh => ?_) ⟨fun hr => ?_, fun hr => ?_⟩
  · cases hroot with
    | sharedLoan hr hle =>
        obtain ⟨π', hr'⟩ := EnvWrite.swap_fwd
          (fun x => ∃ vis ℓ ρ v_l, x = .shrLoan vis ℓ ρ v_l)
          hl hmr hu (fun S x hr ⟨vis, ℓ, ρ, v_l, hx⟩ => by subst hx; exact hQ S vis ℓ ρ v_l hr)
          (fun hAS hS hr ⟨vis, ℓ, ρ, v_l, hx⟩ => hmr.not_shrLoan_above hAS hS hr vis ℓ ρ v_l hx)
          hw hr ⟨_, _, _, _, rfl⟩
        exact .sharedLoan hr' hle
    | anon hm =>
        rw [Env.bindings_consAnon] at hm
        rcases List.mem_cons.mp hm with he | hm
        · obtain ⟨-, rfl⟩ := Prod.mk.inj he
          exact hhead _ hrh
        · refine .anon ?_
          rw [Env.bindings_consAnon]
          cases hw with
          | base _ _ he => subst he; exact List.mem_cons_of_mem _ (Env.anon_mem_update hnamed hm)
    | bot _ =>
        -- TODO(exadt-w3): a bottom root (7e3b11d9) across a move into a mutable place: needs
        -- that the bottoms of the overwritten value are moved with it and that the mutable
        -- read enters no bottom (PlaceProj-Enter-VirtualBottom).
        sorry
  · exact EnvWrite.swap_fwd (fun x => ∃ ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c,
        x = .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c)
      hl hmr hu (fun S x hr ⟨ℓ, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hx⟩ => by
        subst hx; exact hQb S ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hr)
      (fun hAS hS hr ⟨ℓ, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hx⟩ =>
        (hmr.not_jump_above hAS hS hr).1 ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hx) hw hr
      ⟨_, _, _, _, _, _, _, _, rfl⟩
  · exact EnvWrite.swap_fwd (fun x => ∃ vis ℓ Α β₀ β τ_f τs v_c,
        x = .cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c)
      hl hmr hu (fun S x hr ⟨vis, ℓ, Α, β₀, β, τ_f, τs, v_c, hx⟩ => by
        subst hx; exact hQr S vis ℓ Α β₀ β τ_f τs v_c hr)
      (fun hAS hS hr ⟨vis, ℓ, Α, β₀, β, τ_f, τs, v_c, hx⟩ =>
        (hmr.not_jump_above hAS hS hr).2 vis ℓ Α β₀ β τ_f τs v_c hx) hw hr
      ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- `HiddenConstraintsValid.swap` for a written value `w` that is an arbitrary temporary. -/
theorem HiddenConstraintsValid.swapTemp {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {Q : PathElems}
    {root old u w : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old) (hu : Read old Q u)
    (hQ : ∀ S vis ℓ ρ v_l, Read old S (.shrLoan vis ℓ ρ v_l) → ∃ S', S = Q ++ S')
    (hQb : ∀ S ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c,
      Read old S (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) → ∃ S', S = Q ++ S')
    (hQr : ∀ S vis ℓ Α β₀ β τ_f τs v_c,
      Read old S (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) → ∃ S', S = Q ++ S')
    (hw : EnvWrite Ω π w Ω')
    (hnamed : ∀ {b : Binder} {x : Value}, Ω.bindings[π.pos]? = some (b, x) → b ≠ .anon)
    (h : HiddenConstraintsValid Γ (Env.consAnon w Ω)) :
    HiddenConstraintsValid Γ (Env.consAnon u Ω') :=
  h.swap hl hmr hu hQ hQb hQr hw hnamed (fun _ _ =>
    -- TODO(exadt-w3): a forgotten root (7e3b11d9) at the head temporary `w`, which stops being
    -- anonymous once written at `π`; needs that no constraint's only root is the temporary
    -- (`HiddenConstraintsValidHeld`, approved Lean-only device, from the operand/rvalue
    -- simulations).
    sorry)

/-- `hidden_constraints_valid` after moving a value out of a mutable place (Op-Move, Eval-Free):
    an empty bottom is written at `π` and the subvalue `u` at `Q` below the moved value, which
    contains all its shared loans, is pushed. -/
theorem HiddenConstraintsValid.moveOut {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {Q : PathElems}
    {root old u : Value} {τ : BC.Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old) (hu : Read old Q u)
    (hQ : ∀ S vis ℓ ρ v_l, Read old S (.shrLoan vis ℓ ρ v_l) → ∃ S', S = Q ++ S')
    (hQb : ∀ S ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c,
      Read old S (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) → ∃ S', S = Q ++ S')
    (hQr : ∀ S vis ℓ Α β₀ β τ_f τs v_c,
      Read old S (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) → ∃ S', S = Q ++ S')
    (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hnamed : ∀ {b : Binder} {x : Value}, Ω.bindings[π.pos]? = some (b, x) → b ≠ .anon)
    (h : HiddenConstraintsValid Γ Ω) :
    HiddenConstraintsValid Γ (Env.consAnon u Ω') :=
  HiddenConstraintsValid.swap hl hmr hu hQ hQb hQr hw hnamed
    (fun _ ⟨P, r, hr, hh⟩ => by
      cases P with
      | nil => rw [hr.det (.base rfl rfl)] at hh; exact hh.elim
      | cons e P =>
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
          cases e <;> simp [Value.childAt] at hc)
    (h.consAnon _)

/-- Forwarding the values of a shape `X` through a write at a mutable place: those of the
    overwritten value are read in the new value, and no value of shape `X` lies strictly above
    the place. -/
theorem EnvWrite.writeMut_fwd {Ω Ω' : Env} {π : Path} {root old w : Value} (X : Value → Prop)
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old)
    (hshr : ∀ S x, Read old S x → X x → ∃ S', Read w S' x)
    (hab : ∀ {A S : PathElems} {r : Value}, π.projs = A ++ S → S ≠ [] → Read root A r → ¬ X r)
    (hw : EnvWrite Ω π w Ω') :
    ∀ {π_l : Path} {x : Value}, EnvRead Ω π_l x → X x → ∃ π_l', EnvRead Ω' π_l' x := by
  classical
  have hro : Read root π.projs old := hmr.toRead
  intro π_l x hr hX
  obtain ⟨j, R⟩ := π_l
  by_cases hpre : π.IsPrefix ⟨j, R⟩
  · obtain ⟨hpos, S, hS⟩ := hpre
    simp only at hpos hS
    subst hpos hS
    obtain ⟨root', hl', hrd⟩ : ∃ root', Ω.lookup π.pos = some root' ∧
        Read root' (π.projs ++ S) x := by
      cases hr with
      | base hl₀ hr₀ => exact ⟨_, hl₀, hr₀⟩
    obtain rfl := Option.some.inj (hl.symm.trans hl')
    obtain ⟨m, hm, hmS⟩ := hrd.split
    obtain rfl := hm.det hro
    obtain ⟨S', hS'⟩ := hshr S x hmS hX
    have hw' : EnvWrite Ω ⟨π.pos, π.projs⟩ w Ω' := hw
    exact ⟨⟨π.pos, π.projs ++ S'⟩, hw'.read_append.mpr hS'⟩
  · by_cases hpre' : (⟨j, R⟩ : Path).IsPrefix π
    · obtain ⟨hpos, S, hS⟩ := hpre'
      simp only at hpos hS
      have hSne : S ≠ [] := by
        rintro rfl
        apply hpre
        exact ⟨hpos.symm, by rw [← hS, List.append_nil]⟩
      obtain ⟨root', hl', hrd⟩ : ∃ root', Ω.lookup j = some root' ∧
          Read root' R x := by
        cases hr with
        | base hl₀ hr₀ => exact ⟨_, hl₀, hr₀⟩
      rw [hpos, hl] at hl'
      obtain rfl := Option.some.inj hl'
      exact (hab hS.symm hSne hrd hX).elim
    · exact ⟨⟨j, R⟩, (hw.read_disjoint ⟨hpre, hpre'⟩).mpr hr⟩

/-- **Rewriting the value at a mutable place keeps `hidden_constraints_valid`** when every shared
    loan of the overwritten value `old` (with its contents) is read in the new value `w`. A
    mutable read crosses no shared loan, so every other shared loan is untouched. -/
theorem HiddenConstraintsValid.writeMut {Γ : LftCtx} {Ω Ω' : Env} {π : Path}
    {root old w : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old)
    (hshr : ∀ S vis ℓ ρ v_l, Read old S (.shrLoan vis ℓ ρ v_l) →
      ∃ S', Read w S' (.shrLoan vis ℓ ρ v_l))
    (hshrB : ∀ S ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c,
      Read old S (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ S', Read w S' (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hshrR : ∀ S vis ℓ Α β₀ β τ_f τs v_c, Read old S (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ S', Read w S' (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c))
    (hw : EnvWrite Ω π w Ω')
    (hnamed : ∀ {b : Binder} {x : Value}, Ω.bindings[π.pos]? = some (b, x) → b ≠ .anon)
    (h : HiddenConstraintsValid Γ Ω) :
    HiddenConstraintsValid Γ Ω' := by
  refine h.of_roots (fun _ _ hroot _ => ?_) ⟨fun hr => ?_, fun hr => ?_⟩
  · cases hroot with
    | sharedLoan hr hle =>
        obtain ⟨π', hr'⟩ := EnvWrite.writeMut_fwd
          (fun x => ∃ vis ℓ ρ v_l, x = .shrLoan vis ℓ ρ v_l)
          hl hmr (fun S x hr ⟨vis, ℓ, ρ, v_l, hx⟩ => by subst hx; exact hshr S vis ℓ ρ v_l hr)
          (fun hAS hS hr ⟨vis, ℓ, ρ, v_l, hx⟩ => hmr.not_shrLoan_above hAS hS hr vis ℓ ρ v_l hx)
          hw hr ⟨_, _, _, _, rfl⟩
        exact .sharedLoan hr' hle
    | anon hm =>
        cases hw with
        | base _ _ he => subst he; exact .anon (Env.anon_mem_update hnamed hm)
    | bot _ =>
        -- TODO(exadt-w3): a bottom root (7e3b11d9) across a write at a mutable place: needs the
        -- bottoms of the overwritten value read in the new one and that the mutable read
        -- enters no bottom (PlaceProj-Enter-VirtualBottom).
        sorry
  · exact EnvWrite.writeMut_fwd (fun x => ∃ ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c,
        x = .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c)
      hl hmr (fun S x hr ⟨ℓ, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hx⟩ => by
        subst hx; exact hshrB S ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hr)
      (fun hAS hS hr ⟨ℓ, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hx⟩ =>
        (hmr.not_jump_above hAS hS hr).1 ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hx) hw hr
      ⟨_, _, _, _, _, _, _, _, rfl⟩
  · exact EnvWrite.writeMut_fwd (fun x => ∃ vis ℓ Α β₀ β τ_f τs v_c,
        x = .cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c)
      hl hmr (fun S x hr ⟨vis, ℓ, Α, β₀, β, τ_f, τs, v_c, hx⟩ => by
        subst hx; exact hshrR S vis ℓ Α β₀ β τ_f τs v_c hr)
      (fun hAS hS hr ⟨vis, ℓ, Α, β₀, β, τ_f, τs, v_c, hx⟩ =>
        (hmr.not_jump_above hAS hS hr).2 vis ℓ Α β₀ β τ_f τs v_c hx) hw hr
      ⟨_, _, _, _, _, _, _, _, rfl⟩


/-- Every shared loan of a box lies below its dereference. -/
theorem Read.box_prefix {v w : Value} {S : PathElems} (h : Read (.box v) S w)
    (hw : w ≠ .box v) : ∃ S', S = [PathElem.deref] ++ S' := by
  cases S with
  | nil => exact absurd (h.det (.base rfl rfl)) hw
  | cons e S' =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
      cases e with
      | deref => exact ⟨S', rfl⟩
      | loan => simp [Value.childAt] at hc
      | bot => simp [Value.childAt] at hc
      | var => simp [Value.childAt] at hc
      | cycle => simp [Value.childAt] at hc
      | field n => simp [Value.childAt] at hc
      | ifThenElse => simp [Value.childAt] at hc

theorem Read.box_shrLoan_prefix {v v_l : Value} {S : PathElems} {vis : Bool} {ℓ : LoanId}
    {ρ : Option Lifetime} (h : Read (.box v) S (.shrLoan vis ℓ ρ v_l)) :
    ∃ S', S = [PathElem.deref] ++ S' := by
  cases S with
  | nil => cases h.det (.base rfl rfl)
  | cons e S' =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
      cases e with
      | deref => exact ⟨S', rfl⟩
      | loan => simp [Value.childAt] at hc
      | bot => simp [Value.childAt] at hc
      | var => simp [Value.childAt] at hc
      | cycle => simp [Value.childAt] at hc
      | field n => simp [Value.childAt] at hc
      | ifThenElse => simp [Value.childAt] at hc


/-- A value which is not an ADT value and whose only child is `old`, below `e`: each of its ADT
    values is one of `old`, one `e` deeper. -/
theorem Read.adt_of_oneChild {w old r : Value} {e : PathElem} {S : PathElems}
    (hnot : ∀ T n cons αs? τs vs ηs, w ≠ .adt T n cons αs? τs vs ηs)
    (hch : ∀ e' c, w.childAt e' = some c → e' = e ∧ c = old)
    (hr : Read w S r) (hadt : ∃ T n cons αs? τs vs ηs, r = .adt T n cons αs? τs vs ηs) :
    ∃ S', S = e :: S' ∧ Read old S' r := by
  cases S with
  | nil =>
      obtain ⟨T, n, cons, αs?, τs, vs, ηs, rfl⟩ := hadt
      exact (hnot T n cons αs? τs vs ηs (hr.det (.base rfl rfl)).symm).elim
  | cons e' S' =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch e' c hc
      exact ⟨S', rfl, hrc⟩

/-- **Wrapping the value at a place keeps `hidden_wf`.** The value `old` at `π` is replaced by
    `w`, whose ADT values are those of `old` one `e` deeper and whose hidden lifetimes are those
    of `old`; the BC view of `w` adds to that of `old` only lifetimes of `X`, none hidden when
    the binding at `π` is named. -/
theorem HiddenWf.wrapAt {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {old w : Value}
    {e : PathElem} {X : Finset Lifetime}
    (ho : EnvRead Ω π old) (hw : EnvWrite Ω π w Ω')
    (hwr : ∀ S r, Read w S r → (∃ T n cons αs? τs vs ηs, r = .adt T n cons αs? τs vs ηs) →
      ∃ S', S = e :: S' ∧ Read old S' r)
    (hwh : w.hiddenAdt = old.hiddenAdt) (hwret : w.retained = old.retained)
    (hwl : w.toBC.lifetimes ⊆ old.toBC.lifetimes ∪ X)
    (hX : ∀ x r, Ω.bindings[π.pos]? = some (.named x, r) → ∀ a ∈ X, a ∉ Γ.hidden)
    (h : HiddenWf D Γ Ω) : HiddenWf D Γ Ω' := by
  classical
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed⟩ := h
  let g : Path → Path := fun σ =>
    if σ.pos = π.pos ∧ π.projs <+: σ.projs then
      ⟨π.pos, π.projs ++ e :: σ.projs.drop π.projs.length⟩
    else σ
  have back : ∀ {π' : Path} {T n cons αs? τs vs ηs},
      EnvRead Ω' π' (.adt T n cons αs? τs vs ηs) →
        ∃ σ vs₀, EnvRead Ω σ (.adt T n cons αs? τs vs₀ ηs) ∧ g σ = π' := by
    intro π' T n cons αs? τs vs ηs hr
    rcases hw.read_cases hr with ⟨hd, hr₀⟩ | ⟨S, hq, hrS⟩ | ⟨S, hq, hS, old', hro, hwo⟩
    · refine ⟨π', vs, hr₀, ?_⟩
      have hn : ¬ (π'.pos = π.pos ∧ π.projs <+: π'.projs) :=
        fun h => hd.1 ⟨h.1.symm, h.2⟩
      simp only [g, hn, if_false]
    · obtain ⟨S', rfl, hrS'⟩ := hwr S _ hrS ⟨T, n, cons, αs?, τs, vs, ηs, rfl⟩
      refine ⟨⟨π.pos, π.projs ++ S'⟩, vs, ?_, ?_⟩
      · have ho' : EnvRead Ω ⟨π.pos, π.projs⟩ old := ho
        exact ho'.append hrS'
      · subst hq
        simp [g]
        rfl
    · obtain ⟨vs₀, rfl⟩ := hwo.adt_target_inv hS
      refine ⟨π', vs₀, hro, ?_⟩
      have hprojs : π.projs = π'.projs ++ S := congrArg Path.projs hq
      have hn : ¬ (π'.pos = π.pos ∧ π.projs <+: π'.projs) := by
        rintro ⟨-, hp⟩
        have hl := hp.length_le
        rw [hprojs] at hl
        simp only [List.length_append] at hl
        have : S.length ≠ 0 := fun h0 => hS (List.length_eq_zero_iff.mp h0)
        omega
      simp only [g, hn, if_false]
  refine ⟨fun π' T n cons αs? τs vs ηs hr => ?_, ⟨fun π' T n cons αs? τs vs ηs hr => ?_,
    fun π' π'' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_⟩
  case refine_1 =>
    obtain ⟨σ, vs₀, hr₀, -⟩ := back hr
    exact hdecl σ T n cons αs? τs vs₀ ηs hr₀
  case refine_2 =>
    obtain ⟨σ, vs₀, hr₀, -⟩ := back hr
    exact hnodup σ T n cons αs? τs vs₀ ηs hr₀
  case refine_3 =>
    obtain ⟨σ, vs₀, hr₀, hg⟩ := back hr
    obtain ⟨σ', vs₀', hr₀', hg'⟩ := back hr'
    refine hdisj σ σ' T T' n n' cons cons' αs? αs'? τs τs' vs₀ vs₀' ηs ηs' hr₀ hr₀' ?_
    intro hσ
    apply hne
    rw [← hg, ← hg', hσ]
  case refine_4 =>
    cases hw with
    | base hl hW hΩ' =>
        subst hΩ'
        obtain ⟨root, hlr, hro⟩ : ∃ root, Ω.lookup π.pos = some root ∧ Read root π.projs old := by
          cases ho with
          | base hl' hr' => exact ⟨_, hl', hr'⟩
        obtain rfl := Option.some.inj (hl.symm.trans hlr)
        have hΩ := Env.hiddenOf_toFinset_subset_iff.mp hsub
        refine Env.hiddenOf_toFinset_subset_iff.mpr (fun j v hl' => ?_)
        by_cases hj : j = π.pos
        · subst hj
          rw [Env.lookup_update_self hl] at hl'
          cases hl'
          rw [hW.hiddenOf_congr hro hwh hwret]
          exact hΩ _ _ hl
        · rw [Env.lookup_update_ne (Ne.symm hj)] at hl'
          exact hΩ _ _ hl'
  case refine_5 =>
    cases hw with
    | base hl hW hΩ' =>
        subst hΩ'
        obtain ⟨root, hlr, hro⟩ : ∃ root, Ω.lookup π.pos = some root ∧ Read root π.projs old := by
          cases ho with
          | base hl' hr' => exact ⟨_, hl', hr'⟩
        obtain rfl := Option.some.inj (hl.symm.trans hlr)
        intro x v hm
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        obtain ⟨⟨b, r⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hl
        simp only at heq
        subst heq
        rw [Env.bindings_update Ω π.pos _ hget] at hj
        by_cases hji : j = π.pos
        · subst hji
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hj
          cases hj
          have h0 := hnamed x _ (List.mem_of_getElem? hget)
          apply Finset.eq_empty_of_forall_notMem
          intro a ha
          obtain ⟨ha, hah⟩ := Finset.mem_inter.mp ha
          rcases Finset.mem_union.mp (hW.toBC_lifetimes_subset_union hro hwl ha) with ha | ha
          · exact Finset.notMem_empty a (h0 ▸ Finset.mem_inter.mpr ⟨ha, hah⟩)
          · exact hX x _ hget a ha hah
        · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
          exact hnamed x v (List.mem_of_getElem? hj)


/-- A value without children only reads itself. -/
theorem Read.leaf_eq {w r : Value} {S : PathElems} (hleaf : ∀ e, w.childAt e = none)
    (hr : Read w S r) : r = w := by
  cases S with
  | nil => exact hr.det (.base rfl rfl)
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

/-- Replacing the head anonymous binding `v` by `w` keeps `hidden_wf` when the ADT values of `w`
    are those of `v` one `e` deeper and the hidden lifetimes are the same (Rv-MutableBorrow
    wraps the moved value in the fresh borrow). -/
theorem HiddenWf.wrapHead {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {v w : Value} {e : PathElem}
    (hwr : ∀ S r, Read w S r → (∃ T n cons αs? τs vs ηs, r = .adt T n cons αs? τs vs ηs) →
      ∃ S', S = e :: S' ∧ Read v S' r)
    (hwh : w.hiddenAdt = v.hiddenAdt) (hwret : w.retained = v.retained)
    (h : HiddenWf D Γ (Env.consAnon v Ω)) : HiddenWf D Γ (Env.consAnon w Ω) := by
  have hw : EnvWrite (Env.consAnon v Ω) ⟨0, []⟩ w (Env.consAnon w Ω) :=
    .base rfl (.base rfl rfl) (by simp [Env.consAnon, Env.update, Env.updateElems])
  refine HiddenWf.wrapAt (X := w.toBC.lifetimes) (consAnon_envRead_zero.mpr (.base rfl rfl)) hw
    hwr hwh hwret Finset.subset_union_right ?_ h
  intro x r hx
  simp [Env.bindings_consAnon] at hx

/-- A write below the root never produces a shared borrow, and produces a shared loan only
    from a shared loan with the same header. -/
theorem Write.out_shared_of_cons {old new out : Value} {e : PathElem} {S : PathElems}
    (h : Write old (e :: S) new out) :
    (∀ ℓ α₀ τ₀ α τ, out ≠ .shrBorrow ℓ α₀ τ₀ α τ) ∧
    (∀ vis ℓ ρ v', out = .shrLoan vis ℓ ρ v' → ∃ v₀, old = .shrLoan vis ℓ ρ v₀) := by
  cases h with
  | base hP _ => cases hP
  | var _ _ hout _ | derefBox _ _ hout _ | derefMutBorrow _ _ hout _
  | cyclicMutBorrow _ _ hout _ | virtualMutLoan _ _ hout _ | fakeMutLoan _ _ hout _
  | bot _ _ hout _ | activatedResBorrow _ _ hout _
  | resLoan _ _ hout _ | activatedResLoan _ _ hout _ | ghost _ _ hout _
  | cyclicResLoan _ _ hout _ | ifThenElse _ _ hout _ | fieldTuple _ _ _ hout _
  | fieldAdt _ _ _ hout _ =>
      subst hout
      exact ⟨fun _ _ _ _ _ he => (by cases he), fun _ _ _ _ he => (by cases he)⟩
  | shrLoan hv _ hout _ =>
      subst hout
      subst hv
      refine ⟨fun _ _ _ _ _ he => (by cases he), fun _ _ _ _ he => ?_⟩
      cases he
      exact ⟨_, rfl⟩

/-- **Swapping the value at a mutable place keeps `shc_closed`** (Op-Move, assignment, the
    borrow rvalues): `w` is written at `π` and a value `u` is pushed whose shared borrows and
    loans are read in the replaced value `old`. A mutable read crosses no shared loan, so every
    other shared borrow and loan of the new environment is one of the old. -/
theorem ShcClosed.swap {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {root old u w : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old)
    (hub : ∀ R ℓ α₀ τ₀ α τ, Read u R (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ Q, Read old Q (.shrBorrow ℓ α₀ τ₀ α τ))
    (hul : ∀ R vis ℓ ρ v_l, Read u R (.shrLoan vis ℓ ρ v_l) →
      ∃ Q, Read old Q (.shrLoan vis ℓ ρ v_l))
    (hw : EnvWrite Ω π w Ω')
    (h : ShcClosed Γ (Env.consAnon w Ω)) :
    ShcClosed Γ (Env.consAnon u Ω') := by
  have hro : Read root π.projs old := hmr.toRead
  have hold : ∀ {Q x}, Read old Q x → EnvRead (Env.consAnon w Ω) ⟨π.pos + 1, π.projs ++ Q⟩ x :=
    fun hr => consAnon_envRead_succ.mpr (EnvRead.base hl (hro.append hr))
  have hback : ∀ {q : Path} {x : Value}, EnvRead Ω' q x →
      (∀ S, S ≠ [] → π = q ++ S → ∀ old', EnvRead Ω q old' → Write old' S w x → False) →
      ∃ π', EnvRead (Env.consAnon w Ω) π' x := by
    intro q x hq hno
    rcases hw.read_cases hq with ⟨-, hΩ⟩ | ⟨S, rfl, hnew⟩ | ⟨S, hS, hSne, old', hold', hwr⟩
    case inl => exact ⟨⟨q.pos + 1, q.projs⟩, consAnon_envRead_succ.mpr hΩ⟩
    case inr.inl => exact ⟨⟨0, S⟩, consAnon_envRead_zero.mpr hnew⟩
    case inr.inr => exact (hno S hSne hS old' hold' hwr).elim
  apply h.of_shared_read_imp
  · intro q ℓ α₀ τ₀ α τ hr
    obtain ⟨pos, R⟩ := q
    cases pos with
    | zero =>
        obtain ⟨Q, hQ⟩ := hub R ℓ α₀ τ₀ α τ (consAnon_envRead_zero.mp hr)
        exact ⟨_, hold hQ⟩
    | succ j =>
        refine hback (consAnon_envRead_succ.mp hr) ?_
        intro S hSne _ old' _ hwr
        cases S with
        | nil => exact hSne rfl
        | cons e S => exact (Write.out_shared_of_cons hwr).1 ℓ α₀ τ₀ α τ rfl
  · intro q vis ℓ ρ v_l hr
    obtain ⟨pos, R⟩ := q
    cases pos with
    | zero =>
        obtain ⟨Q, hQ⟩ := hul R vis ℓ ρ v_l (consAnon_envRead_zero.mp hr)
        exact ⟨_, hold hQ⟩
    | succ j =>
        refine hback (consAnon_envRead_succ.mp hr) ?_
        intro S hSne hπ old' hold' hwr
        cases S with
        | nil => exact hSne rfl
        | cons e S =>
            obtain ⟨v₀, rfl⟩ := (Write.out_shared_of_cons hwr).2 vis ℓ ρ v_l rfl
            obtain ⟨pos₀, P₀⟩ := π
            have hπ' : pos₀ = j ∧ P₀ = R ++ e :: S := by
              simp only [HAppend.hAppend, Path.mk.injEq] at hπ
              exact hπ
            obtain ⟨rfl, rfl⟩ := hπ'
            cases hold' with
            | base hl' hrd =>
                obtain rfl := Option.some.inj (hl.symm.trans hl')
                exact hmr.not_shrLoan_above rfl (List.cons_ne_nil e S) hrd vis ℓ ρ v₀ rfl

/-- `shc_closed` after moving a value out of a mutable place (Op-Move, Eval-Free): an empty
    bottom is written at `π` and the moved value is pushed. -/
theorem ShcClosed.moveOut {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {root old : Value}
    {τ : BC.Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old)
    (hw : EnvWrite Ω π (.bot none τ) Ω') (h : ShcClosed Γ Ω) :
    ShcClosed Γ (Env.consAnon old Ω') :=
  ShcClosed.swap hl hmr (fun R _ _ _ _ _ hr => ⟨R, hr⟩) (fun R _ _ _ _ hr => ⟨R, hr⟩) hw
    (h.consAnon (fun _ _ _ _ _ _ hr => by cases Read.leaf_eq (fun _ => rfl) hr)
      (fun _ _ _ _ _ hr => by cases Read.leaf_eq (fun _ => rfl) hr))

/-- **Writing at a mutable place keeps `shc_closed`** when every shared borrow and shared loan
    of the written value is read in the replaced value `old`. -/
theorem ShcClosed.writeMut {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {root old w : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs old)
    (hwb : ∀ R ℓ α₀ τ₀ α τ, Read w R (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ Q, Read old Q (.shrBorrow ℓ α₀ τ₀ α τ))
    (hwl : ∀ R vis ℓ ρ v_l, Read w R (.shrLoan vis ℓ ρ v_l) →
      ∃ Q, Read old Q (.shrLoan vis ℓ ρ v_l))
    (hw : EnvWrite Ω π w Ω') (h : ShcClosed Γ Ω) : ShcClosed Γ Ω' := by
  have hro : Read root π.projs old := hmr.toRead
  have h' : ShcClosed Γ (Env.consAnon w Ω) := by
    apply h.of_shared_read_imp
    · intro q ℓ α₀ τ₀ α τ hq
      obtain ⟨pos, R⟩ := q
      cases pos with
      | zero =>
          obtain ⟨Q, hQ⟩ := hwb R ℓ α₀ τ₀ α τ (consAnon_envRead_zero.mp hq)
          exact ⟨⟨π.pos, π.projs ++ Q⟩, EnvRead.base hl (hro.append hQ)⟩
      | succ j => exact ⟨_, consAnon_envRead_succ.mp hq⟩
    · intro q vis ℓ ρ v_l hq
      obtain ⟨pos, R⟩ := q
      cases pos with
      | zero =>
          obtain ⟨Q, hQ⟩ := hwl R vis ℓ ρ v_l (consAnon_envRead_zero.mp hq)
          exact ⟨⟨π.pos, π.projs ++ Q⟩, EnvRead.base hl (hro.append hQ)⟩
      | succ j => exact ⟨_, consAnon_envRead_succ.mp hq⟩
  exact ShcClosed.of_consAnon (ShcClosed.swap hl hmr hwb hwl hw h')

end BorrowCheck.LLBCA

end
