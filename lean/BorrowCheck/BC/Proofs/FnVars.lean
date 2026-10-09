/-
  BorrowCheck.BC.Proofs.FnVars — the type variables of a type (`Value.tyvars`)
  and those used inside a function pointer (`Value.fnVars`).

  The variance soundness lemmas (`BC.Proofs.Variance`) only need regular
  subtyping hypotheses for the type variables in `fn_vars`, and the
  well-formed callability condition of a declaration marks them as callable.
-/
module

public import BorrowCheck.BC.DeclWellFormed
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

theorem Value.tyvars_adt_sub {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} {τ : Value} (hτ : τ ∈ τs) :
    τ.tyvars ⊆ (Value.adt T αs τs).tyvars := by
  simp only [Value.tyvars]
  exact foldl_union_sub hτ

theorem Value.tyvars_cons_sub {T : String} {n : Nat} {τs υs : List Value}
    {υ : Value} (hυ : υ ∈ υs) :
    υ.tyvars ⊆ (Value.cons T n τs υs).tyvars := by
  simp only [Value.tyvars]
  exact foldl_union_sub hυ

theorem Value.tyvars_fnPtr_in_sub {τs : List Value} {τ τ' : Value} (hτ' : τ' ∈ τs) :
    τ'.tyvars ⊆ (Value.fnPtr τs τ).tyvars := by
  simp only [Value.tyvars]
  exact (foldl_union_sub hτ').trans Finset.subset_union_left

theorem Value.tyvars_fnPtr_out_sub {τs : List Value} {τ : Value} :
    τ.tyvars ⊆ (Value.fnPtr τs τ).tyvars := by
  simp only [Value.tyvars]
  exact Finset.subset_union_right

theorem Values.fnVars_sub {D : DeclCtx} {τs : List Value} {τ : Value} (hτ : τ ∈ τs) :
    τ.fnVars D ⊆ Values.fnVars D τs := by
  induction τs with
  | nil => simp at hτ
  | cons τ₀ τs ih =>
      simp only [Values.fnVars]
      simp only [List.mem_cons] at hτ
      cases hτ with
      | inl h =>
          subst h
          exact Finset.subset_union_left
      | inr h => exact (ih h).trans Finset.subset_union_right

/-- The contribution of the `k`-th type argument to `fn_vars` of an ADT. -/
theorem Values.fnVarsAdt_sub {D : DeclCtx} :
    ∀ {C : List Bool} {τs : List Value} {k : Nat} (hk : k < τs.length),
      (if (C[k]?).getD false then τs[k].tyvars else τs[k].fnVars D) ⊆
        Values.fnVarsAdt D C τs
  | _, [], _, hk => by simp at hk
  | C, τ :: τs, 0, _ => by
      simp only [Values.fnVarsAdt]
      cases C with
      | nil => exact Finset.subset_union_left
      | cons c C => exact Finset.subset_union_left
  | C, τ :: τs, k + 1, hk => by
      simp only [Values.fnVarsAdt]
      have hk' : k < τs.length := by simpa using hk
      refine Finset.Subset.trans ?_ Finset.subset_union_right
      cases C with
      | nil =>
          simpa using Values.fnVarsAdt_sub (D := D) (C := []) hk'
      | cons c C =>
          simpa using Values.fnVarsAdt_sub (D := D) (C := C) hk'

/-- The type arguments of a declared ADT, for a parameter marked as callable,
    are entirely in `fn_vars`. -/
theorem Value.tyvars_sub_fnVars_adt {D : DeclCtx} {U : String} {U_d : TypeDecl}
    (hd : D.HasTypeDecl U U_d) {αs : List (Option Lifetime)} {τs : List Value}
    {k : Nat} (hk : k < τs.length) (hc : U_d.callableClause k = true) :
    τs[k].tyvars ⊆ (Value.adt U αs τs).fnVars D := by
  have h := Values.fnVarsAdt_sub (D := D) (C := U_d.callable) hk
  have hc' : (U_d.callable[k]?).getD false = true := hc
  rw [if_pos hc'] at h
  unfold DeclCtx.HasTypeDecl at hd
  simp only [Value.fnVars, hd, Option.map_some, Option.getD_some]
  exact h

/-- The type arguments of a declared ADT, for a parameter not marked as
    callable, contribute their own `fn_vars`. -/
theorem Value.fnVars_sub_fnVars_adt {D : DeclCtx} {U : String} {U_d : TypeDecl}
    (hd : D.HasTypeDecl U U_d) {αs : List (Option Lifetime)} {τs : List Value}
    {k : Nat} (hk : k < τs.length) (hc : U_d.callableClause k = false) :
    τs[k].fnVars D ⊆ (Value.adt U αs τs).fnVars D := by
  have h := Values.fnVarsAdt_sub (D := D) (C := U_d.callable) hk
  have hc' : ¬ (U_d.callable[k]?).getD false = true := by
    simp only [TypeDecl.callableClause] at hc
    simp [hc]
  rw [if_neg hc'] at h
  unfold DeclCtx.HasTypeDecl at hd
  simp only [Value.fnVars, hd, Option.map_some, Option.getD_some]
  exact h

private theorem Values.fnVarsAdt_sub_tyvars {D : DeclCtx} :
    ∀ {C : List Bool} {τs : List Value},
      (∀ τ ∈ τs, τ.fnVars D ⊆ τ.tyvars) →
      Values.fnVarsAdt D C τs ⊆ τs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅
  | _, [], _ => by simp [Values.fnVarsAdt]
  | C, τ :: τs, h => by
      simp only [Values.fnVarsAdt]
      intro x hx
      rw [Finset.mem_union] at hx
      refine foldl_union_mem.mpr (.inr ?_)
      cases hx with
      | inl hx =>
          refine ⟨τ, List.mem_cons_self, ?_⟩
          split at hx
          · exact hx
          · exact h τ List.mem_cons_self hx
      | inr hx =>
          have := Values.fnVarsAdt_sub_tyvars (C := C.tail)
            (fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ')) hx
          obtain (hx | ⟨τ', hτ', hx⟩) := foldl_union_mem.mp this
          · simp at hx
          · exact ⟨τ', List.mem_cons_of_mem _ hτ', hx⟩

private theorem Values.fnVars_sub_tyvars {D : DeclCtx} :
    ∀ {τs : List Value}, (∀ τ ∈ τs, τ.fnVars D ⊆ τ.tyvars) →
      Values.fnVars D τs ⊆ τs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅
  | [], _ => by simp [Values.fnVars]
  | τ :: τs, h => by
      simp only [Values.fnVars]
      intro x hx
      rw [Finset.mem_union] at hx
      refine foldl_union_mem.mpr (.inr ?_)
      cases hx with
      | inl hx => exact ⟨τ, List.mem_cons_self, h τ List.mem_cons_self hx⟩
      | inr hx =>
          have := Values.fnVars_sub_tyvars
            (fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ')) hx
          obtain (hx | ⟨τ', hτ', hx⟩) := foldl_union_mem.mp this
          · simp at hx
          · exact ⟨τ', List.mem_cons_of_mem _ hτ', hx⟩

/-- The type variables used inside a function pointer are type variables of
    the type. -/
theorem Value.fnVars_sub_tyvars {D : DeclCtx} : ∀ τ : Value, τ.fnVars D ⊆ τ.tyvars := by
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _; simp [Value.fnVars]
  case var => intro _; simp [Value.fnVars]
  case tuple =>
    intro τs ih
    simp only [Value.fnVars, Value.tyvars]
    exact Values.fnVars_sub_tyvars ih
  case mutBorrow =>
    intro _ _ _ ihp ihc
    simp only [Value.fnVars, Value.tyvars]
    exact Finset.union_subset_union ihp ihc
  case shrBorrow =>
    intro _ _ ih
    simpa only [Value.fnVars, Value.tyvars] using ih
  case mutLoan =>
    intro _ _ ih
    simpa only [Value.fnVars, Value.tyvars] using ih
  case shrLoan =>
    intro _ _ ih
    simpa only [Value.fnVars, Value.tyvars] using ih
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf
    simp only [Value.fnVars, Value.tyvars]
    exact Finset.union_subset_union (Finset.union_subset_union ihp ihc) ihf
  case resBorrow =>
    intro _ _ _ _ ihp ihf
    simp only [Value.fnVars, Value.tyvars]
    exact Finset.union_subset_union ihp ihf
  case box =>
    intro _ ih
    simpa only [Value.fnVars, Value.tyvars] using ih
  case adt =>
    intro _ _ τs ih
    simp only [Value.fnVars, Value.tyvars]
    exact Values.fnVarsAdt_sub_tyvars ih
  case cons =>
    intro _ _ _ υs _ ih
    simp only [Value.fnVars, Value.tyvars]
    exact Values.fnVars_sub_tyvars ih
  case bot => intro _ _; simp [Value.fnVars]
  case fnPtr =>
    intro τs τ _ _
    simp only [Value.fnVars]
    exact Finset.Subset.refl _
  case symbolic => intro _ _; simp [Value.fnVars]
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁
    simp only [Value.fnVars, Value.tyvars]
    exact Finset.union_subset_union ih₀ ih₁

end BorrowCheck.BC

end
