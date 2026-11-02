module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsEndpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndableDying
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ClosedCyclesSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve

@[expose] public section

namespace BorrowCheck.LLBCA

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

/-- Writing a value whose BC image only adds the lifetimes `S` to the BC image of the
    overwritten value adds at most `S` to the BC image of the target. -/
private theorem Write.toBC_lifetimes_subset_of {source target old new : Value} {P : PathElems}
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
      · rcases set_toBC_lifetimes hget hb hx with h | h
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
          · rcases set_toBC_lifetimes hget hb hx with h | h
            · left
              rw [List.foldl_map, ← List.foldl_map (g := fun a τ => a ∪ τ.lifetimes)
                (f := Value.toBC), mem_foldl_lifetimes]
              exact Or.inr h
            · exact Or.inr h

/-- The BC view of a rewritten value has no new lifetime. -/
local macro "bc_sub" : tactic =>
  `(tactic| (intro z hz
             simp [Value.toBC, BC.Value.lifetimes, BC.LftCtx.endLft] at hz ⊢
             try grind))

/-- The BC view of the result of a value subtyping sequence is the latest future type. -/
private theorem subtypedValSequence.toBC_latest {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v_f : Value} {τ : BC.Value} {τs : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v (τ :: τs) v_f) : v_f.toBC = latestFuture τ τs := by
  induction τs generalizing Γ Λ v τ with
  | nil =>
      obtain ⟨v', -, hto, -, hrest⟩ := h
      simp only [subtypedValSequence] at hrest
      subst hrest
      exact hto
  | cons τ' τs ih =>
      obtain ⟨v', -, -, -, hrest⟩ := h
      exact ih hrest

private theorem toBC_sub_shrLoan (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (v : Value) :
    (Value.shrLoan vis ℓ none v).toBC.lifetimes ⊆ (Value.shrLoan vis ℓ α v).toBC.lifetimes := by
  cases vis with
  | false => simp [Value.toBC]
  | true => bc_sub

private theorem toBC_sub_cyclicMutLoan (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
    (α : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).toBC.lifetimes ⊆
      (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC.lifetimes := by
  cases vis with
  | false => simp [Value.toBC]
  | true => bc_sub

private theorem toBC_sub_resBorrowKeep (res : Bool) (ℓ : LoanId) (α₀ α β₀ : Lifetime)
    (β : Option Lifetime) (τ_p τ_f_0 τ_f : BC.Value) (τs : List BC.Value) :
    (Value.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f).toBC.lifetimes ⊆
      (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).toBC.lifetimes := by
  cases res with
  | false => bc_sub
  | true => bc_sub

private theorem toBC_sub_resLoanKeep (res vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime)
    (α β : Option Lifetime) (τ_p τ_f : BC.Value) (τs : List BC.Value) (v_c : Value) :
    (Value.resLoan res ℓ α₀ none τ_p v_c vis β₀ β τ_f τs).toBC.lifetimes ⊆
      (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC.lifetimes := by
  cases res with
  | true => bc_sub
  | false =>
      cases vis with
      | false => simp [Value.toBC]
      | true => simp [Value.toBC]

/-- A value given back to a mutable loan has no new lifetime in BC. -/
private theorem toBC_sub_giveBack (vis : Bool) (ℓ : LoanId) (α₀ α_l : Lifetime)
    {α' : Option Lifetime} (hα' : α' = some α_l ∨ α' = none) {τ_f : BC.Value}
    {τs : List BC.Value} {v : Value} (hto : v.toBC = latestFuture τ_f τs) :
    (if vis then Value.fakeMutLoan α' v else v).toBC.lifetimes ⊆
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.lifetimes := by
  cases vis with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
      exact Finset.Subset.rfl
  | true =>
      rcases hα' with rfl | rfl
      · intro z hz
        simp only [↓reduceIte, Value.toBC, hto] at hz ⊢
        exact hz
      · bc_sub

/-- A value given back to a cyclic mutable loan has no new lifetime in BC. -/
private theorem toBC_sub_giveBackCyclic (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
    (α_l : Option Lifetime) {τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hto : v.toBC = latestFuture τ_f τs) :
    (if vis then Value.fakeMutLoan α_l v else v).toBC.lifetimes ⊆
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC.lifetimes := by
  cases vis with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
      exact Finset.Subset.rfl
  | true =>
      intro z hz
      simp only [↓reduceIte, Value.toBC, hto] at hz ⊢
      exact hz

private theorem toBC_sub_cyclicResLoan_mutLoan (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
    (β₀ β : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) (v_c : Value) :
    (Value.mutLoan vis ℓ β₀ β τ_f τs).toBC.lifetimes ⊆
      (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC.lifetimes := by
  cases vis with
  | false => simp [Value.toBC]
  | true => simp [Value.toBC]

private theorem toBC_sub_cyclicResReturn (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
    (β₀ β_l : Lifetime) {β' : Option Lifetime} (hβ' : β' = some β_l ∨ β' = none)
    {τ_f : BC.Value} {τs : List BC.Value} (v_c : Value) {v : Value}
    (hto : v.toBC = latestFuture τ_f τs) :
    (if vis then Value.fakeMutLoan β' v else v).toBC.lifetimes ⊆
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c).toBC.lifetimes := by
  cases vis with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
      exact Finset.Subset.rfl
  | true =>
      rcases hβ' with rfl | rfl
      · intro z hz
        simp only [↓reduceIte, Value.toBC, hto] at hz ⊢
        exact hz
      · bc_sub

private theorem toBC_sub_cyclicMutLoan_mutLoan (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
    (α₀ α_l : Lifetime) {α' : Option Lifetime} (hα' : α' = some α_l ∨ α' = none)
    (τ_f : BC.Value) (τs : List BC.Value) :
    (Value.cyclicMutLoan vis ℓ Α_c α' τ_f τs).toBC.lifetimes ⊆
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.lifetimes := by
  cases vis with
  | false => simp [Value.toBC]
  | true =>
      rcases hα' with rfl | rfl
      · simp [Value.toBC]
      · bc_sub

private theorem toBC_sub_activateLoan (res vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime)
    (α_l β_l : Option Lifetime) (τ_p τ_f : BC.Value) (τs : List BC.Value) (v_c : Value) :
    (if res then Value.activatedResLoan α_l τ_p v_c.toBC β_l (latestFuture τ_f τs)
        (if (vis && β_l.isNone) then
          Value.fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f τs)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f τs)
      else if (vis && β_l.isNone) then
          Value.fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f τs)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f τs).toBC.lifetimes ⊆
      (Value.resLoan res ℓ α₀ α_l τ_p v_c vis β₀ β_l τ_f τs).toBC.lifetimes := by
  cases res with
  | true => simp [Value.toBC]
  | false =>
      cases vis with
      | false => simp [Value.toBC]
      | true =>
          cases β_l with
          | none => bc_sub
          | some b => simp [Value.toBC]

private theorem toBC_sub_activateBorrow (res : Bool) (ℓ : LoanId) (α₀ α_b β₀ : Lifetime)
    (β_b : Option Lifetime) (τ_p τ_f_0 τ_f : BC.Value) (τs : List BC.Value) {v_p : Value}
    (hto : v_p.toBC = latestFuture τ_p τs) :
    (if res then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p τs) β_b τ_f
          (.mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p)
      else .mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p).toBC.lifetimes ⊆
      (Value.resBorrow res ℓ α₀ α_b τ_p τs β₀ β_b τ_f_0 τ_f).toBC.lifetimes := by
  cases res with
  | true => simp [Value.toBC]
  | false =>
      intro z hz
      simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] at hz ⊢
      exact hz

private theorem toBC_sub_cyclicBorrow (res : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
    (α₀ α_b β₀ : Lifetime) (β_b : Option Lifetime) (τ_p τ_f_0 τ_f : BC.Value)
    (τs : List BC.Value) :
    (if res then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p τs) β_b τ_f
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_0 τ_f τ_p τs)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_0 τ_f τ_p τs).toBC.lifetimes ⊆
      (Value.resBorrow res ℓ α₀ α_b τ_p τs β₀ β_b τ_f_0 τ_f).toBC.lifetimes := by
  cases res with
  | true => simp [Value.toBC]
  | false => simp [Value.toBC]

private theorem toBC_sub_cyclicLoan (res vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
    (α₀ β₀ : Lifetime) (α_l β_l : Option Lifetime) (τ_p τ_f : BC.Value) (τs : List BC.Value)
    {v_c v'_c : Value} (hc : v'_c.toBC.lifetimes ⊆ v_c.toBC.lifetimes) :
    (if res then Value.activatedResLoan α_l τ_p v'_c.toBC β_l (latestFuture τ_f τs)
        (if (vis && β_l.isNone) then
          Value.fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f τs v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f τs v'_c)
      else if (vis && β_l.isNone) then
          Value.fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f τs v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f τs v'_c).toBC.lifetimes ⊆
      (Value.resLoan res ℓ α₀ α_l τ_p v_c vis β₀ β_l τ_f τs).toBC.lifetimes := by
  cases res with
  | true =>
      intro z hz
      simp only [↓reduceIte, Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with ((hz | hz) | hz) | hz
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inl (Or.inl (Or.inr (hc hz)))
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hz
  | false =>
      cases vis with
      | false => simp [Value.toBC]
      | true =>
          cases β_l with
          | none => bc_sub
          | some b => simp [Value.toBC]

/-- Point 3 of `hidden_wf` survives replacing a root by one whose BC view has no new
    lifetime. -/
private theorem Env.namedAvoid_update' {Z : Finset Lifetime} {Ω : Env} {i : Nat}
    {root out : Value}
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → v.toBC.lifetimes ∩ Z = ∅)
    (hl : Ω.lookup i = some root) (hto : out.toBC.lifetimes ⊆ root.toBC.lifetimes) :
    ∀ x v, (BC.Binder.named x, v) ∈ (Ω.update i out).bindings →
      v.toBC.lifetimes ∩ Z = ∅ := by
  obtain ⟨⟨b, r⟩, hq, hr⟩ := Option.map_eq_some_iff.mp hl
  change r = root at hr
  subst hr
  intro x v hm
  rw [Env.bindings_update _ _ _ hq] at hm
  rcases List.mem_or_eq_of_mem_set hm with hm | he
  · exact h3 x v hm
  · cases he
    refine Finset.subset_empty.mp ?_
    rw [← h3 x r (List.mem_of_getElem? hq)]
    exact Finset.inter_subset_inter_right hto

/-- Point 3 of `hidden_wf` survives overwriting a value by one whose BC view has no new
    lifetime. -/
private theorem EnvWrite.namedAvoid {Z : Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes)
    (h3 : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings → v.toBC.lifetimes ∩ Z = ∅) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.bindings → v.toBC.lifetimes ∩ Z = ∅ := by
  cases hw with
  | @base root out hl hwrite hΩ =>
      subst hΩ
      cases hr with
      | base hl' hread =>
          rw [hl] at hl'
          cases hl'
          refine Env.namedAvoid_update' h3 hl ?_
          have h := hwrite.toBC_lifetimes_subset_of (S := ∅) hread (by
            rw [Finset.union_empty]
            exact hsub)
          rwa [Finset.union_empty] at h

/-- Point 3 of `hidden_wf` along one step of the lifetime-ending phase: each value written
    has, in its BC view, only lifetimes of the BC view it replaces. -/
private theorem DirectReorgEnd.namedAvoid {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Γ Ω Ω')
    (h3 : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.toBC.lifetimes ∩ Γ.hidden = ∅) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.bindings →
      v.toBC.lifetimes ∩ Γ.hidden = ∅ := by
  cases h with
  | deadMutBorrow hr hw => exact hw.namedAvoid hr (by bc_sub) h3
  | deadShrBorrow hr hw => exact hw.namedAvoid hr (by bc_sub) h3
  | shrBorrowKeep hr _ _ hw => exact hw.namedAvoid hr (by bc_sub) h3
  | shrBorrowKill hr _ hw => exact hw.namedAvoid hr (by bc_sub) h3
  | shrLoan hr _ hw => exact hw.namedAvoid hr (toBC_sub_shrLoan _ _ _ _) h3
  | mutBorrowKeep hr _ _ hw => exact hw.namedAvoid hr (by bc_sub) h3
  | mutBorrowKill hb hl hdisj _ hsplit hw₁ _ _ hseq hw₂ =>
      have h3₁ := hw₁.namedAvoid hb (by bc_sub) h3
      refine hw₂.namedAvoid ((hw₁.read_disjoint hdisj).mpr hl) ?_ h3₁
      exact toBC_sub_giveBack _ _ _ _ (by
        rcases hsplit with ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inl h
        · exact Or.inr h) hseq.toBC_latest
  | virtualMutLoan hr _ hsplit _ _ hseq hw =>
      refine hw.namedAvoid hr ?_ h3
      have hto := hseq.toBC_latest
      rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · intro z hz
        simp only [Value.toBC, hto] at hz ⊢
        exact hz
      · bc_sub
  | fakeMutLoan hr _ hw => exact hw.namedAvoid hr (by bc_sub) h3
  | cyclicMutBorrowKeep hr hw => exact hw.namedAvoid hr (by bc_sub) h3
  | cyclicMutLoan hr _ hw => exact hw.namedAvoid hr (toBC_sub_cyclicMutLoan _ _ _ _ _ _) h3
  | @mutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c
      hb hl _ hsplit hwv hw =>
      obtain ⟨pos, P⟩ := π_b
      have hl' : EnvRead Ω ⟨pos, (P ++ [PathElem.deref]) ++ π_l⟩
          (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := by
        rw [List.append_assoc, List.singleton_append]
        exact hl
      obtain ⟨w, hw₀, hrw⟩ := EnvRead.split hl'
      have hwc : w = v_c := hw₀.det (hb.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
      subst hwc
      have hc := hwv.toBC_lifetimes_subset_of (S := ∅) hrw (by
        rw [Finset.union_empty]
        exact toBC_sub_cyclicMutLoan_mutLoan _ _ _ _ _ (by
          rcases hsplit with ⟨-, h⟩ | ⟨-, h⟩
          · exact Or.inl h
          · exact Or.inr h) _ _)
      rw [Finset.union_empty] at hc
      refine hw.namedAvoid hb ?_ h3
      intro z hz
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz ⊢
      rcases hz with (hz | hz) | hz
      · simp at hz
      · exact Or.inl (Or.inr hz)
      · exact Or.inr (hc hz)
  | cyclicMutBorrow hb hl hdisj hw₁ _ _ hseq hw₂ =>
      have h3₁ := hw₁.namedAvoid hb (by bc_sub) h3
      exact hw₂.namedAvoid ((hw₁.read_disjoint hdisj).mpr hl)
        (toBC_sub_giveBackCyclic _ _ _ _ hseq.toBC_latest) h3₁
  | resBorrowKeep hr _ _ hw =>
      exact hw.namedAvoid hr (toBC_sub_resBorrowKeep _ _ _ _ _ _ _ _ _ _) h3
  | resBorrowActivate hl hb _ hdisj _ _ hseq hvb hv'b hβ hvis hvl hv'l hv''l hw₁ hw₂ =>
      subst hvb hv'b hβ hvis hvl hv'l hv''l
      have h3₁ := hw₁.namedAvoid hl (toBC_sub_activateLoan _ _ _ _ _ _ _ _ _ _ _) h3
      exact hw₂.namedAvoid ((hw₁.read_disjoint hdisj).mpr hb)
        (toBC_sub_activateBorrow _ _ _ _ _ _ _ _ _ _ hseq.toBC_latest) h3₁
  | resBorrowCyclic hl hrb _ hvb hv'b hwv hβ hvis hvl hv'l hv''l hw =>
      subst hvb hv'b hβ hvis hvl hv'l hv''l
      have hc := hwv.toBC_lifetimes_subset_of (S := ∅) hrb (by
        rw [Finset.union_empty]
        exact toBC_sub_cyclicBorrow _ _ _ _ _ _ _ _ _ _ _)
      rw [Finset.union_empty] at hc
      exact hw.namedAvoid hl (toBC_sub_cyclicLoan _ _ _ _ _ _ _ _ _ _ _ hc) h3
  | cyclicResBorrow hl hb hdisj _ _ hseq hw₁ hw₂ =>
      have h3₁ := hw₁.namedAvoid hl (toBC_sub_cyclicResLoan_mutLoan _ _ _ _ _ _ _ _) h3
      refine hw₂.namedAvoid ((hw₁.read_disjoint hdisj).mpr hb) ?_ h3₁
      have hto := hseq.toBC_latest
      intro z hz
      simp only [Value.toBC, hto] at hz ⊢
      exact hz
  | cyclicResBorrowMutReturn hl hrb _ hwv hseqP _ _ hseqF hβ hv'f hw =>
      subst hv'f
      refine hw.namedAvoid hl (toBC_sub_cyclicResReturn _ _ _ _ _ ?_ _ hseqF.toBC_latest) h3
      rw [hβ]
      unfold BC.LftCtx.endLft
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
  | cyclicResBorrowKeep hr _ _ hw => exact hw.namedAvoid hr (by bc_sub) h3
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      exact hw.namedAvoid hr (by bc_sub) h3
  | resLoanKeep hr _ _ hw =>
      exact hw.namedAvoid hr (toBC_sub_resLoanKeep _ _ _ _ _ _ _ _ _ _ _) h3
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      exact hw.namedAvoid hr (by bc_sub) h3
  | enlargeCyclicSets he =>
      intro x v hm
      obtain ⟨v₀, hm₀, heq⟩ := (EnlargeCyclicSets.cyclicSetsEq he).mem_bindings hm
      rw [Value.toBC_eq_of_eraseCyclicSets heq]
      exact h3 x v₀ hm₀

/-- Point 3 of `hidden_wf` along the lifetime-ending phase. -/
theorem ReorgEnd.namedAvoid {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : ReorgEnd D Δ Γ Ω Ω')
    (h3 : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.toBC.lifetimes ∩ Γ.hidden = ∅) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.bindings →
      v.toBC.lifetimes ∩ Γ.hidden = ∅ := by
  induction h with
  | refl => exact h3
  | tail _ hstep ih => exact hstep.namedAvoid ih

/-- `hidden_wf` at the end of the lifetime-ending phase: points 1–2 there (carried by
    `Env.ReorgInvariant.hiddenListsWf`), point 3 along the phase. -/
theorem ReorgEnd.hiddenWf {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : ReorgEnd D Δ Γ Ω Ω') (hhid : Env.HiddenWf Γ Ω) (hlists : Env.HiddenListsWf Γ Ω') :
    Env.HiddenWf Γ Ω' :=
  hlists.hiddenWf (h.namedAvoid hhid.2.2)

/-- The lifetime-ending phase of reorganization, in five steps:

1. **`endHardShrBorrows`** — kill every *hard* shared borrow in one batch;
2. **`runHard`** — discharge remaining hard ordinary and reserved obligations,
   activating pending reservations and returning cyclic reservations as needed;
3. **`simpleEndRun`** — clear the remaining target-dead runtime lifetimes;
4. **`dissolveRun`** — dissolve every *broken* cycle with
   `ReorgEnd-CyclicMutableBorrow` or `ReorgEnd-CyclicReservedBorrow`, so that
   `Env.ClosedCycles` holds again;
5. **`simpleEndRun`** once more — a dissolve writes back a value that may carry
   target-dead lifetimes, so `noLifetimeFor` has to be re-established;
   `SimpleReorgEnd` moves no cyclic loan or borrow, so closedness survives
   (`SimpleReorgEnd.closedCycles`).

Steps 4 and 5 *re-establish* `Env.ClosedCycles` rather than transporting it: the
phase does not preserve closedness, because `ReorgEnd-MutableBorrow-Kill` moves
a cyclic mutable loan out of its partner borrow whenever the loan sits inside
the value being given back. The environment's closedness at entry establishes
local closedness of each Var payload, which is maintained during cleanup;
whole-environment closedness is re-established later. -/
theorem reorganization_endLifetimes_sim_of {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hdisj : Alpha ∩ Γ.hidden = ∅)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.killSet Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet Alpha) [] Ω' ∧
      Ω'.toBC = Ω'_r := by
  have hreorgInv :=
    hinv.toReorgInvariantOf hgroup hdisj hendable hend
  have hdead : ∀ α, ¬ BC.LftLive (Γ.killSet Alpha) α →
      BC.LftDead (Γ.killSet Alpha) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  have hendBatch :
      BC.Env.EndLifetimes D (Γ.killSet Alpha)
        (Ω.endHardShrBorrows (Γ.killSet Alpha)).toBC Ω'_r :=
    BC.Env.EndLifetimes.endHardShrBorrows_left
      hdead
      hreorgInv.allValid hreorgInv.wellFormed
      hend
  have hreorgInvBatch :=
    hreorgInv.endHardShrTarget hendBatch
  have hbatchSteps :
      ReorgEnd D Δ (Γ.killSet Alpha) Ω
        (Ω.endHardShrBorrows (Γ.killSet Alpha)) :=
    Env.endHardShrBorrows_reorg hdead Ω
  have hbatchNoShr :
      (Ω.endHardShrBorrows (Γ.killSet Alpha)).NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.endHardShrBorrows_noHardShr
  have hpayloadBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows (Γ.killSet Alpha)) π (.var name payload) → payload.ClosedCycles :=
    Call.endHardShrBorrows_payload_property hreorgInv.wellFormed Finset.inter_subset_right
      (fun hr => hr.var_payload_closed hreorgInv.wellFormed hinv.closedCycles)
  obtain ⟨Ω_h, hhardSteps, hreorgInvHard,
      hhardNoShr, hnoHard⟩ :=
    hreorgInvBatch.runHard_checked hbatchNoShr
  have hpayloadHard : ∀ {π name payload}, EnvRead Ω_h π (.var name payload) → payload.ClosedCycles :=
    (hhardSteps.var_payload_property Finset.inter_subset_right hpayloadBatch hpayloadBatch
      Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
  obtain ⟨Ω_e, hsimpleSteps, -,
      hnoHardEnd, -⟩ :=
    Env.simpleEndRun hreorgInvHard.allValid hnoHard
      (hnoHard.pendingFuturesValid hreorgInvHard.wellFormed) hreorgInvHard.listsLive
  obtain ⟨hreorgInvEnd, hsimpleNoShr⟩ :=
    hsimpleSteps.preserve hreorgInvHard hhardNoShr
  have hpayloadEnd : ∀ {π name payload}, EnvRead Ω_e π (.var name payload) → payload.ClosedCycles :=
    ((hsimpleSteps.checked hreorgInvHard hhardNoShr).var_payload_property Finset.inter_subset_right hpayloadHard hpayloadHard
      Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
  /- **Phase 3a** — dissolve every broken cycle. -/
  obtain ⟨Ω_c, hdissolve, hreorgInvCyc,
      hnoShrCyc, hnoHardCyc, hclosedCyc⟩ :=
    Env.dissolveRun hreorgInvEnd hsimpleNoShr hnoHardEnd hpayloadEnd
  /- **Phase 3b** — one more simple-end run. -/
  obtain ⟨Ω_f, hsimpleSteps₂, -,
      -, hnoneFin⟩ :=
    Env.simpleEndRun hreorgInvCyc.allValid hnoHardCyc
      (hnoHardCyc.pendingFuturesValid hreorgInvCyc.wellFormed) hreorgInvCyc.listsLive
  obtain ⟨hreorgInvFin, _⟩ :=
    hsimpleSteps₂.preserve hreorgInvCyc hnoShrCyc
  have hclosedFin : Ω_f.ClosedCycles :=
    SimpleReorgEnd.closedCycles hclosedCyc hsimpleSteps₂
  have hendingSteps :
      ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω_f :=
    hbatchSteps.trans
      (hhardSteps.toReorgEnd.trans
        (hsimpleSteps.toReorgEnd.trans
          (hdissolve.trans hsimpleSteps₂.toReorgEnd)))
  /- **Phase 4 — the exit is at the permissive mode**
     (`Env.ReorgInvariant.finish`): `ReorgEnd-SharedLoan` retargets a shared loan
     of a dead lifetime to `∅` preserving its visibility, so the phase
     necessarily exits with hidden shared loans at `∅` whose only enclosing
     justifier is dead — a shape the strict mode rejects, and one no retargeting
     can repair. One further `Reorg-Subtype` step **drops** every such loan
     (`Subtype-SharedLoan-Dead-Left` at `Lft-Empty-Dead`); it leaves `Ω.toBC`
     unchanged because `toBC`'s hidden-SL case erases a hidden loan outright,
     so the BC image pinned by `Env.ReorgInvariant` survives. -/
  obtain ⟨Ω', hendLift, hinv', hdrop', hclosed', hto⟩ :=
    hreorgInvFin.finish hnoneFin hclosedFin
  have hhid0 : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  have hhidFin : Env.HiddenWf (Γ.killSet Alpha) Ω_f :=
    hendingSteps.hiddenWf (Env.HiddenWf.killSet hhid0 hdisj)
      (hreorgInvFin.hiddenListsWf.killSet hdisj).1
  obtain ⟨Ω'', hdropStep, hsim'', hto''⟩ :=
    Env.dropDeadHidden_sim hinv.core.wellFormedAndLive.declsWf hinv' hdrop' hclosed'
      (hendLift.borrowDepAcyclic hreorgInvFin.borrowDepAcyclic)
      (hreorgInvFin.outerFrozen.endLifetimes hreorgInvFin.group hnoneFin hendLift)
      (hhidFin.endLifetimes hendLift hnoneFin hhidFin.1.1)
  exact ⟨Ω'',
    (Reorg.single (.endLifetimes hgroup hdisj
      hreorgInv.endableDying rfl hendingSteps hnoneFin hclosedFin
      hendLift)).trans
      hdropStep,
    hsim'', by rw [hto'', hto]⟩

/-- The regular entry: BC's own `Reorg-EndLifetimes` premise makes every named
    binding endable. -/
theorem reorganization_endLifetimes_sim {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hdisj : Alpha ∩ Γ.hidden = ∅)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.killSet Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet Alpha) [] Ω' ∧
      Ω'.toBC = Ω'_r :=
  reorganization_endLifetimes_sim_of hinv hgroup hdisj
    (hinv.toReorgInvariant hgroup hdisj hall hend).endable hend

end BorrowCheck.LLBCA

end
