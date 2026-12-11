module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Proofs.Env

@[expose] public section

namespace BorrowCheck.LLBCA

theorem latestFuture_symbolicIds_subset (τ : BC.Ty) (τs : List BC.Ty) :
    (latestFuture τ τs).symbolicIds ⊆
      τ.symbolicIds ∪ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ := by
  induction τs generalizing τ with
  | nil => simp [latestFuture]
  | cons t ts ih =>
      simp only [latestFuture, foldl_union_cons]
      exact (ih t).trans Finset.subset_union_right

/-- Conversion may discard physical/hidden symbolic ids, but cannot create one. -/
theorem Value.toBC_symbolicIds_subset (v : Value) : v.toBC.symbolicIds ⊆ v.symbolicIds := by
  apply Value.rec
    (motive_1 := fun v => v.toBC.symbolicIds ⊆ v.symbolicIds)
    (motive_2 := fun (vs : List Value) =>
      (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ ⊆
        vs.foldl (fun acc (v : Value) => acc ∪ v.symbolicIds) ∅)
    (motive_3 := fun _ => True)
    (t := v)
  case lit =>
    intro q lv
    cases q with
    | none => simp [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
    | some tag =>
        obtain ⟨s, visible⟩ := tag
        cases visible with
        | false => simp [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
        | true => simp [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
  case var | bot =>
    intros
    simp only [Value.toBC, BC.Ty.symbolicIds, Finset.empty_subset]
  case fnPtr =>
    intros
    simp only [Value.toBC, Value.symbolicIds]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  case tuple =>
    intro vs ih
    simpa only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds] using ih
  case mutLoan =>
    intro vis ℓ α₀ α f ts
    cases vis with
    | false | true =>
        simpa only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds] using latestFuture_symbolicIds_subset f ts
  case cyclicMutLoan =>
    intro vis ℓ _ α f ts
    cases vis with
    | false | true =>
        simpa only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds] using latestFuture_symbolicIds_subset f ts
  case mutBorrow =>
    intro ℓ α₀ α p₀ p v ih
    simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
    intro s hs
    rcases Finset.mem_union.mp hs with hp | hv
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    · exact Finset.mem_union_right _ (ih hv)
  case deadMutBorrow =>
    intro α p₀ p c₀ c v? _
    cases v? with
    | none =>
        simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
        intro u hu
        simp only [Finset.mem_union] at hu ⊢
        tauto
    | some v =>
        simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
        intro u hu
        simp only [Finset.mem_union] at hu ⊢
        tauto
  case cyclicMutBorrow =>
    intros
    simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
    intro u hu
    simp only [Finset.mem_union] at hu ⊢
    tauto
  case pinnedMutBorrow =>
    intros
    simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
    intro u hu
    simp only [Finset.mem_union] at hu ⊢
    tauto
  case virtualMutLoan =>
    intro α₀ α v f ts ih
    simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
    intro s hs
    rcases Finset.mem_union.mp (latestFuture_symbolicIds_subset f ts hs) with hf | ht
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hf)
    · exact Finset.mem_union_right _ ht
  case fakeMutLoan | box =>
    intros
    rename_i ih
    simpa only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds] using ih
  case shrLoan =>
    intro vis ℓ α v ih
    cases vis with
    | false | true => simpa only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds] using ih
  case shrBorrow =>
    intros
    simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
    exact Finset.subset_union_right
  case deadShrBorrow =>
    intro α τ₀ τ v? _
    cases v? with
    | none =>
        simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
        exact Finset.subset_union_right
    | some v =>
        simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
        exact Finset.subset_union_right.trans Finset.subset_union_left
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih
    have hfuture : (latestFuture f ts).symbolicIds ⊆
        p.symbolicIds ∪ v.symbolicIds ∪ f.symbolicIds ∪ ts.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ := by
      intro s hs
      rcases Finset.mem_union.mp (latestFuture_symbolicIds_subset f ts hs) with hf | ht
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hf)
      · exact Finset.mem_union_right _ ht
    cases res with
    | false =>
        cases vis with
        | false | true => simpa only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds] using hfuture
    | true =>
        simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
        refine Finset.union_subset (Finset.union_subset ?_ ?_) hfuture
        · intro s hs
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs))
        · intro s hs
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (ih hs)))
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f₀ f
    have hp : (latestFuture p ts).symbolicIds ⊆
        p.symbolicIds ∪ f₀.symbolicIds ∪ f.symbolicIds ∪ ts.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ := by
      intro s hs
      rcases Finset.mem_union.mp (latestFuture_symbolicIds_subset p ts hs) with hp | ht
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      · exact Finset.mem_union_right _ ht
    have hf : f.symbolicIds ⊆
        p.symbolicIds ∪ f₀.symbolicIds ∪ f.symbolicIds ∪ ts.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ :=
      Finset.subset_union_right.trans Finset.subset_union_left
    cases res with
    | false =>
        simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
        exact Finset.union_subset hf hp
    | true =>
        simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
        exact Finset.union_subset hp hf
  case activatedResLoan | activatedResBorrow =>
    intros
    simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
    exact Finset.subset_union_left
  case cyclicResLoan =>
    intro vis ℓ _ β₀ β f ts v ih
    have hf := (latestFuture_symbolicIds_subset f ts).trans (Finset.subset_union_left (s₂ := v.symbolicIds))
    cases vis with
    | false | true => simpa only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds] using hf
  case cyclicResBorrow =>
    intro ℓ _ β₀ β f₀ f p ts
    simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds]
    apply Finset.union_subset
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · intro s hs
      rcases Finset.mem_union.mp (latestFuture_symbolicIds_subset p ts hs) with hp | ht
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      · exact Finset.mem_union_right _ ht
  case adt =>
    intro T n cons αs ts vs ηs ζ φ ih
    cases cons with
    | true => simpa only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds, ↓reduceIte, Finset.empty_union] using ih
    | false =>
        cases αs with
        | none =>
            simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds, Bool.false_eq_true, ↓reduceIte]
            exact Finset.subset_union_right.trans Finset.subset_union_left
        | some hd =>
            obtain ⟨αs, θ₀⟩ := hd
            simp only [Value.toBC, Value.symbolicIds, BC.Ty.symbolicIds, Bool.false_eq_true, ↓reduceIte]
            exact Finset.subset_union_right.trans Finset.subset_union_left
  case variants =>
    intro T n τs vs V ih
    simp only [Value.toBC, Value.symbolicIds]
    intro s hs
    obtain ⟨υs, hυs, υ, hυ, hsυ⟩ := BC.Ty.mem_symbolicIds_variants.mp hs
    rcases List.mem_or_eq_of_mem_set hυs with hV | he
    · exact Finset.mem_union_left _ (BC.Ty.mem_symbolicIds_variants.mpr ⟨υs, hV, υ, hυ, hsυ⟩)
    · cases he
      exact Finset.mem_union_right _
        (ih ((mem_foldl_union BC.Ty.symbolicIds _ ∅ s).mpr (Or.inr ⟨υ, hυ, hsυ⟩)))
  case ifThenElse =>
    intro s b v τ_i_0 τ ih
    cases b with
    | true =>
        simp only [Value.toBC, ↓reduceIte, Value.symbolicIds, BC.Ty.symbolicIds]
        intro u hu
        have hv := @ih u
        simp only [Finset.mem_union] at hu hv ⊢
        tauto
    | false =>
        simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, Value.symbolicIds, BC.Ty.symbolicIds]
        intro u hu
        have hv := @ih u
        simp only [Finset.mem_union] at hu hv ⊢
        tauto
  case nil => simp only [List.map_nil, List.foldl_nil, Finset.Subset.refl]
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, foldl_union_cons]
    exact Finset.union_subset_union ih iht
  case none => trivial
  case some => intros; trivial

/-- BC sees only named bindings in the current frame; internal support includes
    anonymous bindings, hidden payloads, and every frame. -/
theorem Env.toBC_symbolicIds_subset (Ω : Env) : Ω.toBC.symbolicIds ⊆ Ω.symbolicIds := by
  intro s hs
  rcases (mem_foldl_union (fun p : String × BC.Ty => p.2.symbolicIds)
    Ω.toBC.bindings ∅ s).mp hs with he | ⟨p, hp, hs⟩
  · cases he
  · change p ∈ bindingsToBC Ω.curFrame.bindings at hp
    unfold bindingsToBC at hp
    obtain ⟨⟨binder, v⟩, hv, he⟩ := List.mem_filterMap.mp hp
    cases binder with
    | anon => cases he
    | named x =>
        cases he
        exact (mem_foldl_union (fun p : Binder × Value => p.2.symbolicIds) Ω.bindings ∅ s).mpr
          (Or.inr ⟨(.named x, v), Ω.curFrame_bindings_prefix.sublist.subset hv,
            v.toBC_symbolicIds_subset hs⟩)

@[simp] theorem Value.toBCWithSymbolicIds_id (v : Value) :
    v.toBCWithSymbolicIds id = v.toBC :=
  BC.Ty.substSymbolicIds_id v.toBC

theorem Value.toBCWithSymbolicIds_comp (σ ρ : SymbolicId → SymbolicId) (v : Value) :
    (v.toBCWithSymbolicIds σ).substSymbolicIds ρ = v.toBCWithSymbolicIds (ρ ∘ σ) :=
  BC.Ty.substSymbolicIds_comp σ ρ v.toBC

theorem Value.toBCWithSymbolicIds_congr (v : Value) {σ ρ : SymbolicId → SymbolicId}
    (h : ∀ s ∈ v.toBC.symbolicIds, σ s = ρ s) :
    v.toBCWithSymbolicIds σ = v.toBCWithSymbolicIds ρ :=
  BC.Ty.substSymbolicIds_congr v.toBC h

theorem Value.toBCWithSymbolicIds_congr_of_symbolicIds (v : Value) {σ ρ : SymbolicId → SymbolicId}
    (h : ∀ s ∈ v.symbolicIds, σ s = ρ s) :
    v.toBCWithSymbolicIds σ = v.toBCWithSymbolicIds ρ :=
  v.toBCWithSymbolicIds_congr (fun s hs => h s (v.toBC_symbolicIds_subset hs))

theorem Value.symbolicIds_toBCWithSymbolicIds (σ : SymbolicId → SymbolicId) (v : Value) :
    (v.toBCWithSymbolicIds σ).symbolicIds = v.toBC.symbolicIds.image σ :=
  BC.Ty.symbolicIds_substSymbolicIds σ v.toBC

@[simp] theorem Env.toBCWithSymbolicIds_id (Ω : Env) :
    Ω.toBCWithSymbolicIds id = Ω.toBC :=
  BC.Env.substSymbolicIds_id Ω.toBC

theorem Env.toBCWithSymbolicIds_comp (σ ρ : SymbolicId → SymbolicId) (Ω : Env) :
    (Ω.toBCWithSymbolicIds σ).substSymbolicIds ρ = Ω.toBCWithSymbolicIds (ρ ∘ σ) :=
  BC.Env.substSymbolicIds_comp σ ρ Ω.toBC

theorem Env.toBCWithSymbolicIds_congr (Ω : Env) {σ ρ : SymbolicId → SymbolicId}
    (h : ∀ s ∈ Ω.toBC.symbolicIds, σ s = ρ s) :
    Ω.toBCWithSymbolicIds σ = Ω.toBCWithSymbolicIds ρ :=
  BC.Env.substSymbolicIds_congr Ω.toBC h

theorem Env.toBCWithSymbolicIds_congr_of_symbolicIds (Ω : Env) {σ ρ : SymbolicId → SymbolicId}
    (h : ∀ s ∈ Ω.symbolicIds, σ s = ρ s) :
    Ω.toBCWithSymbolicIds σ = Ω.toBCWithSymbolicIds ρ :=
  Ω.toBCWithSymbolicIds_congr (fun s hs => h s (Ω.toBC_symbolicIds_subset hs))

theorem Env.symbolicIds_toBCWithSymbolicIds (σ : SymbolicId → SymbolicId) (Ω : Env) :
    (Ω.toBCWithSymbolicIds σ).symbolicIds = Ω.toBC.symbolicIds.image σ :=
  BC.Env.symbolicIds_substSymbolicIds σ Ω.toBC

/-- Extend the injective namespace for a newly allocated internal identifier,
    preserving the entire old visible BC environment, not hidden images. -/
theorem Env.fresh_toBCWithSymbolicIds (Ω : Env) {σ : SymbolicId → SymbolicId}
    (hinj : Function.Injective σ) {U : Finset SymbolicId} (hU : Ω.symbolicIds ⊆ U)
    {s : SymbolicId} (hs : s ∉ (Ω.toBCWithSymbolicIds σ).symbolicIds) :
    ∃ t σ', t ∉ U ∧ Function.Injective σ' ∧ σ' t = s ∧
      (∀ u ∈ Ω.toBC.symbolicIds, σ' u = σ u) ∧
      Ω.toBCWithSymbolicIds σ' = Ω.toBCWithSymbolicIds σ := by
  have hfresh : s ∉ Ω.toBC.symbolicIds.image σ := by
    simpa only [Env.symbolicIds_toBCWithSymbolicIds] using hs
  obtain ⟨t, σ', ht, hi, he, hfix⟩ :=
    BC.SymbolicId.fresh_namespace hinj (Ω.toBC_symbolicIds_subset.trans hU) hfresh
  exact ⟨t, σ', ht, hi, he, hfix, Ω.toBCWithSymbolicIds_congr hfix⟩

/-- Realize finitely many external names while fixing all old visible names.
    Requested names not previously visible receive internal preimages outside
    the entire supplied used set, including hidden bindings. -/
theorem Env.finite_toBCWithSymbolicIds (Ω : Env) {σ : SymbolicId → SymbolicId}
    (hinj : Function.Injective σ) {U : Finset SymbolicId} (hU : Ω.symbolicIds ⊆ U)
    (T : Finset SymbolicId) :
    ∃ (σ' ι : SymbolicId → SymbolicId), Function.Injective σ' ∧
      (∀ u ∈ Ω.toBC.symbolicIds, σ' u = σ u) ∧
      Ω.toBCWithSymbolicIds σ' = Ω.toBCWithSymbolicIds σ ∧
      (∀ s ∈ T, σ' (ι s) = s) ∧
      (∀ s ∈ T, s ∉ (Ω.toBCWithSymbolicIds σ).symbolicIds → ι s ∉ U) := by
  obtain ⟨σ', ι, hi, hfix, hpre, hfresh⟩ :=
    BC.SymbolicId.finite_namespace hinj (Ω.toBC_symbolicIds_subset.trans hU) T
  refine ⟨σ', ι, hi, hfix, Ω.toBCWithSymbolicIds_congr hfix, hpre, ?_⟩
  intro s hs hvisible
  exact hfresh s hs (by simpa only [Env.symbolicIds_toBCWithSymbolicIds] using hvisible)

/-- Any external BC type has an exact internal representative after a finite
    namespace extension. The old visible environment is unchanged; layouts
    in the representative are exactly those of the requested type. -/
theorem Env.reifyTypeWithSymbolicIds (Ω : Env) {σ : SymbolicId → SymbolicId}
    (hinj : Function.Injective σ) {U : Finset SymbolicId} (hU : Ω.symbolicIds ⊆ U)
    (τ_r : BC.Ty) :
    ∃ (σ' : SymbolicId → SymbolicId) (τ_l : BC.Ty),
      Function.Injective σ' ∧
      (∀ u ∈ Ω.toBC.symbolicIds, σ' u = σ u) ∧
      Ω.toBCWithSymbolicIds σ' = Ω.toBCWithSymbolicIds σ ∧
      τ_l.substSymbolicIds σ' = τ_r ∧
      ∀ u ∈ τ_l.symbolicIds, u ∈ U → u ∈ Ω.toBC.symbolicIds := by
  obtain ⟨σ', ι, hi, hfix, hΩ, hpre, hfresh⟩ :=
    Ω.finite_toBCWithSymbolicIds hinj hU τ_r.symbolicIds
  refine ⟨σ', τ_r.substSymbolicIds ι, hi, hfix, hΩ, ?_, ?_⟩
  · rw [BC.Ty.substSymbolicIds_comp]
    exact (BC.Ty.substSymbolicIds_congr τ_r (σ := σ' ∘ ι) (ρ := id) hpre).trans
      (BC.Ty.substSymbolicIds_id τ_r)
  · intro u hu hused
    rw [BC.Ty.symbolicIds_substSymbolicIds] at hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    have hvisible : s ∈ (Ω.toBCWithSymbolicIds σ).symbolicIds := by
      by_contra hn
      exact hfresh s hs hn hused
    rw [Env.symbolicIds_toBCWithSymbolicIds] at hvisible
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hvisible
    have heq : ι s = v := hi ((hpre s hs).trans ((hfix v hv).trans he).symm)
    exact heq ▸ hv

end BorrowCheck.LLBCA

end
