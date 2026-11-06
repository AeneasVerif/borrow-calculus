module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Proofs.Env

@[expose] public section

namespace BorrowCheck.LLBCA

theorem latestFuture_symbols_subset (τ : BC.Value) (τs : List BC.Value) :
    (latestFuture τ τs).symbols ⊆
      τ.symbols ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ := by
  induction τs generalizing τ with
  | nil => simp [latestFuture]
  | cons t ts ih =>
      simp only [latestFuture, foldl_union_cons]
      exact (ih t).trans Finset.subset_union_right

/-- Conversion may discard physical/hidden symbols, but cannot create one. -/
theorem Value.toBC_symbols_subset (v : Value) : v.toBC.symbols ⊆ v.symbols := by
  apply Value.rec
    (motive_1 := fun v => v.toBC.symbols ⊆ v.symbols)
    (motive_2 := fun (vs : List Value) =>
      (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.symbols) ∅ ⊆
        vs.foldl (fun acc (v : Value) => acc ∪ v.symbols) ∅)
    (motive_3 := fun _ => True)
    (t := v)
  case lit =>
    intro q lv
    cases q with
    | none => simp [Value.toBC, Value.symbols, BC.Value.symbols]
    | some tag =>
        obtain ⟨s, visible⟩ := tag
        cases visible with
        | false => simp [Value.toBC, Value.symbols, BC.Value.symbols]
        | true => simp [Value.toBC, Value.symbols, BC.Value.symbols]
  case var | bot =>
    intros
    simp only [Value.toBC, BC.Value.symbols, Finset.empty_subset]
  case fnPtr =>
    intros
    simp only [Value.toBC, Value.symbols]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  case tuple =>
    intro vs ih
    simpa only [Value.toBC, Value.symbols, BC.Value.symbols] using ih
  case mutLoan =>
    intro vis ℓ α₀ α f ts
    cases vis with
    | false | true =>
        simpa only [Value.toBC, Value.symbols, BC.Value.symbols] using latestFuture_symbols_subset f ts
  case cyclicMutLoan =>
    intro vis ℓ _ α f ts
    cases vis with
    | false | true =>
        simpa only [Value.toBC, Value.symbols, BC.Value.symbols] using latestFuture_symbols_subset f ts
  case mutBorrow =>
    intro ℓ α₀ α p₀ p v ih
    simp only [Value.toBC, Value.symbols, BC.Value.symbols]
    intro s hs
    rcases Finset.mem_union.mp hs with hp | hv
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    · exact Finset.mem_union_right _ (ih hv)
  case deadMutBorrow =>
    intro α p₀ p c₀ c v? _
    cases v? with
    | none =>
        simp only [Value.toBC, Value.symbols, BC.Value.symbols]
        intro u hu
        simp only [Finset.mem_union] at hu ⊢
        tauto
    | some v =>
        simp only [Value.toBC, Value.symbols, BC.Value.symbols]
        intro u hu
        simp only [Finset.mem_union] at hu ⊢
        tauto
  case cyclicMutBorrow =>
    intros
    simp only [Value.toBC, Value.symbols, BC.Value.symbols]
    intro u hu
    simp only [Finset.mem_union] at hu ⊢
    tauto
  case virtualMutLoan =>
    intro α₀ α v f ts ih
    simp only [Value.toBC, Value.symbols, BC.Value.symbols]
    intro s hs
    rcases Finset.mem_union.mp (latestFuture_symbols_subset f ts hs) with hf | ht
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hf)
    · exact Finset.mem_union_right _ ht
  case fakeMutLoan | box =>
    intros
    rename_i ih
    simpa only [Value.toBC, Value.symbols, BC.Value.symbols] using ih
  case shrLoan =>
    intro vis ℓ α v ih
    cases vis with
    | false | true => simpa only [Value.toBC, Value.symbols, BC.Value.symbols] using ih
  case shrBorrow =>
    intros
    simp only [Value.toBC, Value.symbols, BC.Value.symbols]
    exact Finset.subset_union_right
  case deadShrBorrow =>
    intro α τ₀ τ v? _
    cases v? with
    | none =>
        simp only [Value.toBC, Value.symbols, BC.Value.symbols]
        exact Finset.subset_union_right
    | some v =>
        simp only [Value.toBC, Value.symbols, BC.Value.symbols]
        exact Finset.subset_union_right.trans Finset.subset_union_left
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih
    have hfuture : (latestFuture f ts).symbols ⊆
        p.symbols ∪ v.symbols ∪ f.symbols ∪ ts.foldl (fun acc τ => acc ∪ τ.symbols) ∅ := by
      intro s hs
      rcases Finset.mem_union.mp (latestFuture_symbols_subset f ts hs) with hf | ht
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hf)
      · exact Finset.mem_union_right _ ht
    cases res with
    | false =>
        cases vis with
        | false | true => simpa only [Value.toBC, Value.symbols, BC.Value.symbols] using hfuture
    | true =>
        simp only [Value.toBC, Value.symbols, BC.Value.symbols]
        refine Finset.union_subset (Finset.union_subset ?_ ?_) hfuture
        · intro s hs
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs))
        · intro s hs
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (ih hs)))
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f₀ f
    have hp : (latestFuture p ts).symbols ⊆
        p.symbols ∪ f₀.symbols ∪ f.symbols ∪ ts.foldl (fun acc τ => acc ∪ τ.symbols) ∅ := by
      intro s hs
      rcases Finset.mem_union.mp (latestFuture_symbols_subset p ts hs) with hp | ht
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      · exact Finset.mem_union_right _ ht
    have hf : f.symbols ⊆
        p.symbols ∪ f₀.symbols ∪ f.symbols ∪ ts.foldl (fun acc τ => acc ∪ τ.symbols) ∅ :=
      Finset.subset_union_right.trans Finset.subset_union_left
    cases res with
    | false =>
        simp only [Value.toBC, Value.symbols, BC.Value.symbols]
        exact Finset.union_subset hf hp
    | true =>
        simp only [Value.toBC, Value.symbols, BC.Value.symbols]
        exact Finset.union_subset hp hf
  case activatedResLoan | activatedResBorrow =>
    intros
    simp only [Value.toBC, Value.symbols, BC.Value.symbols]
    exact Finset.subset_union_left
  case cyclicResLoan =>
    intro vis ℓ _ β₀ β f ts v ih
    have hf := (latestFuture_symbols_subset f ts).trans (Finset.subset_union_left (s₂ := v.symbols))
    cases vis with
    | false | true => simpa only [Value.toBC, Value.symbols, BC.Value.symbols] using hf
  case cyclicResBorrow =>
    intro ℓ _ β₀ β f₀ f p ts
    simp only [Value.toBC, Value.symbols, BC.Value.symbols]
    apply Finset.union_subset
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · intro s hs
      rcases Finset.mem_union.mp (latestFuture_symbols_subset p ts hs) with hp | ht
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      · exact Finset.mem_union_right _ ht
  case adt =>
    intro T n cons αs ts vs ih
    cases cons with
    | true => simpa only [Value.toBC, Value.symbols, BC.Value.symbols, ↓reduceIte, Finset.empty_union] using ih
    | false =>
        cases αs with
        | none | some αs =>
            simp only [Value.toBC, Value.symbols, BC.Value.symbols, Bool.false_eq_true, ↓reduceIte]
            exact Finset.subset_union_left
  case ifThenElse =>
    intro s b v τ_i_0 τ ih
    cases b with
    | true =>
        simp only [Value.toBC, ↓reduceIte, Value.symbols, BC.Value.symbols]
        intro u hu
        have hv := @ih u
        simp only [Finset.mem_union] at hu hv ⊢
        tauto
    | false =>
        simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, Value.symbols, BC.Value.symbols]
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
theorem Env.toBC_symbols_subset (Ω : Env) : Ω.toBC.symbols ⊆ Ω.symbols := by
  intro s hs
  rcases (mem_foldl_union (fun p : String × BC.Value => p.2.symbols)
    Ω.toBC.bindings ∅ s).mp hs with he | ⟨p, hp, hs⟩
  · cases he
  · change p ∈ bindingsToBC Ω.curFrame.bindings at hp
    unfold bindingsToBC at hp
    obtain ⟨⟨binder, v⟩, hv, he⟩ := List.mem_filterMap.mp hp
    cases binder with
    | anon => cases he
    | named x =>
        cases he
        exact (mem_foldl_union (fun p : Binder × Value => p.2.symbols) Ω.bindings ∅ s).mpr
          (Or.inr ⟨(.named x, v), Ω.curFrame_bindings_prefix.sublist.subset hv,
            v.toBC_symbols_subset hs⟩)

@[simp] theorem Value.toBCWithSymbols_id (v : Value) :
    v.toBCWithSymbols id = v.toBC :=
  BC.Value.substSymbols_id v.toBC

theorem Value.toBCWithSymbols_comp (σ ρ : SymbolId → SymbolId) (v : Value) :
    (v.toBCWithSymbols σ).substSymbols ρ = v.toBCWithSymbols (ρ ∘ σ) :=
  BC.Value.substSymbols_comp σ ρ v.toBC

theorem Value.toBCWithSymbols_congr (v : Value) {σ ρ : SymbolId → SymbolId}
    (h : ∀ s ∈ v.toBC.symbols, σ s = ρ s) :
    v.toBCWithSymbols σ = v.toBCWithSymbols ρ :=
  BC.Value.substSymbols_congr v.toBC h

theorem Value.toBCWithSymbols_congr_of_symbols (v : Value) {σ ρ : SymbolId → SymbolId}
    (h : ∀ s ∈ v.symbols, σ s = ρ s) :
    v.toBCWithSymbols σ = v.toBCWithSymbols ρ :=
  v.toBCWithSymbols_congr (fun s hs => h s (v.toBC_symbols_subset hs))

theorem Value.symbols_toBCWithSymbols (σ : SymbolId → SymbolId) (v : Value) :
    (v.toBCWithSymbols σ).symbols = v.toBC.symbols.image σ :=
  BC.Value.symbols_substSymbols σ v.toBC

@[simp] theorem Env.toBCWithSymbols_id (Ω : Env) :
    Ω.toBCWithSymbols id = Ω.toBC :=
  BC.Env.substSymbols_id Ω.toBC

theorem Env.toBCWithSymbols_comp (σ ρ : SymbolId → SymbolId) (Ω : Env) :
    (Ω.toBCWithSymbols σ).substSymbols ρ = Ω.toBCWithSymbols (ρ ∘ σ) :=
  BC.Env.substSymbols_comp σ ρ Ω.toBC

theorem Env.toBCWithSymbols_congr (Ω : Env) {σ ρ : SymbolId → SymbolId}
    (h : ∀ s ∈ Ω.toBC.symbols, σ s = ρ s) :
    Ω.toBCWithSymbols σ = Ω.toBCWithSymbols ρ :=
  BC.Env.substSymbols_congr Ω.toBC h

theorem Env.toBCWithSymbols_congr_of_symbols (Ω : Env) {σ ρ : SymbolId → SymbolId}
    (h : ∀ s ∈ Ω.symbols, σ s = ρ s) :
    Ω.toBCWithSymbols σ = Ω.toBCWithSymbols ρ :=
  Ω.toBCWithSymbols_congr (fun s hs => h s (Ω.toBC_symbols_subset hs))

theorem Env.symbols_toBCWithSymbols (σ : SymbolId → SymbolId) (Ω : Env) :
    (Ω.toBCWithSymbols σ).symbols = Ω.toBC.symbols.image σ :=
  BC.Env.symbols_substSymbols σ Ω.toBC

/-- Extend the injective namespace for a newly allocated internal identifier,
    preserving the entire old visible BC environment, not hidden images. -/
theorem Env.fresh_toBCWithSymbols (Ω : Env) {σ : SymbolId → SymbolId}
    (hinj : Function.Injective σ) {U : Finset SymbolId} (hU : Ω.symbols ⊆ U)
    {s : SymbolId} (hs : s ∉ (Ω.toBCWithSymbols σ).symbols) :
    ∃ t σ', t ∉ U ∧ Function.Injective σ' ∧ σ' t = s ∧
      (∀ u ∈ Ω.toBC.symbols, σ' u = σ u) ∧
      Ω.toBCWithSymbols σ' = Ω.toBCWithSymbols σ := by
  have hfresh : s ∉ Ω.toBC.symbols.image σ := by
    simpa only [Env.symbols_toBCWithSymbols] using hs
  obtain ⟨t, σ', ht, hi, he, hfix⟩ :=
    BC.SymbolId.fresh_namespace hinj (Ω.toBC_symbols_subset.trans hU) hfresh
  exact ⟨t, σ', ht, hi, he, hfix, Ω.toBCWithSymbols_congr hfix⟩

/-- Realize finitely many external names while fixing all old visible names.
    Requested names not previously visible receive internal preimages outside
    the entire supplied used set, including hidden bindings. -/
theorem Env.finite_toBCWithSymbols (Ω : Env) {σ : SymbolId → SymbolId}
    (hinj : Function.Injective σ) {U : Finset SymbolId} (hU : Ω.symbols ⊆ U)
    (T : Finset SymbolId) :
    ∃ (σ' ι : SymbolId → SymbolId), Function.Injective σ' ∧
      (∀ u ∈ Ω.toBC.symbols, σ' u = σ u) ∧
      Ω.toBCWithSymbols σ' = Ω.toBCWithSymbols σ ∧
      (∀ s ∈ T, σ' (ι s) = s) ∧
      (∀ s ∈ T, s ∉ (Ω.toBCWithSymbols σ).symbols → ι s ∉ U) := by
  obtain ⟨σ', ι, hi, hfix, hpre, hfresh⟩ :=
    BC.SymbolId.finite_namespace hinj (Ω.toBC_symbols_subset.trans hU) T
  refine ⟨σ', ι, hi, hfix, Ω.toBCWithSymbols_congr hfix, hpre, ?_⟩
  intro s hs hvisible
  exact hfresh s hs (by simpa only [Env.symbols_toBCWithSymbols] using hvisible)

/-- Any external BC type has an exact internal representative after a finite
    namespace extension. The old visible environment is unchanged; layouts
    in the representative are exactly those of the requested type. -/
theorem Env.reifyTypeWithSymbols (Ω : Env) {σ : SymbolId → SymbolId}
    (hinj : Function.Injective σ) {U : Finset SymbolId} (hU : Ω.symbols ⊆ U)
    (τ_r : BC.Value) :
    ∃ (σ' : SymbolId → SymbolId) (τ_l : BC.Value),
      Function.Injective σ' ∧
      (∀ u ∈ Ω.toBC.symbols, σ' u = σ u) ∧
      Ω.toBCWithSymbols σ' = Ω.toBCWithSymbols σ ∧
      τ_l.substSymbols σ' = τ_r ∧
      ∀ u ∈ τ_l.symbols, u ∈ U → u ∈ Ω.toBC.symbols := by
  obtain ⟨σ', ι, hi, hfix, hΩ, hpre, hfresh⟩ :=
    Ω.finite_toBCWithSymbols hinj hU τ_r.symbols
  refine ⟨σ', τ_r.substSymbols ι, hi, hfix, hΩ, ?_, ?_⟩
  · rw [BC.Value.substSymbols_comp]
    exact (BC.Value.substSymbols_congr τ_r (σ := σ' ∘ ι) (ρ := id) hpre).trans
      (BC.Value.substSymbols_id τ_r)
  · intro u hu hused
    rw [BC.Value.symbols_substSymbols] at hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    have hvisible : s ∈ (Ω.toBCWithSymbols σ).symbols := by
      by_contra hn
      exact hfresh s hs hn hused
    rw [Env.symbols_toBCWithSymbols] at hvisible
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hvisible
    have heq : ι s = v := hi ((hpre s hs).trans ((hfix v hv).trans he).symm)
    exact heq ▸ hv

end BorrowCheck.LLBCA

end
