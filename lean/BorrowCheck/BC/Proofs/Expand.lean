/-
  Facts about BC symbolic expansion `Value.expand`/`Env.expand`
  (doc/BC/13-statements.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-- Expanding a symbol absent from a type leaves the type unchanged. -/
theorem Value.expand_eq_self (s : SymbolId) (b : Bool) (v : Value) :
    s ∉ v.symbols → v.expand s b = v := by
  apply Value.rec
    (motive_1 := fun v => s ∉ v.symbols → v.expand s b = v)
    (motive_2 := fun vs =>
      s ∉ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ →
        vs.map (Value.expand s b) = vs)
    (t := v)
  case lit | var | bot | mutLoan | resBorrow | adt =>
    intros
    simp only [Value.expand]
  case tuple =>
    intro vs ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expand, ih hs]
  case mutBorrow =>
    intro α p c ihp ihc hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    cases α with
    | none => simp only [Value.expand]
    | some α => simp only [Value.expand, ihc hs.2]
  case shrBorrow | shrLoan | box =>
    intros
    rename_i ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expand, ih hs]
  case resLoan =>
    intro α p c β f ihp ihc ihf hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expand, ihc hs.1.2]
  case cons =>
    intro T n ts vs iht ihv hs
    simp only [Value.symbols] at hs
    simp only [Value.expand, ihv hs]
  case symbolic =>
    intro s' τ hs
    simp only [Value.symbols, Finset.mem_singleton] at hs
    simp only [Value.expand, hs, false_and, ↓reduceIte]
  case ifThenElse =>
    intro symbol left right ihl ihr hs
    simp only [Value.symbols, Finset.mem_union, Finset.mem_singleton, not_or] at hs
    simp only [Value.expand, ihl hs.1.2, ihr hs.2]
  case nil => intro hs; rfl
  case cons =>
    intro v vs ih iht hs
    simp only [foldl_union_cons, Finset.mem_union, not_or] at hs
    simp only [List.map_cons, ih hs.1, iht hs.2]

private theorem foldl_symbols_map_subset {vs : List Value} (f : Value → Value)
    (h : ∀ v ∈ vs, (f v).symbols ⊆ v.symbols) :
    (vs.map f).foldl (fun acc (v : Value) => acc ∪ v.symbols) ∅ ⊆
      vs.foldl (fun acc (v : Value) => acc ∪ v.symbols) ∅ := by
  intro x hx
  obtain ⟨w, hw, hxw⟩ := ((mem_foldl_union _ _ _ x).mp hx).resolve_left
    (Finset.notMem_empty x)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact (mem_foldl_union _ _ _ x).mpr (Or.inr ⟨v, hv, h v hv hxw⟩)

/-- Expansion introduces no symbol. -/
theorem Value.symbols_expand_subset (s : SymbolId) (b : Bool) (v : Value) :
    (v.expand s b).symbols ⊆ v.symbols := by
  apply Value.rec
    (motive_1 := fun v => (v.expand s b).symbols ⊆ v.symbols)
    (motive_2 := fun vs => ∀ v ∈ vs, (v.expand s b).symbols ⊆ v.symbols)
    (t := v)
  case lit | var | bot | mutLoan | resBorrow | adt =>
    intros
    simp only [Value.expand, Finset.Subset.refl]
  case tuple =>
    intro vs ih
    simp only [Value.expand, Value.symbols]
    exact foldl_symbols_map_subset _ ih
  case mutBorrow =>
    intro α p c ihp ihc
    cases α with
    | none =>
        simp only [Value.expand]
        exact Finset.Subset.refl _
    | some α =>
        simp only [Value.expand, Value.symbols]
        exact Finset.union_subset_union (Finset.Subset.refl _) ihc
  case shrBorrow | shrLoan | box =>
    intros
    rename_i ih
    simpa only [Value.expand, Value.symbols] using ih
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.expand, Value.symbols]
    exact Finset.union_subset_union
      (Finset.union_subset_union (Finset.Subset.refl _) ihc) (Finset.Subset.refl _)
  case cons =>
    intro T n ts vs iht ihv
    simp only [Value.expand, Value.symbols]
    exact foldl_symbols_map_subset _ ihv
  case symbolic =>
    intro s' τ
    simp only [Value.expand]
    split
    · simp only [Value.symbols, Finset.empty_subset]
    · exact Finset.Subset.refl _
  case ifThenElse =>
    intro symbol left right ihl ihr
    simp only [Value.expand, Value.symbols]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihl) ihr
  case nil => intro v hv; cases hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw

theorem Env.symbols_expand_subset (s : SymbolId) (b : Bool) (Ω : Env) :
    (Ω.expand s b).symbols ⊆ Ω.symbols := by
  intro x hx
  simp only [Env.expand, Env.symbols] at hx ⊢
  obtain ⟨p, hp, hxp⟩ := ((mem_foldl_union _ _ _ x).mp hx).resolve_left
    (Finset.notMem_empty x)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (mem_foldl_union _ _ _ x).mpr
    (Or.inr ⟨q, hq, Value.symbols_expand_subset s b q.2 hxp⟩)

/-- Expansion keeps every inspected lifetime valid. -/
theorem Value.AllValidLifetimes.expand {Γ : LftCtx} (s : SymbolId) (b : Bool)
    (v : Value) : v.AllValidLifetimes Γ → (v.expand s b).AllValidLifetimes Γ := by
  apply Value.rec
    (motive_1 := fun v => v.AllValidLifetimes Γ → (v.expand s b).AllValidLifetimes Γ)
    (motive_2 := fun vs => Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (vs.map (Value.expand s b)))
    (t := v)
  case lit | var | bot | mutLoan | resBorrow | adt =>
    intros
    simp only [Value.expand]
    assumption
  case tuple =>
    intro vs ih h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case mutBorrow =>
    intro α p c ihp ihc h
    cases α with
    | none =>
        simp only [Value.expand]
        exact h
    | some α =>
        simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
        exact ⟨h.1, h.2.1, ihc h.2.2⟩
  case shrBorrow | shrLoan =>
    intro α v ih h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case box =>
    intro v ih h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case resLoan =>
    intro α p c β f ihp ihc ihf h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, ihc h.2.2.2.1, h.2.2.2.2⟩
  case cons =>
    intro T n ts vs iht ihv h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ihv h
  case symbolic =>
    intro s' τ h
    simp only [Value.expand]
    split
    · simp only [Value.AllValidLifetimes]
    · exact h
  case ifThenElse =>
    intro symbol left right ihl ihr h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨ihl h.1, ihr h.2⟩
  case nil => intro h; exact h
  case cons =>
    intro v vs ih iht h
    simp only [Values.AllValidLifetimes, List.map_cons] at h ⊢
    exact ⟨ih h.1, iht h.2⟩

/-- Renaming symbols injectively commutes with expansion. -/
theorem Value.substSymbols_expand (σ : SymbolId → SymbolId)
    (hinj : Function.Injective σ) (s : SymbolId) (b : Bool) (v : Value) :
    (v.expand s b).substSymbols σ = (v.substSymbols σ).expand (σ s) b := by
  apply Value.rec
    (motive_1 := fun v =>
      (v.expand s b).substSymbols σ = (v.substSymbols σ).expand (σ s) b)
    (motive_2 := fun vs =>
      (vs.map (Value.expand s b)).map (Value.substSymbols σ) =
        (vs.map (Value.substSymbols σ)).map (Value.expand (σ s) b))
    (t := v)
  case lit | var | bot | mutLoan | resBorrow | adt =>
    intros
    simp only [Value.expand, Value.substSymbols]
  case tuple =>
    intro vs ih
    simp only [Value.expand, Value.substSymbols, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    cases α with
    | none => simp only [Value.expand, Value.substSymbols]
    | some α => simp only [Value.expand, Value.substSymbols, ihc]
  case shrBorrow | shrLoan | box =>
    intros
    rename_i ih
    simp only [Value.expand, Value.substSymbols, ih]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.expand, Value.substSymbols, ihc]
  case cons =>
    intro T n ts vs iht ihv
    simp only [Value.expand, Value.substSymbols, ihv]
  case symbolic =>
    intro s' τ
    by_cases h : s = s' ∧ τ.isBool = true
    · simp only [Value.expand, h, and_self, ↓reduceIte, Value.substSymbols]
    · have h' : ¬ (σ s = σ s' ∧ τ.isBool = true) := fun he => h ⟨hinj he.1, he.2⟩
      simp only [Value.expand, h, h', ↓reduceIte, Value.substSymbols]
  case ifThenElse =>
    intro s' τ₀ τ₁ ih₀ ih₁
    simp only [Value.expand, Value.substSymbols, ih₀, ih₁]
  case nil => rfl
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, ih, iht]

theorem Env.substSymbols_expand (σ : SymbolId → SymbolId)
    (hinj : Function.Injective σ) (s : SymbolId) (b : Bool) (Ω : Env) :
    (Ω.expand s b).substSymbols σ = (Ω.substSymbols σ).expand (σ s) b := by
  cases Ω
  simp [Env.expand, Env.substSymbols, List.map_map, Function.comp_def,
    Value.substSymbols_expand σ hinj]

end BorrowCheck.BC

end
