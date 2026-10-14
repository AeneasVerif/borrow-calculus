/-
  Facts about BC conditional simplification `Value.expand`/`Env.expand`
  (doc/BC/13-statements.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-- Simplification of a guard absent from a type leaves the type unchanged. -/
theorem Value.expand_eq_self (s : SymbolId) (b : Bool) (v : Value) :
    s ∉ v.symbols → v.expand s b = v := by
  apply Value.rec
    (motive_1 := fun v => s ∉ v.symbols → v.expand s b = v)
    (motive_2 := fun vs =>
      s ∉ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ →
        vs.map (Value.expand s b) = vs)
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expand]
  case tuple =>
    intro vs ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expand, ih hs]
  case mutBorrow =>
    intro α p c ihp ihc hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expand, ihp hs.1, ihc hs.2]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expand, ih hs]
  case resBorrow =>
    intro α p β f ihp ihf hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expand, ihp hs.1, ihf hs.2]
  case resLoan =>
    intro α p c β f ihp ihc ihf hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expand, ihp hs.1.1, ihc hs.1.2, ihf hs.2]
  case adt =>
    intro T αs vs ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expand, ih hs]
  case cons =>
    intro T n ts vs iht ihv hs
    simp only [Value.symbols] at hs
    simp only [Value.expand, ihv hs]
  case fnPtr =>
    intro n C τs τ ihs ih hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expand, ihs hs.1, ih hs.2]
  case ifThenElse =>
    intro symbol left right ihl ihr hs
    simp only [Value.symbols, Finset.mem_union, Finset.mem_singleton, not_or] at hs
    simp only [Value.expand, hs.1.1, ↓reduceIte, ihl hs.1.2, ihr hs.2]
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

/-- Simplification introduces no symbol. -/
theorem Value.symbols_expand_subset (s : SymbolId) (b : Bool) (v : Value) :
    (v.expand s b).symbols ⊆ v.symbols := by
  apply Value.rec
    (motive_1 := fun v => (v.expand s b).symbols ⊆ v.symbols)
    (motive_2 := fun vs => ∀ v ∈ vs, (v.expand s b).symbols ⊆ v.symbols)
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expand, Finset.Subset.refl]
  case tuple =>
    intro vs ih
    simp only [Value.expand, Value.symbols]
    exact foldl_symbols_map_subset _ ih
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.expand, Value.symbols]
    exact Finset.union_subset_union ihp ihc
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simpa only [Value.expand, Value.symbols] using ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.expand, Value.symbols]
    exact Finset.union_subset_union ihp ihf
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.expand, Value.symbols]
    exact Finset.union_subset_union (Finset.union_subset_union ihp ihc) ihf
  case adt =>
    intro T αs vs ih
    simp only [Value.expand, Value.symbols]
    exact foldl_symbols_map_subset _ ih
  case cons =>
    intro T n ts vs iht ihv
    simp only [Value.expand, Value.symbols]
    exact foldl_symbols_map_subset _ ihv
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.expand, Value.symbols]
    exact Finset.union_subset_union (foldl_symbols_map_subset _ ihs) ih
  case ifThenElse =>
    intro symbol left right ihl ihr
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simp only [Value.expand, ↓reduceIte, Bool.false_eq_true, Value.symbols]
          exact ihr.trans Finset.subset_union_right
      | true =>
          simp only [Value.expand, ↓reduceIte, Value.symbols]
          exact ihl.trans (Finset.subset_union_right.trans Finset.subset_union_left)
    · simp only [Value.expand, hs, ↓reduceIte, Value.symbols]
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

/-- Simplification keeps every inspected lifetime valid. -/
theorem Value.AllValidLifetimes.expand {Γ : LftCtx} (s : SymbolId) (b : Bool)
    (v : Value) {A : List Nat} :
    v.AllValidLifetimes Γ A → (v.expand s b).AllValidLifetimes Γ A := by
  suffices H : ∀ A, v.AllValidLifetimes Γ A → (v.expand s b).AllValidLifetimes Γ A from H A
  apply Value.rec
    (motive_1 := fun v => ∀ A : List Nat,
      v.AllValidLifetimes Γ A → (v.expand s b).AllValidLifetimes Γ A)
    (motive_2 := fun vs => ∀ A : List Nat, Values.AllValidLifetimes Γ vs A →
      Values.AllValidLifetimes Γ (vs.map (Value.expand s b)) A)
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expand]
    assumption
  case tuple =>
    intro vs ih A h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ih _ h
  case mutBorrow =>
    intro α p c ihp ihc A h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih A h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  case box =>
    intro v ih A h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ih _ h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ihp _ h.2.2.1, ihf _ h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf A h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ihp _ h.2.2.1, ihc _ h.2.2.2.1, ihf _ h.2.2.2.2⟩
  case adt =>
    intro T αs vs ih A h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  case cons =>
    intro T n ts vs iht ihv A h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ihv _ h
  case fnPtr =>
    intro n C τs τ ihs ih A h
    simp only [Value.expand, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ihs _ h.2.2.1, ih _ h.2.2.2⟩
  case ifThenElse =>
    intro symbol left right ihl ihr A h
    simp only [Value.AllValidLifetimes] at h
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using ihr _ h.2
      | true => simpa only [Value.expand, ↓reduceIte] using ihl _ h.1
    · simp only [Value.expand, hs, ↓reduceIte, Value.AllValidLifetimes]
      exact ⟨ihl _ h.1, ihr _ h.2⟩
  case nil => intro A h; exact h
  case cons =>
    intro v vs ih iht A h
    simp only [Values.AllValidLifetimes, List.map_cons] at h ⊢
    exact ⟨ih _ h.1, iht _ h.2⟩

end BorrowCheck.BC

end
