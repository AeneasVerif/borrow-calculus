/-
  Facts about BC conditional expansion `Value.expandSymb`/`Env.expandSymb`
  (doc/BC/13-statements.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-- Expansion of a guard absent from a type leaves the type unchanged. -/
theorem Value.expandSymb_eq_self (s : SymbolId) (b : Bool) (v : Value) :
    s ∉ v.symbols → v.expandSymb s b = v := by
  apply Value.rec
    (motive_1 := fun v => s ∉ v.symbols → v.expandSymb s b = v)
    (motive_2 := fun vs =>
      s ∉ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ →
        vs.map (Value.expandSymb s b) = vs)
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expandSymb]
  case tuple =>
    intro vs ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expandSymb, ih hs]
  case mutBorrow =>
    intro α p c ihp ihc hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expandSymb, ihp hs.1, ihc hs.2]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expandSymb, ih hs]
  case resBorrow =>
    intro α p β f ihp ihf hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expandSymb, ihp hs.1, ihf hs.2]
  case resLoan =>
    intro α p c β f ihp ihc ihf hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expandSymb, ihp hs.1.1, ihc hs.1.2, ihf hs.2]
  case adt =>
    intro T αs vs ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expandSymb, ih hs]
  case cons =>
    intro T n ts vs iht ihv hs
    simp only [Value.symbols] at hs
    simp only [Value.expandSymb, ihv hs]
  case ifThenElse =>
    intro symbol left right ihl ihr hs
    simp only [Value.symbols, Finset.mem_union, Finset.mem_singleton, not_or] at hs
    simp only [Value.expandSymb, hs.1.1, ↓reduceIte, ihl hs.1.2, ihr hs.2]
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
theorem Value.symbols_expandSymb_subset (s : SymbolId) (b : Bool) (v : Value) :
    (v.expandSymb s b).symbols ⊆ v.symbols := by
  apply Value.rec
    (motive_1 := fun v => (v.expandSymb s b).symbols ⊆ v.symbols)
    (motive_2 := fun vs => ∀ v ∈ vs, (v.expandSymb s b).symbols ⊆ v.symbols)
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expandSymb, Finset.Subset.refl]
  case tuple =>
    intro vs ih
    simp only [Value.expandSymb, Value.symbols]
    exact foldl_symbols_map_subset _ ih
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.expandSymb, Value.symbols]
    exact Finset.union_subset_union ihp ihc
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simpa only [Value.expandSymb, Value.symbols] using ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.expandSymb, Value.symbols]
    exact Finset.union_subset_union ihp ihf
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.expandSymb, Value.symbols]
    exact Finset.union_subset_union (Finset.union_subset_union ihp ihc) ihf
  case adt =>
    intro T αs vs ih
    simp only [Value.expandSymb, Value.symbols]
    exact foldl_symbols_map_subset _ ih
  case cons =>
    intro T n ts vs iht ihv
    simp only [Value.expandSymb, Value.symbols]
    exact foldl_symbols_map_subset _ ihv
  case ifThenElse =>
    intro symbol left right ihl ihr
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simp only [Value.expandSymb, ↓reduceIte, Bool.false_eq_true, Value.symbols]
          exact ihr.trans Finset.subset_union_right
      | true =>
          simp only [Value.expandSymb, ↓reduceIte, Value.symbols]
          exact ihl.trans (Finset.subset_union_right.trans Finset.subset_union_left)
    · simp only [Value.expandSymb, hs, ↓reduceIte, Value.symbols]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihl) ihr
  case nil => intro v hv; cases hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw

theorem Env.symbols_expandSymb_subset (s : SymbolId) (b : Bool) (Ω : Env) :
    (Ω.expandSymb s b).symbols ⊆ Ω.symbols := by
  intro x hx
  simp only [Env.expandSymb, Env.symbols] at hx ⊢
  obtain ⟨p, hp, hxp⟩ := ((mem_foldl_union _ _ _ x).mp hx).resolve_left
    (Finset.notMem_empty x)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (mem_foldl_union _ _ _ x).mpr
    (Or.inr ⟨q, hq, Value.symbols_expandSymb_subset s b q.2 hxp⟩)

/-- Expansion keeps every inspected lifetime valid. -/
theorem Value.AllValidLifetimes.expandSymb {Γ : LftCtx} (s : SymbolId) (b : Bool)
    (v : Value) : v.AllValidLifetimes Γ → (v.expandSymb s b).AllValidLifetimes Γ := by
  apply Value.rec
    (motive_1 := fun v => v.AllValidLifetimes Γ → (v.expandSymb s b).AllValidLifetimes Γ)
    (motive_2 := fun vs => Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (vs.map (Value.expandSymb s b)))
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expandSymb]
    assumption
  case tuple =>
    intro vs ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case mutBorrow =>
    intro α p c ihp ihc h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case box =>
    intro v ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ih h
  case resBorrow =>
    intro α p β f ihp ihf h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case adt =>
    intro T αs vs ih h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ⟨h.1, ih h.2⟩
  case cons =>
    intro T n ts vs iht ihv h
    simp only [Value.expandSymb, Value.AllValidLifetimes] at h ⊢
    exact ihv h
  case ifThenElse =>
    intro symbol left right ihl ihr h
    simp only [Value.AllValidLifetimes] at h
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simpa only [Value.expandSymb, ↓reduceIte, Bool.false_eq_true] using ihr h.2
      | true => simpa only [Value.expandSymb, ↓reduceIte] using ihl h.1
    · simp only [Value.expandSymb, hs, ↓reduceIte, Value.AllValidLifetimes]
      exact ⟨ihl h.1, ihr h.2⟩
  case nil => intro h; exact h
  case cons =>
    intro v vs ih iht h
    simp only [Values.AllValidLifetimes, List.map_cons] at h ⊢
    exact ⟨ih h.1, iht h.2⟩

end BorrowCheck.BC

end
