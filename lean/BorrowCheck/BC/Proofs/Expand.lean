/-
  Facts about BC conditional simplification `Value.expand`/`Env.expand`
  (doc/BC/13-statements.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.Equivariance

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

/-- Simplification commutes with opening a binder. -/
theorem Value.openLft_expand (gs : SymbolId) (gb : Bool)
    (βs : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k βs).expand gs gb = (τ.expand gs gb).openLft k βs := by
  apply Value.rec
    (motive_1 := fun τ => ∀ k,
      (τ.openLft k βs).expand gs gb = (τ.expand gs gb).openLft k βs)
    (motive_2 := fun vs => ∀ k, (vs.map (Value.openLft k βs)).map (Value.expand gs gb) =
      (vs.map (Value.expand gs gb)).map (Value.openLft k βs))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.openLft, Value.expand]
  case tuple =>
    intro vs ih k
    simp only [Value.openLft, Value.expand, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Value.openLft, Value.expand, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih k
    simp only [Value.openLft, Value.expand, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Value.openLft, Value.expand, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [Value.openLft, Value.expand, ihp, ihq, ihf]
  case box =>
    intro v ih k
    simp only [Value.openLft, Value.expand, ih]
  case adt =>
    intro T αs vs ih k
    simp only [Value.openLft, Value.expand, ih]
  case cons =>
    intro T n vs ws ihv ihw k
    simp only [Value.openLft, Value.expand, ihw]
  case bot =>
    intro v ih k
    simp only [Value.openLft, Value.expand]
  case fnPtr =>
    intro n C vs v ihs ih k
    simp only [Value.openLft, Value.expand, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw k
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false => simp only [Value.openLft, Value.expand, ↓reduceIte, Bool.false_eq_true, ihw]
      | true => simp only [Value.openLft, Value.expand, ↓reduceIte, ihv]
    · simp only [Value.openLft, Value.expand, hs, ↓reduceIte, ihv, ihw]
  case nil => intro k; rfl
  case cons =>
    intro v vs ih ihs k
    simp only [List.map_cons, ih, ihs]

/-- Simplification keeps every inspected lifetime valid. -/
theorem Value.AllValidLifetimes.expand {Γ : LftCtx} (s : SymbolId) (b : Bool)
    (v : Value) :
    v.AllValidLifetimes Γ → (v.expand s b).AllValidLifetimes Γ := by
  revert Γ
  refine Value.induct_open (motive := fun v => ∀ {Γ : LftCtx},
      v.AllValidLifetimes Γ → (v.expand s b).AllValidLifetimes Γ)
    ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse v
  case lit => intro _ _ h; simpa only [Value.expand] using h
  case var => intro _ _ h; simpa only [Value.expand] using h
  case symbolic => intro _ _ _ h; simpa only [Value.expand] using h
  case bot => intro _ _ _ h; simpa only [Value.expand] using h
  case tuple =>
    intro vs ih Γ h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.expand, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv (h v hv)
  case mutBorrow =>
    intro α p c ihp ihc Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.expand, Value.AllValidLifetimes]
    exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α v ih Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.expand, Value.AllValidLifetimes]
    exact ⟨h.1, ih h.2⟩
  case mutLoan =>
    intro α v ih Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.expand, Value.AllValidLifetimes]
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro α v ih Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.expand, Value.AllValidLifetimes]
    exact ⟨h.1, ih h.2⟩
  case box =>
    intro v ih Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.expand, Value.AllValidLifetimes]
    exact ih h
  case resBorrow =>
    intro α p β f ihp ihf Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.expand, Value.AllValidLifetimes]
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.expand, Value.AllValidLifetimes]
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case adt =>
    intro T αs vs ih Γ h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.expand, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    refine ⟨h.1, fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv (h.2 v hv)
  case cons =>
    intro T n ts vs _ ihv Γ h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.expand, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ihv v hv (h v hv)
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C (τs.map (Value.expand s b)) (τ.expand s b)).allLifetimes) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    rw [Value.expand, Value.AllValidLifetimes]
    refine ⟨βs, hfr.mono fun x hx => ?_, hC, ?_, ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ hx
    · rw [Values.allValidLifetimes_iff]
      intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      rw [Value.openBody, ← Value.openLft_expand]
      exact (ihop 0 (βs.map some)).1 v hv (hτs v hv)
    · rw [Value.openBody, ← Value.openLft_expand]
      exact (ihop 0 (βs.map some)).2 hτ
  case ifThenElse =>
    intro symbol left right ihl ihr Γ h
    rw [Value.AllValidLifetimes] at h
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using ihr h.2
      | true => simpa only [Value.expand, ↓reduceIte] using ihl h.1
    · simp only [Value.expand, hs, ↓reduceIte]
      rw [Value.AllValidLifetimes]
      exact ⟨ihl h.1, ihr h.2⟩

end BorrowCheck.BC

end
