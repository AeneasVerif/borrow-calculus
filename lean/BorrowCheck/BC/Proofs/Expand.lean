/-
  Facts about BC conditional simplification `Value.expandFn`/`Env.expandFn`
  (doc/BC/14-statements.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.OpenClose

@[expose] public section

namespace BorrowCheck.BC

/-- Simplification of a guard absent from a type leaves the type unchanged. -/
theorem Value.expand_eq_self (s : SymbolId) (b : Bool) (v : Value) :
    s ∉ v.symbols → v.expandFn s b = v := by
  apply Value.rec
    (motive_1 := fun v => s ∉ v.symbols → v.expandFn s b = v)
    (motive_2 := fun vs =>
      s ∉ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ →
        vs.map (Value.expandFn s b) = vs)
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expandFn]
  case tuple =>
    intro vs ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expandFn, ih hs]
  case mutBorrow =>
    intro α p c ihp ihc hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expandFn, ihp hs.1, ihc hs.2]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expandFn, ih hs]
  case resBorrow =>
    intro α p β f ihp ihf hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expandFn, ihp hs.1, ihf hs.2]
  case resLoan =>
    intro α p c β f ihp ihc ihf hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expandFn, ihp hs.1.1, ihc hs.1.2, ihf hs.2]
  case adt =>
    intro T αs vs ih hs
    simp only [Value.symbols] at hs
    simp only [Value.expandFn, ih hs]
  case cons =>
    intro T n ts vs iht ihv hs
    simp only [Value.symbols] at hs
    simp only [Value.expandFn, ihv hs]
  case fnPtr =>
    intro n C τs τ ihs ih hs
    simp only [Value.symbols, Finset.mem_union, not_or] at hs
    simp only [Value.expandFn, ihs hs.1, ih hs.2]
  case ifThenElse =>
    intro symbol left right ihl ihr hs
    simp only [Value.symbols, Finset.mem_union, Finset.mem_singleton, not_or] at hs
    simp only [Value.expandFn, hs.1.1, ↓reduceIte, ihl hs.1.2, ihr hs.2]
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
    (v.expandFn s b).symbols ⊆ v.symbols := by
  apply Value.rec
    (motive_1 := fun v => (v.expandFn s b).symbols ⊆ v.symbols)
    (motive_2 := fun vs => ∀ v ∈ vs, (v.expandFn s b).symbols ⊆ v.symbols)
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expandFn, Finset.Subset.refl]
  case tuple =>
    intro vs ih
    simp only [Value.expandFn, Value.symbols]
    exact foldl_symbols_map_subset _ ih
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.expandFn, Value.symbols]
    exact Finset.union_subset_union ihp ihc
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simpa only [Value.expandFn, Value.symbols] using ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.expandFn, Value.symbols]
    exact Finset.union_subset_union ihp ihf
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.expandFn, Value.symbols]
    exact Finset.union_subset_union (Finset.union_subset_union ihp ihc) ihf
  case adt =>
    intro T αs vs ih
    simp only [Value.expandFn, Value.symbols]
    exact foldl_symbols_map_subset _ ih
  case cons =>
    intro T n ts vs iht ihv
    simp only [Value.expandFn, Value.symbols]
    exact foldl_symbols_map_subset _ ihv
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.expandFn, Value.symbols]
    exact Finset.union_subset_union (foldl_symbols_map_subset _ ihs) ih
  case ifThenElse =>
    intro symbol left right ihl ihr
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simp only [Value.expandFn, ↓reduceIte, Bool.false_eq_true, Value.symbols]
          exact ihr.trans Finset.subset_union_right
      | true =>
          simp only [Value.expandFn, ↓reduceIte, Value.symbols]
          exact ihl.trans (Finset.subset_union_right.trans Finset.subset_union_left)
    · simp only [Value.expandFn, hs, ↓reduceIte, Value.symbols]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihl) ihr
  case nil => intro v hv; cases hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw

theorem Env.symbols_expand_subset (s : SymbolId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).symbols ⊆ Ω.symbols := by
  intro x hx
  simp only [Env.expandFn, Env.symbols] at hx ⊢
  obtain ⟨p, hp, hxp⟩ := ((mem_foldl_union _ _ _ x).mp hx).resolve_left
    (Finset.notMem_empty x)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (mem_foldl_union _ _ _ x).mpr
    (Or.inr ⟨q, hq, Value.symbols_expand_subset s b q.2 hxp⟩)

/-- Simplification commutes with opening a binder. -/
theorem Value.openLft_expand (gs : SymbolId) (gb : Bool)
    (βs : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k βs).expandFn gs gb = (τ.expandFn gs gb).openLft k βs := by
  apply Value.rec
    (motive_1 := fun τ => ∀ k,
      (τ.openLft k βs).expandFn gs gb = (τ.expandFn gs gb).openLft k βs)
    (motive_2 := fun vs => ∀ k, (vs.map (Value.openLft k βs)).map (Value.expandFn gs gb) =
      (vs.map (Value.expandFn gs gb)).map (Value.openLft k βs))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.openLft, Value.expandFn]
  case tuple =>
    intro vs ih k
    simp only [Value.openLft, Value.expandFn, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Value.openLft, Value.expandFn, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih k
    simp only [Value.openLft, Value.expandFn, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Value.openLft, Value.expandFn, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [Value.openLft, Value.expandFn, ihp, ihq, ihf]
  case box =>
    intro v ih k
    simp only [Value.openLft, Value.expandFn, ih]
  case adt =>
    intro T αs vs ih k
    simp only [Value.openLft, Value.expandFn, ih]
  case cons =>
    intro T n vs ws ihv ihw k
    simp only [Value.openLft, Value.expandFn, ihw]
  case bot =>
    intro v ih k
    simp only [Value.openLft, Value.expandFn]
  case fnPtr =>
    intro n C vs v ihs ih k
    simp only [Value.openLft, Value.expandFn, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw k
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false => simp only [Value.openLft, Value.expandFn, ↓reduceIte, Bool.false_eq_true, ihw]
      | true => simp only [Value.openLft, Value.expandFn, ↓reduceIte, ihv]
    · simp only [Value.openLft, Value.expandFn, hs, ↓reduceIte, ihv, ihw]
  case nil => intro k; rfl
  case cons =>
    intro v vs ih ihs k
    simp only [List.map_cons, ih, ihs]

/-- Simplification keeps every inspected lifetime valid. -/
theorem Value.AllValidLifetimes.expandFn {Γ : LftCtx} (s : SymbolId) (b : Bool)
    (v : Value) :
    v.AllValidLifetimes Γ → (v.expandFn s b).AllValidLifetimes Γ := by
  revert Γ
  refine Value.induct_open (motive := fun v => ∀ {Γ : LftCtx},
      v.AllValidLifetimes Γ → (v.expandFn s b).AllValidLifetimes Γ)
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse v
  case lit => intro _ _ h; simpa only [Value.expandFn] using h
  case var => intro _ _ h; simpa only [Value.expandFn] using h
  case symbolic => intro _ _ _ h; simpa only [Value.expandFn] using h
  case bot => intro _ _ _ h; simpa only [Value.expandFn] using h
  case tuple =>
    intro vs ih Γ h
    rw [Value.AllValidLifetimes_tuple] at h
    rw [Value.expandFn, Value.AllValidLifetimes_tuple]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv (h v hv)
  case mutBorrow =>
    intro α p c ihp ihc Γ h
    rw [Value.AllValidLifetimes_mutBorrow] at h
    rw [Value.expandFn, Value.AllValidLifetimes_mutBorrow]
    exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α v ih Γ h
    rw [Value.AllValidLifetimes_shrBorrow] at h
    rw [Value.expandFn, Value.AllValidLifetimes_shrBorrow]
    exact ⟨h.1, ih h.2⟩
  case mutLoan =>
    intro α v ih Γ h
    rw [Value.AllValidLifetimes_mutLoan] at h
    rw [Value.expandFn, Value.AllValidLifetimes_mutLoan]
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro α v ih Γ h
    rw [Value.AllValidLifetimes_shrLoan] at h
    rw [Value.expandFn, Value.AllValidLifetimes_shrLoan]
    exact ⟨h.1, ih h.2⟩
  case box =>
    intro v ih Γ h
    rw [Value.AllValidLifetimes_box] at h
    rw [Value.expandFn, Value.AllValidLifetimes_box]
    exact ih h
  case resBorrow =>
    intro α p β f ihp ihf Γ h
    rw [Value.AllValidLifetimes_resBorrow] at h
    rw [Value.expandFn, Value.AllValidLifetimes_resBorrow]
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ h
    rw [Value.AllValidLifetimes_resLoan] at h
    rw [Value.expandFn, Value.AllValidLifetimes_resLoan]
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case adt =>
    intro T αs vs ih Γ h
    rw [Value.AllValidLifetimes_adt] at h
    rw [Value.expandFn, Value.AllValidLifetimes_adt]
    refine ⟨h.1, fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv (h.2 v hv)
  case cons =>
    intro T n ts vs _ ihv Γ h
    rw [Value.AllValidLifetimes_cons] at h
    rw [Value.expandFn, Value.AllValidLifetimes_cons]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ihv v hv (h v hv)
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes ∪
      (Value.fnPtr n C (τs.map (Value.expandFn s b)) (τ.expandFn s b)).lifetimes) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    rw [Value.expandFn, Value.AllValidLifetimes_fnPtr]
    refine ⟨βs, hfr.mono fun x hx => ?_, hC, ?_, ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ hx
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      rw [Value.openBody, ← Value.openLft_expand]
      exact (ihop 0 (βs.map some)).1 v hv (hτs v hv)
    · rw [Value.openBody, ← Value.openLft_expand]
      exact (ihop 0 (βs.map some)).2 hτ
  case ifThenElse =>
    intro symbol left right ihl ihr Γ h
    rw [Value.AllValidLifetimes_ifThenElse] at h
    by_cases hs : s = symbol
    · subst symbol
      cases b with
      | false =>
          simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using ihr h.2
      | true => simpa only [Value.expandFn, ↓reduceIte] using ihl h.1
    · simp only [Value.expandFn, hs, ↓reduceIte]
      rw [Value.AllValidLifetimes_ifThenElse]
      exact ⟨ihl h.1, ihr h.2⟩

/-- Simplification does not introduce lifetimes. -/
theorem Value.lifetimes_expand (gs : SymbolId) (gb : Bool) (τ : Value) :
    ∀ x ∈ (τ.expandFn gs gb).lifetimes, x ∈ τ.lifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ x ∈ (τ.expandFn gs gb).lifetimes,
      x ∈ τ.lifetimes) → ∀ x ∈ (τs.map (Value.expandFn gs gb)).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih x hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact Values.mem_foldl_lifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Value.induct with
  | lit | var | symbolic => intro x hx; simp [Value.expandFn, Value.lifetimes] at hx
  | bot v _ => intro x hx; simpa only [Value.expandFn] using hx
  | tuple τs ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes] at hx ⊢
      exact ih x hx
  | adt T αs τs ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n ts vs iht ihv =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes] at hx ⊢
      exact hlist vs ihv x hx
  | fnPtr n C τs τ ihs ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s a b iha ihb =>
      intro x hx
      by_cases hs : gs = s
      · subst s
        cases gb with
        | false =>
            simp only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] at hx
            simp only [Value.lifetimes, Finset.mem_union]
            exact Or.inr (ihb x hx)
        | true =>
            simp only [Value.expandFn, ↓reduceIte] at hx
            simp only [Value.lifetimes, Finset.mem_union]
            exact Or.inl (iha x hx)
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.lifetimes, Finset.mem_union] at hx ⊢
        exact hx.imp (iha x) (ihb x)

/-- Simplification does not introduce lifetimes. -/
theorem Value.fullLifetimes_expand (gs : SymbolId) (gb : Bool) (τ : Value) :
    ∀ x ∈ (τ.expandFn gs gb).fullLifetimes, x ∈ τ.fullLifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ x ∈ (τ.expandFn gs gb).fullLifetimes,
      x ∈ τ.fullLifetimes) → ∀ x ∈ (τs.map (Value.expandFn gs gb)).foldl
        (fun acc τ => acc ∪ τ.fullLifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih x hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_fullLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact Values.mem_foldl_fullLifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Value.induct with
  | lit | var | symbolic => intro x hx; simp [Value.expandFn, Value.fullLifetimes] at hx
  | bot v _ => intro x hx; simpa only [Value.expandFn] using hx
  | tuple τs ih =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes] at hx ⊢
      exact ih x hx
  | adt T αs τs ih =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n ts vs iht ihv =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist vs ihv x)
  | fnPtr n C τs τ ihs ih =>
      intro x hx; simp only [Value.expandFn, Value.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s a b iha ihb =>
      intro x hx
      by_cases hs : gs = s
      · subst s
        cases gb with
        | false =>
            simp only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] at hx
            simp only [Value.fullLifetimes, Finset.mem_union]
            exact Or.inr (ihb x hx)
        | true =>
            simp only [Value.expandFn, ↓reduceIte] at hx
            simp only [Value.fullLifetimes, Finset.mem_union]
            exact Or.inl (iha x hx)
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.fullLifetimes, Finset.mem_union] at hx ⊢
        exact hx.imp (iha x) (ihb x)

end BorrowCheck.BC

end
