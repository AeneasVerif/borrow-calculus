/-
  Structural facts about `Value.eraseHiddenLoanLifetimes`, the projection used
  by `Value.FrozenLifetimes` (doc/Proofs/llbca.typ, § Environments): erasing
  the lifetimes of hidden shared loans commutes with path reads, path writes
  and conditional simplification, so frozen-lifetimes travels along them.
-/
module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Env
public import BorrowCheck.LLBCA.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.ExpandFn

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Values.eraseHiddenLoanLifetimes_eq_map (vs : List Value) :
    Values.eraseHiddenLoanLifetimes vs = vs.map Value.eraseHiddenLoanLifetimes := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [Values.eraseHiddenLoanLifetimes, List.map_cons, ih]

/-- Erasing hidden-loan lifetimes commutes with reading along a path. -/
theorem Read.eraseHidden {v r : Value} {P : PathElems} (h : Read v P r) :
    Read v.eraseHiddenLoanLifetimes P r.eraseHiddenLoanLifetimes := by
  induction h with
  | base hp hv => subst hv; exact .base hp rfl
  | var hv hp _ ih =>
      subst hv; exact .var rfl hp ih
  | derefBox hv hp _ ih =>
      subst hv; exact .derefBox rfl hp ih
  | derefMutBorrow hv hp _ ih =>
      subst hv; exact .derefMutBorrow rfl hp ih
  | pinnedMutBorrow hv hp _ ih =>
      subst hv; exact .pinnedMutBorrow rfl hp ih
  | cyclicMutBorrow hv hp _ ih =>
      subst hv; exact .cyclicMutBorrow rfl hp ih
  | virtualMutLoan hv hp _ ih =>
      subst hv; exact .virtualMutLoan rfl hp ih
  | fakeMutLoan hv hp _ ih =>
      subst hv; exact .fakeMutLoan rfl hp ih
  | bot hv hp _ ih =>
      subst hv; exact .bot rfl hp ih
  | deadMutBorrow hv hp _ ih =>
      subst hv; exact .deadMutBorrow rfl hp ih
  | deadShrBorrow hv hp _ ih =>
      subst hv; exact .deadShrBorrow rfl hp ih
  | shrLoan hv hp _ ih =>
      subst hv; exact .shrLoan rfl hp ih
  | activatedResBorrow hv hp _ ih =>
      subst hv; exact .activatedResBorrow rfl hp ih
  | resLoan hv hp _ ih =>
      subst hv; exact .resLoan rfl hp ih
  | activatedResLoan hv hp _ ih =>
      subst hv; exact .activatedResLoan rfl hp ih
  | cyclicResLoan hv hp _ ih =>
      subst hv; exact .cyclicResLoan rfl hp ih
  | fieldTuple hv hl hp _ ih =>
      subst hv
      exact .fieldTuple rfl
        (by simp [Values.eraseHiddenLoanLifetimes_eq_map, hl]) hp ih
  | fieldAdt hv hl hp _ ih =>
      subst hv
      exact .fieldAdt rfl
        (by simp [Values.eraseHiddenLoanLifetimes_eq_map, hl]) hp ih
  | fieldVariants hv hl hp _ ih =>
      subst hv
      exact .fieldVariants rfl
        (by simp [Values.eraseHiddenLoanLifetimes_eq_map, hl]) hp ih
  | ifThenElse hv hp _ ih =>
      subst hv; exact .ifThenElse rfl hp ih

/-- Erasing hidden-loan lifetimes commutes with writing along a path. -/
theorem Write.eraseHidden {v n o : Value} {P : PathElems} (h : Write v P n o) :
    Write v.eraseHiddenLoanLifetimes P n.eraseHiddenLoanLifetimes
      o.eraseHiddenLoanLifetimes := by
  induction h with
  | base hp ho => subst ho; exact .base hp rfl
  | var hv hp ho _ ih =>
      subst hv ho
      exact .var rfl hp
        rfl ih
  | derefBox hv hp ho _ ih =>
      subst hv ho
      exact .derefBox rfl hp
        rfl ih
  | derefMutBorrow hv hp ho _ ih =>
      subst hv ho
      exact .derefMutBorrow rfl hp
        rfl ih
  | pinnedMutBorrow hv hp ho _ ih =>
      subst hv ho
      exact .pinnedMutBorrow rfl hp
        rfl ih
  | cyclicMutBorrow hv hp ho _ ih =>
      subst hv ho
      exact .cyclicMutBorrow rfl hp
        rfl ih
  | virtualMutLoan hv hp ho _ ih =>
      subst hv ho
      exact .virtualMutLoan rfl hp
        rfl ih
  | fakeMutLoan hv hp ho _ ih =>
      subst hv ho
      exact .fakeMutLoan rfl hp
        rfl ih
  | bot hv hp ho _ ih =>
      subst hv ho
      exact .bot rfl hp
        rfl ih
  | deadMutBorrow hv hp ho _ ih =>
      subst hv ho
      exact .deadMutBorrow rfl hp
        rfl ih
  | deadShrBorrow hv hp ho _ ih =>
      subst hv ho
      exact .deadShrBorrow rfl hp
        rfl ih
  | shrLoan hv hp ho _ ih =>
      subst hv ho
      exact .shrLoan rfl hp
        rfl ih
  | activatedResBorrow hv hp ho _ ih =>
      subst hv ho
      exact .activatedResBorrow rfl hp
        rfl ih
  | resLoan hv hp ho _ ih =>
      subst hv ho
      exact .resLoan rfl hp
        rfl ih
  | activatedResLoan hv hp ho _ ih =>
      subst hv ho
      exact .activatedResLoan rfl hp
        rfl ih
  | cyclicResLoan hv hp ho _ ih =>
      subst hv ho
      exact .cyclicResLoan rfl hp
        rfl ih
  | fieldTuple hv hl hp ho _ ih =>
      subst hv ho
      exact .fieldTuple rfl
        (by simp [Values.eraseHiddenLoanLifetimes_eq_map, hl]) hp
        (by simp [Value.eraseHiddenLoanLifetimes, Values.eraseHiddenLoanLifetimes_eq_map,
          List.map_set]) ih
  | fieldAdt hv hl hp ho _ ih =>
      subst hv ho
      exact .fieldAdt rfl
        (by simp [Values.eraseHiddenLoanLifetimes_eq_map, hl]) hp
        (by simp [Value.eraseHiddenLoanLifetimes, Values.eraseHiddenLoanLifetimes_eq_map,
          List.map_set]) ih
  | fieldVariants hv hl hp ho _ ih =>
      subst hv ho
      exact .fieldVariants rfl
        (by simp [Values.eraseHiddenLoanLifetimes_eq_map, hl]) hp
        (by simp [Value.eraseHiddenLoanLifetimes, Values.eraseHiddenLoanLifetimes_eq_map,
          List.map_set]) ih
  | ifThenElse hv hp ho _ ih =>
      subst hv ho
      exact .ifThenElse rfl hp
        rfl ih

section Expand
variable (s : SymbolicId) (b : Bool)

mutual
/-- Erasing hidden-loan lifetimes commutes with conditional simplification. -/
theorem Value.eraseHidden_expand :
    ∀ v : Value, (v.expandFn s b).eraseHiddenLoanLifetimes =
      v.eraseHiddenLoanLifetimes.expandFn s b
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none
  | .bot none _ | .fnPtr .. => by simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes]
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .var _ v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .tuple vs => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Values.eraseHidden_expand vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .fakeMutLoan _ v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .shrLoan _ _ _ v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .box v => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Values.eraseHidden_expand vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Values.eraseHidden_expand vs]
  | .bot (some v) _ => by
      simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v]
  | .ifThenElse s' _ v _ _ => by
      by_cases h : s = s'
      · subst h
        simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, ↓reduceIte,
          Value.eraseHidden_expand v]
      · simp only [Value.expandFn, Value.eraseHiddenLoanLifetimes, h, ↓reduceIte,
          Value.eraseHidden_expand v]

theorem Values.eraseHidden_expand :
    ∀ vs : List Value, Values.eraseHiddenLoanLifetimes (vs.map (Value.expandFn s b)) =
      (Values.eraseHiddenLoanLifetimes vs).map (Value.expandFn s b)
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.eraseHiddenLoanLifetimes, Value.eraseHidden_expand v,
        Values.eraseHidden_expand vs]
end

end Expand

mutual
/-- Erasing hidden-loan lifetimes only replaces lifetimes by `none`, so it
    keeps all lifetimes valid. -/
theorem Value.AllValidLifetimes.eraseHidden {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.eraseHiddenLoanLifetimes.AllValidLifetimes Γ
  | .lit .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.eraseHidden (v := c) h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h | .cyclicResBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.eraseHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimes.eraseHidden (v := c) h.2.2.2.1,
        h.2.2.2.2⟩
  | .var _ w, h => Value.AllValidLifetimes.eraseHidden (v := w) h
  | .tuple vs, h => Values.AllValidLifetimes.eraseHidden (Γ := Γ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.AllValidLifetimes.eraseHidden (v := c) h.2.2.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimes.eraseHidden (v := c) h.2.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimes.eraseHidden (v := w) h.2.2.2.2.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        Value.AllValidLifetimes.eraseHidden (v := w) h.2.2.2.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.eraseHidden (v := w) h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h => ⟨h.1, Value.AllValidLifetimes.eraseHidden (v := w) h.2⟩
  | .shrLoan false _ _ w, h => ⟨.inl rfl, Value.AllValidLifetimes.eraseHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h => ⟨h.1, Value.AllValidLifetimes.eraseHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimes.eraseHidden (v := w) h.2.2.2⟩
  | .box w, h => Value.AllValidLifetimes.eraseHidden (v := w) h
  | .adt _ _ _ αs _ vs _ _ _, h => by
      cases αs with
      | none => exact ⟨h.1, Values.AllValidLifetimes.eraseHidden (Γ := Γ) (vs := vs) h.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            Values.AllValidLifetimes.eraseHidden (Γ := Γ) (vs := vs) h.2.2.2.2⟩
  | .variants _ _ _ vs _, h =>
      ⟨Values.AllValidLifetimes.eraseHidden (Γ := Γ) (vs := vs) h.1, h.2⟩
  | .bot none _, h | .fnPtr .., h => h
  | .bot (some w) _, h => Value.AllValidLifetimes.eraseHidden (v := w) h
  | .ifThenElse _ _ w _ _, h => ⟨Value.AllValidLifetimes.eraseHidden (v := w) h.1, h.2⟩

theorem Values.AllValidLifetimes.eraseHidden {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (Values.eraseHiddenLoanLifetimes vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimes.eraseHidden (v := v) h.1,
        Values.AllValidLifetimes.eraseHidden (vs := vs) h.2⟩
end


/-- Erasing hidden-loan lifetimes is invisible to BC: hidden shared loans are
    dropped by `Value.toBC` anyway. -/
theorem Value.toBC_eraseHidden (v : Value) :
    v.eraseHiddenLoanLifetimes.toBC = v.toBC := by
  match v with
  | .tuple vs =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC,
        Values.eraseHiddenLoanLifetimes_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro w hw
      exact Value.toBC_eraseHidden w
  | .adt T n true αs τs vs _ _ _ =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC,
        Values.eraseHiddenLoanLifetimes_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro w hw
      exact Value.toBC_eraseHidden w
  | .adt _ _ false none _ _ _ _ _ | .adt _ _ false (some (_, _)) _ _ _ _ _ =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC]
  | .variants T n τs vs V =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC,
        Values.eraseHiddenLoanLifetimes_eq_map, List.map_map]
      congr 3
      apply List.map_congr_left
      intro w hw
      exact Value.toBC_eraseHidden w
  | .mutBorrow _ _ _ _ _ c =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC, Value.toBC_eraseHidden c]
  | .pinnedMutBorrow _ _ _ _ _ _ c =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC]
  | .fakeMutLoan _ c =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC, Value.toBC_eraseHidden c]
  | .shrLoan true _ _ c =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC, Value.toBC_eraseHidden c,
        ↓reduceIte]
  | .shrLoan false _ _ c =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC, Value.toBC_eraseHidden c]
  | .resLoan true _ _ _ _ c _ _ _ _ _ =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC, Value.toBC_eraseHidden c]
  | .resLoan false _ _ _ _ _ true _ _ _ _ | .resLoan false _ _ _ _ _ false _ _ _ _ =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC]
  | .box c =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC, Value.toBC_eraseHidden c]
  | .ifThenElse _ _ c _ _ =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC, Value.toBC_eraseHidden c]
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _)
  | .cyclicMutLoan .. | .cyclicMutBorrow ..
  | .virtualMutLoan .. | .shrBorrow .. | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _)
  | .resBorrow .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .activatedResLoan .. | .cyclicResLoan true ..
  | .cyclicResLoan false .. | .bot none _ | .bot (some _) _ | .fnPtr .. =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.toBC]
termination_by sizeOf v
decreasing_by
  all_goals
    first
    | (simp_wf; have := List.sizeOf_lt_of_mem hw; omega)
    | (simp_wf; omega)
    | simp_wf

/-- Compatibility with a BC type only sees the BC view. -/
theorem CompatType.eraseHidden {D : BC.DeclCtx} {v : Value} {τ : BC.Ty}
    (h : CompatType D v τ) : CompatType D v.eraseHiddenLoanLifetimes τ := by
  unfold CompatType
  rw [Value.toBC_eraseHidden]
  exact h

mutual
/-- Erasing hidden-loan lifetimes preserves weak well-formedness. -/
theorem Value.WeakWellFormed.eraseHidden {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {v : Value}, v.WeakWellFormed D Δ →
      v.eraseHiddenLoanLifetimes.WeakWellFormed D Δ
  | .lit .., h | .mutLoan .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .cyclicMutLoan .., h | .shrBorrow .., h | .deadShrBorrow _ _ _ none, h
  | .resBorrow .., h | .cyclicResBorrow .., h | .bot none _, h | .fnPtr .., h => h
  | .deadMutBorrow _ _ _ _ _ (some w), h =>
      let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      ⟨h1, h2, h3, h4, h5, h6, h7, h8.eraseHidden,
        Value.WeakWellFormed.eraseHidden (v := w) h9⟩
  | .deadShrBorrow _ _ _ (some w), h =>
      let ⟨h1, h2, h3, h4, h5⟩ := h
      ⟨h1, h2, h3, h4.eraseHidden, Value.WeakWellFormed.eraseHidden (v := w) h5⟩
  | .var _ w, h =>
      let ⟨τ, h1, h2, h3, h4⟩ := h
      ⟨τ, h1, h2, h3.eraseHidden, Value.WeakWellFormed.eraseHidden (v := w) h4⟩
  | .tuple vs, h => Values.WeakWellFormed.eraseHidden (vs := vs) h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1.eraseHidden, Value.WeakWellFormed.eraseHidden (v := c) h.2.1, h.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1.eraseHidden, Value.WeakWellFormed.eraseHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1.eraseHidden, Value.WeakWellFormed.eraseHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨Value.WeakWellFormed.eraseHidden (v := w) h.1, h.2.1.eraseHidden, h.2.2⟩
  | .fakeMutLoan _ w, h => Value.WeakWellFormed.eraseHidden (v := w) h
  | .shrLoan _ _ _ w, h => Value.WeakWellFormed.eraseHidden (v := w) h
  | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, Value.WeakWellFormed.eraseHidden (v := c) h.2.1, h.2.2.eraseHidden⟩
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨Value.WeakWellFormed.eraseHidden (v := c) h.1, h.2.1.eraseHidden, h.2.2⟩
  | .activatedResLoan _ _ _ _ _ c, h =>
      ⟨h.1, Value.WeakWellFormed.eraseHidden (v := c) h.2.1, h.2.2.eraseHidden⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, h =>
      ⟨Value.WeakWellFormed.eraseHidden (v := c) h.1, h.2⟩
  | .box w, h => Value.WeakWellFormed.eraseHidden (v := w) h
  | .bot (some w) _, h =>
      ⟨h.1.eraseHidden, Value.WeakWellFormed.eraseHidden (v := w) h.2.1, h.2.2⟩
  | .ifThenElse _ _ w _ _, h =>
      ⟨Value.WeakWellFormed.eraseHidden (v := w) h.1, h.2.1, h.2.2.1.eraseHidden, h.2.2.2⟩
  | .adt _ _ _ _ _ vs _ _ _, h => by
      obtain ⟨⟨T_d, hd, hc, hαs, hτs, hn, hcons, hfields⟩, hvs, hτ⟩ := h
      refine ⟨⟨T_d, hd, hc, hαs, hτs, hn, hcons, ?_⟩,
        Values.WeakWellFormed.eraseHidden (vs := vs) hvs, hτ⟩
      intro αs' τf hτf
      obtain ⟨hlen, hk⟩ := hfields τf hτf
      rw [Values.eraseHiddenLoanLifetimes_eq_map]
      refine ⟨by simpa only [List.length_map] using hlen, fun k hk₁ hk₂ => ?_⟩
      rw [List.getElem_map]
      exact (hk k (by simpa only [List.length_map] using hk₁) hk₂).eraseHidden
  | .variants _ _ _ vs _, h => by
      obtain ⟨hn, ⟨T_d, hd, hlt, hV, hfields⟩, hvs⟩ := h
      refine ⟨hn, ⟨T_d, hd, hlt, hV, ?_⟩, Values.WeakWellFormed.eraseHidden (vs := vs) hvs⟩
      intro τf hτf
      obtain ⟨hlen, hk⟩ := hfields τf hτf
      rw [Values.eraseHiddenLoanLifetimes_eq_map]
      refine ⟨by simpa only [List.length_map] using hlen, fun k hk₁ hk₂ => ?_⟩
      rw [List.getElem_map]
      exact (hk k (by simpa only [List.length_map] using hk₁) hk₂).eraseHidden

theorem Values.WeakWellFormed.eraseHidden {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {vs : List Value}, Values.WeakWellFormed D Δ vs →
      Values.WeakWellFormed D Δ (Values.eraseHiddenLoanLifetimes vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.WeakWellFormed.eraseHidden (v := v) h.1,
        Values.WeakWellFormed.eraseHidden (vs := vs) h.2⟩
end

/-- Erasing hidden-loan lifetimes commutes with selecting a child. -/
theorem Value.childAt_eraseHidden (v : Value) (e : PathElem) :
    v.eraseHiddenLoanLifetimes.childAt e =
      (v.childAt e).map Value.eraseHiddenLoanLifetimes := by
  match v with
  | .tuple vs =>
      cases e with
      | field i =>
          simp only [Value.eraseHiddenLoanLifetimes, Value.childAt,
            Values.eraseHiddenLoanLifetimes_eq_map, List.getElem?_map]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.eraseHiddenLoanLifetimes, Value.childAt, Option.map_none]
  | .adt T n cons αs τs vs _ _ _ =>
      cases e with
      | field i =>
          simp only [Value.eraseHiddenLoanLifetimes, Value.childAt,
            Values.eraseHiddenLoanLifetimes_eq_map, List.getElem?_map]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.eraseHiddenLoanLifetimes, Value.childAt, Option.map_none]
  | .variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.eraseHiddenLoanLifetimes, Value.childAt,
            Values.eraseHiddenLoanLifetimes_eq_map, List.getElem?_map]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.eraseHiddenLoanLifetimes, Value.childAt, Option.map_none]
  | .lit .. | .var .. | .mutLoan .. | .mutBorrow .. | .pinnedMutBorrow .. | .cyclicMutLoan .. | .cyclicMutBorrow ..
  | .virtualMutLoan .. | .fakeMutLoan .. | .shrLoan .. | .shrBorrow .. | .resBorrow ..
  | .activatedResBorrow .. | .cyclicResBorrow .. | .resLoan .. | .activatedResLoan ..
  | .cyclicResLoan .. | .box .. | .ifThenElse .. | .deadMutBorrow _ _ _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _)
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _)
  | .bot none _ | .bot (some _) _ | .fnPtr .. =>
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
          simp only [Value.eraseHiddenLoanLifetimes, Value.childAt, Option.map_none,
            Option.map_some]

/-- Converse of `Read.eraseHidden`: every read in the erased value is the
    erasure of a read along the same path in the original value. -/
theorem Read.of_eraseHidden {v r : Value} {P : PathElems}
    (h : Read v.eraseHiddenLoanLifetimes P r) :
    ∃ r', Read v P r' ∧ r = r'.eraseHiddenLoanLifetimes := by
  induction P generalizing v with
  | nil => exact ⟨v, .base rfl rfl, Read.det h (.base rfl rfl)⟩
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      rw [Value.childAt_eraseHidden] at hc
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨r', hr', rfl⟩ := ih hr
      exact ⟨r', Read.cons_iff.mpr ⟨c', hc', hr'⟩, rfl⟩

/-- Only a cyclic mutable loan erases to a cyclic mutable loan. -/
theorem Value.eq_cyclicMutLoan_of_eraseHidden {v : Value} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.eraseHiddenLoanLifetimes = .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    v = .cyclicMutLoan vis ℓ Α_c α τ_f τs := by
  match v, h with
  | .cyclicMutLoan .., h => exact h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .variants .., h | .deadMutBorrow _ _ _ _ _ none, h
      | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp only [Value.eraseHiddenLoanLifetimes, reduceCtorEq] at h

/-- Only a cyclic mutable borrow erases to a cyclic mutable borrow. -/
theorem Value.eq_cyclicMutBorrow_of_eraseHidden {v : Value} {ℓ : LoanId}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {w : Value}
    (h : v.eraseHiddenLoanLifetimes = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w) :
    ∃ w', v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w' := by
  match v, h with
  | .cyclicMutBorrow _ _ _ _ _ _ _ w', h =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.cyclicMutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h
      exact ⟨w', rfl⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .variants .., h | .deadMutBorrow _ _ _ _ _ none, h
      | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp only [Value.eraseHiddenLoanLifetimes, reduceCtorEq] at h

/-- Only a cyclic reserved borrow erases to a cyclic reserved borrow. -/
theorem Value.eq_cyclicResBorrow_of_eraseHidden {v : Value} {ℓ : LoanId}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty}
    (h : v.eraseHiddenLoanLifetimes = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :
    v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs := by
  match v, h with
  | .cyclicResBorrow .., h => exact h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h
  | .fakeMutLoan .., h | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h
  | .activatedResBorrow .., h | .resLoan .., h | .activatedResLoan .., h
  | .cyclicResLoan .., h | .box .., h | .ifThenElse .., h | .adt .., h | .variants .., h
  | .deadMutBorrow _ _ _ _ _ none, h | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h | .bot none _, h
  | .bot (some _) _, h =>
      simp only [Value.eraseHiddenLoanLifetimes, reduceCtorEq] at h

/-- Only a cyclic reserved loan erases to a cyclic reserved loan. -/
theorem Value.eq_cyclicResLoan_of_eraseHidden {v : Value} {vis : Bool} {ℓ : LoanId}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {w : Value}
    (h : v.eraseHiddenLoanLifetimes = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w) :
    ∃ w', v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w' := by
  match v, h with
  | .cyclicResLoan _ _ _ _ _ _ _ w', h =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h
      exact ⟨w', rfl⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h
  | .fakeMutLoan .., h | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h
  | .activatedResBorrow .., h | .cyclicResBorrow .., h | .resLoan .., h
  | .activatedResLoan .., h | .box .., h | .ifThenElse .., h | .adt .., h | .variants .., h
  | .deadMutBorrow _ _ _ _ _ none, h | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h | .bot none _, h
  | .bot (some _) _, h =>
      simp only [Value.eraseHiddenLoanLifetimes, reduceCtorEq] at h

end BorrowCheck.LLBCA

end
