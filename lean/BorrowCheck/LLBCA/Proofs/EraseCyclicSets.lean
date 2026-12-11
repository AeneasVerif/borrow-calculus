/-
  Structural facts about `Value.eraseCyclicSets`, the second projection used by
  `Value.FrozenLifetimes` (doc/Proofs/llbca.typ, § Environments): erasing the sets
  stored in cyclic values commutes with path reads, path writes and conditional
  simplification, so frozen-lifetimes travels along them.
-/
module

public import BorrowCheck.LLBCA.Proofs.EraseHidden

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Values.eraseCyclicSets_eq_map (vs : List Value) :
    Values.eraseCyclicSets vs = vs.map Value.eraseCyclicSets := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [Values.eraseCyclicSets, List.map_cons, ih]

@[simp] theorem Value.eraseCyclicSets_deadMutBorrow (α : Option Lifetime)
    (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v? : Option Value) :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).eraseCyclicSets =
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (v?.map Value.eraseCyclicSets) := by
  cases v? with
  | none => rfl
  | some => rfl

@[simp] theorem Value.eraseCyclicSets_deadShrBorrow (α : Option Lifetime) (τ₀ τ : BC.Ty)
    (v? : Option Value) :
    (Value.deadShrBorrow α τ₀ τ v?).eraseCyclicSets =
      .deadShrBorrow α τ₀ τ (v?.map Value.eraseCyclicSets) := by
  cases v? with
  | none => rfl
  | some => rfl

/-- Erasing the stored cyclic sets commutes with reading along a path. -/
theorem Read.eraseCyclicSets {v r : Value} {P : PathElems} (h : Read v P r) :
    Read v.eraseCyclicSets P r.eraseCyclicSets := by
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
        (by simp [Values.eraseCyclicSets_eq_map, hl]) hp ih
  | fieldAdt hv hl hp _ ih =>
      subst hv
      exact .fieldAdt rfl
        (by simp [Values.eraseCyclicSets_eq_map, hl]) hp ih
  | fieldVariants hv hl hp _ ih =>
      subst hv
      exact .fieldVariants rfl
        (by simp [Values.eraseCyclicSets_eq_map, hl]) hp ih
  | ifThenElse hv hp _ ih =>
      subst hv; exact .ifThenElse rfl hp ih

/-- Erasing the stored cyclic sets commutes with writing along a path. -/
theorem Write.eraseCyclicSets {v n o : Value} {P : PathElems} (h : Write v P n o) :
    Write v.eraseCyclicSets P n.eraseCyclicSets
      o.eraseCyclicSets := by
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
        (by simp [Values.eraseCyclicSets_eq_map, hl]) hp
        (by simp [Value.eraseCyclicSets, Values.eraseCyclicSets_eq_map,
          List.map_set]) ih
  | fieldAdt hv hl hp ho _ ih =>
      subst hv ho
      exact .fieldAdt rfl
        (by simp [Values.eraseCyclicSets_eq_map, hl]) hp
        (by simp [Value.eraseCyclicSets, Values.eraseCyclicSets_eq_map,
          List.map_set]) ih
  | fieldVariants hv hl hp ho _ ih =>
      subst hv ho
      exact .fieldVariants rfl
        (by simp [Values.eraseCyclicSets_eq_map, hl]) hp
        (by simp [Value.eraseCyclicSets, Values.eraseCyclicSets_eq_map,
          List.map_set]) ih
  | ifThenElse hv hp ho _ ih =>
      subst hv ho
      exact .ifThenElse rfl hp
        rfl ih

section Expand
variable (s : SymbolicId) (b : Bool)

mutual
/-- Erasing the stored cyclic sets commutes with conditional simplification. -/
theorem Value.eraseCyclicSets_expand :
    ∀ v : Value, (v.expandFn s b).eraseCyclicSets =
      v.eraseCyclicSets.expandFn s b
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none
  | .bot none _ | .fnPtr .. => by simp only [Value.expandFn, Value.eraseCyclicSets]
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .var _ v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .tuple vs => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Values.eraseCyclicSets_expand vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .fakeMutLoan _ v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .shrLoan _ _ _ v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .box v => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Values.eraseCyclicSets_expand vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Values.eraseCyclicSets_expand vs]
  | .bot (some v) _ => by
      simp only [Value.expandFn, Value.eraseCyclicSets, Value.eraseCyclicSets_expand v]
  | .ifThenElse s' _ v _ _ => by
      by_cases h : s = s'
      · subst h
        simp only [Value.expandFn, Value.eraseCyclicSets, ↓reduceIte,
          Value.eraseCyclicSets_expand v]
      · simp only [Value.expandFn, Value.eraseCyclicSets, h, ↓reduceIte,
          Value.eraseCyclicSets_expand v]

theorem Values.eraseCyclicSets_expand :
    ∀ vs : List Value, Values.eraseCyclicSets (vs.map (Value.expandFn s b)) =
      (Values.eraseCyclicSets vs).map (Value.expandFn s b)
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.eraseCyclicSets, Value.eraseCyclicSets_expand v,
        Values.eraseCyclicSets_expand vs]
end

end Expand

mutual
/-- Erasing the stored cyclic sets only replaces lifetimes by `none`, so it
    keeps all lifetimes valid. -/
theorem Value.AllValidLifetimes.eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.eraseCyclicSets.AllValidLifetimes Γ
  | .lit .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.eraseCyclicSets (v := c) h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h => h
  | .cyclicResBorrow .., h =>
      ⟨h.1, h.2.1, fun _ hγ => by simp at hγ, h.2.2.2⟩
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.eraseCyclicSets (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, fun _ hγ => by simp at hγ,
        Value.AllValidLifetimes.eraseCyclicSets (v := c) h.2.2.2.1, h.2.2.2.2⟩
  | .var _ w, h => Value.AllValidLifetimes.eraseCyclicSets (v := w) h
  | .tuple vs, h => Values.AllValidLifetimes.eraseCyclicSets (Γ := Γ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.AllValidLifetimes.eraseCyclicSets (v := c) h.2.2.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimes.eraseCyclicSets (v := c) h.2.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Value.AllValidLifetimes.eraseCyclicSets (v := w) h.2.2.2.2.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h => ⟨h.1, fun _ hγ => by simp at hγ, h.2.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h =>
      ⟨h.1, fun _ hγ => by simp at hγ, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        Value.AllValidLifetimes.eraseCyclicSets (v := w) h.2.2.2.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.eraseCyclicSets (v := w) h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h => ⟨h.1, Value.AllValidLifetimes.eraseCyclicSets (v := w) h.2⟩
  | .shrLoan _ _ _ w, h => ⟨h.1, Value.AllValidLifetimes.eraseCyclicSets (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some w), h =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimes.eraseCyclicSets (v := w) h.2.2.2⟩
  | .box w, h => Value.AllValidLifetimes.eraseCyclicSets (v := w) h
  | .adt _ _ _ αs _ vs _ _ _, h => by
      cases αs with
      | none => exact ⟨h.1, Values.AllValidLifetimes.eraseCyclicSets (Γ := Γ) (vs := vs) h.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            Values.AllValidLifetimes.eraseCyclicSets (Γ := Γ) (vs := vs) h.2.2.2.2⟩
  | .variants _ _ _ vs _, h =>
      ⟨Values.AllValidLifetimes.eraseCyclicSets (Γ := Γ) (vs := vs) h.1, h.2⟩
  | .bot none _, h | .fnPtr .., h => h
  | .bot (some w) _, h => Value.AllValidLifetimes.eraseCyclicSets (v := w) h
  | .ifThenElse _ _ w _ _, h => ⟨Value.AllValidLifetimes.eraseCyclicSets (v := w) h.1, h.2⟩

theorem Values.AllValidLifetimes.eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (Values.eraseCyclicSets vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimes.eraseCyclicSets (v := v) h.1,
        Values.AllValidLifetimes.eraseCyclicSets (vs := vs) h.2⟩
end


/-- Erasing the stored cyclic sets is invisible to BC: the stored sets are
    dropped by `Value.toBC` anyway. -/
theorem Value.toBC_eraseCyclicSets (v : Value) :
    v.eraseCyclicSets.toBC = v.toBC := by
  match v with
  | .tuple vs =>
      simp only [Value.eraseCyclicSets, Value.toBC,
        Values.eraseCyclicSets_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro w hw
      exact Value.toBC_eraseCyclicSets w
  | .adt T n true αs τs vs _ _ _ =>
      simp only [Value.eraseCyclicSets, Value.toBC,
        Values.eraseCyclicSets_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro w hw
      exact Value.toBC_eraseCyclicSets w
  | .adt _ _ false none _ _ _ _ _ | .adt _ _ false (some (_, _)) _ _ _ _ _ =>
      simp only [Value.eraseCyclicSets, Value.toBC]
  | .variants T n τs vs V =>
      simp only [Value.eraseCyclicSets, Value.toBC,
        Values.eraseCyclicSets_eq_map, List.map_map]
      congr 3
      apply List.map_congr_left
      intro w hw
      exact Value.toBC_eraseCyclicSets w
  | .mutBorrow _ _ _ _ _ c =>
      simp only [Value.eraseCyclicSets, Value.toBC, Value.toBC_eraseCyclicSets c]
  | .pinnedMutBorrow _ _ _ _ _ _ c =>
      simp only [Value.eraseCyclicSets, Value.toBC]
  | .fakeMutLoan _ c =>
      simp only [Value.eraseCyclicSets, Value.toBC, Value.toBC_eraseCyclicSets c]
  | .shrLoan true _ _ c | .shrLoan false _ _ c =>
      simp only [Value.eraseCyclicSets, Value.toBC, Value.toBC_eraseCyclicSets c]
  | .resLoan true _ _ _ _ c _ _ _ _ _ =>
      simp only [Value.eraseCyclicSets, Value.toBC, Value.toBC_eraseCyclicSets c]
  | .resLoan false _ _ _ _ _ true _ _ _ _ | .resLoan false _ _ _ _ _ false _ _ _ _ =>
      simp only [Value.eraseCyclicSets, Value.toBC]
  | .box c =>
      simp only [Value.eraseCyclicSets, Value.toBC, Value.toBC_eraseCyclicSets c]
  | .ifThenElse _ _ c _ _ =>
      simp only [Value.eraseCyclicSets, Value.toBC, Value.toBC_eraseCyclicSets c]
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _)
  | .cyclicMutLoan true .. | .cyclicMutLoan false ..
  | .cyclicMutBorrow .. | .virtualMutLoan .. | .shrBorrow .. | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _)
  | .resBorrow .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .activatedResLoan .. | .cyclicResLoan true ..
  | .cyclicResLoan false .. | .bot none _ | .bot (some _) _ | .fnPtr .. =>
      simp only [Value.eraseCyclicSets, Value.toBC]
termination_by sizeOf v
decreasing_by
  all_goals
    first
    | (simp_wf; have := List.sizeOf_lt_of_mem hw; omega)
    | (simp_wf; omega)
    | simp_wf

/-- Compatibility with a BC type only sees the BC view. -/
theorem CompatType.eraseCyclicSets {D : BC.DeclCtx} {v : Value} {τ : BC.Ty}
    (h : CompatType D v τ) : CompatType D v.eraseCyclicSets τ := by
  unfold CompatType
  rw [Value.toBC_eraseCyclicSets]
  exact h

mutual
/-- Erasing the stored cyclic sets preserves weak well-formedness. -/
theorem Value.WeakWellFormed.eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {v : Value}, v.WeakWellFormed D Δ →
      v.eraseCyclicSets.WeakWellFormed D Δ
  | .lit .., h | .mutLoan .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .cyclicMutLoan .., h | .shrBorrow .., h | .deadShrBorrow _ _ _ none, h
  | .resBorrow .., h | .cyclicResBorrow .., h | .bot none _, h | .fnPtr .., h => h
  | .deadMutBorrow _ _ _ _ _ (some w), h =>
      let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      ⟨h1, h2, h3, h4, h5, h6, h7, h8.eraseCyclicSets,
        Value.WeakWellFormed.eraseCyclicSets (v := w) h9⟩
  | .deadShrBorrow _ _ _ (some w), h =>
      let ⟨h1, h2, h3, h4, h5⟩ := h
      ⟨h1, h2, h3, h4.eraseCyclicSets, Value.WeakWellFormed.eraseCyclicSets (v := w) h5⟩
  | .var _ w, h =>
      let ⟨τ, h1, h2, h3, h4⟩ := h
      ⟨τ, h1, h2, h3.eraseCyclicSets, Value.WeakWellFormed.eraseCyclicSets (v := w) h4⟩
  | .tuple vs, h => Values.WeakWellFormed.eraseCyclicSets (vs := vs) h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1.eraseCyclicSets, Value.WeakWellFormed.eraseCyclicSets (v := c) h.2.1, h.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1.eraseCyclicSets, Value.WeakWellFormed.eraseCyclicSets (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1.eraseCyclicSets, Value.WeakWellFormed.eraseCyclicSets (v := c) h.2.2.1, h.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨Value.WeakWellFormed.eraseCyclicSets (v := w) h.1, h.2.1.eraseCyclicSets, h.2.2⟩
  | .fakeMutLoan _ w, h => Value.WeakWellFormed.eraseCyclicSets (v := w) h
  | .shrLoan _ _ _ w, h => Value.WeakWellFormed.eraseCyclicSets (v := w) h
  | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, Value.WeakWellFormed.eraseCyclicSets (v := c) h.2.1, h.2.2.eraseCyclicSets⟩
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨Value.WeakWellFormed.eraseCyclicSets (v := c) h.1, h.2.1.eraseCyclicSets, h.2.2⟩
  | .activatedResLoan _ _ _ _ _ c, h =>
      ⟨h.1, Value.WeakWellFormed.eraseCyclicSets (v := c) h.2.1, h.2.2.eraseCyclicSets⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, h =>
      ⟨Value.WeakWellFormed.eraseCyclicSets (v := c) h.1, h.2⟩
  | .box w, h => Value.WeakWellFormed.eraseCyclicSets (v := w) h
  | .bot (some w) _, h =>
      ⟨h.1.eraseCyclicSets, Value.WeakWellFormed.eraseCyclicSets (v := w) h.2.1, h.2.2⟩
  | .ifThenElse _ _ w _ _, h =>
      ⟨Value.WeakWellFormed.eraseCyclicSets (v := w) h.1, h.2.1, h.2.2.1.eraseCyclicSets,
        h.2.2.2⟩
  | .adt _ _ _ _ _ vs _ _ _, h => by
      obtain ⟨⟨T_d, hd, hc, hαs, hτs, hn, hcons, hfields⟩, hvs, hτ⟩ := h
      refine ⟨⟨T_d, hd, hc, hαs, hτs, hn, hcons, ?_⟩,
        Values.WeakWellFormed.eraseCyclicSets (vs := vs) hvs, hτ⟩
      intro αs' τf hτf
      obtain ⟨hlen, hk⟩ := hfields τf hτf
      rw [Values.eraseCyclicSets_eq_map]
      refine ⟨by simpa only [List.length_map] using hlen, fun k hk₁ hk₂ => ?_⟩
      rw [List.getElem_map]
      exact (hk k (by simpa only [List.length_map] using hk₁) hk₂).eraseCyclicSets
  | .variants _ _ _ vs _, h => by
      obtain ⟨hn, ⟨T_d, hd, hlt, hV, hfields⟩, hvs⟩ := h
      refine ⟨hn, ⟨T_d, hd, hlt, hV, ?_⟩, Values.WeakWellFormed.eraseCyclicSets (vs := vs) hvs⟩
      intro τf hτf
      obtain ⟨hlen, hk⟩ := hfields τf hτf
      rw [Values.eraseCyclicSets_eq_map]
      refine ⟨by simpa only [List.length_map] using hlen, fun k hk₁ hk₂ => ?_⟩
      rw [List.getElem_map]
      exact (hk k (by simpa only [List.length_map] using hk₁) hk₂).eraseCyclicSets

theorem Values.WeakWellFormed.eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {vs : List Value}, Values.WeakWellFormed D Δ vs →
      Values.WeakWellFormed D Δ (Values.eraseCyclicSets vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.WeakWellFormed.eraseCyclicSets (v := v) h.1,
        Values.WeakWellFormed.eraseCyclicSets (vs := vs) h.2⟩
end

/-- Erasing the stored cyclic sets commutes with selecting a child. -/
theorem Value.childAt_eraseCyclicSets (v : Value) (e : PathElem) :
    v.eraseCyclicSets.childAt e =
      (v.childAt e).map Value.eraseCyclicSets := by
  match v with
  | .tuple vs =>
      cases e with
      | field i =>
          simp only [Value.eraseCyclicSets, Value.childAt,
            Values.eraseCyclicSets_eq_map, List.getElem?_map]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.eraseCyclicSets, Value.childAt, Option.map_none]
  | .adt T n cons αs τs vs _ _ _ =>
      cases e with
      | field i =>
          simp only [Value.eraseCyclicSets, Value.childAt,
            Values.eraseCyclicSets_eq_map, List.getElem?_map]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.eraseCyclicSets, Value.childAt, Option.map_none]
  | .variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.eraseCyclicSets, Value.childAt,
            Values.eraseCyclicSets_eq_map, List.getElem?_map]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.eraseCyclicSets, Value.childAt, Option.map_none]
  | .lit .. | .var .. | .mutLoan .. | .mutBorrow .. | .pinnedMutBorrow .. | .cyclicMutLoan .. | .cyclicMutBorrow ..
  | .virtualMutLoan .. | .fakeMutLoan .. | .shrLoan .. | .shrBorrow .. | .resBorrow ..
  | .activatedResBorrow .. | .cyclicResBorrow .. | .resLoan .. | .activatedResLoan ..
  | .cyclicResLoan .. | .box .. | .ifThenElse .. | .deadMutBorrow _ _ _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _)
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _)
  | .bot none _ | .bot (some _) _ | .fnPtr .. =>
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
          simp only [Value.eraseCyclicSets, Value.childAt, Option.map_none,
            Option.map_some]

/-- Converse of `Read.eraseCyclicSets`: every read in the erased value is the
    erasure of a read along the same path in the original value. -/
theorem Read.of_eraseCyclicSets {v r : Value} {P : PathElems}
    (h : Read v.eraseCyclicSets P r) :
    ∃ r', Read v P r' ∧ r = r'.eraseCyclicSets := by
  induction P generalizing v with
  | nil => exact ⟨v, .base rfl rfl, Read.det h (.base rfl rfl)⟩
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      rw [Value.childAt_eraseCyclicSets] at hc
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨r', hr', rfl⟩ := ih hr
      exact ⟨r', Read.cons_iff.mpr ⟨c', hc', hr'⟩, rfl⟩

/-- Only a cyclic mutable loan erases to a cyclic mutable loan. -/
theorem Value.eq_cyclicMutLoan_of_eraseCyclicSets {v : Value} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.eraseCyclicSets = .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    ∃ Α', v = .cyclicMutLoan vis ℓ Α' α τ_f τs := by
  match v, h with
  | .cyclicMutLoan _ _ Α' _ _ _, h =>
      simp only [Value.eraseCyclicSets, Value.cyclicMutLoan.injEq] at h
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := h
      exact ⟨Α', rfl⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .variants .., h | .deadMutBorrow _ _ _ _ _ none, h
      | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h | .fnPtr .., h =>
      simp only [Value.eraseCyclicSets, reduceCtorEq] at h

/-- Only a cyclic mutable borrow erases to a cyclic mutable borrow. -/
theorem Value.eq_cyclicMutBorrow_of_eraseCyclicSets {v : Value} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {w : Value}
    (h : v.eraseCyclicSets = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w) :
    ∃ Α' w', v = .cyclicMutBorrow ℓ Α' β τ_p_0 τ_p τ_c_0 τ_c w' := by
  match v, h with
  | .cyclicMutBorrow _ Α' _ _ _ _ _ w', h =>
      simp only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq] at h
      obtain ⟨rfl, -, rfl, rfl, rfl, rfl, rfl, -⟩ := h
      exact ⟨Α', w', rfl⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .variants .., h | .deadMutBorrow _ _ _ _ _ none, h
      | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h | .fnPtr .., h =>
      simp only [Value.eraseCyclicSets, reduceCtorEq] at h

/-- Only a cyclic reserved borrow erases to a cyclic reserved borrow. -/
theorem Value.eq_cyclicResBorrow_of_eraseCyclicSets {v : Value} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty}
    {τs : List BC.Ty}
    (h : v.eraseCyclicSets = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :
    ∃ Α', v = .cyclicResBorrow ℓ Α' β₀ β τ_f_0 τ_f τ_p τs := by
  match v, h with
  | .cyclicResBorrow _ Α' _ _ _ _ _ _, h =>
      simp only [Value.eraseCyclicSets, Value.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, -, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨Α', rfl⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .variants .., h | .deadMutBorrow _ _ _ _ _ none, h
      | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h | .fnPtr .., h =>
      simp only [Value.eraseCyclicSets, reduceCtorEq] at h

/-- Only a cyclic reserved loan erases to a cyclic reserved loan. -/
theorem Value.eq_cyclicResLoan_of_eraseCyclicSets {v : Value} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {w : Value}
    (h : v.eraseCyclicSets = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w) :
    ∃ Α' w', v = .cyclicResLoan vis ℓ Α' β₀ β τ_f τs w' := by
  match v, h with
  | .cyclicResLoan _ _ Α' _ _ _ _ w', h =>
      simp only [Value.eraseCyclicSets, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, rfl, -⟩ := h
      exact ⟨Α', w', rfl⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .variants .., h | .deadMutBorrow _ _ _ _ _ none, h
      | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h | .fnPtr .., h =>
      simp only [Value.eraseCyclicSets, reduceCtorEq] at h


end BorrowCheck.LLBCA

end
