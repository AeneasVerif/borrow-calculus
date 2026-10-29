module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutMap

@[expose] public section

/-! # The simulation invariant along a layout map

`L_φ` (`Value.layoutMap`, `LayoutMap.lean`) renames the lifetimes of the layout annotations
only. It keeps the constructors, the loan and borrow identifiers, the lifetimes outside the
layout annotations, the hidden and retained lists and the reads of an environment, so the
structural conjuncts of the simulation invariant transfer read by read. -/

namespace BorrowCheck.LLBCA

local notation "BCL" => BCValue.layoutMap

/-! ### Hidden lifetimes -/

private theorem foldl_union_congr (f g : Value → Finset Lifetime) :
    ∀ (vs : List Value) (acc : Finset Lifetime), (∀ w ∈ vs, f w = g w) →
      vs.foldl (fun a w => a ∪ f w) acc = vs.foldl (fun a w => a ∪ g w) acc
  | [], _, _ => rfl
  | w :: ws, acc, h => by
    simp only [List.foldl_cons]
    rw [h w List.mem_cons_self]
    exact foldl_union_congr f g ws _ (fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem foldl_add_congr (f g : Value → Multiset Lifetime) :
    ∀ (vs : List Value) (acc : Multiset Lifetime), (∀ w ∈ vs, f w = g w) →
      vs.foldl (fun a w => a + f w) acc = vs.foldl (fun a w => a + g w) acc
  | [], _, _ => rfl
  | w :: ws, acc, h => by
    simp only [List.foldl_cons]
    rw [h w List.mem_cons_self]
    exact foldl_add_congr f g ws _ (fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem foldl_union_congr' {β : Type} [DecidableEq β] (f g : Value → Finset β) :
    ∀ (vs : List Value) (acc : Finset β), (∀ w ∈ vs, f w = g w) →
      vs.foldl (fun a w => a ∪ f w) acc = vs.foldl (fun a w => a ∪ g w) acc
  | [], _, _ => rfl
  | w :: ws, acc, h => by
    simp only [List.foldl_cons]
    rw [h w List.mem_cons_self]
    exact foldl_union_congr' f g ws _ (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem Value.hiddenAdt_layoutMap (φ : Lifetime → Lifetime) :
    ∀ v : Value, (v.layoutMap φ).hiddenAdt = v.hiddenAdt
  | .lit _ _ => by simp [Value.layoutMap, Value.hiddenAdt]
  | .var _ v => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .tuple vs => by
    simp only [Value.layoutMap, Value.hiddenAdt, List.foldl_map]
    exact foldl_union_congr _ _ vs ∅ (fun w hw => Value.hiddenAdt_layoutMap φ w)
  | .mutLoan .. => by simp [Value.layoutMap, Value.hiddenAdt]
  | .mutBorrow _ _ _ _ _ v => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .deadMutBorrow .. => by simp [Value.layoutMap, Value.hiddenAdt]
  | .cyclicMutLoan .. => by simp [Value.layoutMap, Value.hiddenAdt]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .virtualMutLoan _ _ v _ _ => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .fakeMutLoan _ v => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .shrLoan _ _ _ v => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .shrBorrow .. => by simp [Value.layoutMap, Value.hiddenAdt]
  | .deadShrBorrow .. => by simp [Value.layoutMap, Value.hiddenAdt]
  | .resBorrow .. => by simp [Value.layoutMap, Value.hiddenAdt]
  | .activatedResBorrow _ _ _ _ v => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .cyclicResBorrow .. => by simp [Value.layoutMap, Value.hiddenAdt]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .activatedResLoan _ _ _ _ _ v _ => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .box v => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .adt _ _ _ _ _ vs _ => by
    simp only [Value.layoutMap, Value.hiddenAdt, List.foldl_map]
    rw [foldl_union_congr _ _ vs ∅ (fun w hw => Value.hiddenAdt_layoutMap φ w)]
  | .bot none _ => by simp [Value.layoutMap, Value.hiddenAdt]
  | .bot (some v) _ => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .fnPtr .. => by simp [Value.layoutMap, Value.hiddenAdt]
  | .ifThenElse _ _ v _ _ => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
  | .ghost v _ => by
    simp only [Value.layoutMap, Value.hiddenAdt]
    exact Value.hiddenAdt_layoutMap φ v
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hw; omega)

theorem Value.retained_layoutMap (φ : Lifetime → Lifetime) :
    ∀ v : Value, (v.layoutMap φ).retained = v.retained
  | .lit _ _ => by simp [Value.layoutMap, Value.retained]
  | .var _ v => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .tuple vs => by
    simp only [Value.layoutMap, Value.retained, List.foldl_map]
    exact foldl_add_congr _ _ vs 0 (fun w hw => Value.retained_layoutMap φ w)
  | .mutLoan .. => by simp [Value.layoutMap, Value.retained]
  | .mutBorrow _ _ _ _ _ v => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .deadMutBorrow .. => by simp [Value.layoutMap, Value.retained]
  | .cyclicMutLoan .. => by simp [Value.layoutMap, Value.retained]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .virtualMutLoan _ _ v _ _ => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .fakeMutLoan _ v => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .shrLoan _ _ _ v => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .shrBorrow .. => by simp [Value.layoutMap, Value.retained]
  | .deadShrBorrow .. => by simp [Value.layoutMap, Value.retained]
  | .resBorrow .. => by simp [Value.layoutMap, Value.retained]
  | .activatedResBorrow _ _ _ _ v => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .cyclicResBorrow .. => by simp [Value.layoutMap, Value.retained]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .activatedResLoan _ _ _ _ _ v _ => by
    simp only [Value.layoutMap, Value.retained]
    rw [Value.retained_layoutMap φ v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .box v => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .adt _ _ _ _ _ vs _ => by
    simp only [Value.layoutMap, Value.retained, List.foldl_map]
    exact foldl_add_congr _ _ vs 0 (fun w hw => Value.retained_layoutMap φ w)
  | .bot none _ => by simp [Value.layoutMap, Value.retained]
  | .bot (some v) _ => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .fnPtr .. => by simp [Value.layoutMap, Value.retained]
  | .ifThenElse _ _ v _ _ => by
    simp only [Value.layoutMap, Value.retained]
    exact Value.retained_layoutMap φ v
  | .ghost v _ => by
    simp only [Value.layoutMap, Value.retained]
    rw [Value.retained_layoutMap φ v]
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hw; omega)

theorem Value.hiddenOf_layoutMap (φ : Lifetime → Lifetime) (v : Value) :
    (v.layoutMap φ).hiddenOf = v.hiddenOf := by
  simp only [Value.hiddenOf, Value.hiddenAdt_layoutMap, Value.retained_layoutMap]

theorem Env.hiddenOf_layoutMap (φ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.layoutMap φ).hiddenOf = Ω.hiddenOf := by
  unfold Env.hiddenOf
  rw [Env.bindings_layoutMap, List.foldl_map]
  simp only [Value.hiddenOf_layoutMap]

/-! ### Inversion of `L_φ` at a known head -/

theorem Value.layoutMap_eq_adt {φ : Lifetime → Lifetime} {v : Value} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime}
    (h : v.layoutMap φ = .adt T n cons αs? τs vs ηs) :
    ∃ τs₀ vs₀, v = .adt T n cons αs? τs₀ vs₀ ηs ∧ vs = vs₀.map (Value.layoutMap φ) := by
  cases v with
  | adt T' n' cons' αs' τs' vs' ηs' =>
      simp only [Value.layoutMap, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl⟩ := h
      exact ⟨τs', vs', rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

theorem Value.layoutMap_eq_mutBorrow {φ : Lifetime → Lifetime} {v : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : v.layoutMap φ = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) :
    ∃ τ_p_0' τ_p' v_c', v = .mutBorrow ℓ α₀ α τ_p_0' τ_p' v_c' ∧ v_c = v_c'.layoutMap φ := by
  cases v with
  | mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v_c' =>
      simp only [Value.layoutMap, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, rfl⟩ := h
      exact ⟨τ_p_0', τ_p', v_c', rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

theorem Value.layoutMap_eq_resLoan {φ : Lifetime → Lifetime} {v : Value} {res : Bool}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.layoutMap φ = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :
    ∃ τ_p' v_c' τ_f' τs', v = .resLoan res ℓ α₀ α τ_p' v_c' vis β₀ β τ_f' τs' ∧
      v_c = v_c'.layoutMap φ := by
  cases v with
  | resLoan res' ℓ' α₀' α' τ_p' v_c' vis' β₀' β' τ_f' τs' =>
      simp only [Value.layoutMap, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, -, -⟩ := h
      exact ⟨τ_p', v_c', τ_f', τs', rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

theorem Value.layoutMap_eq_shrBorrow {φ : Lifetime → Lifetime} {v : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (h : v.layoutMap φ = .shrBorrow ℓ α₀ τ₀ α τ) :
    ∃ τ₀' τ', v = .shrBorrow ℓ α₀ τ₀' α τ' ∧ τ₀ = BCL φ τ₀' ∧ τ = BCL φ τ' := by
  cases v with
  | shrBorrow ℓ' α₀' τ₀' α' τ' =>
      simp only [Value.layoutMap, Value.shrBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ₀', τ', rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

theorem Value.layoutMap_eq_shrLoan {φ : Lifetime → Lifetime} {v : Value} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    (h : v.layoutMap φ = .shrLoan vis ℓ α w) :
    ∃ w', v = .shrLoan vis ℓ α w' ∧ w = w'.layoutMap φ := by
  cases v with
  | shrLoan vis' ℓ' α' w' =>
      simp only [Value.layoutMap, Value.shrLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨w', rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

theorem Value.layoutMap_eq_cyclicMutLoan {φ : Lifetime → Lifetime} {v : Value} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.layoutMap φ = .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    ∃ τ_f' τs', v = .cyclicMutLoan vis ℓ Α_c α τ_f' τs' ∧ τ_f = BCL φ τ_f' ∧
      τs = τs'.map (BCL φ) := by
  cases v with
  | cyclicMutLoan vis' ℓ' Α' α' τ_f' τs' =>
      simp only [Value.layoutMap, Value.cyclicMutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_f', τs', rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

theorem Value.layoutMap_eq_cyclicMutBorrow {φ : Lifetime → Lifetime} {v : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    {v_c : Value}
    (h : v.layoutMap φ = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) :
    ∃ τ_p_0' τ_p' τ_c_0' τ_c' v_c',
      v = .cyclicMutBorrow ℓ Α_c β τ_p_0' τ_p' τ_c_0' τ_c' v_c' ∧
      τ_p_0 = BCL φ τ_p_0' ∧ τ_p = BCL φ τ_p' ∧ τ_c_0 = BCL φ τ_c_0' ∧ τ_c = BCL φ τ_c' ∧
      v_c = v_c'.layoutMap φ := by
  cases v with
  | cyclicMutBorrow ℓ' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c' =>
      simp only [Value.layoutMap, Value.cyclicMutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_p_0', τ_p', τ_c_0', τ_c', v_c', rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

theorem Value.layoutMap_eq_cyclicResLoan {φ : Lifetime → Lifetime} {v : Value} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (h : v.layoutMap φ = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) :
    ∃ τ_f' τs' v_c', v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f' τs' v_c' ∧
      τ_f = BCL φ τ_f' ∧ τs = τs'.map (BCL φ) ∧ v_c = v_c'.layoutMap φ := by
  cases v with
  | cyclicResLoan vis' ℓ' Α' β₀' β' τ_f' τs' v_c' =>
      simp only [Value.layoutMap, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_f', τs', v_c', rfl, rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

theorem Value.layoutMap_eq_cyclicResBorrow {φ : Lifetime → Lifetime} {v : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
    (h : v.layoutMap φ = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :
    ∃ τ_f_0' τ_f' τ_p' τs', v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0' τ_f' τ_p' τs' ∧
      τ_f_0 = BCL φ τ_f_0' ∧ τ_f = BCL φ τ_f' ∧ τ_p = BCL φ τ_p' ∧ τs = τs'.map (BCL φ) := by
  cases v with
  | cyclicResBorrow ℓ' Α' β₀' β' τ_f_0' τ_f' τ_p' τs' =>
      simp only [Value.layoutMap, Value.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_f_0', τ_f', τ_p', τs', rfl, rfl, rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

/-! ### Shared hidden constraints -/

theorem Value.sharedHiddenConstraints_layoutMap (φ : Lifetime → Lifetime) (Γ : LftCtx) :
    ∀ (m : BC.ExtSubtypeMode) (v : Value),
      Value.sharedHiddenConstraints Γ m (v.layoutMap φ) = Value.sharedHiddenConstraints Γ m v := by
  have key : ∀ n, ∀ (v : Value), sizeOf v < n → ∀ (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ m (v.layoutMap φ) =
        Value.sharedHiddenConstraints Γ m v := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
        intro v hv m
        by_cases hm : m = .sharedStrict
        · subst hm
          simp [Value.sharedHiddenConstraints]
        have hfold : ∀ (m' : BC.ExtSubtypeMode) (vs : List Value), sizeOf vs < sizeOf v →
            (vs.map (Value.layoutMap φ)).foldl
                (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅ =
              vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅ := by
          intro m' vs hvs
          rw [List.foldl_map]
          refine foldl_union_congr' _ _ vs ∅ (fun w hw => ?_)
          have := List.sizeOf_lt_of_mem hw
          exact ih w (by omega) m'
        cases v with
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr =>
            simp [Value.layoutMap, Value.sharedHiddenConstraints]
        | bot v_b τ =>
            cases v_b with
            | none => simp [Value.layoutMap, Value.sharedHiddenConstraints]
            | some w =>
                have := ih w (by simp at hv; omega)
                simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | box w =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | virtualMutLoan α₀ α w τ_f τs =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | fakeMutLoan α w =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | shrLoan vis ℓ α w =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | activatedResBorrow α τ_p β τ_f w =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | ghost w ηs =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | ifThenElse s' b w τ_i_0 τ =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            have := ih w (by simp at hv; omega)
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, this]
        | tuple vs =>
            simp only [Value.layoutMap, Value.sharedHiddenConstraints, hfold m vs (by simp)]
        | adt T n cons αs? τs vs ηs =>
            match m, hm with
            | .sharedExists (some ρ), _ =>
                simp only [Value.layoutMap, Value.sharedHiddenConstraints,
                  hfold _ vs (by simp; omega)]
            | .sharedExists none, _ => simp [Value.layoutMap, Value.sharedHiddenConstraints]
            | .regular, _ => simp [Value.layoutMap, Value.sharedHiddenConstraints]
            | .fnptr, _ => simp [Value.layoutMap, Value.sharedHiddenConstraints]
  intro m v
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) m

/-! ### Borrow graph -/

private theorem Values.borrowGraph_transport {R : LoanId → LoanId → Prop}
    {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length),
      ws[i].zeroLoans = vs[i].zeroLoans ∧
        (vs[i].BorrowBound R → ws[i].BorrowBound R)) :
    Values.zeroLoans ws = Values.zeroLoans vs ∧
      (Values.BorrowBound R vs → Values.BorrowBound R ws) := by
  induction vs generalizing ws with
  | nil =>
      have heq : ws = [] := by simpa using hlen.symm
      subst ws
      exact ⟨rfl, id⟩
  | cons v vs ih =>
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          have hhead := h 0 (by simp)
          obtain ⟨htail, hbound⟩ := ih (by simpa using hlen)
            (fun i hi => h (i + 1) (by simp [hi]))
          exact ⟨congrArg₂ List.append hhead.1 htail,
            fun hb => ⟨hhead.2 hb.1, hbound hb.2⟩⟩


private theorem Values.borrowGraph_map {R : LoanId → LoanId → Prop}
    {vs : List Value} {f : Value → Value}
    (h : ∀ v ∈ vs, (f v).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (f v).BorrowBound R)) :
    Values.zeroLoans (vs.map f) = Values.zeroLoans vs ∧
      (Values.BorrowBound R vs → Values.BorrowBound R (vs.map f)) :=
  Values.borrowGraph_transport (by simp)
    (fun i hi => by simpa only [List.getElem_map] using h vs[i] (List.getElem_mem hi))

/-- `L_φ` does not change loan identifiers or the zero-distance graph. -/
theorem Value.layoutMap_borrowBound (φ : Lifetime → Lifetime) (v : Value)
    {R : LoanId → LoanId → Prop} :
    (v.layoutMap φ).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (v.layoutMap φ).BorrowBound R) := by
  apply Value.rec
    (motive_1 := fun v => (v.layoutMap φ).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (v.layoutMap φ).BorrowBound R))
    (motive_2 := fun vs => ∀ v ∈ vs, (v.layoutMap φ).zeroLoans = v.zeroLoans ∧
      (v.BorrowBound R → (v.layoutMap φ).BorrowBound R))
    (motive_3 := fun v? => ∀ v, v? = some v →
      (v.layoutMap φ).zeroLoans = v.zeroLoans ∧
        (v.BorrowBound R → (v.layoutMap φ).BorrowBound R))
    (t := v)
  case ifThenElse =>
    intros
    simp only [Value.layoutMap]
    assumption
  case resBorrow | cyclicResBorrow =>
    intros
    simp only [Value.layoutMap]
    exact ⟨rfl, id⟩
  case activatedResLoan | activatedResBorrow =>
    intros
    simp only [Value.layoutMap]
    assumption
  case resLoan =>
    intro res ℓ a₀ α p c vis b₀ β f ts ih
    simp only [Value.layoutMap, Value.zeroLoans, Value.BorrowBound]
    exact ⟨congrArg (List.cons _) ih.1, fun h => ⟨fun id hid => h.1 id (ih.1 ▸ hid), ih.2 h.2⟩⟩
  case cyclicResLoan =>
    intro vis ℓ Α_c b₀ β f ts c ih
    simp only [Value.layoutMap, Value.zeroLoans, Value.BorrowBound]
    exact ⟨congrArg (List.cons _) ih.1, fun h => ⟨fun id hid => h.1 id (ih.1 ▸ hid), ih.2 h.2⟩⟩
  case lit => intros; simp only [Value.layoutMap]; exact ⟨trivial, id⟩
  case fnPtr => intros; simp only [Value.layoutMap]; exact ⟨rfl, id⟩
  case mutLoan => intros; simp only [Value.layoutMap]; exact ⟨rfl, id⟩
  case cyclicMutLoan => intros; simp only [Value.layoutMap]; exact ⟨rfl, id⟩
  case shrBorrow => intros; simp only [Value.layoutMap]; exact ⟨rfl, id⟩
  case var => intros; simp only [Value.layoutMap]; assumption
  case virtualMutLoan => intros; simp only [Value.layoutMap]; assumption
  case fakeMutLoan => intros; simp only [Value.layoutMap]; assumption
  case shrLoan => intros; simp only [Value.layoutMap]; assumption
  case ghost => intros; simp only [Value.layoutMap]; assumption
  case box =>
    intro v ih
    simp only [Value.layoutMap]
    exact ⟨rfl, ih.2⟩
  case mutBorrow =>
    intro ℓ α₀ α τ_p_0 τ_p v ih
    simp only [Value.layoutMap]
    refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
    intro t ht
    rw [ih.1] at ht
    exact hb.1 t ht
  case cyclicMutBorrow =>
    intro ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v ih
    simp only [Value.layoutMap]
    refine ⟨rfl, fun hb => ⟨?_, ih.2 hb.2⟩⟩
    intro t ht
    rw [ih.1] at ht
    exact hb.1 t ht
  case deadMutBorrow =>
    intro α τ_p_0 τ_p τ_c_0 τ_c _
    simp only [Value.layoutMap]; exact ⟨rfl, id⟩
  case deadShrBorrow =>
    intro α τ₀ τ
    simp only [Value.layoutMap]; exact ⟨rfl, id⟩
  case bot =>
    intro v τ ih
    cases v with
    | none => simp only [Value.layoutMap]; exact ⟨rfl, id⟩
    | some v => simp only [Value.layoutMap]; exact ih v rfl
  case tuple =>
    intro vs ih
    simp only [Value.layoutMap]
    exact Values.borrowGraph_map ih
  case adt =>
    intro T n cons αs τs vs ηs ih
    simp only [Value.layoutMap]
    exact Values.borrowGraph_map ih
  case nil => simp
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw
  case none => simp
  case some =>
    intro v ih w heq
    cases heq
    exact ih

theorem Env.BorrowBound.layoutMap {R : LoanId → LoanId → Prop} {Ω : Env}
    (hb : Ω.BorrowBound R) (φ : Lifetime → Lifetime) : (Ω.layoutMap φ).BorrowBound R := by
  intro i v hlook
  rw [Env.lookup_layoutMap] at hlook
  obtain ⟨v₀, hlook₀, rfl⟩ := Option.map_eq_some_iff.mp hlook
  exact (v₀.layoutMap_borrowBound φ).2 (hb hlook₀)

theorem Env.BorrowDepAcyclic.layoutMap {Ω : Env} (h : Ω.BorrowDepAcyclic)
    (φ : Lifetime → Lifetime) : (Ω.layoutMap φ).BorrowDepAcyclic :=
  Env.BorrowBound.acyclic_of_origin (Env.BorrowBound.layoutMap (Env.borrowBound_self Ω) φ) h

/-! ### Outer shared loans and closed cycles -/

theorem OuterSharedLoans.layoutMap (φ : Lifetime → Lifetime) {Γ : LftCtx} {Ω : Env}
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {P : Projs}
    (h : OuterSharedLoans Γ Ω Α π v P Α' π') :
    OuterSharedLoans Γ (Ω.layoutMap φ) Α π (v.layoutMap φ) P Α' π' := by
  induction h with
  | base hP => exact .base hP
  | ifThenElse hv _ ih => subst hv; exact .ifThenElse (by simp only [Value.layoutMap]; exact rfl) ih
  | derefBox hv hP _ ih => subst hv; exact .derefBox (by simp only [Value.layoutMap]) hP ih
  | derefMutBorrow hv hP _ ih => subst hv; exact .derefMutBorrow (by simp only [Value.layoutMap]; exact rfl) hP ih
  | enterSharedLoan hv _ ih => subst hv; exact .enterSharedLoan (by simp only [Value.layoutMap]; exact rfl) ih
  | enterVirtualMutLoan hv _ ih => subst hv; exact .enterVirtualMutLoan (by simp only [Value.layoutMap]; exact rfl) ih
  | enterFakeMutLoan hv _ ih => subst hv; exact .enterFakeMutLoan (by simp only [Value.layoutMap]; exact rfl) ih
  | cyclicMutLoan hv hb _ ih =>
      subst hv
      exact .cyclicMutLoan (by simp only [Value.layoutMap]; exact rfl) (by simpa only [Value.layoutMap] using EnvRead.layoutMap φ hb) ih
  | cyclicResBorrow hv hP hl _ ih =>
      subst hv
      exact .cyclicResBorrow (by simp only [Value.layoutMap]; exact rfl) hP (by simpa only [Value.layoutMap] using EnvRead.layoutMap φ hl) ih
  | enterVirtualBottom hv _ ih => subst hv; exact .enterVirtualBottom (by simp only [Value.layoutMap]; exact rfl) ih
  | enterActivatedResBorrow hv _ ih => subst hv; exact .enterActivatedResBorrow (by simp only [Value.layoutMap]; exact rfl) ih
  | enterResLoan hv _ ih => subst hv; exact .enterResLoan (by simp only [Value.layoutMap]; exact rfl) ih
  | enterActivatedResLoan hv _ ih => subst hv; exact .enterActivatedResLoan (by simp only [Value.layoutMap]; exact rfl) ih
  | enterGhost hv _ ih => subst hv; exact .enterGhost (by simp only [Value.layoutMap]; exact rfl) ih
  | fieldTuple hv hget hP _ ih =>
      subst hv
      exact .fieldTuple (by simp only [Value.layoutMap]; exact rfl) (by simp [List.getElem?_map, hget]) hP ih
  | fieldAdt hv hget hP _ ih =>
      subst hv
      exact .fieldAdt (by simp only [Value.layoutMap]; exact rfl) (by simp [List.getElem?_map, hget]) hP ih

theorem Env.ClosedCycles.layoutMap (φ : Lifetime → Lifetime) {Ω : Env}
    (h : Env.ClosedCycles Ω) : Env.ClosedCycles (Ω.layoutMap φ) := by
  refine ⟨fun {π_l vis ℓ Α_c α τ_f τs} hl => ?_, fun {π_b ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs} hb => ?_⟩
  case refine_1 =>
    obtain ⟨w, hl₀, hw⟩ := EnvRead.layoutMap_inv φ hl
    obtain ⟨τ_f', τs', rfl, -, -⟩ := Value.layoutMap_eq_cyclicMutLoan hw
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := h.1 hl₀
    have hb' := EnvRead.layoutMap φ hb
    simp only [Value.layoutMap] at hb'
    exact ⟨π_b, β, _, _, _, _, _, hb', hpre⟩
  case refine_2 =>
    obtain ⟨w, hb₀, hw⟩ := EnvRead.layoutMap_inv φ hb
    obtain ⟨τ_b_0', τ_b', τ_p', τs'', rfl, -, -, -, -⟩ := Value.layoutMap_eq_cyclicResBorrow hw
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hpre⟩ := h.2 hb₀
    have hl' := EnvRead.layoutMap φ hl
    simp only [Value.layoutMap] at hl'
    exact ⟨π_l, vis, β, _, _, _, hl', hpre⟩

/-! ### The BC image -/

theorem latestFuture_layoutMap (φ : Lifetime → Lifetime) :
    ∀ (τ_f : BC.Value) (τs : List BC.Value),
      latestFuture (BCL φ τ_f) (τs.map (BCL φ)) = BCL φ (latestFuture τ_f τs)
  | _, [] => rfl
  | _, τ :: τs => by
    simp only [List.map_cons, latestFuture]
    exact latestFuture_layoutMap φ τ τs

theorem Value.toBC_layoutMap (φ : Lifetime → Lifetime) :
    ∀ v : Value, (v.layoutMap φ).toBC = BCL φ v.toBC
  | .lit none _ => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .lit (some (_, false)) _ => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .lit (some (_, true)) _ => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .var _ _ => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .tuple vs => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, List.map_map]
    congr 1
    exact List.map_congr_left fun w _ => Value.toBC_layoutMap φ w
  | .mutLoan true .. => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, latestFuture_layoutMap]
  | .mutLoan false .. => by
    simp only [Value.layoutMap, Value.toBC, latestFuture_layoutMap]
  | .mutBorrow _ _ _ _ _ v => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, Value.toBC_layoutMap φ v]
  | .deadMutBorrow .. => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .cyclicMutLoan true .. => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, latestFuture_layoutMap]
  | .cyclicMutLoan false .. => by
    simp only [Value.layoutMap, Value.toBC, latestFuture_layoutMap]
  | .cyclicMutBorrow .. => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .virtualMutLoan .. => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, latestFuture_layoutMap]
  | .fakeMutLoan _ v => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, Value.toBC_layoutMap φ v]
  | .shrLoan true _ _ v => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, Value.toBC_layoutMap φ v]
  | .shrLoan false _ _ v => by
    simp only [Value.layoutMap, Value.toBC, Value.toBC_layoutMap φ v]
  | .shrBorrow .. => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .deadShrBorrow .. => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .resBorrow true .. => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, latestFuture_layoutMap]
  | .resBorrow false .. => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, latestFuture_layoutMap]
  | .activatedResBorrow .. => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .cyclicResBorrow .. => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, latestFuture_layoutMap]
  | .resLoan true _ _ _ _ v _ _ _ _ _ => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, latestFuture_layoutMap,
      Value.toBC_layoutMap φ v]
  | .resLoan false _ _ _ _ _ true _ _ _ _ => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, latestFuture_layoutMap]
  | .resLoan false _ _ _ _ _ false _ _ _ _ => by
    simp only [Value.layoutMap, Value.toBC, latestFuture_layoutMap]
  | .activatedResLoan .. => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .ghost v _ => by simp only [Value.layoutMap, Value.toBC, Value.toBC_layoutMap φ v]
  | .cyclicResLoan true .. => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, latestFuture_layoutMap]
  | .cyclicResLoan false .. => by
    simp only [Value.layoutMap, Value.toBC, latestFuture_layoutMap]
  | .box v => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, Value.toBC_layoutMap φ v]
  | .adt _ _ true _ _ vs _ => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, if_true, List.map_map]
    congr 1
    exact List.map_congr_left fun w _ => Value.toBC_layoutMap φ w
  | .adt _ _ false (some _) _ _ _ => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, Bool.false_eq_true, if_false]
  | .adt _ _ false none _ _ _ => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, Bool.false_eq_true, if_false]
  | .bot none _ => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .bot (some _) _ => by simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap]
  | .fnPtr .. => by simp only [Value.layoutMap, Value.toBC]
  | .ifThenElse _ true v _ _ => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, if_true, Value.toBC_layoutMap φ v]
  | .ifThenElse _ false v _ _ => by
    simp only [Value.layoutMap, Value.toBC, BCValue.layoutMap, Bool.false_eq_true, if_false,
      Value.toBC_layoutMap φ v]

private theorem foldl_union_lifetimes_congr (f g : BC.Value → Finset Lifetime) :
    ∀ (τs : List BC.Value) (acc : Finset Lifetime), (∀ τ ∈ τs, f τ = g τ) →
      τs.foldl (fun a τ => a ∪ f τ) acc = τs.foldl (fun a τ => a ∪ g τ) acc
  | [], _, _ => rfl
  | τ :: τs, acc, h => by
    simp only [List.foldl_cons]
    rw [h τ List.mem_cons_self]
    exact foldl_union_lifetimes_congr f g τs _ (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- `L_φ` keeps the lifetimes outside the layout annotations. -/
theorem BCValue.lifetimes_layoutMap (φ : Lifetime → Lifetime) :
    ∀ τ : BC.Value, (BCL φ τ).lifetimes = τ.lifetimes
  | .lit _ => by simp only [BCValue.layoutMap]
  | .var _ => by simp only [BCValue.layoutMap]
  | .tuple τs => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, List.foldl_map]
    exact foldl_union_lifetimes_congr _ _ τs ∅ fun τ _ => BCValue.lifetimes_layoutMap φ τ
  | .mutBorrow _ τ_p τ_c => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, BCValue.lifetimes_layoutMap φ τ_p,
      BCValue.lifetimes_layoutMap φ τ_c]
  | .shrBorrow _ τ => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, BCValue.lifetimes_layoutMap φ τ]
  | .mutLoan _ τ => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, BCValue.lifetimes_layoutMap φ τ]
  | .shrLoan _ τ => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, BCValue.lifetimes_layoutMap φ τ]
  | .resBorrow _ τ_p _ τ_f => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, BCValue.lifetimes_layoutMap φ τ_p,
      BCValue.lifetimes_layoutMap φ τ_f]
  | .resLoan _ τ_p τ_c _ τ_f => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, BCValue.lifetimes_layoutMap φ τ_p,
      BCValue.lifetimes_layoutMap φ τ_c, BCValue.lifetimes_layoutMap φ τ_f]
  | .box τ => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, BCValue.lifetimes_layoutMap φ τ]
  | .adt _ _ τs => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, List.foldl_map]
    rw [foldl_union_lifetimes_congr _ _ τs ∅ fun τ _ => BCValue.lifetimes_layoutMap φ τ]
  | .cons _ _ _ υs => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, List.foldl_map]
    exact foldl_union_lifetimes_congr _ _ υs ∅ fun τ _ => BCValue.lifetimes_layoutMap φ τ
  | .bot _ => by simp only [BCValue.layoutMap, BC.Value.lifetimes]
  | .fnPtr _ _ τs τ => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, List.foldl_map,
      BCValue.lifetimes_layoutMap φ τ]
    rw [foldl_union_lifetimes_congr _ _ τs ∅ fun τ _ => BCValue.lifetimes_layoutMap φ τ]
  | .symbolic _ _ => by simp only [BCValue.layoutMap]
  | .ifThenElse _ τ₀ τ₁ => by
    simp only [BCValue.layoutMap, BC.Value.lifetimes, BCValue.lifetimes_layoutMap φ τ₀,
      BCValue.lifetimes_layoutMap φ τ₁]

end BorrowCheck.LLBCA

end
