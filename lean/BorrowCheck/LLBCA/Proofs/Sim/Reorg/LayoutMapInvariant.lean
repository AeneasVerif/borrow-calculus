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

theorem Value.layoutMap_eq_resBorrow {φ : Lifetime → Lifetime} {v : Value} {res : Bool}
    {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τ_s : List BC.Value}
    (h : v.layoutMap φ = .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) :
    ∃ τ'_p τ'_s τ'_f_0 τ'_f, v = .resBorrow res ℓ α₀ α τ'_p τ'_s β₀ β τ'_f_0 τ'_f := by
  cases v with
  | resBorrow res' ℓ' α₀' α' τ'_p τ'_s β₀' β' τ'_f_0 τ'_f =>
      simp only [Value.layoutMap, Value.resBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, rfl, -, -⟩ := h
      exact ⟨τ'_p, τ'_s, τ'_f_0, τ'_f, rfl⟩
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

/-! ### The structural conjuncts -/

private theorem HiddenPathConds.layoutMap {φ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    {«λ» : Lifetime} {v : Value} {P : PathElems} (h : HiddenPathConds Γ «λ» v P) :
    HiddenPathConds Γ «λ» (v.layoutMap φ) P := by
  obtain ⟨hmb, hrl⟩ := h
  refine ⟨fun P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hb => ?_,
    fun P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hb => ?_⟩
  case refine_1 =>
    obtain ⟨w₀, hb₀, hw₀⟩ := Read.layoutMap_inv φ P₁ hb
    obtain ⟨τ_p_0', τ_p', v_c', rfl, -⟩ := Value.layoutMap_eq_mutBorrow hw₀
    exact hmb P₁ P₂ ℓ' α₀ α τ_p_0' τ_p' v_c' hP hb₀
  case refine_2 =>
    obtain ⟨w₀, hb₀, hw₀⟩ := Read.layoutMap_inv φ P₁ hb
    obtain ⟨τ_p', v_c', τ_f', τs', rfl, -⟩ := Value.layoutMap_eq_resLoan hw₀
    exact hrl P₁ P₂ res ℓ' α₀ α τ_p' v_c' vis' β₀ β τ_f' τs' hP hb₀

/-- A logical read is mapped by `L_φ`. -/
theorem HiddenLogicalRead.layoutMap (φ : Lifetime → Lifetime) {Γ : BC.LftCtx} {Ω : Env}
    {«λ» : Lifetime} {a r : Value} (h : HiddenLogicalRead Γ Ω «λ» a r) :
    HiddenLogicalRead Γ (Ω.layoutMap φ) «λ» (a.layoutMap φ) (r.layoutMap φ) := by
  obtain ⟨x, hx, rfl⟩ := h.transport id (fun a a' => a' = a.layoutMap φ)
    (fun a a' => a' = a.layoutMap φ) (fun _ h => h)
    (fun {a a' r P} hR hread hP => by
      subst hR
      exact ⟨P, _, Read.layoutMap φ P hread, HiddenPathConds.layoutMap hP, rfl⟩)
    (fun {vis ℓ Α α τ_f τs w'} hR => by
      subst hR
      simp only [Value.layoutMap]
      exact ⟨_, _, _, _, _, rfl⟩)
    (fun {π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c} hb => by
      have h := EnvRead.layoutMap φ hb
      simp only [Value.layoutMap] at h
      exact ⟨π, _, _, _, _, _, _, _, h, rfl⟩)
    (fun {ℓ Α β₀ β τ_f_0 τ_f τ_p τs w'} hR => by
      subst hR
      simp only [Value.layoutMap]
      exact ⟨_, _, _, _, _, _, rfl⟩)
    (fun {π vis ℓ Α β₀ β τ_f τs v_c} hl => by
      have h := EnvRead.layoutMap φ hl
      simp only [Value.layoutMap] at h
      exact ⟨π, _, _, _, _, _, _, h, rfl⟩)
    rfl
  exact hx

/-- The positional bounds are mapped by `L_φ` (shared loans keep their lifetimes). -/
theorem Value.BoundAtLoan.layoutMap (φ : Lifetime → Lifetime) {Ω : Env}
    {U : List (Option Lifetime)} {l : Value} (h : Value.BoundAtLoan Ω U l) :
    Value.BoundAtLoan (Ω.layoutMap φ) U (l.layoutMap φ) := by
  obtain ⟨π_o, vis, ℓ, ρ_o, w, hr, hρo, hlog⟩ := h
  refine ⟨π_o, vis, ℓ, ρ_o, w.layoutMap φ, ?_, hρo, fun Γ ρ hρ => ?_⟩
  · simpa only [Value.layoutMap] using EnvRead.layoutMap φ hr
  · simpa only [Value.layoutMap] using (hlog Γ ρ hρ).layoutMap φ

/-- `ReadTy` on `L_φ(τ)` reads the image of a read of `τ`. -/
private theorem ReadTy.layoutMap_inv (φ : Lifetime → Lifetime) {v τ : BC.Value}
    {P : PathElems} (h : ReadTy v P τ) :
    ∀ {τ₀ : BC.Value}, v = BCL φ τ₀ → ∃ τ₀', ReadTy τ₀ P τ₀' ∧ BCL φ τ₀' = τ := by
  induction h with
  | base hp he =>
    intro τ₀ hτ₀
    subst he hτ₀
    exact ⟨τ₀, .base hp rfl, rfl⟩
  | derefBox hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | box t =>
      simp only [BCValue.layoutMap, BC.Value.box.injEq] at hv
      obtain ⟨τ₀', hr, he⟩ := ih hv.symm
      exact ⟨τ₀', .derefBox rfl hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | derefMutBorrow hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | mutBorrow a p c =>
      simp only [BCValue.layoutMap, BC.Value.mutBorrow.injEq] at hv
      obtain ⟨rfl, -, hc⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih hc.symm
      exact ⟨τ₀', .derefMutBorrow rfl hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | cycleMutBorrow hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | mutBorrow a p c =>
      simp only [BCValue.layoutMap, BC.Value.mutBorrow.injEq] at hv
      obtain ⟨rfl, -, hc⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih hc.symm
      exact ⟨τ₀', .cycleMutBorrow rfl hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | mutLoan hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | mutLoan a t =>
      simp only [BCValue.layoutMap, BC.Value.mutLoan.injEq] at hv
      obtain ⟨rfl, ht⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih ht.symm
      exact ⟨τ₀', .mutLoan rfl hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | derefShrBorrow hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | shrBorrow a t =>
      simp only [BCValue.layoutMap, BC.Value.shrBorrow.injEq] at hv
      obtain ⟨rfl, ht⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih ht.symm
      exact ⟨τ₀', .derefShrBorrow rfl hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | shrLoan hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | shrLoan a t =>
      simp only [BCValue.layoutMap, BC.Value.shrLoan.injEq] at hv
      obtain ⟨rfl, ht⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih ht.symm
      exact ⟨τ₀', .shrLoan rfl hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | resLoan hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | resLoan a p c b f =>
      simp only [BCValue.layoutMap, BC.Value.resLoan.injEq] at hv
      obtain ⟨rfl, -, hc, rfl, -⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih hc.symm
      exact ⟨τ₀', .resLoan rfl hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | fieldTuple hv hi hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | tuple ts =>
      simp only [BCValue.layoutMap, BC.Value.tuple.injEq] at hv
      subst hv
      rw [List.getElem?_map] at hi
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨τ₀', hr, he⟩ := ih rfl
      exact ⟨τ₀', .fieldTuple rfl ht hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | fieldCons hv hi hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | cons T n ts us =>
      simp only [BCValue.layoutMap, BC.Value.cons.injEq] at hv
      obtain ⟨rfl, rfl, -, hus⟩ := hv
      subst hus
      rw [List.getElem?_map] at hi
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨τ₀', hr, he⟩ := ih rfl
      exact ⟨τ₀', .fieldCons rfl hu hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | ifThenElseThen hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | ifThenElse s t₁ t₂ =>
      simp only [BCValue.layoutMap, BC.Value.ifThenElse.injEq] at hv
      obtain ⟨rfl, h₁, -⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih h₁.symm
      exact ⟨τ₀', .ifThenElseThen rfl hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv
  | ifThenElseElse hv hp _ ih =>
    intro τ₀ hτ₀
    rw [hτ₀] at hv
    cases τ₀ with
    | ifThenElse s t₁ t₂ =>
      simp only [BCValue.layoutMap, BC.Value.ifThenElse.injEq] at hv
      obtain ⟨rfl, -, h₂⟩ := hv
      obtain ⟨τ₀', hr, he⟩ := ih h₂.symm
      exact ⟨τ₀', .ifThenElseElse rfl hp hr, he⟩
    | _ => simp [BCValue.layoutMap] at hv

/-- The stored contents and views of `L_φ(Ω)` are the images of those of `Ω`. -/
private theorem StoredContentView.layoutMap_inv (φ : Lifetime → Lifetime) {Ω : Env}
    {v_c : Value} {τ_v : BC.Value} (h : StoredContentView (Ω.layoutMap φ) v_c τ_v) :
    ∃ u_c τ₀, StoredContentView Ω u_c τ₀ ∧ u_c.layoutMap φ = v_c ∧ BCL φ τ₀ = τ_v := by
  cases h with
  | virtualMutLoan hr hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.layoutMap_inv φ hr
    cases w with
    | virtualMutLoan a b u f fs =>
      simp only [Value.layoutMap, Value.virtualMutLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
      obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
        (show _ ∈ (f :: fs).map (BCL φ) from hτ)
      exact ⟨u, τ₀, .virtualMutLoan hw hm, rfl, rfl⟩
    | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at he
      | some w => simp [Value.layoutMap] at he
    | _ => simp [Value.layoutMap] at he
  | mutLoan hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨w', hw', he'⟩ := EnvRead.layoutMap_inv φ hr'
    obtain ⟨_, _, u, rfl, rfl⟩ := Value.layoutMap_eq_mutBorrow he'
    cases w with
    | mutLoan vis ℓ a b f fs =>
      simp only [Value.layoutMap, Value.mutLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
        (show _ ∈ (f :: fs).map (BCL φ) from hτ)
      exact ⟨u, τ₀, .mutLoan hw hw' hm, rfl, rfl⟩
    | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at he
      | some w => simp [Value.layoutMap] at he
    | _ => simp [Value.layoutMap] at he
  | cyclicMutLoan hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨w', hw', he'⟩ := EnvRead.layoutMap_inv φ hr'
    cases w' with
    | cyclicMutBorrow ℓ A b p0 p c0 c u =>
      simp only [Value.layoutMap, Value.cyclicMutBorrow.injEq] at he'
      obtain ⟨rfl, rfl, rfl, -, -, -, -, rfl⟩ := he'
      cases w with
      | cyclicMutLoan vis ℓ' A' a f fs =>
        simp only [Value.layoutMap, Value.cyclicMutLoan.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
          (show _ ∈ (f :: fs).map (BCL φ) from hτ)
        exact ⟨u, τ₀, .cyclicMutLoan hw hw' hm, rfl, rfl⟩
      | bot inner τ =>
        cases inner with
        | none => simp [Value.layoutMap] at he
        | some w => simp [Value.layoutMap] at he
      | _ => simp [Value.layoutMap] at he
    | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at he'
      | some w => simp [Value.layoutMap] at he'
    | _ => simp [Value.layoutMap] at he'
  | resLoan hr hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.layoutMap_inv φ hr
    cases w with
    | resLoan res ℓ a₀ a p u vis b₀ b f fs =>
      simp only [Value.layoutMap, Value.resLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
        (show _ ∈ (f :: fs).map (BCL φ) from hτ)
      exact ⟨u, τ₀, .resLoan hw hm, rfl, rfl⟩
    | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at he
      | some w => simp [Value.layoutMap] at he
    | _ => simp [Value.layoutMap] at he
  | resLoanResBorrow hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨w', hw', he'⟩ := EnvRead.layoutMap_inv φ hr'
    cases w' with
    | resBorrow res' ℓ' a₀' a' p ps b₀' b' f0 f =>
      simp only [Value.layoutMap, Value.resBorrow.injEq] at he'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he'
      cases w with
      | resLoan res ℓ a₀ a pl u vis b₀ b fl fls =>
        simp only [Value.layoutMap, Value.resLoan.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
          (show _ ∈ (p :: ps).map (BCL φ) from hτ)
        exact ⟨u, τ₀, .resLoanResBorrow hw hw' hm, rfl, rfl⟩
      | bot inner τ =>
        cases inner with
        | none => simp [Value.layoutMap] at he
        | some w => simp [Value.layoutMap] at he
      | _ => simp [Value.layoutMap] at he
    | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at he'
      | some w => simp [Value.layoutMap] at he'
    | _ => simp [Value.layoutMap] at he'
  | cyclicResLoan hr hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.layoutMap_inv φ hr
    cases w with
    | cyclicResLoan vis ℓ A b₀ b f fs u =>
      simp only [Value.layoutMap, Value.cyclicResLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
        (show _ ∈ (f :: fs).map (BCL φ) from hτ)
      exact ⟨u, τ₀, .cyclicResLoan hw hm, rfl, rfl⟩
    | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at he
      | some w => simp [Value.layoutMap] at he
    | _ => simp [Value.layoutMap] at he
  | cyclicResLoanCyclicResBorrow hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨w', hw', he'⟩ := EnvRead.layoutMap_inv φ hr'
    cases w' with
    | cyclicResBorrow ℓ' A' b₀' b' f0 f p ps =>
      simp only [Value.layoutMap, Value.cyclicResBorrow.injEq] at he'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he'
      cases w with
      | cyclicResLoan vis ℓ A b₀ b fl fls u =>
        simp only [Value.layoutMap, Value.cyclicResLoan.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp
          (show _ ∈ (p :: ps).map (BCL φ) from hτ)
        exact ⟨u, τ₀, .cyclicResLoanCyclicResBorrow hw hw' hm, rfl, rfl⟩
      | bot inner τ =>
        cases inner with
        | none => simp [Value.layoutMap] at he
        | some w => simp [Value.layoutMap] at he
      | _ => simp [Value.layoutMap] at he
    | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at he'
      | some w => simp [Value.layoutMap] at he'
    | _ => simp [Value.layoutMap] at he'
  | activatedResBorrow hr hτ =>
    obtain ⟨w, hw, he⟩ := EnvRead.layoutMap_inv φ hr
    cases w with
    | activatedResBorrow a p b f u =>
      simp only [Value.layoutMap, Value.activatedResBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
      subst hτ
      exact ⟨u, .mutBorrow b f p, .activatedResBorrow hw rfl, rfl, by
        simp only [BCValue.layoutMap]⟩
    | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at he
      | some w => simp [Value.layoutMap] at he
    | _ => simp [Value.layoutMap] at he

variable {D : BC.DeclCtx}

/-- **The structural conjuncts of the simulation invariant along `L_φ`**: given the core
    invariant of `L_φ(Ω)`, every other conjunct transfers from `Ω`. -/
theorem Env.SimInvariant.layoutMap_of_core {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcore : Env.CoreSimInvariant D Δ Γ [] (Ω.layoutMap φ)) :
    Env.SimInvariant D Δ Γ [] (Ω.layoutMap φ) := by
  have hcc : Env.ClosedCycles Ω := hinv.closedCycles
  have hacyc : Ω.BorrowDepAcyclic := hinv.borrowDepAcyclic
  have hhwf : HiddenWf D Γ Ω := hinv.hiddenWf
  have hhcv : HiddenConstraintsValid Γ Ω := hinv.hiddenConstraintsValid
  have hcov : CyclicSetsCovered Γ Ω := hinv.cyclicSetsCovered
  have hshc : ShcClosed Γ Ω := hinv.shcClosed
  refine ⟨hcore, hcc.layoutMap φ, hacyc.layoutMap φ, ?_, ?_, ?_, ?_⟩
  · -- `hidden_wf`: the ADT values of `L_φ(Ω)` are the images of those of `Ω`, with the same
    -- declaration, constructor and hidden list.
    obtain ⟨hw1, ⟨hw2, hw3, hw4⟩, hw5, hw6, hw7⟩ := hhwf
    refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
      fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_, ?_,
      ?_⟩
    case refine_7 =>
      intro v_c τ_v hv Pi_v Pi_t he res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht
      obtain ⟨u_c, τ₀, hu, rfl, rfl⟩ := StoredContentView.layoutMap_inv φ hv
      obtain ⟨r₀, hr₀, hre⟩ := Read.layoutMap_inv φ _ hr
      obtain ⟨_, _, _, _, rfl⟩ := Value.layoutMap_eq_resBorrow hre
      obtain ⟨τ₀', ht₀, rfl⟩ := ReadTy.layoutMap_inv φ ht rfl
      obtain ⟨hrb, hmb⟩ := hw7 u_c τ₀ hu Pi_v Pi_t he _ _ _ _ _ _ _ _ _ _ τ₀' hr₀ ht₀
      refine ⟨fun a' τ'_p β' τ'_f he₁ => ?_, fun β' τ'_p τ'_c he₁ => ?_⟩
      · cases τ₀' with
        | resBorrow a p b f =>
          simp only [BCValue.layoutMap, BC.Value.resBorrow.injEq] at he₁
          obtain ⟨rfl, -, rfl, -⟩ := he₁
          exact hrb a' p β' f rfl
        | _ => simp [BCValue.layoutMap] at he₁
      · cases τ₀' with
        | mutBorrow b p c =>
          simp only [BCValue.layoutMap, BC.Value.mutBorrow.injEq] at he₁
          obtain ⟨rfl, -, -⟩ := he₁
          exact hmb β' p c rfl
        | _ => simp [BCValue.layoutMap] at he₁
    case refine_6 =>
      intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
      obtain ⟨w, hr₀, hw⟩ := EnvRead.layoutMap_inv φ hr
      obtain ⟨τ'_p, τ'_s, τ'_f_0, τ'_f, rfl⟩ := Value.layoutMap_eq_resBorrow hw
      exact hw6 _ _ _ _ _ _ _ _ _ _ _ hr₀
    case refine_1 =>
      obtain ⟨w, hr₀, hw⟩ := EnvRead.layoutMap_inv φ hr
      obtain ⟨τs₀, vs₀, rfl, -⟩ := Value.layoutMap_eq_adt hw
      exact hw1 _ _ _ _ _ _ _ _ hr₀
    case refine_2 =>
      obtain ⟨w, hr₀, hw⟩ := EnvRead.layoutMap_inv φ hr
      obtain ⟨τs₀, vs₀, rfl, -⟩ := Value.layoutMap_eq_adt hw
      exact hw2 _ _ _ _ _ _ _ _ hr₀
    case refine_3 =>
      obtain ⟨w, hr₀, hw⟩ := EnvRead.layoutMap_inv φ hr
      obtain ⟨τs₀, vs₀, rfl, -⟩ := Value.layoutMap_eq_adt hw
      obtain ⟨w', hr₀', hw'⟩ := EnvRead.layoutMap_inv φ hr'
      obtain ⟨τs₀', vs₀', rfl, -⟩ := Value.layoutMap_eq_adt hw'
      exact hw3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr₀ hr₀' hne
    case refine_4 =>
      change (Ω.layoutMap φ).hiddenOf.toFinset ⊆ _
      rw [Env.hiddenOf_layoutMap]
      exact hw4
    case refine_5 =>
      intro x w hmem
      change (BC.Binder.named x, w) ∈ (Env.layoutMap φ Ω).bindings at hmem
      rw [Env.bindings_layoutMap] at hmem
      obtain ⟨⟨b, w₀⟩, hmem₀, he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [Value.toBC_layoutMap, BCValue.lifetimes_layoutMap]
      exact hw5 x w₀ hmem₀
  · -- `hidden_constraints_valid`: the justifying shared loan and logical read are mapped.
    intro c hc
    obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hle, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hlog⟩ :=
      hhcv c hc
    have hr' : EnvRead (Ω.layoutMap φ) π_l (.shrLoan vis ℓ ρ (v_l.layoutMap φ)) := by
      simpa only [Value.layoutMap] using EnvRead.layoutMap φ hr
    have hx := hlog.layoutMap φ
    exact ⟨π_l, vis, ℓ, ρ, v_l.layoutMap φ, _, hr', hle,
      ⟨T, n, cons, αs?, _, vs.map (Value.layoutMap φ), ηs, by simp only [Value.layoutMap]; exact rfl,
        hη⟩, hx⟩
  · -- `cyclic_sets_covered`: the cyclic pairs of `L_φ(Ω)` are the images of those of `Ω`, with
    -- the same sets, and so are their anchor walks.
    refine ⟨fun π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl => ?_,
      fun π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb => ?_⟩
    case refine_1 =>
      obtain ⟨w_b, hb₀, hw_b⟩ := EnvRead.layoutMap_inv φ hb
      obtain ⟨_, _, _, _, _, rfl, -⟩ := Value.layoutMap_eq_cyclicMutBorrow hw_b
      obtain ⟨w_l, hl₀, hw_l⟩ := EnvRead.layoutMap_inv φ hl
      obtain ⟨_, _, rfl, -⟩ := Value.layoutMap_eq_cyclicMutLoan hw_l
      obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcover⟩ :=
        hcov.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb₀ hl₀
      exact ⟨π_src, v_src.layoutMap φ, P_src, Α_l, EnvRead.layoutMap φ hsrc,
        hwalk.layoutMap φ, hcover⟩
    case refine_2 =>
      obtain ⟨w_l, hl₀, hw_l⟩ := EnvRead.layoutMap_inv φ hl
      obtain ⟨_, _, _, rfl, -⟩ := Value.layoutMap_eq_cyclicResLoan hw_l
      obtain ⟨w_b, hb₀, hw_b⟩ := EnvRead.layoutMap_inv φ hb
      obtain ⟨_, _, _, _, rfl, -⟩ := Value.layoutMap_eq_cyclicResBorrow hw_b
      obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcover⟩ :=
        hcov.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl₀ hb₀
      exact ⟨π_src, v_src.layoutMap φ, P_src, Α_b, EnvRead.layoutMap φ hsrc,
        hwalk.layoutMap φ, hcover⟩
  · -- `shc_closed`: the shared borrows and loans of `L_φ(Ω)` are the images of those of `Ω`,
    -- with the same lifetimes, and `L_φ` keeps the shared hidden constraints.
    intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hh hl c hc
    obtain ⟨w_b, hb₀, hw_b⟩ := EnvRead.layoutMap_inv φ hb
    obtain ⟨τ₀', τ', rfl, -, -⟩ := Value.layoutMap_eq_shrBorrow hw_b
    obtain ⟨w_l, hl₀, hw_l⟩ := EnvRead.layoutMap_inv φ hl
    obtain ⟨u, rfl, rfl⟩ := Value.layoutMap_eq_shrLoan hw_l
    rw [Value.sharedHiddenConstraints_layoutMap] at hc
    exact hshc π_b ℓ α₀ τ₀' α τ' π_l vis ρ u hb₀ hh hl₀ c hc

/-! ### Validity of the BC types along `L_φ` -/

/-- `L_φ(τ)` only depends on `φ` on the lifetimes of `τ`. -/
theorem BCValue.layoutMap_congr {φ ψ : Lifetime → Lifetime} :
    ∀ τ : BC.Value, (∀ x ∈ τ.allLifetimes, φ x = ψ x) → BCL φ τ = BCL ψ τ
  | .lit _, _ => by simp only [BCValue.layoutMap]
  | .var _, _ => by simp only [BCValue.layoutMap]
  | .tuple τs, h => by
    simp only [BCValue.layoutMap]
    congr 1
    exact List.map_congr_left fun τ hτ => BCValue.layoutMap_congr τ fun x hx =>
      h x (by simpa only [BC.Value.allLifetimes] using BC.Values.mem_foldl_allLifetimes hτ hx)
  | .mutBorrow _ τ_p τ_c, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap, BCValue.layoutMap_congr τ_p fun x hx => h x (Or.inl (Or.inr hx)),
      BCValue.layoutMap_congr τ_c fun x hx => h x (Or.inr hx)]
  | .shrBorrow _ τ, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap, BCValue.layoutMap_congr τ fun x hx => h x (Or.inr hx)]
  | .mutLoan _ τ, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap, BCValue.layoutMap_congr τ fun x hx => h x (Or.inr hx)]
  | .shrLoan _ τ, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap, BCValue.layoutMap_congr τ fun x hx => h x (Or.inr hx)]
  | .resBorrow _ τ_p _ τ_f, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap,
      BCValue.layoutMap_congr τ_p fun x hx => h x (Or.inl (Or.inl (Or.inr hx))),
      BCValue.layoutMap_congr τ_f fun x hx => h x (Or.inr hx)]
  | .resLoan _ τ_p τ_c _ τ_f, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap,
      BCValue.layoutMap_congr τ_p fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx)))),
      BCValue.layoutMap_congr τ_c fun x hx => h x (Or.inl (Or.inl (Or.inr hx))),
      BCValue.layoutMap_congr τ_f fun x hx => h x (Or.inr hx)]
  | .box τ, h => by
    simp only [BC.Value.allLifetimes] at h
    simp only [BCValue.layoutMap, BCValue.layoutMap_congr τ h]
  | .adt _ _ τs, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap]
    congr 1
    exact List.map_congr_left fun τ hτ => BCValue.layoutMap_congr τ fun x hx =>
      h x (Or.inr (BC.Values.mem_foldl_allLifetimes hτ hx))
  | .cons _ _ τs υs, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap]
    congr 1
    · exact List.map_congr_left fun τ hτ => BC.Value.substLifetimes_congr τ fun x hx =>
        h x (Or.inl (BC.Values.mem_foldl_allLifetimes hτ hx))
    · exact List.map_congr_left fun τ hτ => BCValue.layoutMap_congr τ fun x hx =>
        h x (Or.inr (BC.Values.mem_foldl_allLifetimes hτ hx))
  | .bot τ, h => by
    simp only [BC.Value.allLifetimes] at h
    simp only [BCValue.layoutMap, BC.Value.substLifetimes_congr τ h]
  | .fnPtr _ _ τs τ, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap, BCValue.layoutMap_congr τ fun x hx => h x (Or.inr hx)]
    congr 1
    exact List.map_congr_left fun τ' hτ => BCValue.layoutMap_congr τ' fun x hx =>
      h x (Or.inl (Or.inr (BC.Values.mem_foldl_allLifetimes hτ hx)))
  | .symbolic _ _, _ => by simp only [BCValue.layoutMap]
  | .ifThenElse _ τ₀ τ₁, h => by
    simp only [BC.Value.allLifetimes, Finset.mem_union] at h
    simp only [BCValue.layoutMap, BCValue.layoutMap_congr τ₀ fun x hx => h x (Or.inl hx),
      BCValue.layoutMap_congr τ₁ fun x hx => h x (Or.inr hx)]

/-- Opening commutes with `L_φ` when `φ` fixes the opening lifetimes. -/
theorem BCValue.layoutMap_openLft {φ : Lifetime → Lifetime} {βs : List (Option Lifetime)}
    (hβ : βs.map (·.map φ) = βs) :
    ∀ (τ : BC.Value) (k : Nat), BCL φ (τ.openLft k βs) = (BCL φ τ).openLft k βs
  | .lit _, _ => by simp only [BC.Value.openLft, BCValue.layoutMap]
  | .var _, _ => by simp only [BC.Value.openLft, BCValue.layoutMap]
  | .tuple τs, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, List.map_map]
    congr 1
    exact List.map_congr_left fun τ _ => BCValue.layoutMap_openLft hβ τ k
  | .mutBorrow _ τ_p τ_c, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, BCValue.layoutMap_openLft hβ τ_p k,
      BCValue.layoutMap_openLft hβ τ_c k]
  | .shrBorrow _ τ, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, BCValue.layoutMap_openLft hβ τ k]
  | .mutLoan _ τ, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, BCValue.layoutMap_openLft hβ τ k]
  | .shrLoan _ τ, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, BCValue.layoutMap_openLft hβ τ k]
  | .resBorrow _ τ_p _ τ_f, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, BCValue.layoutMap_openLft hβ τ_p k,
      BCValue.layoutMap_openLft hβ τ_f k]
  | .resLoan _ τ_p τ_c _ τ_f, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, BCValue.layoutMap_openLft hβ τ_p k,
      BCValue.layoutMap_openLft hβ τ_c k, BCValue.layoutMap_openLft hβ τ_f k]
  | .box τ, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, BCValue.layoutMap_openLft hβ τ k]
  | .adt _ _ τs, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, List.map_map]
    congr 1
    exact List.map_congr_left fun τ _ => BCValue.layoutMap_openLft hβ τ k
  | .cons _ _ τs υs, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, List.map_map]
    congr 1
    · refine List.map_congr_left fun τ _ => ?_
      simp only [Function.comp_apply, BC.Value.substLifetimes_openLft, hβ]
    · exact List.map_congr_left fun τ _ => BCValue.layoutMap_openLft hβ τ k
  | .bot τ, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, BC.Value.substLifetimes_openLft, hβ]
  | .fnPtr _ _ τs τ, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, List.map_map,
      BCValue.layoutMap_openLft hβ τ (k + 1)]
    congr 1
    exact List.map_congr_left fun τ _ => BCValue.layoutMap_openLft hβ τ (k + 1)
  | .symbolic _ _, _ => by simp only [BC.Value.openLft, BCValue.layoutMap]
  | .ifThenElse _ τ₀ τ₁, k => by
    simp only [BC.Value.openLft, BCValue.layoutMap, BCValue.layoutMap_openLft hβ τ₀ k,
      BCValue.layoutMap_openLft hβ τ₁ k]

/-- **Validity ignores the layout annotations**: `Γ ⊢ valid(τ)` gives `Γ ⊢ valid(L_φ(τ))`. -/
theorem BCValue.AllValidLifetimes.layoutMap :
    ∀ (τ : BC.Value) (Γ : BC.LftCtx) (φ : Lifetime → Lifetime),
      τ.AllValidLifetimes Γ → (BCL φ τ).AllValidLifetimes Γ := by
  intro τ
  induction τ using BC.Value.induct_open with
  | lit | var | symbolic =>
      intro Γ φ h
      simpa only [BCValue.layoutMap] using h
  | tuple τs ih =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_tuple] at h
      simp only [BCValue.layoutMap, BC.Value.AllValidLifetimes_tuple, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ Γ φ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_mutBorrow] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_mutBorrow]
      exact ⟨h.1, ihp Γ φ h.2.1, ihc Γ φ h.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_shrBorrow] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_shrBorrow]
      exact ⟨h.1, ih Γ φ h.2⟩
  | mutLoan α τ ih =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_mutLoan] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_mutLoan]
      exact ⟨h.1, ih Γ φ h.2⟩
  | shrLoan α τ ih =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_shrLoan] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_shrLoan]
      exact ⟨h.1, ih Γ φ h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_resLoan] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_resLoan]
      exact ⟨h.1, h.2.1, ihp Γ φ h.2.2.1, ihc Γ φ h.2.2.2.1, ihf Γ φ h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_resBorrow] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_resBorrow]
      exact ⟨h.1, h.2.1, ihp Γ φ h.2.2.1, ihf Γ φ h.2.2.2⟩
  | box τ ih =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_box] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_box]
      exact ih Γ φ h
  | adt T αs τs ih =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_adt] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_adt]
      refine ⟨h.1, ?_⟩
      simp only [List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ Γ φ (h.2 τ hτ)
  | cons T n τs υs _ ihυ =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_cons] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_cons]
      simp only [List.mem_map]
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ Γ φ (h υ hυ)
  | bot τ _ =>
      intro Γ φ _
      simp only [BCValue.layoutMap, BC.Value.AllValidLifetimes_bot]
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ φ h
      classical
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := BC.Lifetime.exists_fresh_list
        (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
          (BCL φ (BC.Value.fnPtr n C τs τ)).allLifetimes) n
      have hfr₀ : BC.Fresh n ηs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) :=
        ⟨hlenη, hnd, Finset.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
          exact hfr x (List.mem_toFinset.mp hx₁) (Finset.mem_union_left _ hx₂)⟩
      have hfr₁ : BC.Fresh n ηs (Γ.lifetimes ∪ (BCL φ (BC.Value.fnPtr n C τs τ)).allLifetimes) :=
        ⟨hlenη, hnd, Finset.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp hx₂ with hx₂ | hx₂
          · exact hfr x (List.mem_toFinset.mp hx₁)
              (Finset.mem_union_left _ (Finset.mem_union_left _ hx₂))
          · exact hfr x (List.mem_toFinset.mp hx₁) (Finset.mem_union_right _ hx₂)⟩
      obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall hfr₀
      let φ' : Lifetime → Lifetime := fun a => if a ∈ ηs then a else φ a
      have hφ'η : (ηs.map some).map (·.map φ') = ηs.map some := by
        simp only [List.map_map]
        exact List.map_congr_left fun a ha => by simp [φ', ha]
      have hcomp : ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ x.allLifetimes,
          a ∈ (BC.Value.fnPtr n C τs τ).allLifetimes := by
        intro x hx a ha
        simp only [BC.Value.allLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (BC.Values.mem_foldl_allLifetimes hx ha))
        · exact Or.inr ha
      have hopen : ∀ x, (x ∈ τs ∨ x = τ) →
          (BCL φ x).openBody (ηs.map some) = BCL φ' (x.openBody (ηs.map some)) := by
        intro x hx
        simp only [BC.Value.openBody]
        rw [BCValue.layoutMap_openLft hφ'η]
        congr 1
        refine BCValue.layoutMap_congr x fun a ha => ?_
        have ha' : a ∉ ηs := fun haη => hfr a haη
          (Finset.mem_union_left _ (Finset.mem_union_right _ (hcomp x hx a ha)))
        simp [φ', ha']
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_fnPtr]
      refine ⟨ηs, ?_, hC, ?_, ?_⟩
      · simpa only [BCValue.layoutMap] using hfr₁
      · simp only [List.mem_map]
        rintro _ ⟨τ', hτ', rfl⟩
        rw [hopen τ' (Or.inl hτ')]
        exact (ihopen 0 (ηs.map some)).1 τ' hτ' _ φ' (hτs τ' hτ')
      · rw [hopen τ (Or.inr rfl)]
        exact (ihopen 0 (ηs.map some)).2 _ φ' hτ
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ φ h
      rw [BC.Value.AllValidLifetimes_ifThenElse] at h
      rw [BCValue.layoutMap, BC.Value.AllValidLifetimes_ifThenElse]
      exact ⟨ih₀ Γ φ h.1, ih₁ Γ φ h.2⟩

/-! ### Validity of the LLBCα values along `L_φ` -/

/-- No unfolded constructor application of `v` carries lifetime arguments (`Value.WellFormed`
    gives `cons = true ↔ α⃗^? = none`). `Γ ⊢ valid(v)` inspects the type arguments of a
    constructor application with lifetime arguments, which `L_φ` renames fully when `cons` is
    true. Proof-only. -/
def Value.UnfoldedArgsFree (v : Value) : Prop :=
  ∀ (P : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Value)
    (vs : List Value) (ηs : List Lifetime), ¬ Read v P (.adt T n true (some αs) τs vs ηs)

theorem Value.UnfoldedArgsFree.child {v c : Value} {e : PathElem} (h : v.UnfoldedArgsFree)
    (hc : v.childAt e = some c) : c.UnfoldedArgsFree :=
  fun P T n αs τs vs ηs hr => h (e :: P) T n αs τs vs ηs (Read.cons_iff.mpr ⟨c, hc, hr⟩)

private theorem BCValues.AllValidLifetimes.layoutMap {Γ : BC.LftCtx} (φ : Lifetime → Lifetime)
    {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    ∀ τ ∈ τs.map (BCL φ), τ.AllValidLifetimes Γ := by
  intro τ hτ
  obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
  exact BCValue.AllValidLifetimes.layoutMap τ₀ Γ φ (h τ₀ hτ₀)

/-- **Validity along `L_φ`**, for values whose unfolded constructor applications carry no
    lifetime arguments. -/
theorem Value.AllValidLifetimes.layoutMap {Γ : BC.LftCtx} (φ : Lifetime → Lifetime) :
    ∀ v : Value, v.AllValidLifetimes Γ → v.UnfoldedArgsFree →
      (v.layoutMap φ).AllValidLifetimes Γ := by
  have hb := fun τ h => BCValue.AllValidLifetimes.layoutMap τ Γ φ h
  have hbl := fun τs h => BCValues.AllValidLifetimes.layoutMap (Γ := Γ) φ (τs := τs) h
  have key : ∀ n (v : Value), sizeOf v < n → v.AllValidLifetimes Γ → v.UnfoldedArgsFree →
      (v.layoutMap φ).AllValidLifetimes Γ := by
    intro n
    induction n with
    | zero => intro v hsize; omega
    | succ n ih =>
        intro v hsize h hfree
        have hch : ∀ {e : PathElem} {c : Value}, v.childAt e = some c →
            c.AllValidLifetimes Γ → (c.layoutMap φ).AllValidLifetimes Γ := fun hc hv =>
          ih _ (by have := Value.sizeOf_childAt hc; omega) hv (hfree.child hc)
        have hvals : ∀ vs : List Value, (∀ w ∈ vs, ∃ e, v.childAt e = some w) →
            Values.AllValidLifetimes Γ vs →
            Values.AllValidLifetimes Γ (vs.map (Value.layoutMap φ)) := by
          intro vs
          induction vs with
          | nil => intro _ _; trivial
          | cons w ws ihTail =>
              intro hmem hall
              obtain ⟨e, he⟩ := hmem w List.mem_cons_self
              exact ⟨hch he hall.1,
                ihTail (fun u hu => hmem u (List.mem_cons_of_mem _ hu)) hall.2⟩
        have hfield : ∀ vs : List Value, (∀ i, v.childAt (.field i) = vs[i]?) →
            ∀ w ∈ vs, ∃ e, v.childAt e = some w := by
          intro vs hv w hw
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
          exact ⟨.field i, (hv i).trans hi⟩
        cases v with
        | lit => simpa only [Value.layoutMap] using h
        | var x w =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact hch (e := .var) rfl h
        | tuple vs =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact hvals vs (hfield vs fun _ => rfl) h
        | mutLoan =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, hb _ h.2.2.1, hbl _ h.2.2.2⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, hb _ h.2.2.1, hb _ h.2.2.2.1, hch (e := .deref) rfl h.2.2.2.2⟩
        | deadMutBorrow =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, hb _ h.2.1, hb _ h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2⟩
        | cyclicMutLoan =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, hb _ h.2.2.1, hbl _ h.2.2.2⟩
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, hb _ h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2.1,
              hb _ h.2.2.2.2.2.1, hch (e := .cycle) rfl h.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, hch (e := .loan) rfl h.2.2.1, hb _ h.2.2.2.1, hbl _ h.2.2.2.2⟩
        | fakeMutLoan α w =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, hch (e := .loan) rfl h.2⟩
        | shrLoan vis ℓ α w =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, hch (e := .loan) rfl h.2⟩
        | shrBorrow =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, hb _ h.2.1, h.2.2.1, hb _ h.2.2.2⟩
        | deadShrBorrow =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, hb _ h.2.1, hb _ h.2.2⟩
        | resBorrow =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hb _ h.2.2.2.2.1, hb _ h.2.2.2.2.2.1,
              hb _ h.2.2.2.2.2.2.1, hbl _ h.2.2.2.2.2.2.2⟩
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, hch (e := .loan) rfl h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2⟩
        | cyclicResBorrow =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2.1, hb _ h.2.2.2.2.2.1,
              hbl _ h.2.2.2.2.2.2⟩
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hch (e := .loan) rfl h.2.2.2.2.1,
              hb _ h.2.2.2.2.2.1, hb _ h.2.2.2.2.2.2.1, hbl _ h.2.2.2.2.2.2.2⟩
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, hch (e := .loan) rfl h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2.1,
              hb _ h.2.2.2.2.2⟩
        | ghost w ηs =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact hch (e := .loan) rfl h
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, hch (e := .loan) rfl h.2.2.2.1, hb _ h.2.2.2.2.1,
              hbl _ h.2.2.2.2.2⟩
        | box w =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact hch (e := .deref) rfl h
        | adt T k cons αs? τs vs ηs =>
            have hvs := hvals vs (hfield vs fun _ => rfl)
            cases αs? with
            | none =>
                simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
                exact ⟨hvs h.1, h.2⟩
            | some αs =>
                cases cons with
                | true => exact absurd (Read.base rfl rfl) (hfree [] T k αs τs vs ηs)
                | false =>
                    simp only [Value.layoutMap, Bool.false_eq_true, if_false,
                      Value.AllValidLifetimes] at h ⊢
                    exact ⟨h.1, hbl _ h.2.1, hvs h.2.2.1, h.2.2.2⟩
        | bot inner τ =>
            cases inner with
            | none => simp only [Value.layoutMap, Value.AllValidLifetimes]
            | some w =>
                simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
                exact hch (e := .bot) rfl h
        | fnPtr =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨hbl _ h.1, hb _ h.2.1, hb _ h.2.2⟩
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.layoutMap, Value.AllValidLifetimes] at h ⊢
            exact ⟨hch (e := .ifThenElse) rfl h.1, hb _ h.2.1, hb _ h.2.2⟩
  intro v h hfree
  exact key _ v (Nat.lt_succ_self _) h hfree

/-- A well-formed value has no unfolded constructor application with lifetime arguments. -/
theorem Value.WellFormed.unfoldedArgsFree {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hwf : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed) :
    v.UnfoldedArgsFree := by
  intro P T n αs τs vs ηs hr
  obtain ⟨Α', hr'⟩ := hwf.read hr hD
  simp only [Value.WellFormed] at hr'
  obtain ⟨⟨T_d, -, hcons, -⟩, -⟩ := hr'
  revert hcons
  simp

theorem Env.AllValidLifetimes.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (φ : Lifetime → Lifetime) (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (h : Env.AllValidLifetimes Γ Ω) : Env.AllValidLifetimes Γ (Ω.layoutMap φ) := by
  intro p hp
  rw [Env.bindings_layoutMap] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Value.AllValidLifetimes.layoutMap φ q.2 (h q hq)
    ((hwf.bindingsWf q hq).unfoldedArgsFree hwf.declsWf)

/-! ### Erasures and `L_φ` -/

/-- `L_φ` commutes with erasing hidden-loan lifetimes. -/
theorem Value.eraseHidden_layoutMap (φ : Lifetime → Lifetime) (v : Value) :
    (v.layoutMap φ).eraseHiddenLoanLifetimes =
      v.eraseHiddenLoanLifetimes.layoutMap φ := by
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.layoutMap φ).eraseHiddenLoanLifetimes =
        v.eraseHiddenLoanLifetimes.layoutMap φ := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        have hlist : ∀ vs : List Value, sizeOf vs < n →
            Values.eraseHiddenLoanLifetimes (vs.map (Value.layoutMap φ)) =
              (Values.eraseHiddenLoanLifetimes vs).map (Value.layoutMap φ) := by
          intro vs hvs
          simp only [Values.eraseHiddenLoanLifetimes_eq_map, List.map_map]
          refine List.map_congr_left fun w hw => ?_
          have hw' : sizeOf w < sizeOf vs := List.sizeOf_lt_of_mem hw
          exact ih w (by omega)
        cases v with
        | lit q l =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
        | fnPtr f τs τ_fn τ_fn_0 =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
        | var a w =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | ghost w ηs =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | tuple vs =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              hlist vs (by simp at hsize; omega)]
        | mutLoan =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
        | cyclicMutLoan =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | fakeMutLoan α w =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | shrLoan vis ℓ α w =>
            cases vis with
            | false =>
                simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
                  Bool.false_eq_true, ↓reduceIte,
                  ih w (by simp at hsize; omega)]
            | true =>
                simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
                  ↓reduceIte, ih w (by simp at hsize; omega)]
        | shrBorrow =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
        | deadShrBorrow α τ₀ τ => simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
        | resBorrow =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | cyclicResBorrow =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | activatedResLoan α τ_p τ_c β τ_f w =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | box w =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
        | adt T k cons αs τs vs =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              hlist vs (by simp at hsize; omega)]
        | bot inner τ =>
            cases inner with
            | none => simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes]
            | some w =>
                simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
                  ih w (by simp at hsize; omega)]
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.layoutMap, Value.eraseHiddenLoanLifetimes,
              ih w (by simp at hsize; omega)]
  exact key _ v (Nat.lt_succ_self _)

/-- `L_φ` commutes with erasing stored cyclic sets. -/
theorem Value.eraseCyclicSets_layoutMap (φ : Lifetime → Lifetime) (v : Value) :
    (v.layoutMap φ).eraseCyclicSets =
      v.eraseCyclicSets.layoutMap φ := by
  have key : ∀ n (v : Value), sizeOf v < n →
      (v.layoutMap φ).eraseCyclicSets =
        v.eraseCyclicSets.layoutMap φ := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize
        have hlist : ∀ vs : List Value, sizeOf vs < n →
            Values.eraseCyclicSets (vs.map (Value.layoutMap φ)) =
              (Values.eraseCyclicSets vs).map (Value.layoutMap φ) := by
          intro vs hvs
          simp only [Values.eraseCyclicSets_eq_map, List.map_map]
          refine List.map_congr_left fun w hw => ?_
          have hw' : sizeOf w < sizeOf vs := List.sizeOf_lt_of_mem hw
          exact ih w (by omega)
        cases v with
        | lit q l =>
            simp only [Value.layoutMap, Value.eraseCyclicSets]
        | fnPtr f τs τ_fn τ_fn_0 =>
            simp only [Value.layoutMap, Value.eraseCyclicSets]
        | var a w =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | ghost w ηs =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | tuple vs =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              hlist vs (by simp at hsize; omega)]
        | mutLoan =>
            simp only [Value.layoutMap, Value.eraseCyclicSets]
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp only [Value.layoutMap, Value.eraseCyclicSets]
        | cyclicMutLoan =>
            simp only [Value.layoutMap, Value.eraseCyclicSets]
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | fakeMutLoan α w =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | shrLoan vis ℓ α w =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | shrBorrow =>
            simp only [Value.layoutMap, Value.eraseCyclicSets]
        | deadShrBorrow α τ₀ τ => simp only [Value.layoutMap, Value.eraseCyclicSets]
        | resBorrow =>
            simp only [Value.layoutMap, Value.eraseCyclicSets]
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | cyclicResBorrow =>
            simp only [Value.layoutMap, Value.eraseCyclicSets]
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | activatedResLoan α τ_p τ_c β τ_f w =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | box w =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
        | adt T k cons αs τs vs =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              hlist vs (by simp at hsize; omega)]
        | bot inner τ =>
            cases inner with
            | none => simp only [Value.layoutMap, Value.eraseCyclicSets]
            | some w =>
                simp only [Value.layoutMap, Value.eraseCyclicSets,
                  ih w (by simp at hsize; omega)]
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.layoutMap, Value.eraseCyclicSets,
              ih w (by simp at hsize; omega)]
  exact key _ v (Nat.lt_succ_self _)

private theorem Read.map_inv {f : Value → Value}
    (hf : ∀ (v : Value) (e : PathElem), (f v).childAt e = (v.childAt e).map f) :
    ∀ (P : PathElems) {v w : Value}, Read (f v) P w → ∃ w₀, Read v P w₀ ∧ f w₀ = w := by
  intro P
  induction P with
  | nil =>
      intro v w h
      exact ⟨v, .base rfl rfl, (h.det (.base rfl rfl)).symm⟩
  | cons e P ih =>
      intro v w h
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      rw [hf] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨w₀, hr₀, hw⟩ := ih hr
      exact ⟨w₀, Read.cons_iff.mpr ⟨c₀, hc₀, hr₀⟩, hw⟩

/-- A value map commuting with taking children and reflecting the unfolded constructor
    applications with lifetime arguments keeps `Value.UnfoldedArgsFree`. -/
theorem Value.UnfoldedArgsFree.map {f : Value → Value}
    (hf : ∀ (v : Value) (e : PathElem), (f v).childAt e = (v.childAt e).map f)
    (hadt : ∀ {v : Value} {T : String} {n : Nat} {αs : List (Option Lifetime)}
      {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime},
      f v = .adt T n true (some αs) τs vs ηs → ∃ τs' vs' ηs', v = .adt T n true (some αs) τs' vs' ηs')
    {v : Value} (h : v.UnfoldedArgsFree) : (f v).UnfoldedArgsFree := by
  intro P T n αs τs vs ηs hr
  obtain ⟨w₀, hr₀, hw⟩ := Read.map_inv hf P hr
  obtain ⟨τs', vs', ηs', rfl⟩ := hadt hw
  exact h P T n αs τs' vs' ηs' hr₀

theorem Value.eraseHidden_eq_adt_true {v : Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} (h : v.eraseHiddenLoanLifetimes = .adt T n true (some αs) τs vs ηs) :
    ∃ τs' vs' ηs', v = .adt T n true (some αs) τs' vs' ηs' := by
  cases v with
  | adt T' n' cons' αs' τs' vs' ηs' =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, -, -⟩ := h
      exact ⟨τs', vs', ηs', rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.eraseHiddenLoanLifetimes] at h
      | some w => simp [Value.eraseHiddenLoanLifetimes] at h
  | _ => simp [Value.eraseHiddenLoanLifetimes] at h

theorem Value.eraseCyclicSets_eq_adt_true {v : Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} (h : v.eraseCyclicSets = .adt T n true (some αs) τs vs ηs) :
    ∃ τs' vs' ηs', v = .adt T n true (some αs) τs' vs' ηs' := by
  cases v with
  | adt T' n' cons' αs' τs' vs' ηs' =>
      simp only [Value.eraseCyclicSets, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, -, -⟩ := h
      exact ⟨τs', vs', ηs', rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.eraseCyclicSets] at h
      | some w => simp [Value.eraseCyclicSets] at h
  | _ => simp [Value.eraseCyclicSets] at h

theorem Env.outFrames_bindings_layoutMap (φ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.layoutMap φ).outFrames.bindings =
      Ω.outFrames.bindings.map (fun (b, v) => (b, v.layoutMap φ)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              simpa [Env.layoutMap, Env.outFrames] using Env.bindings_layoutMap φ ⟨rest⟩
          | binding b v => exact ih

/-- The *outer frames are frozen* invariant along `L_φ`, for outer bindings whose unfolded
    constructor applications carry no lifetime arguments. -/
theorem Env.OuterFramesFrozen.layoutMap {Γ : LftCtx} {Ω : Env} (φ : Lifetime → Lifetime)
    (hfree : ∀ p ∈ Ω.outFrames.bindings, p.2.UnfoldedArgsFree)
    (h : Env.OuterFramesFrozen Γ Ω) : Env.OuterFramesFrozen Γ (Ω.layoutMap φ) := by
  intro p hp
  rw [Env.outFrames_bindings_layoutMap] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  change Value.AllValidLifetimes _ (Value.eraseHiddenLoanLifetimes _).eraseCyclicSets
  rw [Value.eraseHidden_layoutMap, Value.eraseCyclicSets_layoutMap]
  refine Value.AllValidLifetimes.layoutMap φ _ (h q hq) ?_
  exact Value.UnfoldedArgsFree.map Value.childAt_eraseCyclicSets
    Value.eraseCyclicSets_eq_adt_true
    (Value.UnfoldedArgsFree.map Value.childAt_eraseHidden Value.eraseHidden_eq_adt_true
      (hfree q hq))

/-! ### `L_φ` is a layout equivalence -/

/-- **`τ` and `L_φ(τ)` are layout-equivalent** for a closed well-formed `τ`: `L_φ` changes the
    bottom annotations and the type arguments of unfolded constructors, up to compatibility
    (`Compat` ignores lifetimes). -/
theorem BCValue.layoutEquivalent_layoutMap {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} :
    ∀ (τ : BC.Value) (φ : Lifetime → Lifetime), τ.WellFormedL D Δ → τ.Closed →
      BC.Value.LayoutEquivalent D τ (BCL φ τ) := by
  have hcompat : ∀ (φ : Lifetime → Lifetime) (τ : BC.Value), τ.WellFormedL D Δ →
      τ.Closed → BC.Compat D τ (τ.substLifetimes φ) := fun φ τ hw hc => by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.compat_mapOptLifetimesRec hD _ hw hc (BC.Value.LC_mapOptLifetimes _ τ hc)
  intro τ
  induction τ using BC.Value.induct_open with
  | lit | var | symbolic =>
      intro φ _ _
      exact .refl (by simp only [BCValue.layoutMap])
  | tuple τs ih =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.tuple_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      refine .tuple rfl (by simp only [BCValue.layoutMap]; exact rfl) (by simp) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih _ (List.getElem_mem hi) φ (hw _ (List.getElem_mem hi)) (hc _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .mutBorrow rfl (by simp only [BCValue.layoutMap]) (ihp φ hw.2.1 hc.2.1)
        (ihc φ hw.2.2 hc.2.2)
  | shrBorrow α τ ih =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.shrBorrow_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .shrBorrow rfl (by simp only [BCValue.layoutMap]) (ih φ hw hc.2)
  | mutLoan α τ ih =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.mutLoan_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .mutLoan rfl (by simp only [BCValue.layoutMap]) (ih φ hw hc.2)
  | shrLoan α τ ih =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.shrLoan_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .shrLoan rfl (by simp only [BCValue.layoutMap]) (ih φ hw hc.2)
  | resBorrow α p β f ihp ihf =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .resBorrow rfl (by simp only [BCValue.layoutMap]) (ihp φ hw.2.1 hc.2.1)
        (ihf φ hw.2.2 hc.2.2.2)
  | resLoan α p c β f ihp ihc ihf =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.resLoan_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .resLoan rfl (by simp only [BCValue.layoutMap]) (ihp φ hw.2.2.1 hc.2.1)
        (ihc φ hw.2.2.2.1 hc.2.2.1) (ihf φ hw.2.2.2.2 hc.2.2.2.2)
  | box τ ih =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.box_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .box rfl (by simp only [BCValue.layoutMap]) (ih φ hw hc)
  | adt T αs τs ih =>
      intro φ hw hc
      rw [BC.Value.WellFormedL.adt_iff] at hw
      obtain ⟨⟨T_d, hd, _, _⟩, hws⟩ := hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      refine .adt rfl (by simp only [BCValue.layoutMap]; exact rfl) hd (by simp) (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih _ (List.getElem_mem hi) φ (hws _ (List.getElem_mem hi))
        (hc.2 _ (List.getElem_mem hi))
  | cons T n τs υs _ ihυ =>
      intro φ hw hc
      rw [BC.Value.WellFormedL.cons_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      refine .cons rfl (by simp only [BCValue.layoutMap]; exact rfl) (by simp) (fun i hi => ?_) (by simp)
        (fun i hi => ?_)
      · simp only [List.getElem_map]
        exact hcompat φ _ (hw.1 _ (List.getElem_mem hi)) (hc.1 _ (List.getElem_mem hi))
      · simp only [List.getElem_map]
        exact ihυ _ (List.getElem_mem hi) φ (hw.2.2 _ (List.getElem_mem hi))
          (hc.2 _ (List.getElem_mem hi))
  | bot τ _ =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.bot_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .bot rfl (by simp only [BCValue.layoutMap]) (hcompat φ τ hw hc)
  | fnPtr n C τs τ _ _ ihopen =>
      intro φ hw hc
      classical
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := BC.Lifetime.exists_fresh_list
        ((BC.Value.fnPtr n C τs τ).allLifetimes ∪ (BCL φ (BC.Value.fnPtr n C τs τ)).allLifetimes) n
      let φ' : Lifetime → Lifetime := fun a => if a ∈ ηs then a else φ a
      have hφ'η : (ηs.map some).map (·.map φ') = ηs.map some := by
        simp only [List.map_map]
        exact List.map_congr_left fun a ha => by simp [φ', ha]
      have hcomp : ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ x.allLifetimes,
          a ∈ (BC.Value.fnPtr n C τs τ).allLifetimes := by
        intro x hx a ha
        simp only [BC.Value.allLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (BC.Values.mem_foldl_allLifetimes hx ha))
        · exact Or.inr ha
      have hopen : ∀ x, (x ∈ τs ∨ x = τ) →
          (BCL φ x).openBody (ηs.map some) = BCL φ' (x.openBody (ηs.map some)) := by
        intro x hx
        simp only [BC.Value.openBody]
        rw [BCValue.layoutMap_openLft hφ'η]
        congr 1
        refine BCValue.layoutMap_congr x fun a ha => ?_
        have ha' : a ∉ ηs := fun haη => hfr a haη (Finset.mem_union_left _ (hcomp x hx a ha))
        simp [φ', ha']
      have hwo := BC.Value.WellFormedL.fnPtr_open hD hw hc (ηs.map some) (by simpa using hlenη)
      have hcl := hc
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hcl
      have hβ : (ηs.map some).length = n := by simpa using hlenη
      simp only [BCValue.layoutMap]
      refine BC.Value.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
        (fun a ha => by simpa [BCValue.layoutMap] using hfr a ha) (fun i hi => ?_) ?_
      · have hx : τs[i] ∈ τs ∨ τs[i] = τ := Or.inl (List.getElem_mem hi)
        simp only [List.getElem_map]
        rw [hopen _ hx]
        exact (ihopen 0 (ηs.map some)).1 _ (List.getElem_mem hi) φ'
          (hwo.2.1 _ (List.getElem_mem hi))
          (BC.Value.LC_openBody hβ (hcl.2.1 _ (List.getElem_mem hi)))
      · rw [hopen τ (Or.inr rfl)]
        exact (ihopen 0 (ηs.map some)).2 φ' hwo.2.2 (BC.Value.LC_openBody hβ hcl.2.2)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro φ hw hc
      simp only [BC.Value.WellFormedL.ifThenElse_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .ifThenElse rfl (by simp only [BCValue.layoutMap]) (ih₀ φ hw.2.1 hc.1)
        (ih₁ φ hw.2.2 hc.2)

end BorrowCheck.LLBCA

end
