module

public import BorrowCheck.LLBCA.Path

/-! # The cyclic nodes of a value

Lean-only bookkeeping for the subtype transports: the cyclic mutable borrows and the cyclic
reserved loans read in a value, with their retained values. A transport that only copies
these retained values (an identity content step) keeps the set of cyclic nodes, which gives
`Value.CyclicContentsKept` (`RetargetComplete.lean`). Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: a cyclic node read in a value: a cyclic mutable borrow (loan identifier,
    lifetime set, retained value) or a cyclic reserved loan (loan identifier, lifetime set,
    initial lifetime of the reservation, retained value). Proof-only. -/
inductive CyclicNode where
  | cmb : LoanId → BC.LftSet → Value → CyclicNode
  | crl : LoanId → BC.LftSet → Lifetime → Value → CyclicNode

/-- Lean-only: the cyclic nodes read in a value (through every `Read` edge). Proof-only. -/
def Value.cyclicSet : Value → Set CyclicNode
  | .lit _ _ => ∅
  | .var _ v => v.cyclicSet
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.cyclicSet) ∅
  | .mutLoan .. => ∅
  | .mutBorrow _ _ _ _ _ v => v.cyclicSet
  | .deadMutBorrow .. => ∅
  | .cyclicMutLoan .. => ∅
  | .cyclicMutBorrow ℓ Α_c _ _ _ _ _ v => insert (.cmb ℓ Α_c v) v.cyclicSet
  | .virtualMutLoan _ _ v _ _ => v.cyclicSet
  | .fakeMutLoan _ v => v.cyclicSet
  | .shrLoan _ _ _ v => v.cyclicSet
  | .shrBorrow .. => ∅
  | .deadShrBorrow .. => ∅
  | .resBorrow .. => ∅
  | .activatedResBorrow _ _ _ _ v_b => v_b.cyclicSet
  | .cyclicResBorrow .. => ∅
  | .resLoan _ _ _ _ _ v_c _ _ _ _ _ => v_c.cyclicSet
  | .activatedResLoan _ _ _ _ _ v_l _ => v_l.cyclicSet
  | .cyclicResLoan _ ℓ Α_c β₀ _ _ _ v_c => insert (.crl ℓ Α_c β₀ v_c) v_c.cyclicSet
  | .box v => v.cyclicSet
  | .adt _ _ _ _ _ vs _ => vs.foldl (fun acc v => acc ∪ v.cyclicSet) ∅
  | .bot none _ => ∅
  | .bot (some v) _ => v.cyclicSet
  | .fnPtr .. => ∅
  | .ifThenElse _ _ v _ _ => v.cyclicSet
  | .ghost v _ => v.cyclicSet

theorem mem_foldl_cyclicSet_iff {x : CyclicNode} {vs : List Value} {acc : Set CyclicNode} :
    x ∈ vs.foldl (fun acc v => acc ∪ v.cyclicSet) acc ↔ x ∈ acc ∨ ∃ v ∈ vs, x ∈ v.cyclicSet := by
  induction vs generalizing acc with
  | nil => simp
  | cons w ws ih =>
      simp only [List.foldl_cons, ih, Set.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨v, hv, hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨w, Or.inl rfl, h⟩
        · exact Or.inr ⟨v, Or.inr hv, hx⟩
      · rintro (h | ⟨v, rfl | hv, hx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨v, hv, hx⟩

theorem cyclicSet_tuple_get (vs : List Value) (i : Nat) (hi : i < vs.length) :
    vs[i].cyclicSet ⊆ (Value.tuple vs).cyclicSet := fun x hx => by
  simp only [Value.cyclicSet, mem_foldl_cyclicSet_iff]
  exact Or.inr ⟨vs[i], List.getElem_mem hi, hx⟩

theorem cyclicSet_tuple_pointwise {vs ws : List Value} (hlen : ws.length = vs.length)
    (h : ∀ i (hi : i < ws.length), ws[i].cyclicSet ⊆ (vs[i]'(hlen ▸ hi)).cyclicSet) :
    (Value.tuple ws).cyclicSet ⊆ (Value.tuple vs).cyclicSet := fun x hx => by
  simp only [Value.cyclicSet, mem_foldl_cyclicSet_iff] at hx ⊢
  rcases hx with hx | ⟨w, hw, hx⟩
  · simp at hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact Or.inr ⟨_, List.getElem_mem _, h i hi hx⟩

theorem cyclicSet_adt_get {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} (vs : List Value)
    (ηs : List Lifetime) (i : Nat) (hi : i < vs.length) :
    vs[i].cyclicSet ⊆ (Value.adt T n cons αs τs vs ηs).cyclicSet := fun x hx => by
  simp only [Value.cyclicSet, mem_foldl_cyclicSet_iff]
  exact Or.inr ⟨vs[i], List.getElem_mem hi, hx⟩

theorem cyclicSet_adt_pointwise {T T' : String} {n n' : Nat} {cons cons' : Bool}
    {αs αs' : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
    {ηs ηs' : List Lifetime} {vs ws : List Value} (hlen : ws.length = vs.length)
    (h : ∀ i (hi : i < ws.length), ws[i].cyclicSet ⊆ (vs[i]'(hlen ▸ hi)).cyclicSet) :
    (Value.adt T' n' cons' αs' τs' ws ηs').cyclicSet ⊆
      (Value.adt T n cons αs τs vs ηs).cyclicSet := fun x hx => by
  simp only [Value.cyclicSet, mem_foldl_cyclicSet_iff] at hx ⊢
  rcases hx with hx | ⟨w, hw, hx⟩
  · simp at hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact Or.inr ⟨_, List.getElem_mem _, h i hi hx⟩

/-- The cyclic nodes of a value read in `v` are cyclic nodes of `v`. -/
theorem Read.cyclicSet_subset {v c : Value} {P : PathElems} (h : Read v P c) :
    c.cyclicSet ⊆ v.cyclicSet := by
  induction h with
  | base _ he => subst he; exact subset_rfl
  | var hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | derefBox hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | derefMutBorrow hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | cyclicMutBorrow hv _ _ ih =>
      subst hv
      simp only [Value.cyclicSet]
      exact ih.trans (Set.subset_insert _ _)
  | virtualMutLoan hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | fakeMutLoan hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | bot hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | shrLoan hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | activatedResBorrow hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | resLoan hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | activatedResLoan hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | ghost hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih
  | cyclicResLoan hv _ _ ih =>
      subst hv
      simp only [Value.cyclicSet]
      exact ih.trans (Set.subset_insert _ _)
  | fieldTuple hv hg _ _ ih =>
      subst hv
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      exact ih.trans (cyclicSet_tuple_get _ _ hi)
  | fieldAdt hv hg _ _ ih =>
      subst hv
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      exact ih.trans (cyclicSet_adt_get _ _ _ hi)
  | ifThenElse hv _ _ ih => subst hv; simpa only [Value.cyclicSet] using ih

theorem Read.cmb_mem_cyclicSet {v : Value} {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c : Value}
    (h : Read v P (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c)) :
    CyclicNode.cmb ℓ Α_c c ∈ v.cyclicSet :=
  h.cyclicSet_subset (by simp only [Value.cyclicSet]; exact Set.mem_insert _ _)

theorem Read.crl_mem_cyclicSet {v : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {c : Value}
    (h : Read v P (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c)) :
    CyclicNode.crl ℓ Α_c β₀ c ∈ v.cyclicSet :=
  h.cyclicSet_subset (by simp only [Value.cyclicSet]; exact Set.mem_insert _ _)

/-- A cyclic node of a value is read in it. -/
theorem Value.read_of_mem_cyclicSet : ∀ (v : Value) {x : CyclicNode}, x ∈ v.cyclicSet →
    (∀ ℓ Α_c c, x = .cmb ℓ Α_c c → ∃ P β τ_p_0 τ_p τ_c_0 τ_c,
      Read v P (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c)) ∧
    (∀ ℓ Α_c β₀ c, x = .crl ℓ Α_c β₀ c → ∃ P vis β τ_f τs,
      Read v P (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c))
  | .lit .., _, h | .mutLoan .., _, h | .deadMutBorrow .., _, h | .cyclicMutLoan .., _, h
  | .shrBorrow .., _, h | .deadShrBorrow .., _, h | .resBorrow .., _, h
  | .cyclicResBorrow .., _, h | .bot none _, _, h | .fnPtr .., _, h => by
      simp [Value.cyclicSet] at h
  | .var _ w, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .var rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .var rfl rfl hr⟩
  | .mutBorrow _ _ _ _ _ w, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .derefMutBorrow rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .derefMutBorrow rfl rfl hr⟩
  | .virtualMutLoan _ _ w _ _, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .virtualMutLoan rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .virtualMutLoan rfl rfl hr⟩
  | .fakeMutLoan _ w, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .fakeMutLoan rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .fakeMutLoan rfl rfl hr⟩
  | .shrLoan _ _ _ w, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .shrLoan rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .shrLoan rfl rfl hr⟩
  | .activatedResBorrow _ _ _ _ w, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .activatedResBorrow rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .activatedResBorrow rfl rfl hr⟩
  | .resLoan _ _ _ _ _ w _ _ _ _ _, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .resLoan rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .resLoan rfl rfl hr⟩
  | .activatedResLoan _ _ _ _ _ w _, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .activatedResLoan rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .activatedResLoan rfl rfl hr⟩
  | .box w, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .derefBox rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .derefBox rfl rfl hr⟩
  | .bot (some w) _, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .bot rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .bot rfl rfl hr⟩
  | .ifThenElse _ _ w _ _, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .ifThenElse rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .ifThenElse rfl rfl hr⟩
  | .ghost w _, x, h => by
      simp only [Value.cyclicSet] at h
      obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
      refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
      · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
        exact ⟨_, β, a, b, d, e, .ghost rfl rfl hr⟩
      · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
        exact ⟨_, vis, β, f, ts, .ghost rfl rfl hr⟩
  | .cyclicMutBorrow ℓ' Α' β' a' b' d' e' w, x, h => by
      simp only [Value.cyclicSet, Set.mem_insert_iff] at h
      rcases h with rfl | h
      · refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
        · cases hx
          exact ⟨[], β', a', b', d', e', .base rfl rfl⟩
        · cases hx
      · obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
        refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
        · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
          exact ⟨_, β, a, b, d, e, .cyclicMutBorrow rfl rfl hr⟩
        · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
          exact ⟨_, vis, β, f, ts, .cyclicMutBorrow rfl rfl hr⟩
  | .cyclicResLoan vis' ℓ' Α' β₀' β' f' ts' w, x, h => by
      simp only [Value.cyclicSet, Set.mem_insert_iff] at h
      rcases h with rfl | h
      · refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
        · cases hx
        · cases hx
          exact ⟨[], vis', β', f', ts', .base rfl rfl⟩
      · obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet w h
        refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
        · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
          exact ⟨_, β, a, b, d, e, .cyclicResLoan rfl rfl hr⟩
        · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
          exact ⟨_, vis, β, f, ts, .cyclicResLoan rfl rfl hr⟩
  | .tuple vs, x, h => by
      simp only [Value.cyclicSet, mem_foldl_cyclicSet_iff] at h
      rcases h with h | ⟨w, hw, h⟩
      · simp at h
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet vs[i] h
        refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
        · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
          exact ⟨_, β, a, b, d, e, .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr⟩
        · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
          exact ⟨_, vis, β, f, ts, .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr⟩
  | .adt _ _ _ _ _ vs _, x, h => by
      simp only [Value.cyclicSet, mem_foldl_cyclicSet_iff] at h
      rcases h with h | ⟨w, hw, h⟩
      · simp at h
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        obtain ⟨h₁, h₂⟩ := Value.read_of_mem_cyclicSet vs[i] h
        refine ⟨fun ℓ Α_c c hx => ?_, fun ℓ Α_c β₀ c hx => ?_⟩
        · obtain ⟨P, β, a, b, d, e, hr⟩ := h₁ ℓ Α_c c hx
          exact ⟨_, β, a, b, d, e, .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr⟩
        · obtain ⟨P, vis, β, f, ts, hr⟩ := h₂ ℓ Α_c β₀ c hx
          exact ⟨_, vis, β, f, ts, .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr⟩
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem ‹_›); omega)

end BorrowCheck.LLBCA
