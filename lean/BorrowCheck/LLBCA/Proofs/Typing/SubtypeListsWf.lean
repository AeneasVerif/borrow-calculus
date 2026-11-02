/-
  BorrowCheck.LLBCA.Proofs.Typing.SubtypeListsWf — LLBCα subtyping in a sealed context
  only keeps or drops hidden lists

  `Value.ListsWf v`: the hidden lists of the ADT values read in `v` are duplicate-free and
  pairwise disjoint (at distinct paths), the per-value part of the second point of
  `hidden_wf`. `Value.ListsKept v v'`: `v'` satisfies it whenever `v` does, and
  `lists(v') ⊆ lists(v)`.

  `Subtype.listsKept`: a value subtyping derivation in a sealed context keeps every
  hidden list or drops it (sealed `hidden_step` neither folds to, nor hides with, a new
  non-empty list), so `Value.ListsKept v v'`. `subtypedValSequence.listsKept`: the same
  along a sealed sequence.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeHiddenLists

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The hidden list of `v` itself: `η⃗` for an ADT value, `[]` otherwise. Proof-only. -/
def Value.ownList : Value → List Lifetime
  | .adt _ _ _ _ _ _ ηs _ => ηs
  | _ => []

/-- The hidden lists of the ADT values read in `v` are duplicate-free and pairwise
    disjoint at distinct paths. Proof-only. -/
def Value.ListsWf (v : Value) : Prop :=
  ∀ (P P' : PathElems) (T T' : String) (n n' : Nat) (c c' : Bool)
    (a a' : Option (List (Option Lifetime))) (t t' : List BC.Value) (u u' : List Value)
    (ηs ηs' : List Lifetime) (p p' : Option BC.Value),
    Read v P (.adt T n c a t u ηs p) → Read v P' (.adt T' n' c' a' t' u' ηs' p') →
    ηs.Nodup ∧ (P ≠ P' → ηs.toFinset ∩ ηs'.toFinset = ∅)

/-- `v'` keeps the hidden lists of `v` or drops them: `Value.ListsWf` is transported
    and `lists(v') ⊆ lists(v)`. Proof-only. -/
def Value.ListsKept (v v' : Value) : Prop :=
  v.ListsWf → v'.ListsWf ∧ v'.hiddenLists ⊆ v.hiddenLists

theorem Value.ownList_of_read_nil {v : Value} {T : String} {n : Nat} {c : Bool}
    {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
    {ηs : List Lifetime} {p : Option BC.Value} (h : Read v [] (.adt T n c a t u ηs p)) :
    v.ownList = ηs := by
  rw [Read.det (.base rfl rfl) h]
  rfl

theorem Value.read_nil_of_mem_ownList {v : Value} {η : Lifetime} (h : η ∈ v.ownList) :
    ∃ T n c a t u p, Read v [] (.adt T n c a t u v.ownList p) := by
  cases v with
  | adt T n c a t u ηs p => exact ⟨T, n, c, a, t, u, p, .base rfl rfl⟩
  | lit | ifThenElse | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | box | bot | fnPtr | resLoan | cyclicResLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResBorrow =>
      simp [Value.ownList] at h

theorem Value.mem_hiddenLists_of_ownList {v : Value} {η : Lifetime} (h : η ∈ v.ownList) :
    η ∈ v.hiddenLists := by
  obtain ⟨T, n, c, a, t, u, p, hr⟩ := Value.read_nil_of_mem_ownList h
  exact Value.mem_hiddenLists.mpr ⟨[], T, n, c, a, t, u, v.ownList, p, hr, h⟩

private theorem mem_hiddenLists_of_read {v : Value} {S : PathElems} {T : String} {n : Nat}
    {c : Bool} {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
    {ηs : List Lifetime} {p : Option BC.Value} {η : Lifetime}
    (h : Read v S (.adt T n c a t u ηs p)) (hη : η ∈ ηs) : η ∈ v.hiddenLists :=
  Value.mem_hiddenLists.mpr ⟨S, T, n, c, a, t, u, ηs, p, h, hη⟩

/-- Two finite sets of lifetimes with no common member are disjoint. -/
theorem Lifetimes.inter_eq_empty_of {A B : Finset Lifetime} (h : ∀ z, z ∈ A → z ∈ B → False) :
    A ∩ B = ∅ :=
  Finset.eq_empty_of_forall_notMem fun z hz =>
    h z (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2

/-- A common member of two disjoint finite sets of lifetimes is absurd. -/
theorem Lifetimes.not_mem_of_inter_empty {A B : Finset Lifetime} (h : A ∩ B = ∅) {z : Lifetime}
    (hA : z ∈ A) (hB : z ∈ B) : False := by
  have hz : z ∈ A ∩ B := Finset.mem_inter.mpr ⟨hA, hB⟩
  rw [h] at hz
  exact Finset.notMem_empty z hz

/-! ### `Value.ListsWf` by the shape of `v` -/

theorem Value.ListsWf.child {v c : Value} {e : PathElem} (h : v.ListsWf)
    (hc : v.childAt e = some c) : c.ListsWf := by
  intro P P' T T' n n' c₁ c₂ a a' t t' u u' ηs ηs' p p' hr hr'
  obtain ⟨hnd, hdis⟩ := h (e :: P) (e :: P') T T' n n' c₁ c₂ a a' t t' u u' ηs ηs' p p'
    (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c, hc, hr'⟩)
  exact ⟨hnd, fun hne => hdis fun he => hne (List.cons.inj he).2⟩

theorem Value.ListsWf.ownList_nodup {v : Value} (h : v.ListsWf) : v.ownList.Nodup := by
  by_cases hnil : v.ownList = []
  · rw [hnil]
    exact List.nodup_nil
  · obtain ⟨η, hη⟩ := List.exists_mem_of_ne_nil _ hnil
    obtain ⟨T, n, c, a, t, u, p, hr⟩ := Value.read_nil_of_mem_ownList hη
    exact (h [] [] T T n n c c a a t t u u _ _ p p hr hr).1

theorem Value.ListsWf.ownList_inter_child {v c : Value} {e : PathElem} (h : v.ListsWf)
    (hc : v.childAt e = some c) : v.ownList.toFinset ∩ c.hiddenLists = ∅ := by
  refine Lifetimes.inter_eq_empty_of fun z hz hzc => ?_
  have hz' : z ∈ v.ownList := List.mem_toFinset.mp hz
  obtain ⟨T, n, c₀, a, t, u, p, hr⟩ := Value.read_nil_of_mem_ownList hz'
  obtain ⟨S, T', n', c', a', t', u', ηs', p', hr', hm⟩ := Value.mem_hiddenLists.mp hzc
  have hdis := (h [] (e :: S) T T' n n' c₀ c' a a' t t' u u' _ ηs' p p' hr
    (Read.cons_iff.mpr ⟨c, hc, hr'⟩)).2 (List.cons_ne_nil e S).symm
  exact Lifetimes.not_mem_of_inter_empty hdis hz (List.mem_toFinset.mpr hm)

theorem Value.ListsWf.child_inter_child {v c c' : Value} {e e' : PathElem} (h : v.ListsWf)
    (hne : e ≠ e') (hc : v.childAt e = some c) (hc' : v.childAt e' = some c') :
    c.hiddenLists ∩ c'.hiddenLists = ∅ := by
  refine Lifetimes.inter_eq_empty_of fun z hz hz' => ?_
  obtain ⟨S, T, n, c₀, a, t, u, ηs, p, hr, hm⟩ := Value.mem_hiddenLists.mp hz
  obtain ⟨S', T', n', c₁, a', t', u', ηs', p', hr', hm'⟩ := Value.mem_hiddenLists.mp hz'
  have hdis := (h (e :: S) (e' :: S') T T' n n' c₀ c₁ a a' t t' u u' ηs ηs' p p'
    (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)).2
    (fun he => hne (List.cons.inj he).1)
  exact Lifetimes.not_mem_of_inter_empty hdis (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hm')

/-- `Value.ListsWf` from the shape of `v`: its own list is duplicate-free, its children
    satisfy it, and the lists of its own list and of its children are pairwise
    disjoint. -/
theorem Value.ListsWf.of_node {v : Value} (hown : v.ownList.Nodup)
    (hch : ∀ e c, v.childAt e = some c → c.ListsWf ∧ v.ownList.toFinset ∩ c.hiddenLists = ∅)
    (hdis : ∀ e e' c c', e ≠ e' → v.childAt e = some c → v.childAt e' = some c' →
      c.hiddenLists ∩ c'.hiddenLists = ∅) :
    v.ListsWf := by
  intro P P' T T' n n' c₀ c₁ a a' t t' u u' ηs ηs' p p' hr hr'
  cases P with
  | nil =>
      have h0 := Value.ownList_of_read_nil hr
      refine ⟨h0 ▸ hown, fun hne => ?_⟩
      cases P' with
      | nil => exact absurd rfl hne
      | cons e' S' =>
          obtain ⟨w', hw', hrw'⟩ := Read.cons_iff.mp hr'
          refine Lifetimes.inter_eq_empty_of fun z hz hz' => ?_
          refine Lifetimes.not_mem_of_inter_empty (hch e' w' hw').2 (h0 ▸ hz) ?_
          exact mem_hiddenLists_of_read hrw' (List.mem_toFinset.mp hz')
  | cons e S =>
      obtain ⟨w, hw, hrw⟩ := Read.cons_iff.mp hr
      have hwf := (hch e w hw).1
      refine ⟨(hwf S S T T n n c₀ c₀ a a t t u u ηs ηs p p hrw hrw).1, fun hne => ?_⟩
      cases P' with
      | nil =>
          have h0 := Value.ownList_of_read_nil hr'
          refine Lifetimes.inter_eq_empty_of fun z hz hz' => ?_
          refine Lifetimes.not_mem_of_inter_empty (hch e w hw).2 (h0 ▸ hz') ?_
          exact mem_hiddenLists_of_read hrw (List.mem_toFinset.mp hz)
      | cons e' S' =>
          obtain ⟨w', hw', hrw'⟩ := Read.cons_iff.mp hr'
          by_cases he : e = e'
          · subst he
            rw [hw] at hw'
            cases hw'
            exact (hwf S S' T T' n n' c₀ c₁ a a' t t' u u' ηs ηs' p p' hrw hrw').2
              (fun hS => hne (by rw [hS]))
          · refine Lifetimes.inter_eq_empty_of fun z hz hz' => ?_
            refine Lifetimes.not_mem_of_inter_empty (z := z) (hdis e e' w w' he hw hw') ?_ ?_
            · exact mem_hiddenLists_of_read hrw (List.mem_toFinset.mp hz)
            · exact mem_hiddenLists_of_read hrw' (List.mem_toFinset.mp hz')

/-! ### `Value.ListsKept` -/

theorem Value.ListsKept.refl {v : Value} : Value.ListsKept v v :=
  fun h => ⟨h, Finset.Subset.rfl⟩

theorem Value.ListsKept.trans {v₀ v₁ v₂ : Value} (h₀₁ : Value.ListsKept v₀ v₁)
    (h₁₂ : Value.ListsKept v₁ v₂) : Value.ListsKept v₀ v₂ := fun h => by
  obtain ⟨h₁, hs₁⟩ := h₀₁ h
  obtain ⟨h₂, hs₂⟩ := h₁₂ h₁
  exact ⟨h₂, hs₂.trans hs₁⟩

/-- A node keeping or dropping its own list, whose children keep the lists of the
    children of the source at the same edges, keeps the lists. -/
theorem Value.ListsKept.of_node {v v' : Value}
    (hown : v'.ownList = v.ownList ∨ v'.ownList = [])
    (hch : ∀ e c', v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧ Value.ListsKept c c') :
    Value.ListsKept v v' := fun hw => by
  have hk : ∀ e c', v'.childAt e = some c' →
      ∃ c, v.childAt e = some c ∧ c'.ListsWf ∧ c'.hiddenLists ⊆ c.hiddenLists := by
    intro e c' h
    obtain ⟨c, hc, hkc⟩ := hch e c' h
    exact ⟨c, hc, hkc (hw.child hc)⟩
  have hownSub : v'.ownList.toFinset ⊆ v.ownList.toFinset := by
    rcases hown with h | h
    · rw [h]
    · rw [h]
      exact Finset.empty_subset _
  refine ⟨.of_node ?_ ?_ ?_, ?_⟩
  · rcases hown with h | h
    · rw [h]
      exact hw.ownList_nodup
    · rw [h]
      exact List.nodup_nil
  · intro e c' hc'
    obtain ⟨c, hc, hwc', hsub⟩ := hk e c' hc'
    refine ⟨hwc', Finset.subset_empty.mp ?_⟩
    rw [← hw.ownList_inter_child hc]
    exact Finset.inter_subset_inter hownSub hsub
  · intro e e' c₁' c₂' hne hc₁' hc₂'
    obtain ⟨c₁, hc₁, -, hsub₁⟩ := hk e c₁' hc₁'
    obtain ⟨c₂, hc₂, -, hsub₂⟩ := hk e' c₂' hc₂'
    refine Finset.subset_empty.mp ?_
    rw [← hw.child_inter_child hne hc₁ hc₂]
    exact Finset.inter_subset_inter hsub₁ hsub₂
  · refine Value.hiddenLists_subset_of (fun T n cons αs? τs υs ηs τ_h_0? he η hη => ?_) ?_
    · subst he
      exact Value.mem_hiddenLists_of_ownList (List.mem_toFinset.mp
        (hownSub (List.mem_toFinset.mpr hη)))
    · intro e c' hc'
      obtain ⟨c, hc, -, hsub⟩ := hk e c' hc'
      exact hsub.trans (Value.hiddenLists_childAt hc)

/-- A source unwrapped to one of its children. -/
theorem Value.ListsKept.child_left {v u v' : Value} {e : PathElem} (hc : v.childAt e = some u)
    (hk : Value.ListsKept u v') : Value.ListsKept v v' := fun hw => by
  obtain ⟨h₁, hs⟩ := hk (hw.child hc)
  exact ⟨h₁, hs.trans (Value.hiddenLists_childAt hc)⟩

/-- A target wrapping a single child, with no own list. -/
theorem Value.ListsKept.wrap_right {v u' v' : Value} {e₀ : PathElem}
    (hk : Value.ListsKept v u') (hown : v'.ownList = [])
    (hch : ∀ e c, v'.childAt e = some c → e = e₀ ∧ c = u') : Value.ListsKept v v' := fun hw => by
  obtain ⟨hu', hsub⟩ := hk hw
  refine ⟨.of_node ?_ ?_ ?_, ?_⟩
  · rw [hown]
    exact List.nodup_nil
  · intro e c hc
    obtain ⟨-, rfl⟩ := hch e c hc
    refine ⟨hu', ?_⟩
    rw [hown]
    rfl
  · intro e e' c c' hne hc hc'
    exact absurd ((hch e c hc).1.trans (hch e' c' hc').1.symm) hne
  · refine Value.hiddenLists_subset_of (fun T n cons αs? τs υs ηs τ_h_0? he η hη => ?_) ?_
    · subst he
      simp only [Value.ownList] at hown
      subst hown
      cases hη
    · intro e c hc
      obtain ⟨-, rfl⟩ := hch e c hc
      exact hsub

/-- A target without children and own list. -/
theorem Value.ListsKept.of_leaf {v v' : Value} (hown : v'.ownList = [])
    (hch : ∀ e, v'.childAt e = none) : Value.ListsKept v v' := fun _ => by
  refine ⟨.of_node ?_ ?_ ?_, ?_⟩
  · rw [hown]
    exact List.nodup_nil
  · intro e c hc
    rw [hch e] at hc
    cases hc
  · intro e e' c c' _ hc
    rw [hch e] at hc
    cases hc
  · refine Value.hiddenLists_subset_of (fun T n cons αs? τs υs ηs τ_h_0? he η hη => ?_) ?_
    · subst he
      simp only [Value.ownList] at hown
      subst hown
      cases hη
    · intro e c hc
      rw [hch e] at hc
      cases hc

/-- A sealed `hidden_step` keeps the list or drops it. -/
theorem LftCtx.HiddenStep.keep_of_sealed {Γ : LftCtx} {cons cons' : Bool}
    {ηs ηs' : List Lifetime} (h : Γ.HiddenStep cons ηs cons' ηs') (hs : Γ.sealed = true) :
    ηs' = ηs ∨ ηs' = [] := by
  rcases h with ⟨-, -, he | he | ⟨-, -, -, hse⟩⟩ | ⟨-, -, -, -, -, hse⟩ | ⟨-, -, he⟩ |
      ⟨-, -, he, -⟩
  · exact Or.inl he
  · exact Or.inr he
  · rw [hs] at hse
    cases hse
  · by_cases hnil : ηs' = []
    · exact Or.inr hnil
    · have hf := hse hnil
      rw [hs] at hf
      cases hf
  · exact Or.inl he
  · exact Or.inr he

/-! ### Single-child values -/

private theorem childAt_box' {t c : Value} {e : PathElem}
    (h : (Value.box t).childAt e = some c) : e = .deref ∧ c = t := by
  cases e with
  | deref => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_mutBorrow' {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {t c : Value} {e : PathElem}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p t).childAt e = some c) : e = .deref ∧ c = t := by
  cases e with
  | deref => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_cyclicMutBorrow' {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {t c : Value} {e : PathElem}
    (h : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c t).childAt e = some c) :
    e = .cycle ∧ c = t := by
  cases e with
  | cycle => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_virtualMutLoan' {α₀ α : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} {t c : Value} {e : PathElem}
    (h : (Value.virtualMutLoan α₀ α t τ_f τs).childAt e = some c) : e = .loan ∧ c = t := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_fakeMutLoan' {α : Option Lifetime} {t c : Value} {e : PathElem}
    (h : (Value.fakeMutLoan α t).childAt e = some c) : e = .loan ∧ c = t := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_shrLoan' {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {t c : Value} {e : PathElem} (h : (Value.shrLoan vis ℓ α t).childAt e = some c) :
    e = .loan ∧ c = t := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_resLoan' {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {t c : Value}
    {e : PathElem}
    (h : (Value.resLoan res ℓ α₀ α τ_p t vis β₀ β τ_f τs).childAt e = some c) :
    e = .loan ∧ c = t := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_activatedResLoan' {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    {t c : Value} {e : PathElem}
    (h : (Value.activatedResLoan α τ_p τ_c β τ_f t).childAt e = some c) :
    e = .loan ∧ c = t := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_activatedResBorrow' {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    {t c : Value} {e : PathElem}
    (h : (Value.activatedResBorrow α τ_p β τ_f t).childAt e = some c) :
    e = .loan ∧ c = t := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_cyclicResLoan' {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    {t c : Value} {e : PathElem}
    (h : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs t).childAt e = some c) :
    e = .loan ∧ c = t := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_botSome' {τ : BC.Value} {t c : Value} {e : PathElem}
    (h : (Value.bot (some t) τ).childAt e = some c) : e = .bot ∧ c = t := by
  cases e with
  | bot => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_ifThenElse' {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value}
    {t c : Value} {e : PathElem} (h : (Value.ifThenElse s b t τ_i_0 τ).childAt e = some c) :
    e = .ifThenElse ∧ c = t := by
  cases e with
  | ifThenElse => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h

/-- Wrapping the target in a fake mutable loan keeps the lists. -/
theorem Value.ListsKept.fakeMutLoan_right {v u : Value} (α : Option Lifetime)
    (hk : Value.ListsKept v u) : Value.ListsKept v (.fakeMutLoan α u) :=
  .wrap_right hk rfl fun _ _ h => childAt_fakeMutLoan' h

/-- Wrapping the target in a cyclic mutable borrow keeps the lists. -/
theorem Value.ListsKept.cyclicMutBorrow_right {v u : Value} (ℓ : LoanId) (Α_c : BC.LftSet)
    (α : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value)
    (hk : Value.ListsKept v u) :
    Value.ListsKept v (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c u) :=
  .wrap_right hk rfl fun _ _ h => childAt_cyclicMutBorrow' h

/-- Wrapping the target in a mutable borrow keeps the lists. -/
theorem Value.ListsKept.mutBorrow_right {v u : Value} (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Value) (hk : Value.ListsKept v u) :
    Value.ListsKept v (.mutBorrow ℓ α₀ α τ_p_0 τ_p u) :=
  .wrap_right hk rfl fun _ _ h => childAt_mutBorrow' h

/-- Wrapping the target in an activated reserved borrow keeps the lists. -/
theorem Value.ListsKept.activatedResBorrow_right {v u : Value} (α β : Option Lifetime)
    (τ_p τ_f : BC.Value) (hk : Value.ListsKept v u) :
    Value.ListsKept v (.activatedResBorrow α τ_p β τ_f u) :=
  .wrap_right hk rfl fun _ _ h => childAt_activatedResBorrow' h

/-- Wrapping the target in an activated reserved loan keeps the lists. -/
theorem Value.ListsKept.activatedResLoan_right {v u : Value} (α β : Option Lifetime)
    (τ_p τ_c τ_f : BC.Value) (hk : Value.ListsKept v u) :
    Value.ListsKept v (.activatedResLoan α τ_p τ_c β τ_f u) :=
  .wrap_right hk rfl fun _ _ h => childAt_activatedResLoan' h

/-- Wrapping the target in a cyclic reserved loan keeps the lists. -/
theorem Value.ListsKept.cyclicResLoan_right {v u : Value} (vis : Bool) (ℓ : LoanId)
    (Α_c : BC.LftSet) (β₀ β : Lifetime) (τ_f : BC.Value) (τs : List BC.Value)
    (hk : Value.ListsKept v u) :
    Value.ListsKept v (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs u) :=
  .wrap_right hk rfl fun _ _ h => childAt_cyclicResLoan' h

/-- Unwrapping the current value of a reserved loan. -/
theorem Value.ListsKept.resLoan_left {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {u v' : Value}
    (hk : Value.ListsKept u v') :
    Value.ListsKept (.resLoan res ℓ α₀ α τ_p u vis β₀ β τ_f τs) v' :=
  .child_left (e := .loan) rfl hk

/-- Unwrapping the current value of a cyclic reserved loan. -/
theorem Value.ListsKept.cyclicResLoan_left {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {u v' : Value}
    (hk : Value.ListsKept u v') :
    Value.ListsKept (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs u) v' :=
  .child_left (e := .loan) rfl hk

/-- Unwrapping the content of a mutable borrow. -/
theorem Value.ListsKept.mutBorrow_left {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {u v' : Value} (hk : Value.ListsKept u v') :
    Value.ListsKept (.mutBorrow ℓ α₀ α τ_p_0 τ_p u) v' :=
  .child_left (e := .deref) rfl hk

/-- Same single edge on both sides, no own list in the target. -/
private theorem keep_unary {v v' u u' : Value} {e₀ : PathElem}
    (hv : v.childAt e₀ = some u) (hown : v'.ownList = [])
    (hch : ∀ e c, v'.childAt e = some c → e = e₀ ∧ c = u') (hk : Value.ListsKept u u') :
    Value.ListsKept v v' :=
  Value.ListsKept.child_left hv (Value.ListsKept.wrap_right hk hown hch)

/-- Children at field edges kept pointwise. -/
private theorem keep_fields {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (ih : ∀ k (hk : k < vs.length), Value.ListsKept vs[k] (vs'[k]'(hlen ▸ hk)))
    (k : Nat) (c' : Value) (h : vs'[k]? = some c') :
    ∃ c, vs[k]? = some c ∧ Value.ListsKept c c' := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨vs[k]'(hlen ▸ hk), List.getElem?_eq_getElem _, ih k (hlen ▸ hk)⟩

/-- **LLBCα subtyping in a sealed context keeps or drops the hidden lists**:
    `Value.ListsWf` is transported and `lists(v') ⊆ lists(v)`. -/
theorem Subtype.listsKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') (hs : Γ.sealed = true) :
    Value.ListsKept v v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Γ _ _ v v' _ => Γ.sealed = true → Value.ListsKept v v')
    (motive_2 := fun _ _ _ _ _ => True)
  case refl =>
    intro Γ Α Λ v v' he _
    subst he
    exact .refl
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hs
    exact (ih₀₁ hs).trans (ih₁₂ hs)
  case literalValue =>
    intro Γ Α Λ v v' lit hv hv' _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case symbolicElim =>
    intro Γ Α Λ v v' s v_lit hv hv' _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case symbolicSubtype =>
    intro Γ Α Λ v v' s vis v_lit v'_lit hv hv' hsubLit ih _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case fnPtr =>
    intro Γ Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hshape hs' _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case fnPtr => intros; trivial
  case ifThenElse =>
    intro Γ Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hinner ht ih hs
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_ifThenElse' h) (ih hs)
  case mutBorrow =>
    intro Γ Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c hv hv' hα hpromise hsubInner ih hs
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_mutBorrow' h) (ih hs)
  case deadMutBorrow =>
    intro Γ Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c hv hv' hα hpromise hcurrent _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case shrBorrow =>
    intro Γ Α Λ v v' ℓ α₀ τ₀ α β τ τ' hv hv' hα hshared _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case deadShrBorrow =>
    intro Γ Α Λ v v' α β τ₀ τ τ' hv hv' hα hshared _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case mutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs' hv hv' hα hprefix hseq hdead _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case cyclicMutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ Α_c α β τ_f τs τs' hv hv' hα hprefix hseq hdead _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case cyclicMutBorrow =>
    intro Γ Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hv hv' hα hpromise hcurrent _
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_cyclicMutBorrow' h) .refl
  case virtualMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α₀ α β τ_f τs τs' hv hv' hα hprefix hsubInner hseq
      hbase hforget ih _ hs
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_virtualMutLoan' h) (ih hs)
  case fakeMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α β hv hv' hα hsubInner ih hs
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_fakeMutLoan' h) (ih hs)
  case fakeMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α hv hdead hsubInner ih hs
    subst hv
    exact Value.ListsKept.child_left (e := .loan) rfl (ih hs)
  case shrLoan =>
    intro Γ Α Λ v v' v_inner v'_inner vis vis' ℓ α β hv hv' hα hhidden hsubInner ih _
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_shrLoan' h) (ih rfl)
  case shrLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih _
    subst hv
    exact Value.ListsKept.child_left (e := .loan) rfl (ih rfl)
  case box =>
    intro Γ Α Λ v v' v_inner v'_inner hv hv' hsubInner ih hs
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_box' h) (ih hs)
  case tuple =>
    intro Γ Α Λ v v' vs vs' hv hv' hlen hsubs ih hs
    subst hv
    subst hv'
    refine .of_node (Or.inl rfl) (fun e c' h => ?_)
    cases e with
    | field k => exact keep_fields hlen (fun k hk => ih k hk hs) k c' h
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  case bot =>
    intro Γ Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner hforget hcompat ih _ hs
    subst hv
    subst hv'
    exact Value.ListsKept.wrap_right (ih hs) rfl (fun _ _ h => childAt_botSome' h)
  case botBotEmpty =>
    intro Γ Α Λ v v' τ τ_b hv hv' hcompat _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case botBotValue =>
    intro Γ Α Λ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner hforget hinnerCompat ih _ hs
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_botSome' h) (ih hs)
  case virtualMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α τ_f τs hv hv' hlive hsubInner hforget hbase hseq ih _ hs
    subst hv
    subst hv'
    exact Value.ListsKept.wrap_right (ih hs) rfl (fun _ _ h => childAt_virtualMutLoan' h)
  case fakeMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih hs
    subst hv
    subst hv'
    exact Value.ListsKept.wrap_right (ih hs) rfl (fun _ _ h => childAt_fakeMutLoan' h)
  case shrLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh hvalueFresh hhidden hsubInner ih _
    subst hv
    subst hv'
    exact Value.ListsKept.wrap_right (ih rfl) rfl (fun _ _ h => childAt_shrLoan' h)
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α₀ α τ_f τ_seq vl hv hdead hlen hfirst hlast hsubs htos ih _
    subst hv
    have hchain : ∀ i (hi : i ≤ (τ_f :: τ_seq).length),
        Value.ListsKept vl[0] (vl[i]'(by omega)) := by
      intro i hi
      induction i with
      | zero => exact .refl
      | succ i ihIndex =>
          exact (ihIndex (Nat.le_of_succ_le hi)).trans (ih i (Nat.lt_of_succ_le hi) rfl)
    have hl := hchain (τ_f :: τ_seq).length (Nat.le_refl _)
    rw [hfirst, hlast] at hl
    exact Value.ListsKept.child_left (e := .loan) rfl hl
  case adt =>
    intro Γ Α Λ v v' T n cons cons' αs αs' τs τs' vs vs' ηs ηs' τ_h_0? τ'_h_0?
      hv hv' hshape hshape' hhid hlenη hlenττ' hcompatτ hbcsub hpinCons hpin hlen hfieldsub
      hfieldTypes ih hs
    subst hv
    subst hv'
    refine .of_node (hhid.keep_of_sealed hs) (fun e c' h => ?_)
    cases e with
    | field k => exact keep_fields hlen (fun k hk => ih k hk hs) k c' h
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  case resLoan =>
    intro Γ Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs' hd hf ht hvis ih ihf hs
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_resLoan' h) (ih hs)
  case resBorrow =>
    intro Γ Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs' hf hres _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case cyclicResLoan =>
    intro Γ Α Λ v v' c vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs' hd _
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_cyclicResLoan' h) .refl
  case cyclicResBorrow =>
    intro Γ Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs' _
    subst hv'
    exact .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case activatedResLoan =>
    intro Γ Α Λ v v' l l' α α' β β' p p' c c' f f' hv hv' hs' hd hi ht ih hs
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_activatedResLoan' h) (ih hs)
  case activatedResBorrow =>
    intro Γ Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs' hi ht ih hs
    subst hv
    subst hv'
    exact keep_unary rfl rfl (fun _ _ h => childAt_activatedResBorrow' h) (ih hs)
  case activatedResLoanLeft =>
    intro Γ Α Λ v v' l α β p c f hv hd hi ht ih hs
    subst hv
    exact Value.ListsKept.child_left (e := .loan) rfl (ih hs)
  case ghost =>
    intro Γ Α Λ v v' hf _ hs
    exact absurd (hf.symm.trans hs) (by decide)
  case activatedResBorrowLeft =>
    intro Γ Α Λ v v' b α β p f hv hd hi ht ih hs
    subst hv
    exact Value.ListsKept.child_left (e := .loan) rfl (ih hs)
  case activatedResLoanRight =>
    intro Γ Α Λ v v' α β p c f hv hd hpc hcf ht _
    subst hv
    exact Value.ListsKept.wrap_right .refl rfl (fun _ _ h => childAt_activatedResLoan' h)
  case activatedResBorrowRight =>
    intro Γ Α Λ v v' α β p f hv ht _
    subst hv
    exact Value.ListsKept.wrap_right .refl rfl (fun _ _ h => childAt_activatedResBorrow' h)
  case lit => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial
  case ifThenElse => intros; trivial
  exact hs

/-- A value subtyping sequence in a sealed context keeps or drops the hidden lists. -/
theorem subtypedValSequence.listsKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v_f : Value} {τ_seq : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v τ_seq v_f) (hs : Γ.sealed = true) :
    Value.ListsKept v v_f := by
  induction τ_seq generalizing Γ Λ v with
  | nil =>
      simp only [subtypedValSequence] at h
      subst h
      exact .refl
  | cons τ τ_seq ih =>
      obtain ⟨v', hsub, -, -, hrest⟩ := h
      exact (hsub.listsKept hs).trans (ih hrest rfl)

end BorrowCheck.LLBCA

end
