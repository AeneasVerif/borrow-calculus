/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.DetachDeadBorrow — facts for the simulation of
  Reorg-DetachDeadBorrow

  Reorg-DetachDeadBorrow (`doc/Proofs/llbca.typ`, § Reorganizations) replaces the hidden
  initial lifetime `α₀` of a mutable borrow that BC sees as dead, and of its loan, by a fresh
  hidden lifetime `α'`. The content of the borrow is checked under the enclosing shared-loan
  set filtered at the initial lifetime (`filterLe(Γ, α₀, Α)`, `Value.WellFormed`). Both `α₀`
  and `α'` are live and unconstrained, so both filters are empty as soon as no enclosing shared
  loan has the lifetime `α₀`; the content is then well formed under any enclosing set.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EntryFacts
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewPath

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The filter at a live lifetime that is the end of no constraint is empty unless the
    lifetime itself is in the filtered set. -/
theorem LftSet.filterLe_eq_empty_of_unconstrained {Γ : LftCtx} {α₀ : Lifetime}
    {Α : BC.LftSet} (hlive : α₀ ∈ Γ.live)
    (hfree : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ≠ α₀ ∧ β ≠ α₀)
    (hnotin : some α₀ ∉ Α) :
    BC.LftSet.filterLe Γ.toLftCtx (some α₀) Α = ∅ := by
  ext β
  simp only [Finset.notMem_empty, iff_false]
  intro hβ
  obtain ⟨hl, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  rcases LftCtx.le_eq_or_dead_of_unconstrained (fun a b hc => (hfree a b hc).2) hle with
    heq | hdead
  · subst heq
    have hγeq := LftCtx.le_eq_of_unconstrained hlive (fun a b hc => (hfree a b hc).1) hβγ
    subst hγeq
    exact hnotin hγ
  · exact hl.not_dead hdead

/-- The content of a mutable borrow whose initial lifetime is live and unconstrained, below no
    enclosing shared loan of that lifetime, is well formed under any enclosing shared-loan set:
    in particular under the filter at the fresh lifetime of Reorg-DetachDeadBorrow. -/
theorem Value.WellFormed.of_filterLe_unconstrained {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α₀ : Lifetime} {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ (BC.LftSet.filterLe Γ.toLftCtx (some α₀) Α) allowDead)
    (hlive : α₀ ∈ Γ.live)
    (hfree : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ≠ α₀ ∧ β ≠ α₀)
    (hnotin : some α₀ ∉ Α) :
    v.WellFormed D Δ Γ Α' allowDead := by
  rw [LftSet.filterLe_eq_empty_of_unconstrained hlive hfree hnotin] at h
  exact h.of_empty_alpha

/-- The lifetimes of the BC view of a value reached along a view path are lifetimes of the BC
    view of the root. -/
theorem Value.ViewPath.lifetimes_subset {v w : Value} {P : PathElems}
    (hp : Value.ViewPath v P w) : w.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  induction hp with
  | base _ hw =>
      subst hw
      exact Finset.Subset.refl _
  | derefBox hv _ _ ih =>
      subst hv
      simp only [Value.toBC, BC.Value.lifetimes]
      exact ih
  | derefMutBorrow hv _ _ ih =>
      subst hv
      simp only [Value.toBC, BC.Value.lifetimes]
      exact ih.trans Finset.subset_union_right
  | fakeMutLoan hv _ _ ih =>
      subst hv
      simp only [Value.toBC, BC.Value.lifetimes]
      exact ih.trans Finset.subset_union_right
  | @shrLoan v w P vis ℓ α v₀ Q hv _ _ ih =>
      subst hv
      cases vis with
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          exact ih.trans Finset.subset_union_right
      | false =>
          simp only [Value.toBC]
          exact ih
  | @ifThenElse v w P s b v₀ τ_i_0 τ Q hv _ _ ih =>
      subst hv
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Value.lifetimes]
          exact ih.trans Finset.subset_union_left
      | false =>
          simp only [Value.toBC, if_neg Bool.false_ne_true, BC.Value.lifetimes]
          exact ih.trans Finset.subset_union_right
  | resLoan hv _ _ ih =>
      subst hv
      simp only [Value.toBC, BC.Value.lifetimes]
      intro x hx
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (ih hx)))
  | fieldTuple hv hget _ _ ih =>
      subst hv
      simp only [Value.toBC, BC.Value.lifetimes]
      intro x hx
      exact BC.Values.mem_foldl_lifetimes_iff.mpr
        (Or.inr ⟨_, List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩, ih hx⟩)
  | fieldAdt hv hget _ _ ih =>
      subst hv
      simp only [Value.toBC, BC.Value.lifetimes]
      intro x hx
      exact BC.Values.mem_foldl_lifetimes_iff.mpr
        (Or.inr ⟨_, List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩, ih hx⟩)

/-- Along a view path, a live lifetime that is the end of no constraint enters the enclosing
    shared-loan set only as the lifetime of a shared loan that BC sees: it is in the set of the
    root or in the BC view of the root. -/
theorem Value.ViewPath.mem_alphaAt_unconstrained {Γ : LftCtx} {α₀ : Lifetime}
    (hlive : α₀ ∈ Γ.live)
    (hfree : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ≠ α₀ ∧ β ≠ α₀)
    {v w : Value} {P : PathElems} (hp : Value.ViewPath v P w) :
    ∀ {Α : BC.LftSet}, some α₀ ∈ Value.alphaAt Γ.toLftCtx Α v P →
      some α₀ ∈ Α ∨ α₀ ∈ v.toBC.lifetimes := by
  have hfiltered : ∀ {μ : Option Lifetime} {Α : BC.LftSet},
      some α₀ ∈ BC.LftSet.filterLe Γ.toLftCtx μ Α → some α₀ ∈ Α := by
    intro μ Α hmem
    obtain ⟨-, -, γ, hγ, hle⟩ := BC.LftSet.mem_filterLe.mp hmem
    have hγeq := LftCtx.le_eq_of_unconstrained hlive (fun a b hc => (hfree a b hc).1) hle
    subst hγeq
    exact hγ
  induction hp with
  | base hP hw =>
      subst hP hw
      intro Α hmem
      exact Or.inl hmem
  | derefBox hv hP _ ih =>
      subst hv hP
      intro Α hmem
      simp only [Value.alphaAt] at hmem
      simp only [Value.toBC, BC.Value.lifetimes]
      exact ih hmem
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      intro Α hmem
      simp only [Value.alphaAt] at hmem
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
      rcases ih hmem with h | h
      · exact Or.inl (hfiltered h)
      · exact Or.inr (Or.inr h)
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      intro Α hmem
      simp only [Value.alphaAt] at hmem
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
      rcases ih hmem with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  | @shrLoan v w P vis ℓ α v₀ Q hv hP _ ih =>
      subst hv hP
      intro Α hmem
      simp only [Value.alphaAt] at hmem
      cases vis with
      | true =>
          simp only [if_true] at hmem
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
          rcases ih hmem with h | h
          · rcases Finset.mem_insert.mp h with heq | h
            · subst heq
              exact Or.inr (Or.inl (by
                simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
            · exact Or.inl h
          · exact Or.inr (Or.inr h)
      | false =>
          simp only [Bool.false_eq_true, if_false] at hmem
          simp only [Value.toBC]
          exact ih hmem
  | @ifThenElse v w P s b v₀ τ_i_0 τ Q hv hP _ ih =>
      subst hv hP
      intro Α hmem
      simp only [Value.alphaAt] at hmem
      rcases ih hmem with h | h
      · exact Or.inl h
      · cases b with
        | true =>
            simp only [Value.toBC, ↓reduceIte, BC.Value.lifetimes, Finset.mem_union]
            exact Or.inr (Or.inl h)
        | false =>
            simp only [Value.toBC, if_neg Bool.false_ne_true, BC.Value.lifetimes,
              Finset.mem_union]
            exact Or.inr (Or.inr h)
  | resLoan hv hP _ ih =>
      subst hv hP
      intro Α hmem
      simp only [Value.alphaAt] at hmem
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
      rcases ih hmem with h | h
      · exact Or.inl (hfiltered h)
      · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  | fieldTuple hv hget hP _ ih =>
      subst hv hP
      intro Α hmem
      simp only [Value.alphaAt, hget] at hmem
      rcases ih hmem with h | h
      · exact Or.inl h
      · simp only [Value.toBC, BC.Value.lifetimes]
        exact Or.inr (BC.Values.mem_foldl_lifetimes_iff.mpr
          (Or.inr ⟨_, List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩, h⟩))
  | fieldAdt hv hget hP _ ih =>
      subst hv hP
      intro Α hmem
      simp only [Value.alphaAt, hget] at hmem
      rcases ih hmem with h | h
      · exact Or.inl h
      · simp only [Value.toBC, BC.Value.lifetimes]
        exact Or.inr (BC.Values.mem_foldl_lifetimes_iff.mpr
          (Or.inr ⟨_, List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩, h⟩))

/-- A hidden lifetime is not in the enclosing shared-loan set of a position on a view path of
    a value whose BC view mentions no hidden lifetime (point 3 of `hidden_wf` for a named
    binding), the root being checked with no enclosing shared loan. So, by
    `Value.WellFormed.of_filterLe_unconstrained`, the content of a mutable borrow at that
    position with a hidden initial lifetime is well formed under any enclosing set. -/
theorem Value.ViewPath.not_mem_alphaAt_hidden {Γ : LftCtx} {α₀ : Lifetime}
    (hw : Γ.HiddenCtxWf) (hα₀ : α₀ ∈ Γ.hidden) {v w : Value} {P : PathElems}
    (hp : Value.ViewPath v P w) (hvis : v.toBC.lifetimes ∩ Γ.hidden = ∅) :
    some α₀ ∉ Value.alphaAt Γ.toLftCtx ∅ v P := by
  intro hmem
  have hfree : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ≠ α₀ ∧ β ≠ α₀ :=
    fun α β hc => ⟨fun he => (hw.2.2 α β hc).1 (he ▸ hα₀), fun he => (hw.2.2 α β hc).2 (he ▸ hα₀)⟩
  rcases hp.mem_alphaAt_unconstrained (hw.1 hα₀) hfree hmem with h | h
  · exact Finset.notMem_empty _ h
  · have hin : α₀ ∈ v.toBC.lifetimes ∩ Γ.hidden := Finset.mem_inter.mpr ⟨h, hα₀⟩
    rw [hvis] at hin
    exact Finset.notMem_empty _ hin

end BorrowCheck.LLBCA
