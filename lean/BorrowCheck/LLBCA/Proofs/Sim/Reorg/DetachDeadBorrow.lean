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
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.EnlargeRead
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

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

/-! ### The lifetime context after Reorg-DetachDeadBorrow -/

/-- The context of Reorg-DetachDeadBorrow, `Γ' = {live = Γ.live ∪ {α'}, frozen = Γ.frozen,
    constraints = Γ.constraints, hidden = Γ.hidden ∪ {α'}}`, keeps the first point of
    `hidden_wf`: `α'` is fresh, so it is neither frozen nor constrained. -/
theorem LftCtx.HiddenCtxWf.detach {Γ Γ' : LftCtx} {α' : Lifetime} (h : Γ.HiddenCtxWf)
    (hfresh : BC.LftCtx.fresh Γ.toLftCtx α')
    (hrec : Γ'.IsRecord (Γ.live ∪ {α'}) Γ.frozen Γ.constraints (Γ.hidden ∪ {α'})) :
    Γ'.HiddenCtxWf := by
  obtain ⟨hl, hf, hc, hh⟩ := hrec
  refine ⟨?_, ?_, fun α β hαβ => ?_⟩
  · rw [hh, hl]
    exact Finset.union_subset_union h.1 (subset_refl _)
  · rw [hh, hf, Finset.union_inter_distrib_right, h.2.1, Finset.empty_union,
      Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx', hxf⟩ := Finset.mem_inter.mp hx
    rw [Finset.mem_singleton.mp hx'] at hxf
    exact hfresh.2.1 hxf
  · rw [hc] at hαβ
    obtain ⟨hα, hβ⟩ := h.2.2 α β hαβ
    obtain ⟨hsα, hsβ⟩ := hfresh.2.2 _ hαβ
    rw [hh]
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hα hm
      · exact hsα (Finset.mem_singleton.mp hm)
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hβ hm
      · exact hsβ (Finset.mem_singleton.mp hm)

/-- **BC sees the same lifetime context after Reorg-DetachDeadBorrow**: `α'` is added to the
    live and to the hidden lifetimes. -/
theorem LftCtx.toBC_detach {Γ Γ' : LftCtx} {α' : Lifetime} (h : Γ.HiddenCtxWf)
    (hfresh : BC.LftCtx.fresh Γ.toLftCtx α')
    (hrec : Γ'.IsRecord (Γ.live ∪ {α'}) Γ.frozen Γ.constraints (Γ.hidden ∪ {α'})) :
    Γ'.toBC = Γ.toBC := by
  have h' := h.detach hfresh hrec
  obtain ⟨hl, hf, hc, hh⟩ := hrec
  refine bcLftCtx_ext ?_ ?_ ?_
  · rw [h'.toBC_live, h.toBC_live, hl, hh]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact ⟨hx, fun hm => hn (Or.inl hm)⟩
      · exact absurd (Or.inr hx) hn
    · rintro ⟨hx, hn⟩
      refine ⟨Or.inl hx, fun hm => ?_⟩
      rcases hm with hm | hm
      · exact hn hm
      · subst hm
        exact hfresh.1 hx
  · rw [h'.toBC_frozen, h.toBC_frozen, hf]
  · rw [h'.toBC_constraints, h.toBC_constraints, hc]

/-! ### The BC view after Reorg-DetachDeadBorrow

The retained loan `ML(vis, ℓ, α₀, α₀, τ_f, τ⃗_s)` is visible (`vis = false` would need
`dead(α₀)`, but `α₀` is hidden, hence live), so its BC view `mutLoan α₀ …` changes to
`mutLoan α' …`. BC only sees the named bindings of the current frame, whose views avoid the
hidden lifetimes (`hidden_wf`): the loan is therefore in an anonymous binding, in an outer frame,
or below an entry whose BC view does not contain it, and `toBC(Ω)` is unchanged. -/

/-- Proof-only: the entries whose BC view does not contain the child (`var` payload, `⊥`
    content, the retained values of a virtual mutable loan, a cyclic mutable borrow, a cyclic
    reserved loan, an activated reserved borrow or loan, the content of a reserved loan with
    `res = false`, and the fields of a folded ADT). -/
inductive Value.OffViewChild : Value → PathElem → Value → Prop where
  | var : ∀ {v c : Value} {e : PathElem} {a : String},
      v = .var a c → e = .var → OffViewChild v e c
  | bot : ∀ {v c : Value} {e : PathElem} {τ : BC.Value},
      v = .bot (some c) τ → e = .bot → OffViewChild v e c
  | virtualMutLoan : ∀ {v c : Value} {e : PathElem} {α₀ α : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
      v = .virtualMutLoan α₀ α c τ_f τs → e = .loan → OffViewChild v e c
  | cyclicMutBorrow : ∀ {v c : Value} {e : PathElem} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c → e = .cycle → OffViewChild v e c
  | cyclicResLoan : ∀ {v c : Value} {e : PathElem} {vis : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c → e = .loan → OffViewChild v e c
  | activatedResBorrow : ∀ {v c : Value} {e : PathElem} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f c → e = .loan → OffViewChild v e c
  | activatedResLoan : ∀ {v c : Value} {e : PathElem} {α β : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value},
      v = .activatedResLoan α τ_p τ_c β τ_f c → e = .loan → OffViewChild v e c
  | resLoan : ∀ {v c : Value} {e : PathElem} {vis : Bool} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      v = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs → e = .loan → OffViewChild v e c
  | fieldAdt : ∀ {v c : Value} {e : PathElem} {T : String} {n : Nat}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {f : Nat},
      v = .adt T n false αs? τs υs ηs τ_h_0? → υs[f]? = some c → e = .field f →
      OffViewChild v e c

/-- **A read is a view path, or crosses an entry whose BC view does not contain the child.** -/
theorem Read.viewPath_or_offView {v w : Value} {P : PathElems} (h : Read v P w) :
    Value.ViewPath v P w ∨
      ∃ (Q R : PathElems) (e : PathElem) (u c : Value),
        P = Q ++ e :: R ∧ Value.ViewPath v Q u ∧ Value.OffViewChild u e c ∧ Read c R w := by
  induction h with
  | base hP hw => exact Or.inl (.base hP hw)
  | var hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .var, _, _, rfl, .base rfl rfl, .var hv rfl, hr⟩
  | derefBox hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.derefBox hv rfl hk)
      · exact Or.inr ⟨.deref :: Q, R, e, u, c, rfl, .derefBox hv rfl hk, hu, hr⟩
  | derefMutBorrow hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.derefMutBorrow hv rfl hk)
      · exact Or.inr ⟨.deref :: Q, R, e, u, c, rfl, .derefMutBorrow hv rfl hk, hu, hr⟩
  | cyclicMutBorrow hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .cycle, _, _, rfl, .base rfl rfl, .cyclicMutBorrow hv rfl, hr⟩
  | virtualMutLoan hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .loan, _, _, rfl, .base rfl rfl, .virtualMutLoan hv rfl, hr⟩
  | fakeMutLoan hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.fakeMutLoan hv rfl hk)
      · exact Or.inr ⟨.loan :: Q, R, e, u, c, rfl, .fakeMutLoan hv rfl hk, hu, hr⟩
  | bot hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .bot, _, _, rfl, .base rfl rfl, .bot hv rfl, hr⟩
  | shrLoan hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.shrLoan hv rfl hk)
      · exact Or.inr ⟨.loan :: Q, R, e, u, c, rfl, .shrLoan hv rfl hk, hu, hr⟩
  | activatedResBorrow hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .loan, _, _, rfl, .base rfl rfl, .activatedResBorrow hv rfl, hr⟩
  | @resLoan v w v_c res vis ℓ α₀ β₀ α β τ_p τ_f τs Pi Q hv hP hr ih =>
      subst hP
      cases res with
      | false =>
          exact Or.inr ⟨[], _, .loan, _, _, rfl, .base rfl rfl, .resLoan hv rfl, hr⟩
      | true =>
          rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
          · exact Or.inl (.resLoan hv rfl hk)
          · exact Or.inr ⟨.loan :: Q, R, e, u, c, rfl, .resLoan hv rfl hk, hu, hr⟩
  | activatedResLoan hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .loan, _, _, rfl, .base rfl rfl, .activatedResLoan hv rfl, hr⟩
  | cyclicResLoan hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .loan, _, _, rfl, .base rfl rfl, .cyclicResLoan hv rfl, hr⟩
  | fieldTuple hv hget hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.fieldTuple hv hget rfl hk)
      · exact Or.inr ⟨.field _ :: Q, R, e, u, c, rfl, .fieldTuple hv hget rfl hk, hu, hr⟩
  | @fieldAdt v w component T n cons αs? τs υs ηs τ_h_0? f Pi Q hv hget hP hr ih =>
      subst hP
      cases cons with
      | false =>
          exact Or.inr ⟨[], _, .field f, _, _, rfl, .base rfl rfl, .fieldAdt hv hget rfl, hr⟩
      | true =>
          rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
          · exact Or.inl (.fieldAdt hv hget rfl hk)
          · exact Or.inr ⟨.field _ :: Q, R, e, u, c, rfl, .fieldAdt hv hget rfl hk, hu, hr⟩
  | ifThenElse hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.ifThenElse hv rfl hk)
      · exact Or.inr ⟨.ifThenElse :: Q, R, e, u, c, rfl, .ifThenElse hv rfl hk, hu, hr⟩

private theorem Value.toBC_cyclicResLoan_child {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {x y : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs x).toBC =
      (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs y).toBC := by
  cases vis with
  | true => simp only [Value.toBC]
  | false => simp only [Value.toBC]

private theorem Value.toBC_resLoan_false_child {vis : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {x y : Value} :
    (Value.resLoan false ℓ α₀ α τ_p x vis β₀ β τ_f τs).toBC =
      (Value.resLoan false ℓ α₀ α τ_p y vis β₀ β τ_f τs).toBC := by
  cases vis with
  | true => simp only [Value.toBC]
  | false => simp only [Value.toBC]

private theorem Value.toBC_adtFolded_fields {T : String} {n : Nat}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs υs' : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value} :
    (Value.adt T n false αs? τs υs ηs τ_h_0?).toBC =
      (Value.adt T n false αs? τs υs' ηs τ_h_0?).toBC := by
  cases αs? with
  | none => simp only [Value.toBC]
  | some αs => simp only [Value.toBC]

/-- A view path is a read. -/
theorem Value.ViewPath.read {v w : Value} {P : PathElems} (h : Value.ViewPath v P w) :
    Read v P w := by
  induction h with
  | base hP hw => exact .base hP hw
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP _ ih => exact .derefMutBorrow hv hP ih
  | fakeMutLoan hv hP _ ih => exact .fakeMutLoan hv hP ih
  | shrLoan hv hP _ ih => exact .shrLoan hv hP ih
  | ifThenElse hv hP _ ih => exact .ifThenElse hv hP ih
  | resLoan hv hP _ ih => exact .resLoan hv hP ih
  | fieldTuple hv hget hP _ ih => exact .fieldTuple hv hget hP ih
  | fieldAdt hv hget hP _ ih => exact .fieldAdt hv hget hP ih

/-- A write below an entry whose BC view does not contain the child keeps the entry's view. -/
theorem Value.toBC_write_offViewChild {u c new out : Value} {e : PathElem} {R : PathElems}
    (hu : Value.OffViewChild u e c) (hw : Write u (e :: R) new out) :
    out.toBC = u.toBC := by
  cases hu with
  | var hv he =>
      subst hv he
      cases hw with
      | var hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | bot hv he =>
      subst hv he
      cases hw with
      | bot hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv he =>
      subst hv he
      cases hw with
      | virtualMutLoan hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv he =>
      subst hv he
      cases hw with
      | cyclicMutBorrow hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv he =>
      subst hv he
      cases hw with
      | activatedResBorrow hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv he =>
      subst hv he
      cases hw with
      | activatedResLoan hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv he =>
      subst hv he
      cases hw with
      | cyclicResLoan hv' _ hout _ =>
          cases hv'
          subst hout
          exact Value.toBC_cyclicResLoan_child
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv he =>
      subst hv he
      cases hw with
      | resLoan hv' _ hout _ =>
          cases hv'
          subst hout
          exact Value.toBC_resLoan_false_child
      | _ => simp only [reduceCtorEq] at *
  | fieldAdt hv _ he =>
      subst hv he
      cases hw with
      | fieldAdt hv' _ hP' hout _ =>
          cases hv'
          cases hP'
          subst hout
          exact Value.toBC_adtFolded_fields
      | _ => simp only [reduceCtorEq] at *

/-- **A write leaving the BC view keeps the BC view of the root.** -/
theorem Value.toBC_write_viewPath_offView {root u c new out : Value}
    {Q R : PathElems} {e : PathElem}
    (hp : Value.ViewPath root Q u) (hu : Value.OffViewChild u e c)
    (hw : Write root (Q ++ e :: R) new out) : out.toBC = root.toBC := by
  obtain ⟨v₁, v₁', hr, hw₁, hw₀⟩ := hw.split
  have hv₁ : v₁ = u := hr.det hp.read
  subst hv₁
  exact hw₀.toBC_congr hr (Value.toBC_write_offViewChild hu hw₁)

/-- Replacing the value of a binding of a list by one with the same BC view, or replacing the
    value of an anonymous binding, keeps the BC bindings. -/
private theorem bindingsToBC_set {l : List (Binder × Value)} {i : Nat} {b : Binder}
    {w v : Value} (hget : l[i]? = some (b, w)) (h : b = .anon ∨ v.toBC = w.toBC) :
    bindingsToBC (l.set i (b, v)) = bindingsToBC l := by
  induction l generalizing i with
  | nil => simp at hget
  | cons p l ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rcases h with hanon | himg
          · subst hanon
            simp only [List.set_cons_zero, bindingsToBC, List.filterMap_cons]
          · cases b with
            | named x => simp only [List.set_cons_zero, bindingsToBC, List.filterMap_cons, himg]
            | anon => simp only [List.set_cons_zero, bindingsToBC, List.filterMap_cons]
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          have hrest := ih hget
          simp only [bindingsToBC] at hrest
          simp only [List.set_cons_succ, bindingsToBC, List.filterMap_cons, hrest]

/-- `toBC(Ω)` is unchanged by an update outside the current frame, of an anonymous binding, or
    by a value with the same BC view. -/
theorem Env.toBC_update_of {Ω : Env} {i : Nat} {b : Binder} {w v : Value}
    (hget : Ω.bindings[i]? = some (b, w))
    (h : ¬ i < Ω.curFrame.bindings.length ∨ b = .anon ∨ v.toBC = w.toBC) :
    (Ω.update i v).toBC = Ω.toBC := by
  by_cases hlt : i < Ω.curFrame.bindings.length
  · have hget' : Ω.curFrame.bindings[i]? = some (b, w) := by
      rw [Env.curFrame_bindings_getElem? hlt]
      exact hget
    simp only [Env.toBC, Env.curFrame_bindings_update Ω i v hget',
      bindingsToBC_set hget' (h.resolve_left (not_not.mpr hlt))]
  · have hnone : Ω.curFrame.bindings[i]? = none := List.getElem?_eq_none (by omega)
    simp only [Env.toBC, Env.curFrame_bindings_update_of_none Ω i v hnone]

/-- The named bindings keep avoiding a lifetime set in their BC views across an update by a
    value with the same BC view. -/
theorem Env.namedViewsAvoid_update {Ω : Env} {i : Nat} {b : Binder} {w v : Value}
    {H : Finset Lifetime} (hget : Ω.bindings[i]? = some (b, w)) (himg : v.toBC = w.toBC)
    (hhw : ∀ (x : String) (u : Value), (.named x, u) ∈ Ω.bindings → u.toBC.lifetimes ∩ H = ∅) :
    ∀ (x : String) (u : Value), (.named x, u) ∈ (Ω.update i v).bindings →
      u.toBC.lifetimes ∩ H = ∅ := by
  intro x u hmem
  rw [Env.bindings_update Ω i v hget] at hmem
  rcases List.mem_or_eq_of_mem_set hmem with hold | heq
  · exact hhw x u hold
  · injection heq with hb hu
    subst hu hb
    rw [himg]
    exact hhw x w (List.mem_of_getElem? hget)

/-- **A write at a position whose old value shows a lifetime of `H` keeps `toBC(Ω)`** when no
    named binding shows a lifetime of `H`: the position is not on the BC view of a named binding
    of the current frame (`Read.viewPath_or_offView`, `Value.ViewPath.lifetimes_subset`). -/
theorem Env.toBC_write_of_view_mem {Ω Ω' : Env} {π : Path} {old new : Value}
    {H : Finset Lifetime} {a : Lifetime}
    (hread : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hhw : ∀ (x : String) (u : Value), (.named x, u) ∈ Ω.bindings → u.toBC.lifetimes ∩ H = ∅)
    (ha : a ∈ H) (hold : a ∈ old.toBC.lifetimes) : Ω'.toBC = Ω.toBC := by
  cases hw with
  | @base root out hlook hwr hΩ =>
      subst hΩ
      obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      change root' = root at hroot
      subst root'
      cases hread with
      | @base root₂ hlook₂ hinner =>
          rw [hlook] at hlook₂
          injection hlook₂ with h₂
          subst h₂
          refine Env.toBC_update_of hget ?_
          cases b with
          | anon => exact Or.inr (Or.inl rfl)
          | named x =>
              refine Or.inr (Or.inr ?_)
              rcases Read.viewPath_or_offView hinner with hv | ⟨Q, R, e, u, c, hP, hk, hu, -⟩
              · exfalso
                have hmem : a ∈ root.toBC.lifetimes ∩ H :=
                  Finset.mem_inter.mpr ⟨hv.lifetimes_subset hold, ha⟩
                rw [hhw x root (List.mem_of_getElem? hget)] at hmem
                exact Finset.notMem_empty _ hmem
              · rw [hP] at hwr
                exact Value.toBC_write_viewPath_offView hk hu hwr

/-- **Reorg-DetachDeadBorrow keeps the BC view of the environment.** The borrow's view
    `mutb(∅, τ_p, toBC(v_c))` does not mention the initial lifetime. The loan's view is
    `latestFuture` when it is hidden, unchanged; when it is visible it mentions the hidden `α₀`,
    so it is on the view of no named binding (`hidden_wf`, point 3), and BC does not see it. -/
theorem Env.toBC_detach {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {ℓ : LoanId}
    {α₀ α' : Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value} {vis : Bool} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hhw : ∀ (x : String) (u : Value), (.named x, u) ∈ Ω.bindings →
      u.toBC.lifetimes ∩ Γ.hidden = ∅)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α₀ τ_f τs))
    (hh : α₀ ∈ Γ.hidden)
    (hw₁ : EnvWrite Ω π_b (.mutBorrow ℓ α' none τ_p_0 τ_p v_c) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (.mutLoan vis ℓ α' α' τ_f τs) Ω') :
    Ω'.toBC = Ω.toBC := by
  have hl₁ := hw₁.detach_loan_read hb hl
  obtain ⟨h₁, hhw₁⟩ : Ω₁.toBC = Ω.toBC ∧
      ∀ (x : String) (u : Value), (.named x, u) ∈ Ω₁.bindings →
        u.toBC.lifetimes ∩ Γ.hidden = ∅ := by
    cases hw₁ with
    | @base root out hlook hwr hΩ =>
        subst hΩ
        obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
        change root' = root at hroot
        subst root'
        cases hb with
        | @base root₂ hlook₂ hinner =>
            rw [hlook] at hlook₂
            injection hlook₂ with h₂
            subst h₂
            have himg : out.toBC = root.toBC :=
              hwr.toBC_congr hinner (by simp only [Value.toBC])
            exact ⟨Env.toBC_update_of hget (Or.inr (Or.inr himg)),
              Env.namedViewsAvoid_update hget himg hhw⟩
  rw [← h₁]
  cases vis with
  | false =>
      cases hw₂ with
      | @base root out hlook hwr hΩ =>
          subst hΩ
          obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
          change root' = root at hroot
          subst root'
          cases hl₁ with
          | @base root₂ hlook₂ hinner =>
              rw [hlook] at hlook₂
              injection hlook₂ with h₂
              subst h₂
              exact Env.toBC_update_of hget
                (Or.inr (Or.inr (hwr.toBC_congr hinner (by simp only [Value.toBC]))))
  | true =>
      exact Env.toBC_write_of_view_mem hl₁ hw₂ hhw₁ hh
        (by simp [Value.toBC, BC.Value.lifetimes])

/-! ### The invariant in the context of Reorg-DetachDeadBorrow, before its writes -/

/-- `hidden_wf` in the context of Reorg-DetachDeadBorrow, for an environment where every named
    binding is well formed and valid: `α'` is fresh, so it is in no view. -/
theorem Env.HiddenWf.detach {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {α' : Lifetime} (h : Env.HiddenWf Γ Ω)
    (hfresh : BC.LftCtx.fresh Γ.toLftCtx α')
    (hrec : Γ'.IsRecord (Γ.live ∪ {α'}) Γ.frozen Γ.constraints (Γ.hidden ∪ {α'}))
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ true)
    (hvalid : Env.AllValidLifetimes Γ Ω) :
    Env.HiddenWf Γ' Ω := by
  have h1 := LftCtx.HiddenCtxWf.detach h.1 hfresh hrec
  obtain ⟨-, -, -, hh⟩ := hrec
  refine ⟨h1, fun π T n cons αs? τs υs ηs τ_h_0? hr => ?_, fun x v hmem => ?_⟩
  · obtain ⟨hsub, hnd, hdis⟩ := h.2.1 π T n cons αs? τs υs ηs τ_h_0? hr
    refine ⟨fun η hη => ?_, hnd, hdis⟩
    rw [hh]
    exact Finset.mem_union_left _ (hsub hη)
  · rw [hh, Finset.inter_union_distrib_left, h.2.2 x v hmem, Finset.empty_union,
      Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hzv, hz'⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_singleton.mp hz'] at hzv
    exact hfresh.1 (Value.toBC_lifetimes_live (sizeOf v + 1) v (Nat.lt_succ_self _)
      (hwf _ hmem) (hvalid _ hmem) α' hzv)

/-- **The simulation invariant in the context of Reorg-DetachDeadBorrow**, before its writes:
    `α'` is added live (`Env.SimInvariant.addLive`), then hidden (`Env.SimInvariant.mono`; the BC
    context is unchanged). -/
theorem Env.SimInvariant.detachCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {α' : Lifetime} (h : Env.SimInvariant D Δ Γ [] Ω)
    (hfresh : BC.LftCtx.fresh Γ.toLftCtx α')
    (hrec : Γ'.IsRecord (Γ.live ∪ {α'}) Γ.frozen Γ.constraints (Γ.hidden ∪ {α'})) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  have h₁ := h.addLive hfresh
  have hhw := h.core.hiddenWf
  simp only [Env.consAnonList_nil] at hhw
  have hwf := h.core.wellFormedAndLive
  simp only [Env.consAnonList_nil] at hwf
  have hhw' : Env.HiddenWf Γ' Ω :=
    hhw.detach hfresh hrec (fun p hp => (hwf.bindingsWf p hp).mono_allowDead hwf.declsWf)
      hwf.allLive
  obtain ⟨hl, hf, hc, hh⟩ := hrec
  have hctx : (Γ.addLive α').toLftCtx = Γ'.toLftCtx := by
    ext x
    · simp only [LftCtx.addLive, BC.LftCtx.addLive, Finset.mem_insert, hl, Finset.mem_union,
        Finset.mem_singleton]
      exact or_comm
    · simp only [LftCtx.addLive, BC.LftCtx.addLive, hf]
    · simp only [LftCtx.addLive, BC.LftCtx.addLive, hc]
  have htv := h₁.core.wellFormedAndLive.tyVarsWf
  rw [hctx] at htv
  refine h₁.mono (hctx ▸ BC.Ctx.Le.refl _) (by rw [← hctx])
    (by simp only [LftCtx.addLive, hh]; exact Finset.subset_union_left)
    (fun α hd => hctx ▸ hd) (fun α hl' => hctx ▸ hl') htv.frozen htv.forget hhw'

/-! ### Reads after the writes of Reorg-DetachDeadBorrow -/

/-- **Value-level read-back through a shape-preserving write**: a read after writing `nv` over
    `ov` (same children) at `P` is the written value itself, a read of the source at the same
    path, or a read at a strict prefix of `P`, whose value is the old one with `nv` written
    below. -/
theorem Write.sameShape_read_back_value {src out ov nv x : Value} {P R : PathElems}
    (hr : Read src P ov) (hw : Write src P nv out)
    (hc : ∀ e, ov.childAt e = nv.childAt e) (hx : Read out R x) :
    (R = P ∧ x = nv) ∨ Read src R x ∨
      (∃ S, P = R ++ S ∧ S ≠ [] ∧ ∃ old, Read src R old ∧ Write old S nv x) := by
  rcases hw.read_cases hx with ⟨_, hs⟩ | ⟨S, hR, hn⟩ | hpre
  · exact Or.inr (Or.inl hs)
  · subst hR
    cases S with
    | nil =>
        have he := hn.det (.base rfl rfl)
        subst he
        exact Or.inl ⟨List.append_nil P, rfl⟩
    | cons e S =>
        obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hn
        rw [← hc e] at hce
        exact Or.inr (Or.inl (hr.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩)))
  · exact Or.inr (Or.inr hpre)

end BorrowCheck.LLBCA
