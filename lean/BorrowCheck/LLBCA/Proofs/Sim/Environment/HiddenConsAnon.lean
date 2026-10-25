/- `hidden_wf` and `hidden_constraints_valid` when a value without hidden
   lifetimes is pushed as an anonymous binding. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem hiddenOf_foldl_union (s : Finset Lifetime) (l : List (Binder × Value)) :
    l.foldl (fun acc bv => acc ∪ bv.2.hiddenOf) s =
      s ∪ l.foldl (fun acc bv => acc ∪ bv.2.hiddenOf) ∅ := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
      simp only [List.foldl_cons]
      rw [ih, ih (∅ ∪ b.2.hiddenOf), Finset.empty_union, Finset.union_assoc]

theorem Env.hiddenOf_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).hiddenOf = v.hiddenOf ∪ Ω.hiddenOf := by
  simp only [Env.hiddenOf, Env.bindings_consAnon, List.foldl_cons]
  rw [hiddenOf_foldl_union, Finset.empty_union]

/-- Pushing an anonymous value keeps every hidden constraint justified: the
    justifying shared loan is still read, one position further. -/
theorem HiddenConstraintsValid.consAnon {Γ : LftCtx} {Ω : Env} (v : Value)
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ (Env.consAnon v Ω) := by
  intro c hc
  obtain ⟨⟨i, P_l⟩, vis, ℓ, ρ, v_l, P, w, hr, hrest⟩ := h c hc
  exact ⟨⟨i + 1, P_l⟩, vis, ℓ, ρ, v_l, P, w, consAnon_envRead_succ.mpr hr, hrest⟩

/-- Pushing an anonymous value that contains no ADT value keeps `hidden_wf`. -/
theorem HiddenWf.consAnon {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {v : Value}
    (hadt : ∀ P T n cons αs? τs vs ηs, ¬ Read v P (.adt T n cons αs? τs vs ηs))
    (hhid : v.hiddenOf = ∅)
    (h : HiddenWf D Γ Ω) : HiddenWf D Γ (Env.consAnon v Ω) := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed⟩ := h
  have back : ∀ {π : Path} {T n cons αs? τs vs ηs},
      EnvRead (Env.consAnon v Ω) π (.adt T n cons αs? τs vs ηs) →
        ∃ i, π.pos = i + 1 ∧ EnvRead Ω ⟨i, π.projs⟩ (.adt T n cons αs? τs vs ηs) := by
    intro π T n cons αs? τs vs ηs hr
    obtain ⟨pos, P⟩ := π
    cases pos with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) (hadt _ _ _ _ _ _ _ _)
    | succ i => exact ⟨i, rfl, consAnon_envRead_succ.mp hr⟩
  refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
    fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, -, hr⟩ := back hr
    exact hdecl _ T n cons αs? τs vs ηs hr
  · obtain ⟨i, -, hr⟩ := back hr
    exact hnodup _ T n cons αs? τs vs ηs hr
  · obtain ⟨i, hi, hr⟩ := back hr
    obtain ⟨j, hj, hr'⟩ := back hr'
    refine hdisj _ _ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' ?_
    intro he
    apply hne
    obtain ⟨pos, P⟩ := π
    obtain ⟨pos', P'⟩ := π'
    simp only [Path.mk.injEq] at he hi hj ⊢
    exact ⟨by omega, he.2⟩
  · rw [Env.hiddenOf_consAnon, hhid, Finset.empty_union]
    exact hsub
  · intro x w hm
    rw [Env.bindings_consAnon, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact hnamed x w hm

/-- Popping an anonymous value keeps `hidden_wf`. -/
theorem HiddenWf.of_consAnon {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : HiddenWf D Γ (Env.consAnon v Ω)) : HiddenWf D Γ Ω := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed⟩ := h
  refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
    fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, P⟩ := π
    exact hdecl _ T n cons αs? τs vs ηs (consAnon_envRead_succ.mpr hr)
  · obtain ⟨i, P⟩ := π
    exact hnodup _ T n cons αs? τs vs ηs (consAnon_envRead_succ.mpr hr)
  · obtain ⟨i, P⟩ := π
    obtain ⟨j, P'⟩ := π'
    refine hdisj _ _ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs'
      (consAnon_envRead_succ.mpr hr) (consAnon_envRead_succ.mpr hr') ?_
    intro he
    apply hne
    simp only [Path.mk.injEq, Nat.add_right_cancel_iff] at he ⊢
    exact he
  · rw [Env.hiddenOf_consAnon] at hsub
    exact Finset.union_subset_right hsub
  · intro x w hm
    apply hnamed x w
    rw [Env.bindings_consAnon]
    exact List.mem_cons_of_mem _ hm

/-- Popping an anonymous value containing no shared loan keeps every hidden
    constraint justified. -/
theorem HiddenConstraintsValid.of_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (hno : ∀ P vis ℓ ρ w, ¬ Read v P (.shrLoan vis ℓ ρ w))
    (h : HiddenConstraintsValid Γ (Env.consAnon v Ω)) : HiddenConstraintsValid Γ Ω := by
  intro c hc
  obtain ⟨⟨i, P_l⟩, vis, ℓ, ρ, v_l, P, w, hr, hrest⟩ := h c hc
  cases i with
  | zero => exact absurd (consAnon_envRead_zero.mp hr) (hno _ _ _ _ _)
  | succ i => exact ⟨⟨i, P_l⟩, vis, ℓ, ρ, v_l, P, w, consAnon_envRead_succ.mp hr, hrest⟩

/-- A literal only reads itself. -/
theorem Read.lit_eq {q : Option (SymbolId × Bool)} {lv : Literal} {P : PathElems}
    {w : Value} (h : Read (.lit q lv) P w) : w = .lit q lv := by
  cases h with
  | base _ he => exact he
  | var he0 _ _ => simp at he0
  | derefBox he0 _ _ => simp at he0
  | derefMutBorrow he0 _ _ => simp at he0
  | cyclicMutBorrow he0 _ _ => simp at he0
  | virtualMutLoan he0 _ _ => simp at he0
  | fakeMutLoan he0 _ _ => simp at he0
  | bot he0 _ _ => simp at he0
  | shrLoan he0 _ _ => simp at he0
  | fieldTuple he0 _ _ _ => simp at he0
  | fieldAdt he0 _ _ _ => simp at he0
  | resLoan he0 | activatedResLoan he0 | activatedResBorrow he0 | cyclicResLoan he0 => cases he0
  | ifThenElse he0 => cases he0

/-- A literal contains no ADT value. -/
theorem Read.lit_not_adt {q : Option (SymbolId × Bool)} {lv : Literal} :
    ∀ P T n cons αs? τs vs ηs, ¬ Read (.lit q lv) P (.adt T n cons αs? τs vs ηs) := by
  intro P T n cons αs? τs vs ηs h
  cases h with
  | base _ he => cases he
  | var he0 _ _ => simp at he0
  | derefBox he0 _ _ => simp at he0
  | derefMutBorrow he0 _ _ => simp at he0
  | cyclicMutBorrow he0 _ _ => simp at he0
  | virtualMutLoan he0 _ _ => simp at he0
  | fakeMutLoan he0 _ _ => simp at he0
  | bot he0 _ _ => simp at he0
  | shrLoan he0 _ _ => simp at he0
  | fieldTuple he0 _ _ _ => simp at he0
  | fieldAdt he0 _ _ _ => simp at he0
  | resLoan he0 | activatedResLoan he0 | activatedResBorrow he0 | cyclicResLoan he0 => cases he0
  | ifThenElse he0 => cases he0

end BorrowCheck.LLBCA

end
