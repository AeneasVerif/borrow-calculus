/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndDeadResLoan — facts for the simulation of
  Reorg-EndDeadReservedLoan

  Reorg-EndDeadReservedLoan (`doc/Proofs/llbca.typ`, § Reorganizations) ends an un-reserved
  reserved loan whose BC lifetime is `∅`, with its disjoint borrow. Both writes keep the BC image
  of the written value, so `toBC(Ω)` is unchanged, and the lists of the given-back value are those
  of the loan's content when the sequences keep them.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndDeadBorrow

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The dead borrow written by Reorg-EndDeadReservedLoan has the un-reserved borrow's BC view. -/
theorem Value.toBC_endDeadResLoan_borrow (ℓ : LoanId) (α₀ α_b β₀ : Lifetime)
    (τ_p τ_b_0 τ_b : BC.Value) (τs' : List BC.Value) :
    (Value.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')).toBC =
      (Value.resBorrow false ℓ α₀ α_b τ_p τs' β₀ none τ_b_0 τ_b).toBC := by
  simp [Value.toBC]

/-- The value written at the loan by Reorg-EndDeadReservedLoan has the loan's BC view. -/
theorem Value.toBC_endDeadResLoan_loan (vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime)
    (α : Option Lifetime) (τ_p_l τ_f : BC.Value) (τs : List BC.Value) (v_c v_f : Value)
    (h : v_f.toBC = latestFuture τ_f τs) :
    (if vis then Value.fakeMutLoan none v_f else v_f).toBC =
      (Value.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs).toBC := by
  cases vis with
  | false => simp [Value.toBC, h]
  | true => simp [Value.toBC, h]

/-- **Reorg-EndDeadReservedLoan keeps the BC view of the environment.** -/
theorem Env.toBC_endDeadResLoan {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α : Option Lifetime} {τ_p_l τ_f τ_p τ_b_0 τ_b : BC.Value}
    {τs τs' : List BC.Value} {v_c v_f : Value}
    (hl : EnvRead Ω π_l (.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs))
    (hb : EnvRead Ω π_b (.resBorrow false ℓ α₀ α_b τ_p τs' β₀ none τ_b_0 τ_b))
    (hd : Path.Disjoint π_l π_b)
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')) Ω₁)
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan none v_f else v_f) Ω') :
    Ω'.toBC = Ω.toBC := by
  have hl₁ := (EnvWrite.read_disjoint hw₁ ⟨hd.2, hd.1⟩).mpr hl
  rw [Env.toBC_write_of_toBC_eq hl₁ hw₂
      (Value.toBC_endDeadResLoan_loan vis ℓ α₀ β₀ α τ_p_l τ_f τs v_c v_f hto),
    Env.toBC_write_of_toBC_eq hb hw₁
      (Value.toBC_endDeadResLoan_borrow ℓ α₀ α_b β₀ τ_p τ_b_0 τ_b τs')]

/-- **`hidden_wf` after Reorg-EndDeadReservedLoan**, when the given-back value keeps the lists
    of the loan's content (`Value.ListsKept`, given by sealed sequences). -/
theorem Env.HiddenWf.endDeadResLoan {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_l π_b : Path}
    {vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {α : Option Lifetime}
    {τ_p_l τ_f τ_p τ_b_0 τ_b : BC.Value} {τs τs' : List BC.Value} {v_c v_f : Value}
    (h : Env.HiddenWf Γ Ω)
    (hl : EnvRead Ω π_l (.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs))
    (hb : EnvRead Ω π_b (.resBorrow false ℓ α₀ α_b τ_p τs' β₀ none τ_b_0 τ_b))
    (hd : Path.Disjoint π_l π_b)
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')) Ω₁)
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan none v_f else v_f) Ω')
    (hkept : Value.ListsKept v_c v_f) :
    Env.HiddenWf Γ Ω' := by
  have hl₁ := (EnvWrite.read_disjoint hw₁ ⟨hd.2, hd.1⟩).mpr hl
  have hlists₁ : Env.ListsIn Γ.hidden Ω₁ :=
    h.listsWf.2.write_kept hb hw₁ (Value.ListsKept.of_leaf rfl (fun e => by
      cases e with
      | var | deref | loan | bot | cycle | field _ | ifThenElse => rfl))
  have hchild : (Value.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs).childAt .loan =
      some v_c := rfl
  have hkeptLoan : Value.ListsKept (.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs)
      (if vis then .fakeMutLoan none v_f else v_f) := by
    cases vis with
    | false => exact Value.ListsKept.child_left hchild hkept
    | true => exact Value.ListsKept.child_left hchild (hkept.fakeMutLoan_right none)
  have hlists : Env.ListsIn Γ.hidden Ω' := hlists₁.write_kept hl₁ hw₂ hkeptLoan
  refine (show Env.HiddenListsWf Γ Ω' from ⟨h.1, hlists⟩).hiddenWf ?_
  exact Env.namedViewsAvoid_write_of_toBC_eq hl₁ hw₂
    (Value.toBC_endDeadResLoan_loan vis ℓ α₀ β₀ α τ_p_l τ_f τs v_c v_f hto)
    (Env.namedViewsAvoid_write_of_toBC_eq hb hw₁
      (Value.toBC_endDeadResLoan_borrow ℓ α₀ α_b β₀ τ_p τ_b_0 τ_b τs') h.2.2)

/-- The hidden lists after Reorg-EndDeadReservedLoan are lists of the environment before it. -/
theorem Env.hiddenLists_endDeadResLoan {Ω Ω₁ Ω' : Env} {π_l π_b : Path}
    {vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α : Option Lifetime}
    {τ_p_l τ_f τ_p τ_b_0 τ_b : BC.Value} {τs τs' : List BC.Value} {v_c v_f : Value}
    {H : Finset Lifetime} (hHw : Env.ListsIn H Ω)
    (hl : EnvRead Ω π_l (.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs))
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan none v_f else v_f) Ω')
    (hkept : Value.ListsKept v_c v_f) :
    Ω'.hiddenLists ⊆ Ω.hiddenLists := by
  have hcurRead : EnvRead Ω (π_l ++ [PathElem.loan]) v_c :=
    hl.append (.resLoan rfl rfl (.base rfl rfl))
  have hresLists : v_f.hiddenLists ⊆ Ω.hiddenLists :=
    (hkept (hHw.read hcurRead).1).2.trans hcurRead.hiddenLists_subset
  have hdmbLists :
      (Value.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')).hiddenLists = ∅ :=
    Value.hiddenLists_eq_empty_of_noAdt (Value.noAdt_deadMutBorrow _ _ _ _ _)
  intro η hη
  rcases Finset.mem_union.mp (hw₂.hiddenLists_subset hη) with h | h
  · rcases Finset.mem_union.mp (hw₁.hiddenLists_subset h) with h' | h'
    · exact h'
    · rw [hdmbLists] at h'
      exact absurd h' (Finset.notMem_empty _)
  · cases vis with
    | false => exact hresLists h
    | true =>
        rw [if_pos rfl, Value.hiddenLists_fakeMutLoan] at h
        exact hresLists h

/-- **The framing rule after Reorg-EndDeadReservedLoan**, at framing-rule write positions. -/
theorem Env.framing_endDeadResLoan {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_l π_b : Path}
    {vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α : Option Lifetime}
    {τ_p_l τ_f τ_p τ_b_0 τ_b : BC.Value} {τs τs' : List BC.Value} {v_c v_f : Value}
    {H : Finset Lifetime}
    (hview : Env.OuterFramesViewFrozen Γ Ω) (hkeptO : Env.OuterFramesInitsKept Γ Ω)
    (hHw : Env.ListsIn H Ω)
    (hl : EnvRead Ω π_l (.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs))
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan none v_f else v_f) Ω')
    (hkept : Value.ListsKept v_c v_f)
    (hposB : Env.FramingWritePos Ω π_b) (hposL : Env.FramingWritePos Ω₁ π_l) :
    Env.OuterFramesViewFrozen Γ Ω' ∧ Env.OuterFramesInitsKept Γ Ω' := by
  have hlists := Env.hiddenLists_endDeadResLoan hHw hl hw₁ hw₂ hkept
  exact ⟨hview.envWrite₂_framing hw₁ hposB hw₂ hposL hlists,
    hkeptO.envWrite₂_framing hw₁ hposB hw₂ hposL hlists⟩

end BorrowCheck.LLBCA

end
