module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewPath
public import BorrowCheck.LLBCA.EvalRvalue

@[expose] public section

/-! Scratch (not imported, not committed): `reports/report-reveal.md`, Checkpoint 4.

W-F4, option (a): which form of "the hidden lifetimes of a payload are among its own hidden
lists" is an invariant.

1. **Plain locality is not preserved by copies.** The payload
   `src = S{cons}[η]( ⊥(SB ℓ η u32 η u32) )` (a constructor application `S` that still lists
   `η`, whose field is a bottom holding a shared borrow at `η`) satisfies the plain check
   `frozen_in(Γ.frozen ∪ lists(src), src)`. Copy-Adt drops the list and Copy-Bottom copies the
   bottom's content, so the copy is `tgt = S{cons}[]( SB ℓ β u32 β u32 )` with `β ≤ η`; as
   `η` is hidden, hence unconstrained, `β = η`. Then `lists(tgt) = ∅` and the plain check
   fails on `tgt`. The former check (`Value.Frozen`, hidden lifetimes count as frozen)
   accepts `tgt`; the W-F0 check (view only) rejects it.
   The scoped form `frozen_local` rejects `src` (the list of a constructor application is not
   a binder), so the state is excluded.
2. **Reorg-DetachDeadBorrow below a `var` breaks `frozen_local`.** A payload
   `S{folded}[η]( ML ℓ η η u32 )` is `frozen_local`; detaching its loan (fresh hidden `α'`)
   gives a payload that is not, while the former check accepts it. The insertion policy
   (loan reached through shells only; a `var` is not a shell) excludes this step.
3. **No orphan in a payload.** An orphan is the initial lifetime of a borrow detached by
   Reorg-DetachDeadBorrow, whose current lifetime is `∅`; such a borrow is never
   `frozen_local`. -/

namespace BorrowCheck.LLBCA.Tests.WF4LocalityCex

def η : Lifetime := ⟨"eta"⟩
def ρ : Lifetime := ⟨"rho"⟩
def α' : Lifetime := ⟨"alpha'"⟩

def u32 : BC.Value := .lit (.int .u32)

def sb (ℓ : LoanId) (κ : Lifetime) : Value := .shrBorrow ℓ κ u32 (some κ) u32

/-- The source payload: a constructor application listing `η`, with a shared borrow at `η`
    in a bottom's content. -/
def src (ℓ : LoanId) : Value := .adt "S" 0 true none [] [.bot (some (sb ℓ η)) u32] [η] none

/-- Its copy (Copy-Adt drops the list, Copy-Bottom copies the content, Copy-SharedBorrow at
    `β = η`). -/
def tgt (ℓ : LoanId) : Value := .adt "S" 0 true none [] [sb ℓ η] [] none

/-- `ρ` frozen, `η` hidden. -/
def Γ : LftCtx where
  live := {ρ, η}
  frozen := {ρ}
  constraints := ∅
  frozenLive := by decide
  liveValid := by simp
  hidden := {η}

theorem η_ne_ρ : η ≠ ρ := by decide
theorem α'_ne_ρ : α' ≠ ρ := by decide
theorem α'_ne_η : α' ≠ η := by decide

theorem η_mem_lists_src (ℓ : LoanId) : η ∈ (src ℓ).hiddenLists :=
  Value.mem_hiddenLists_adt (List.mem_singleton_self η)

theorem lists_tgt (ℓ : LoanId) : (tgt ℓ).hiddenLists = ∅ := by
  apply Finset.subset_empty.mp
  apply Value.hiddenLists_adt_subset (fun _ h => by simp at h)
  intro k hk
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  rw [Value.hiddenLists_eq_empty_of_leaf]
  · intro e
    cases e with
    | var => rfl
    | deref => rfl
    | loan => rfl
    | cycle => rfl
    | bot => rfl
    | field i => rfl
    | ifThenElse => rfl
  · intro _ _ _ _ _ _ _ _ h
    simp [sb] at h

/-- 1a. The plain check holds on the source (lists of `src` counted as frozen). -/
example (ℓ : LoanId) : (src ℓ).FrozenIn (Γ.toLftCtx.addFrozen [η]) := by
  simp [src, sb, Value.FrozenIn, Values.FrozenIn, BC.LftCtx.addFrozen, Γ, u32,
    BCValueAllFrozenDeep, BC.LftFrozenOpt]

/-- 1b. The plain check fails on the copy: its lists are empty and `η` is not frozen. -/
example (ℓ : LoanId) (Γ' : BC.LftCtx)
    (hΓ' : Γ'.frozen = Γ.frozen ∪ (tgt ℓ).hiddenLists) : ¬ (tgt ℓ).FrozenIn Γ' := by
  rw [lists_tgt, Finset.union_empty] at hΓ'
  simp [tgt, sb, Value.FrozenIn, Values.FrozenIn, hΓ', Γ, η_ne_ρ]

/-- 1c. The former check accepts the copy (`η` hidden counts as frozen). -/
example (ℓ : LoanId) : (tgt ℓ).Frozen Γ := by
  simp [tgt, sb, Value.Frozen, Value.FrozenIn, Values.FrozenIn, LftCtx.hiddenFrozen, Γ, u32,
    BCValueAllFrozenDeep, BC.LftFrozenOpt]

/-- 1d. `frozen_local` rejects the source: the list of a constructor application is checked,
    and `η` is not frozen. -/
example (ℓ : LoanId) : ¬ (src ℓ).FrozenLocal Γ.toLftCtx := by
  simp [src, Value.FrozenLocal, Γ, η_ne_ρ]

/-- 1e. The copy step itself, below the ADT: Copy-Bottom then Copy-SharedBorrow at `β = η`
    (the reflexive shared-subtyping and outlives premises are taken as hypotheses). -/
example (D : BC.DeclCtx) (Δ : TyVarCtx) (ℓ : LoanId)
    (hss : BC.SharedSubtype D Δ.toBC Γ.toLftCtx u32 u32)
    (hge : BC.LftGe Γ.toLftCtx (some η) (some η)) :
    Copy D Δ Γ (.bot (some (sb ℓ η)) u32) (sb ℓ η) :=
  .botSkip rfl (.shrBorrow rfl rfl hss hge)

/-! 2. Detach below a `var`. -/

def payload (κ : Lifetime) (ℓ : LoanId) : Value :=
  .adt "S" 0 false (some []) [] [.mutLoan true ℓ κ κ u32 []] [η] none

/-- After the detach, `α'` is hidden too. -/
def Γ₁ : LftCtx where
  live := {ρ, η, α'}
  frozen := {ρ}
  constraints := ∅
  frozenLive := by decide
  liveValid := by simp
  hidden := {η, α'}

/-- 2a. Before: the loan's lifetime `η` is the folded value's own list. -/
example (ℓ : LoanId) : (payload η ℓ).FrozenLocal Γ.toLftCtx := by
  simp [payload, Value.FrozenLocal, Values.FrozenLocal, BC.LftCtx.addFrozen, Γ, u32,
    BCValueAllFrozenDeep]

/-- 2b. After: `α'` is neither frozen nor listed. -/
example (ℓ : LoanId) : ¬ (payload α' ℓ).FrozenLocal Γ₁.toLftCtx := by
  simp [payload, Value.FrozenLocal, Values.FrozenLocal, BC.LftCtx.addFrozen, Γ₁, α'_ne_ρ,
    α'_ne_η]

/-- 2c. The former check accepts the detached payload. -/
example (ℓ : LoanId) : (payload α' ℓ).Frozen Γ₁ := by
  simp [payload, Value.Frozen, Value.FrozenIn, Values.FrozenIn, LftCtx.hiddenFrozen, Γ₁, u32,
    BCValueAllFrozenDeep, BC.LftFrozenOpt]

/-! 3. A borrow with current lifetime `∅` is never `frozen_local`. -/

example (Γ' : BC.LftCtx) (ℓ : LoanId) (κ : Lifetime) (τ_p_0 τ_p : BC.Value) (v_c : Value) :
    ¬ (Value.mutBorrow ℓ κ none τ_p_0 τ_p v_c).FrozenLocal Γ' := by
  simp [Value.FrozenLocal, BC.LftFrozenOpt]

end BorrowCheck.LLBCA.Tests.WF4LocalityCex

end
