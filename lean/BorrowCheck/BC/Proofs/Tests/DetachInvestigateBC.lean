module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Proofs.Lifetime

@[expose] public section

/-! Scratch (never imported, never committed): `reports/detach-blocker-investigation.md` §2.
BC steps of the trace in which a BC-dead borrow `x`, whose loan sits in a folded
`S { exists 'a, alloc : Box<mut_loan 'a u32> }`, holds a live loan `κ` in its content.

* caller (`main`): `x = &mut *b; y = &mut *x;` then `x : &η mut (u32 | mut_loan κ u32)` is
  weakened to `&∅ mut (…)` **without** any kill-step (`weaken_no_killstep`);
* callee (`f(p : &ρ mut S)`), after `match *p` revealed `γ`: ending `γ` is allowed
  (`callee_end_gamma`: `no_outlive_frozen` and `endable` of `p`), after which `*(*p).alloc` is
  accessible for writing (`callee_access_through_dead_loan`). -/

namespace BorrowCheck.BC.Tests.DetachInvestigate

def η : Lifetime := ⟨"eta"⟩
def κ : Lifetime := ⟨"kappa"⟩
def ρ : Lifetime := ⟨"rho"⟩
def γ : Lifetime := ⟨"gamma"⟩

def u32 : Value := .lit (.int .u32)

/-- The caller's context before the fold: `η` (the borrow `x` and its loan in `b`) and `κ`
    (the reborrow `y`) are live and unconstrained. -/
def Γm : LftCtx where
  live := {η, κ}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- `x : &η mut (u32 | mut_loan κ u32)` is weakened to `&∅ mut (u32 | mut_loan κ u32)` by
    Subtype-MutableBorrow (`η ≥ ∅` by Lft-Dead-Le): the kill-step `mut_loan κ u32 ≤ u32`
    (false, `κ` is live) is not checked. -/
theorem weaken_no_killstep (D : DeclCtx) (Δ : TyVarCtx) :
    Subtype D Δ Γm ∅ (.mutBorrow (some η) u32 (.mutLoan (some κ) u32))
      (.mutBorrow none u32 (.mutLoan (some κ) u32)) :=
  .mutBorrow (α := some η) (β := none) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)

/-- The callee's context after `match *p` revealed `γ`: `ρ` (signature lifetime) frozen,
    `γ` live and unconstrained. -/
def Γc : LftCtx where
  live := {ρ, γ}
  frozen := {ρ}
  constraints := ∅
  frozenLive := by decide
  liveValid := by simp

/-- The type of `p` after the unfold: `&ρ mut (S | S.C { alloc : Box<mut_loan γ u32> })`. -/
def τp : Value :=
  .mutBorrow (some ρ) (.adt "S" [] []) (.cons "S" 0 [] [.box (.mutLoan (some γ) u32)])

theorem ρ_live_kill : ρ ∈ (Γc.killSet {γ}).live := by
  simp only [LftCtx.killSet, Finset.mem_filter]
  refine ⟨by simp [Γc], ?_⟩
  rintro ⟨α, hα, hle⟩
  have hαγ : α = γ := by simpa using hα
  subst hαγ
  have := LftLe.eq_of_no_outgoing (Γ := Γc) (α := ρ) (by simp [LftLive, Γc])
    (by simp [Γc]) hle rfl
  simp [ρ, γ] at this

theorem γ_dead_kill : LftDead (Γc.killSet {γ}) (some γ) := by
  refine .mem ?_
  simp only [LftCtx.killSet, Finset.mem_filter, not_and, not_not]
  intro _
  exact ⟨γ, by simp, .refl rfl⟩

/-- BC's Reorg-EndLifetimes for `{γ}` in the callee: `no_outlive_frozen` holds and `p` is
    endable (BC only checks the callee's bindings; the caller's `x` is not checked). -/
theorem callee_end_gamma (D : DeclCtx) (Δ : TyVarCtx) :
    NoOutliveFrozen Γc {γ} ∧ τp.Endable D Δ (Γc.killSet {γ}) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, hdead⟩
    have hαρ : α = ρ := by simpa [Γc] using hα
    subst hαρ
    cases hdead with
    | mem hn => exact hn ρ_live_kill
  · refine .mutBorrow (α := some ρ) rfl ?_ ?_
    · intro hdead
      cases hdead with
      | mem hn => exact absurd ρ_live_kill hn
    · refine .cons rfl ?_
      intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact .box rfl (.mutLoan (α := some γ) rfl (.lit rfl))

/-- After `γ` ended, the callee reaches `*(*p).alloc` with the `mut` capability (write or
    move): PlaceProj-Deref-MutableBorrow, -Field-Cons, -Deref-Box, -Enter-MutableLoan (dead). -/
theorem callee_access_through_dead_loan :
    Access (Γc.killSet {γ}) τp [.deref, .field 0, .deref] .mut u32
      [.deref, .field 0, .deref, .loan] :=
  .derefMutBorrow (α := ρ) rfl rfl rfl (.inl rfl)
    (.fieldCons rfl rfl rfl rfl
      (.derefBox rfl rfl rfl
        (.enterMutableLoan (α := some γ) rfl γ_dead_kill rfl rfl (.base rfl rfl rfl))))

end BorrowCheck.BC.Tests.DetachInvestigate

end
