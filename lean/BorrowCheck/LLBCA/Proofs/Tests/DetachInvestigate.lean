module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.LLBCA.WellFormed

@[expose] public section

/-! Scratch (never imported, never committed): `reports/detach-blocker-investigation.md` §3–§4.
The early end of a BC-dead borrow (candidate (B), rule `Reorg-EndDeadBorrow`) keeps every BC
view, and repairs the outer-frame check `inits_kept` that `x` fails. -/

namespace BorrowCheck.LLBCA.Tests.DetachInvestigate

/-- (B), loan side: a visible loan and the fake loan holding the given-back value have the same
    BC view as soon as the value realizes the latest future type, which `subtyped_val_sequence`
    guarantees (its last step converts to the last type of the sequence). -/
theorem view_loan_kept (ℓ : LoanId) (α₀ α_l : Lifetime) (τ_f : BC.Value) (τs : List BC.Value)
    (v_f : Value) (h : v_f.toBC = latestFuture τ_f τs) :
    (Value.mutLoan true ℓ α₀ α_l τ_f τs).toBC = (Value.fakeMutLoan (some α_l) v_f).toBC := by
  simp only [Value.toBC, h]
  rfl

/-- (B), borrow side: the dead borrow written by the rule has the borrow's BC view. -/
theorem view_borrow_kept (D : BC.DeclCtx) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value)
    (v_c : Value) :
    (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC =
      (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC).toBC := by
  simp [Value.toBC]

/-- The detach of `Reorg-DetachDeadBorrow` changes the loan's view (Checkpoint 35). -/
theorem view_loan_detach_changes (ℓ : LoanId) (α₀ α' : Lifetime) (τ_f : BC.Value)
    (τs : List BC.Value) (hne : α₀ ≠ α') :
    (Value.mutLoan true ℓ α₀ α₀ τ_f τs).toBC ≠ (Value.mutLoan true ℓ α' α' τ_f τs).toBC := by
  intro heq
  have h' : (some (BC.LftVar.free α₀) : Option BC.LftVar) = some (BC.LftVar.free α') := by
    have := congrArg (fun
      | BC.Value.mutLoan a _ => a
      | _ => none) heq
    simpa [Value.toBC, BC.LftVar.ofOpt] using this
  simp at h'
  exact hne h'

def η : Lifetime := ⟨"eta"⟩
def ρ : Lifetime := ⟨"rho"⟩

def u32 : BC.Value := .lit (.int .u32)
def zero : Value := .lit none ⟨false, .int .u32 0⟩

/-- Caller context of the canonical state: `η` hidden (the list of `s`), `ρ` frozen. -/
def Γ : LftCtx where
  live := {ρ, η}
  frozen := {ρ}
  constraints := ∅
  frozenLive := by decide
  liveValid := by simp
  hidden := {η}

/-- `X = hidden(Γ) ∖ hidden_lists(Ω) = ∅`: `η` is the list of `s`. -/
def X : Finset Lifetime := ∅

/-- The canonical state: `x ↦ MB ℓ η ∅ u32 (u32 | 0)` fails `inits_kept`. -/
theorem x_fails (ℓ : LoanId) :
    ¬ Value.InitsKept Γ.toLftCtx X (.mutBorrow ℓ η none u32 u32 zero) := by
  intro h
  cases h with
  | mutBorrow heq hmem _ =>
      cases heq
      simp [Γ, X, η, ρ] at hmem
  | _ => cases ‹_ = _›

/-- After (B): `x ↦ DMB(∅, u32, u32, u32, u32)` passes. -/
theorem x_after (D : BC.DeclCtx) :
    Value.InitsKept Γ.toLftCtx X
      (.deadMutBorrow none u32 u32 (zero.sharedCore D) zero.toBC) :=
  .deadMutBorrow rfl

/-- After (B): `s ↦ S{ alloc : box(FML(η, 0)) }` with list `[η]` passes (the loan side). -/
theorem s_after :
    Value.InitsKept Γ.toLftCtx X
      (.adt "S" 0 false (some []) [] [.box (.fakeMutLoan (some η) zero)] [η] none) := by
  refine .adtFolded rfl ?_
  intro k hk
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  exact .box rfl (.fakeMutLoan rfl (.lit rfl))

/-- The kill-step premise of (B) for the canonical content (`0 : u32` against the future type
    `u32`) holds by reflexivity. -/
theorem killstep_refl (D : BC.DeclCtx) (Δ : TyVarCtx) (Α : BC.LftSet) (Λ : Finset LoanId) :
    subtypedValSequence D Δ Γ Α Λ zero [u32] zero := by
  refine ⟨zero, .refl rfl, by simp [zero, u32, Value.toBC, Literal.toBC, BC.Literal.Val.ty], ⟨Γ, ?_⟩, rfl⟩
  simp [zero, Value.AllValidLifetimes]

end BorrowCheck.LLBCA.Tests.DetachInvestigate

end
