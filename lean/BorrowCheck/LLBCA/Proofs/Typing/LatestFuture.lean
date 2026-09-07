module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem BC.Value.AllValidLifetimes.latestFuture
    {Γ : BC.LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ) :
    BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp))
        (fun τ' hτ' => hs τ' (by simp [hτ']))

/-- `latestFuture` of well-formed types is well formed. -/
theorem BC.Value.WellFormed.latestFuture {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) :
    (latestFuture τ_f τs).WellFormed D Δ.toBC := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp)) (fun τ' hτ' => hs τ' (by simp [hτ']))

private theorem BC.Values.AllValidLifetimes.of_get {Γ : LftCtx}
    {τs : List BC.Value}
    (h : ∀ i (hi : i < τs.length), τs[i].AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨by
          convert h 0 (by simp) using 1
          simp only [List.getElem_cons_zero],
        ih (fun i hi => by
          convert h (i + 1)
            (by simpa using Nat.succ_lt_succ hi) using 1
          simp only [List.getElem_cons_succ])⟩

theorem toBC_allLive {Γ : LftCtx} {v : Value} {τ_v : BC.Value}
    (hal : Value.AllValidLifetimes Γ v) (h : ToBC v τ_v) :
    τ_v.AllValidLifetimes Γ := by
  induction h with
  | lit _ hτ =>
      subst hτ
      trivial
  | var _ hτ =>
      subst hτ
      trivial
  | tuple hv hτ hlen htos ih =>
      subst hv
      subst hτ
      exact BC.Values.AllValidLifetimes.of_get (fun i hi =>
        ih i (by grind)
          (Values.AllValidLifetimes.get hal i (by grind)))
  | adt hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.1, BC.Values.AllValidLifetimes.of_get (fun i hi =>
        hal.2.1 _ (List.getElem_mem hi))⟩
  | cons hv hlen htos hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.1,
        BC.Values.AllValidLifetimes.of_get (fun i hi =>
          hal.2.1 _ (List.getElem_mem hi)),
        BC.Values.AllValidLifetimes.of_get (fun i hi =>
          ih i (by grind)
            (Values.AllValidLifetimes.get hal.2.2 i (by grind)))⟩
  | mutLoanVisible hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.1, BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2⟩
  | mutLoanHidden hv hτ =>
      /- ToBc-MutLoan-Hidden exposes the latest future view directly, with no BC
         mutable-loan wrapper, so there is no lifetime left to check. -/
      subst hv
      subst hτ
      exact BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
  | mutBorrow hv _ hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.2.1, hal.2.2.1, ih hal.2.2.2⟩
  | cyclicMutLoanVisible hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.1, BC.Value.AllValidLifetimes.latestFuture hal.2.1 hal.2.2⟩
  | cyclicMutLoanHidden hv hτ =>
      /- Like `ToBc-MutLoan-Hidden`: the latest future view is exposed directly. -/
      subst hv
      subst hτ
      exact BC.Value.AllValidLifetimes.latestFuture hal.2.1 hal.2.2
  | cyclicMutBorrow hv hτ =>
      /- A cyclic mutable borrow converts to a dead BC mutable borrow over its
         stored lifetime and its two stored types only. -/
      subst hv
      subst hτ
      exact ⟨hal.1, hal.2.1, hal.2.2.1⟩
  | deadMutBorrow hv hτ =>
      rename_i α τ_p τ_c v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none => exact ⟨hal.1, hal.2.1, hal.2.2⟩
      | some v_inner => exact ⟨hal.1, hal.2.1, hal.2.2.1⟩
  | virtualMutLoan hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.1,
        BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2⟩
  | fakeMutLoan hv _ hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.1, ih hal.2⟩
  | shrLoanVisible hv _ hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.1, ih hal.2⟩
  | shrLoanHidden hv _ hτ ih =>
      /- Like `ToBc-MutLoan-Hidden`: BC does not see the loan at all, so only the
         payload's lifetimes remain to be checked. -/
      subst hv
      subst hτ
      exact ih hal.2
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.2.1, hal.2.2.2⟩
  | deadShrBorrow hv hτ =>
      rename_i α τ_b v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none => exact ⟨hal.1, hal.2⟩
      | some v_inner => exact ⟨hal.1, hal.2.1⟩
  | box hv _ hτ ih =>
      subst hv
      subst hτ
      exact ih hal
  | bot hv hτ =>
      subst hv
      subst hτ
      trivial


end BorrowCheck.LLBCA

end
