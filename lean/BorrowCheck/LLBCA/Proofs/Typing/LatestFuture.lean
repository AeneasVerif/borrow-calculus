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
    (hal : Value.AllValidLifetimes Γ v) (h : v.toBC = τ_v) :
    τ_v.AllValidLifetimes Γ := by
  subst τ_v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit lv => simp only [Value.toBC, BC.Literal.Val.toType, BC.Value.AllValidLifetimes]
      | var name inner => simp only [Value.toBC, BC.Value.AllValidLifetimes]
      | tuple vs =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes]
          apply BC.Values.AllValidLifetimes.of_get
          intro i hi
          have hi' : i < vs.length := by simpa only [List.length_map] using hi
          have hv := ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi'
            omega) (Values.AllValidLifetimes.get hal i hi') rfl
          exact (List.getElem_map Value.toBC (h := hi)).symm ▸ hv
      | mutLoan vis ℓ α₀ α τ_f τs =>
          have hfuture := BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC]
              exact ⟨hal.2.1, hfuture⟩
      | mutBorrow ℓ α₀ α τ_p inner =>
          have hv := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hal.2.2.2 rfl
          simp only [Value.toBC]
          exact ⟨hal.2.1, hal.2.2.1, hv⟩
      | deadMutBorrow α τ_p τ_c inner =>
          simp only [Value.toBC]
          cases inner with
          | none => exact ⟨hal.1, hal.2.1, hal.2.2⟩
          | some inner => exact ⟨hal.1, hal.2.1, hal.2.2.1⟩
      | cyclicMutLoan vis ℓ α τ_f τs =>
          have hfuture := BC.Value.AllValidLifetimes.latestFuture hal.2.1 hal.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC]
              exact ⟨hal.1, hfuture⟩
      | cyclicMutBorrow ℓ α τ_p τ_c inner =>
          simp only [Value.toBC]
          exact ⟨hal.1, hal.2.1, hal.2.2.1⟩
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC]
          exact ⟨hal.2.1,
            BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2⟩
      | fakeMutLoan α inner =>
          have hv := ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hal.2 rfl
          simp only [Value.toBC]
          exact ⟨hal.1, hv⟩
      | shrLoan vis ℓ α inner =>
          have hv := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) hal.2 rfl
          cases vis with
          | false => simpa only [Value.toBC] using hv
          | true =>
              simp only [Value.toBC]
              exact ⟨hal.1, hv⟩
      | shrBorrow ℓ P α₀ τ₀ α τ =>
          simp only [Value.toBC]
          exact ⟨hal.2.2.1, hal.2.2.2⟩
      | deadShrBorrow α τ inner =>
          simp only [Value.toBC]
          cases inner with
          | none => exact ⟨hal.1, hal.2⟩
          | some inner => exact ⟨hal.1, hal.2.1⟩
      | box inner =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes]
          exact ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hal rfl
      | adt T index cons αs τs vs =>
          have htypes := BC.Values.AllValidLifetimes.of_get
            (fun i hi => hal.2.1 _ (List.getElem_mem hi))
          cases cons with
          | false =>
              simp only [Value.toBC]
              exact ⟨hal.1, htypes⟩
          | true =>
              cases index with
              | none =>
                  simp only [Value.toBC]
                  exact ⟨hal.1, htypes⟩
              | some index =>
                  simp only [Value.toBC, BC.Value.AllValidLifetimes]
                  refine ⟨hal.1, htypes, BC.Values.AllValidLifetimes.of_get ?_⟩
                  intro i hi
                  have hi' : i < vs.length := by simpa only [List.length_map] using hi
                  have hv := ih (sizeOf vs[i]) (by
                    have hlt := Values.getElem_sizeOf_lt vs i hi'
                    simp only [Value.adt.sizeOf_spec] at hsize
                    omega) (Values.AllValidLifetimes.get hal.2.2 i hi') rfl
                  exact (List.getElem_map Value.toBC (h := hi)).symm ▸ hv
      | bot inner τ => simp only [Value.toBC, BC.Value.AllValidLifetimes]

end BorrowCheck.LLBCA

end
