module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Held
public import BorrowCheck.LLBCA.Proofs.Sim.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowDep

@[expose] public section

namespace BorrowCheck.LLBCA.Call.Held

private theorem source_read {α : Lifetime} {π : Path} {v : Value}
    (h : EnvRead (source α) π v) :
    (π = ⟨0, []⟩ ∧ v = boxedLoan α) ∨
    (π = ⟨0, [.deref]⟩ ∧ v = .shrLoan true ⟨0⟩ (some α) (.lit (.bool false))) ∨
    (π = ⟨0, [.deref, .loan]⟩ ∧ v = .lit (.bool false)) ∨
    (π = ⟨1, []⟩ ∧ v = borrower α) := by
  rcases π with ⟨i, P⟩
  cases h with
  | @base root hlook hr =>
      cases i with
      | zero =>
          change some (boxedLoan α) = some root at hlook
          cases Option.some.inj hlook
          unfold boxedLoan at hr
          cases hr with
          | base hP hv =>
              change P = [] at hP
              exact Or.inl ⟨by rw [hP], hv⟩
          | derefBox heq hP hr =>
              change P = _ at hP
              cases heq
              cases hr with
              | base hQ hv => exact Or.inr (Or.inl ⟨by simp [hP, hQ], hv⟩)
              | shrLoan heq hQ hr =>
                  cases heq
                  cases hr with
                  | base hR hv => exact Or.inr (Or.inr (Or.inl ⟨by simp [hP, hQ, hR], hv⟩))
                  | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
                  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
                  | fieldAdt | bot => simp_all only [reduceCtorEq]
              | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
              | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | fieldTuple
              | fieldAdt | bot => simp_all only [reduceCtorEq]
          | var | derefMutBorrow | deadMutBorrow | deadShrBorrow
          | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
          | fieldAdt | bot => simp_all only [reduceCtorEq]
      | succ i =>
          cases i with
          | zero =>
              change some (borrower α) = some root at hlook
              cases Option.some.inj hlook
              unfold borrower at hr
              cases hr with
              | base hP hv =>
                  change P = [] at hP
                  exact Or.inr (Or.inr (Or.inr ⟨by rw [hP], hv⟩))
              | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
              | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
              | fieldAdt | bot => simp_all only [reduceCtorEq]
          | succ i => simp [source, Env.lookup, Env.bindings] at hlook

private theorem read_no_mut {α : Lifetime} {π : Path} {v : Value}
    (h : EnvRead (source α) π v) : v.mutBorrowId = none := by
  rcases source_read h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl

private theorem read_loan {α : Lifetime} {π : Path} {v : Value} {ℓ : LoanId}
    (h : EnvRead (source α) π v) (hi : v.loanId = some ℓ) :
    π = ⟨0, [.deref]⟩ := by
  rcases source_read h with ⟨_, rfl⟩ | ⟨hπ, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · cases hi
  · exact hπ
  · cases hi
  · cases hi

theorem source_invariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (α : Lifetime) (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hα : BC.LftLive Γ α) :
    Env.SimInvariant D Δ Γ [] (source α) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := hD
        tyVarsWf := hΔ
        bindingsWf := ?_
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        allLive := ?_ }
    · intro p hp
      simp [source, Env.bindings] at hp
      rcases hp with rfl | rfl
      · simp [boxedLoan, Value.WellFormed]
      · exact ⟨.refl rfl, .refl rfl, by simp, by simp⟩
    · intro π vis ℓ α₀ β τ_f τs hr
      have h := source_read hr
      simp [boxedLoan, borrower] at h
    · intro π ℓ α₀ β τ_p v hr
      have h := source_read hr
      simp [boxedLoan, borrower] at h
    · intro π vis ℓ β τ_f τs hr
      have h := source_read hr
      simp [boxedLoan, borrower] at h
    · intro π ℓ β τ_p τ_c v hr
      have h := source_read hr
      simp [boxedLoan, borrower] at h
    · intro π π' ℓ v v' hr hr' hid hid'
      exact (read_loan hr' hid').trans (read_loan hr hid).symm
    · intro π π' ℓ v v' hr hr' hid hid'
      rw [read_no_mut hr] at hid
      cases hid
    · intro π ℓ P α₀ τ₀ β τ hr
      have h := source_read hr
      simp [boxedLoan, borrower] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨⟨0, [.deref]⟩, ⟨0, [.deref, .loan]⟩, true, some α₀,
        .lit (.bool false), .lit (.bool false), ?_, .refl rfl,
        .base rfl rfl, .lit rfl rfl⟩
      exact .base rfl (.derefBox rfl rfl (.base rfl rfl))
    · intro p hp
      simp [source, Env.bindings] at hp
      rcases hp with rfl | rfl
      · simpa [boxedLoan, Value.AllValidLifetimes, BC.LftLiveOpt] using hα
      · simpa [borrower, Value.AllValidLifetimes, BC.Value.AllValidLifetimes,
          BC.LftLiveOpt] using hα
  · intro b v hb ha
    simp [source, Env.bindings] at hb
    rcases hb with h | h
    · rcases h with ⟨rfl, _⟩
      cases ha
    · rcases h with ⟨rfl, _⟩
      cases ha
  · simp [source, Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ β τ_f τs hr
    have h := source_read hr
    simp [boxedLoan, borrower] at h

theorem source_acyclic (α : Lifetime) : (source α).BorrowDepAcyclic := by
  have hno : ∀ {π v}, EnvRead (source α) π v →
      v.toMutOrCyclicBorrow = none := by
    intro π v hr
    rcases source_read hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · rfl
    · rfl
    · rfl
  have hdep : ∀ {ℓ ℓ' n}, BorrowDep (source α) ℓ ℓ' n → False := by
    intro ℓ ℓ' n h
    induction h with
    | single h =>
        cases h with
        | borrow hr hb hi ht hn =>
            rw [hno hr] at hb
            cases hb
        | loan hr hb hi ht hn =>
            rw [hno hr] at hb
            cases hb
    | trans hn h₁ h₂ ih₁ ih₂ => exact ih₁
  intro ℓ n h
  exact (hdep h).elim

end BorrowCheck.LLBCA.Call.Held

end
