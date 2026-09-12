module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Normalize

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem read_literal_or_bottom {Ω : Env}
    (hleaves : ∀ p ∈ Ω.bindings,
      (∃ l, p.2 = Value.lit l) ∨ ∃ τ, p.2 = Value.bot none τ)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    (∃ l, v = Value.lit l) ∨ ∃ τ, v = Value.bot none τ := by
  cases hr with
  | base hlook hread =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
      rcases hleaves _ hb with ⟨l, rfl⟩ | ⟨τ, rfl⟩
      · cases hread with
        | base hp hv => exact Or.inl ⟨l, hv⟩
        | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
        | fieldAdt | bot => simp_all only [reduceCtorEq]
      · cases hread with
        | base hp hv => exact Or.inr ⟨τ, hv⟩
        | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
        | fieldAdt => simp_all only [reduceCtorEq]
        | bot heq hp hr => cases heq

theorem literal_bottom_closedCycles {Ω : Env}
    (hleaves : ∀ p ∈ Ω.bindings,
      (∃ l, p.2 = Value.lit l) ∨ ∃ τ, p.2 = Value.bot none τ) :
    Ω.ClosedCycles := by
  intro π vis ℓ α τ_f τs hr
  have h := read_literal_or_bottom hleaves hr
  simp at h

theorem literal_bottom_acyclic {Ω : Env}
    (hleaves : ∀ p ∈ Ω.bindings,
      (∃ l, p.2 = Value.lit l) ∨ ∃ τ, p.2 = Value.bot none τ) :
    Ω.BorrowDepAcyclic := by
  have hdep : ∀ {ℓ ℓ' n}, BorrowDep Ω ℓ ℓ' n → False := by
    intro ℓ ℓ' n h
    induction h with
    | single h =>
        cases h with
        | borrow hr hb hi ht hn =>
            rcases read_literal_or_bottom hleaves hr with ⟨l, rfl⟩ | ⟨τ, rfl⟩
            · cases hb
            · cases hb
        | loan hr hb hi ht hn =>
            rcases read_literal_or_bottom hleaves hr with ⟨l, rfl⟩ | ⟨τ, rfl⟩
            · cases hb
            · cases hb
    | trans hn h₁ h₂ ih₁ ih₂ => exact ih₁
  intro ℓ n h
  exact (hdep h).elim

theorem literal_bottom_invariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hD : D.WellFormed)
    (hΔ : Δ.WellFormed D Γ)
    (hleaves : ∀ p ∈ Ω.bindings,
      (∃ l, p.2 = Value.lit l) ∨ ∃ τ, p.2 = Value.bot none τ)
    (hvalues : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅)
    (houter : Ω.OuterFramesFrozen Γ) :
    Env.SimInvariant D Δ Γ [] Ω := by
  refine ⟨⟨?_, ?_, houter⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := hD
        tyVarsWf := hΔ
        bindingsWf := hvalues
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        allLive := ?_ }
    · intro π vis ℓ α₀ α τ_f τs hr
      have h := read_literal_or_bottom hleaves hr
      simp at h
    · intro π ℓ α₀ α τ_p v hr
      have h := read_literal_or_bottom hleaves hr
      simp at h
    · intro π vis ℓ α τ_f τs hr
      have h := read_literal_or_bottom hleaves hr
      simp at h
    · intro π ℓ β τ_p τ_c v hr
      have h := read_literal_or_bottom hleaves hr
      simp at h
    · intro π π' ℓ v v' hr hr' hid hid'
      rcases read_literal_or_bottom hleaves hr with ⟨l, rfl⟩ | ⟨τ, rfl⟩
      · cases hid
      · cases hid
    · intro π π' ℓ v v' hr hr' hid hid'
      rcases read_literal_or_bottom hleaves hr with ⟨l, rfl⟩ | ⟨τ, rfl⟩
      · cases hid
      · cases hid
    · intro π ℓ P α₀ τ₀ α τ hr
      have h := read_literal_or_bottom hleaves hr
      simp at h
    · intro p hp
      rcases hleaves p hp with ⟨l, heq⟩ | ⟨τ, heq⟩
      · rw [heq]; trivial
      · rw [heq]; trivial
  · intro b v hp ha
    rcases hleaves _ hp with ⟨l, heq⟩ | ⟨τ, heq⟩
    · exact .lit heq
    · exact .bot heq
  · rw [Env.consAnonList_nil]
    exact literal_bottom_closedCycles hleaves

end BorrowCheck.LLBCA.Call

end
