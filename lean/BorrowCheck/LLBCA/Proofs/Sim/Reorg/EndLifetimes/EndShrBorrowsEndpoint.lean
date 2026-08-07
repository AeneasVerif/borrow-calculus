import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrowsReorg

namespace BorrowCheck.LLBCA

theorem BC.Value.EndLifetimes.endHardShrBorrows_left
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value} {target : BC.Value}
    (hΓ : LftCtxWellFormed (Γ.killSet Alpha))
    (hdead : ∀ α ∈ Alpha,
      BC.LftDead (Γ.killSet Alpha) (some α))
    (hvalid : v.AllValidLifetimes Γ)
    (hwf : v.WellFormed (Γ.killSet Alpha))
    (hend : v.toBC.EndLifetimes Alpha target) :
    (v.endHardShrBorrows Alpha).toBC.EndLifetimes Alpha target := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v target with
  | h n ih =>
    cases v with
    | lit =>
        exact hend
    | pair left right =>
        simp only [Value.toBC, BC.Value.EndLifetimes] at hend ⊢
        obtain ⟨targetLeft, targetRight, rfl,
          hendLeft, hendRight⟩ := hend
        exact ⟨targetLeft, targetRight, rfl,
          ih (sizeOf left) (by
            simp at hsize ⊢
            omega) hvalid.1 hwf.1 hendLeft rfl,
          ih (sizeOf right) (by
            simp at hsize ⊢
            omega) hvalid.2 hwf.2 hendRight rfl⟩
    | mutLoan =>
        exact hend
    | mutBorrow ℓ α₀ α τ_p current =>
        simp only [Value.endHardShrBorrows,
          Value.toBC, BC.Value.EndLifetimes] at hend ⊢
        by_cases hα : BC.LftMem α Alpha
        · simp only [hα, ↓reduceIte] at hend ⊢
          obtain ⟨targetPromise, targetCurrent, rfl,
            hendPromise, hendCurrent⟩ := hend
          exact ⟨targetPromise, targetCurrent, rfl,
            hendPromise,
            ih (sizeOf current) (by
              simp at hsize ⊢
              omega) hvalid.2.2.2 hwf.2.2 hendCurrent rfl⟩
        · simp only [hα, ↓reduceIte] at hend ⊢
          obtain ⟨targetPromise, targetCurrent, rfl,
            hendPromise, hendCurrent⟩ := hend
          exact ⟨targetPromise, targetCurrent, rfl,
            hendPromise,
            ih (sizeOf current) (by
              simp at hsize ⊢
              omega) hvalid.2.2.2 hwf.2.2 hendCurrent rfl⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => exact hend
        | some current => exact hend
    | virtualMutLoan =>
        exact hend
    | fakeMutLoan α current =>
        simp only [Value.endHardShrBorrows,
          Value.toBC, BC.Value.EndLifetimes] at hend ⊢
        by_cases hα : BC.LftMem α Alpha
        · simp only [hα, ↓reduceIte] at hend ⊢
          obtain ⟨targetCurrent, rfl, hendCurrent⟩ := hend
          exact ⟨targetCurrent, rfl,
            ih (sizeOf current) (by
              simp at hsize ⊢
              omega) hvalid.2 hwf hendCurrent rfl⟩
        · simp only [hα, ↓reduceIte] at hend ⊢
          obtain ⟨targetCurrent, rfl, hendCurrent⟩ := hend
          exact ⟨targetCurrent, rfl,
            ih (sizeOf current) (by
              simp at hsize ⊢
              omega) hvalid.2 hwf hendCurrent rfl⟩
    | shrLoan ℓ α current =>
        simp only [Value.endHardShrBorrows,
          Value.toBC, BC.Value.EndLifetimes] at hend ⊢
        by_cases hα : BC.LftMem α Alpha
        · simp only [hα, ↓reduceIte] at hend ⊢
          obtain ⟨targetCurrent, rfl, hendCurrent⟩ := hend
          exact ⟨targetCurrent, rfl,
            ih (sizeOf current) (by
              simp at hsize ⊢
              omega) hvalid.2 hwf hendCurrent rfl⟩
        · simp only [hα, ↓reduceIte] at hend ⊢
          obtain ⟨targetCurrent, rfl, hendCurrent⟩ := hend
          exact ⟨targetCurrent, rfl,
            ih (sizeOf current) (by
              simp at hsize ⊢
              omega) hvalid.2 hwf hendCurrent rfl⟩
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hα₀ : α₀ ∈ Alpha
        · have hαPending : α = none ∨ BC.LftMem α Alpha := by
            cases α with
            | none =>
                exact Or.inl rfl
            | some β =>
                by_cases hβ : β ∈ Alpha
                · exact Or.inr hβ
                · have hβLive :
                      BC.LftLive (Γ.killSet Alpha) β :=
                    ⟨hvalid.2.2.1, hβ⟩
                  have hβDead :
                      BC.LftDead (Γ.killSet Alpha) (some β) :=
                    .leDead (hdead α₀ hα₀) hwf.1
                  exact (hΓ.not_live_of_dead
                    hβDead hβLive).elim
          rcases hαPending with hnone | hmem
          · subst α
            simpa [Value.endHardShrBorrows, hα₀,
              Value.toBC, BC.Value.EndLifetimes] using hend
          · simpa [Value.endHardShrBorrows, hα₀,
              Value.toBC, BC.Value.EndLifetimes, hmem] using hend
        · simpa [Value.endHardShrBorrows, hα₀] using hend
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => exact hend
        | some current => exact hend
    | box current =>
        simp only [Value.endHardShrBorrows,
          Value.toBC, BC.Value.EndLifetimes] at hend ⊢
        obtain ⟨targetCurrent, rfl, hendCurrent⟩ := hend
        exact ⟨targetCurrent, rfl,
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid hwf hendCurrent rfl⟩
    | bot inner τ =>
        cases inner with
        | none => exact hend
        | some current => exact hend

theorem BC.Env.EndLifetimes.endHardShrBorrows_left
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {target : BC.Env}
    (hΓ : LftCtxWellFormed (Γ.killSet Alpha))
    (hdead : ∀ α ∈ Alpha,
      BC.LftDead (Γ.killSet Alpha) (some α))
    (hvalid : Ω.AllValidLifetimes Γ)
    (hwf : Ω.WellFormed (Γ.killSet Alpha))
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC target) :
    BC.Env.EndLifetimes Alpha
      (Ω.endHardShrBorrows Alpha).toBC target := by
  cases Ω with
  | mk bindings =>
    cases target with
    | mk targets =>
      have hbindingsWf :
          ∀ p ∈ bindings,
            p.2.WellFormed (Γ.killSet Alpha) :=
        hwf.bindingsWf
      clear hwf
      unfold Env.toBC at hend ⊢
      unfold Env.endHardShrBorrows
      induction bindings generalizing targets with
      | nil =>
          exact hend
      | cons p bindings ih =>
          obtain ⟨binder, value⟩ := p
          cases binder with
          | mk binder ty =>
            cases binder with
            | anon =>
                simp only [List.map_cons, bindingsToBC,
                  List.filterMap_cons] at hend ⊢
                exact ih
                  (fun p hp => hvalid p (by simp [hp]))
                  targets hend
                  (fun p hp => hbindingsWf p (by simp [hp]))
            | named x =>
                simp only [List.map_cons, bindingsToBC,
                  List.filterMap_cons] at hend ⊢
                cases hend with
                | cons hhead htail =>
                    exact .cons
                      ⟨hhead.1,
                        BC.Value.EndLifetimes.endHardShrBorrows_left
                          hΓ hdead
                          (hvalid (⟨.named x, ty⟩, value)
                            (by simp))
                          (hbindingsWf
                            (⟨.named x, ty⟩, value)
                            (by simp))
                          hhead.2⟩
                      (ih
                        (fun p hp => hvalid p (by simp [hp]))
                        _ htail
                        (fun p hp => hbindingsWf p (by simp [hp])))

end BorrowCheck.LLBCA
