module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrowsReorg

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.endHardShrBorrows_eq_map
    (Alpha : Finset Lifetime) (vs : List Value) :
    Values.endHardShrBorrows Alpha vs =
      vs.map (Value.endHardShrBorrows Alpha) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.endHardShrBorrows, List.map_cons, ih]

private theorem BC.Value.EndLifetimes.shrBorrow_none_left
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ target : BC.Value}
    (hmem : BC.LftMem α Alpha)
    (h : BC.Value.EndLifetimes D Alpha
      (.shrBorrow α τ) target) :
    BC.Value.EndLifetimes D Alpha
      (.shrBorrow none τ) target := by
  cases h with
  | shrBorrowDead hsource htarget hmem' hinner =>
      injection hsource
      subst_vars
      exact .shrBorrowLive rfl rfl
        (by simp [BC.LftMem]) hinner
  | shrBorrowLive hsource htarget hnot hinner =>
      injection hsource
      subst_vars
      exact (hnot hmem).elim
  | _ => simp only [reduceCtorEq] at *

private theorem BC.Value.EndLifetimes.endHardShrBorrows_left {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet}
    {allowDead : Bool}
    {v : Value} {target : BC.Value}
    (hΓ : LftCtxWellFormed (Γ.killSet Alpha))
    (hdead : ∀ α ∈ Alpha,
      BC.LftDead (Γ.killSet Alpha) (some α))
    (hvalid : v.AllValidLifetimes Γ)
    (hwf : v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hend : v.toBC.EndLifetimes D Alpha target) :
    (v.endHardShrBorrows Alpha).toBC.EndLifetimes D Alpha target := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v target Α with
  | h n ih =>
    cases v with
    | lit =>
        exact hend
    | cyclicMutLoan =>
        exact hend
    | cyclicMutBorrow ℓ β τ_p τ_c current =>
        simpa only [Value.endHardShrBorrows, Value.toBC] using hend
    | var =>
        simpa [Value.endHardShrBorrows, Value.toBC] using hend
    | tuple vs =>
        cases hend with
        | tuple hsource htarget hlen hcomponents =>
            rename_i sourceTypes targetTypes
            simp only [Value.toBC] at hsource
            injection hsource with hsourceTypes
            subst sourceTypes
            subst target
            rw [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map]
            simp only [Value.toBC]
            exact BC.Value.EndLifetimes.tuple rfl rfl
              (by simpa using hlen) (fun i hi => by
              have hiSource : i < vs.length := by
                simpa using hi
              have hiTarget : i < targetTypes.length := by
                have hiMapped :
                    i < (vs.map Value.toBC).length := by
                  simpa using hiSource
                omega
              have hcomponent :
                  BC.Value.EndLifetimes D Alpha
                    vs[i].toBC
                    (targetTypes.get ⟨i, hiTarget⟩) := by
                convert hcomponents i (by simpa using hiSource) using 1
                · simp only [List.getElem_map]
                · simp only [List.get_eq_getElem]
              have hresult :=
                ih (sizeOf vs[i]) (by
                  have hlt := Value.getElem_size_lt vs i hiSource
                  omega)
                  (Values.AllValidLifetimes.get hvalid i hiSource)
                  (Values.WellFormed.get hwf i hiSource)
                  hcomponent rfl
              convert hresult using 1
              · simp only [List.getElem_map]
              · simp only [List.get_eq_getElem])
        | _ => simp_all [Value.toBC]
    | mutLoan =>
        exact hend
    | mutBorrow ℓ α₀ α τ_p current =>
        have hend' :
            BC.Value.EndLifetimes D Alpha
              (.mutBorrow α τ_p current.toBC) target := by
          simpa only [Value.toBC] using hend
        obtain ⟨targetPromise, targetCurrent, rfl,
          hendPromise, hendCurrent⟩ := hend'.mutBorrow_inv
        have hendCurrent' :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2 hwf.2.2.1 hendCurrent rfl
        by_cases hα : BC.LftMem α Alpha
        · simpa [Value.endHardShrBorrows, Value.toBC,
            BC.endLifetime, hα] using
            BC.Value.EndLifetimes.mutBorrowDead
              rfl rfl hα hendPromise hendCurrent'
        · simpa [Value.endHardShrBorrows, Value.toBC,
            BC.endLifetime, hα] using
            BC.Value.EndLifetimes.mutBorrowLive
              rfl rfl hα hendPromise hendCurrent'
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => exact hend
        | some current =>
            simpa [Value.endHardShrBorrows, Value.toBC] using hend
    | virtualMutLoan =>
        simpa [Value.endHardShrBorrows, Value.toBC] using hend
    | fakeMutLoan α current =>
        have hend' :
            BC.Value.EndLifetimes D Alpha
              (.mutLoan α current.toBC) target := by
          simpa only [Value.toBC] using hend
        obtain ⟨targetCurrent, rfl, hendCurrent⟩ :=
          hend'.mutLoan_inv
        have hendCurrent' :=
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid.2 hwf hendCurrent rfl
        by_cases hα : BC.LftMem α Alpha
        · simpa [Value.endHardShrBorrows, Value.toBC,
            BC.endLifetime, hα] using
            BC.Value.EndLifetimes.mutLoanDead
              rfl rfl hα hendCurrent'
        · simpa [Value.endHardShrBorrows, Value.toBC,
            BC.endLifetime, hα] using
            BC.Value.EndLifetimes.mutLoanLive
              rfl rfl hα hendCurrent'
    | shrLoan vis ℓ α current =>
        cases vis with
        | false =>
            /- `ToBc-SharedLoan-Hidden` erases the wrapper on both sides, so the
               BC derivation is the payload's verbatim and the index is
               unchanged. -/
            have hend' :
                BC.Value.EndLifetimes D Alpha current.toBC target := by
              simpa only [Value.toBC] using hend
            have hendCurrent' :=
              ih (sizeOf current) (by
                simp at hsize ⊢
                omega) hvalid.2 (by simpa using hwf.2) hend' rfl
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              hendCurrent'
        | true =>
            have hend' :
                BC.Value.EndLifetimes D Alpha
                  (.shrLoan α current.toBC) target := by
              simpa only [Value.toBC] using hend
            obtain ⟨targetCurrent, rfl, hendCurrent⟩ :=
              hend'.shrLoan_inv
            have hendCurrent' :=
              ih (sizeOf current) (by
                simp at hsize ⊢
                omega) hvalid.2 (by simpa using hwf.2) hendCurrent rfl
            by_cases hα : BC.LftMem α Alpha
            · simpa [Value.endHardShrBorrows, Value.toBC,
                BC.endLifetime, hα] using
                BC.Value.EndLifetimes.shrLoanDead
                  rfl rfl hα hendCurrent'
            · simpa [Value.endHardShrBorrows, Value.toBC,
                BC.endLifetime, hα] using
                BC.Value.EndLifetimes.shrLoanLive
                  rfl rfl hα hendCurrent'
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
              Value.toBC] using hend
          · have hend' :
                BC.Value.EndLifetimes D Alpha
                  (.shrBorrow α τ) target := by
              simpa only [Value.toBC] using hend
            simpa [Value.endHardShrBorrows, hα₀,
              Value.toBC] using
                BC.Value.EndLifetimes.shrBorrow_none_left
                  hmem hend'
        · simpa [Value.endHardShrBorrows, hα₀] using hend
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => exact hend
        | some current =>
            simpa [Value.endHardShrBorrows, Value.toBC] using hend
    | box current =>
        have hlt : sizeOf current < n := by
          simp at hsize ⊢
          omega
        change current.AllValidLifetimes Γ at hvalid
        change current.WellFormed D Δ (Γ.killSet Alpha) Α allowDead at hwf
        cases hend with
        | box hsource htarget hendCurrent =>
            simp only [Value.toBC] at hsource
            injection hsource
            subst_vars
            simpa only [Value.endHardShrBorrows, Value.toBC] using
              BC.Value.EndLifetimes.box rfl rfl
                (ih (sizeOf current) hlt
                  hvalid hwf hendCurrent rfl)
        | _ => simp_all [Value.toBC]
    | bot inner τ =>
        cases inner with
        | none => exact hend
        | some current =>
            simpa [Value.endHardShrBorrows, Value.toBC] using hend
    | adt T n? cons αs τs vs =>
        have hsmaller : ∀ k (hk : k < vs.length), sizeOf vs[k] < n := by
          intro k hk
          have hlt := Values.getElem_sizeOf_lt vs k hk
          simp at hsize
          omega
        cases hn : n? with
        | none =>
            -- `ToBc-Adt`: the conversion ignores the fields, so ending hard
            -- shared borrows inside them does not change the BC value.
            subst hn
            simpa [Value.endHardShrBorrows, Value.toBC] using hend
        | some n =>
            cases hcons : cons with
            | false =>
                subst hn
                subst hcons
                simpa [Value.endHardShrBorrows, Value.toBC] using hend
            | true =>
                subst hn
                subst hcons
                cases hend with
                | cons hsource htarget hlenτ hcomponentsτ hlenυ
                    hcomponentsυ =>
                    rename_i targetTypes targetFields
                    simp only [Value.toBC] at hsource
                    injection hsource with _ _ hβs hτs' hvs
                    subst_vars
                    rw [Value.endHardShrBorrows,
                      Values.endHardShrBorrows_eq_map]
                    simp only [Value.toBC]
                    refine BC.Value.EndLifetimes.cons rfl rfl hlenτ
                      hcomponentsτ (by simpa using hlenυ)
                      (fun k hk => ?_)
                    have hkSource : k < vs.length := by simpa using hk
                    have hcomponent :=
                      hcomponentsυ k (by simpa using hkSource)
                    simp only [List.getElem_map] at hcomponent ⊢
                    exact ih (sizeOf vs[k]) (hsmaller k hkSource)
                      (Values.AllValidLifetimes.get hvalid.2.2 k
                        hkSource)
                      (Values.WellFormed.get hwf.2.1 k hkSource)
                      hcomponent rfl
                | _ => simp_all [Value.toBC]

private theorem bindingsToBC_endHardShrBorrows_endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    (hΓ : LftCtxWellFormed (Γ.killSet Alpha))
    (hdead : ∀ α ∈ Alpha,
      BC.LftDead (Γ.killSet Alpha) (some α)) :
    ∀ (bl : List (TypedBinder × Value)),
      (∀ p ∈ bl, p.2.AllValidLifetimes Γ) →
      (∀ p ∈ bl, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead) →
      ∀ targets : List (String × BC.Value),
        BC.Env.EndLifetimes D Alpha ⟨bindingsToBC bl⟩ ⟨targets⟩ →
        BC.Env.EndLifetimes D Alpha
          ⟨bindingsToBC
            (bl.map (fun p => (p.1, p.2.endHardShrBorrows Alpha)))⟩
          ⟨targets⟩ := by
  intro bl
  induction bl with
  | nil =>
      intro _ _ _ hend
      exact hend
  | cons p bl ih =>
      intro hvalid hbindingsWf targets hend
      obtain ⟨binder, value⟩ := p
      cases binder with
      | mk binder ty =>
        cases binder with
        | anon =>
            simp only [List.map_cons, bindingsToBC,
              List.filterMap_cons] at hend ⊢
            exact ih
              (fun p hp => hvalid p (by simp [hp]))
              (fun p hp => hbindingsWf p (by simp [hp]))
              targets hend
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
                    (fun p hp => hbindingsWf p (by simp [hp]))
                    _ htail)

/-- BC only ever sees the current frame, so the batch drop of the hard shared
    borrows acts on `Ω.toBC` binding by binding through
    `Env.curFrame_bindings_endHardShrBorrows`. -/
theorem BC.Env.EndLifetimes.endHardShrBorrows_left {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω : Env} {target : BC.Env}
    (hΓ : LftCtxWellFormed (Γ.killSet Alpha))
    (hdead : ∀ α ∈ Alpha,
      BC.LftDead (Γ.killSet Alpha) (some α))
    (hvalid : Ω.AllValidLifetimes Γ)
    (hwf : Ω.WellFormed D Δ (Γ.killSet Alpha) allowDead)
    (hend : BC.Env.EndLifetimes D Alpha Ω.toBC target) :
    BC.Env.EndLifetimes D Alpha
      (Ω.endHardShrBorrows Alpha).toBC target := by
  cases target with
  | mk targets =>
      unfold Env.toBC at hend ⊢
      rw [Env.curFrame_bindings_endHardShrBorrows]
      exact bindingsToBC_endHardShrBorrows_endLifetimes hΓ hdead
        Ω.curFrame.bindings
        (fun p hp => hvalid p (Env.mem_bindings_of_mem_curFrame hp))
        (fun p hp =>
          hwf.bindingsWf p (Env.mem_bindings_of_mem_curFrame hp))
        targets hend

end BorrowCheck.LLBCA

end
