import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrowsLinks
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrowsInvariant
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBackSharedEnv
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic

namespace BorrowCheck.LLBCA

private theorem Values.endHardShrBorrows_eq_map
    (Alpha : Finset Lifetime) (vs : List Value) :
    Values.endHardShrBorrows Alpha vs =
      vs.map (Value.endHardShrBorrows Alpha) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.endHardShrBorrows, List.map_cons, ih]

private theorem Values.AllValidLifetimes.of_get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      constructor
      · exact h 0 (by simp)
      · exact ih (fun i hi => by
          have hsucc := h (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc)

private theorem Values.Endable.of_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {hidden : Bool}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].Endable D Δ Γ Alpha hidden) :
    Values.Endable D Δ Γ Alpha hidden vs := by
  simp only [Values.Endable]
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact h i hi

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {hidden : Bool}
    {vs : List Value}
    (h : Values.Endable D Δ Γ Alpha hidden vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ Γ Alpha hidden := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

theorem Value.endHardShrBorrows_mutLoan_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.endHardShrBorrows Alpha =
      .mutLoan ℓ α₀ α τ_f τs) :
    v = .mutLoan ℓ α₀ α τ_f τs := by
  cases v with
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan =>
      simpa [Value.endHardShrBorrows] using h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      by_cases hmem : α₀ ∈ Alpha
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt => simp [Value.endHardShrBorrows] at h

theorem Value.endHardShrBorrows_mutBorrow_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current : Value}
    (h : v.endHardShrBorrows Alpha =
      .mutBorrow ℓ α₀ α τ_p current) :
    ∃ sourceCurrent,
      v = .mutBorrow ℓ α₀ α τ_p sourceCurrent ∧
      current = sourceCurrent.endHardShrBorrows Alpha := by
  cases v with
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow ℓ' α'₀ α' τ'_p sourceCurrent =>
      simp only [Value.endHardShrBorrows] at h
      injection h
      subst_vars
      exact ⟨sourceCurrent, rfl, rfl⟩
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      by_cases hmem : α₀ ∈ Alpha
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt => simp [Value.endHardShrBorrows] at h

theorem Value.endHardShrBorrows_shrLoan_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {α : Option Lifetime} {inner : Value}
    (h : v.endHardShrBorrows Alpha = .shrLoan ℓ α inner) :
    ∃ sourceInner,
      v = .shrLoan ℓ α sourceInner ∧
      inner = sourceInner.endHardShrBorrows Alpha := by
  cases v with
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan ℓ' α' sourceInner =>
      simp only [Value.endHardShrBorrows] at h
      injection h
      subst_vars
      exact ⟨sourceInner, rfl, rfl⟩
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      by_cases hmem : α₀ ∈ Alpha
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp [Value.endHardShrBorrows, hmem] at h
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt => simp [Value.endHardShrBorrows] at h

theorem Value.endHardShrBorrows_shrBorrow_inv
    {Alpha : Finset Lifetime} {v : Value}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (h : v.endHardShrBorrows Alpha =
      .shrBorrow ℓ P α₀ τ₀ α τ) :
    v = .shrBorrow ℓ P α₀ τ₀ α τ ∧ α₀ ∉ Alpha := by
  cases v with
  | lit => simp [Value.endHardShrBorrows] at h
  | var => simp [Value.endHardShrBorrows] at h
  | tuple => simp [Value.endHardShrBorrows] at h
  | mutLoan => simp [Value.endHardShrBorrows] at h
  | mutBorrow => simp [Value.endHardShrBorrows] at h
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | virtualMutLoan => simp [Value.endHardShrBorrows] at h
  | fakeMutLoan => simp [Value.endHardShrBorrows] at h
  | shrLoan => simp [Value.endHardShrBorrows] at h
  | shrBorrow ℓ' P' α'₀ τ'₀ α' τ' =>
      by_cases hmem : α'₀ ∈ Alpha
      · simp [Value.endHardShrBorrows, hmem] at h
      · simp only [Value.endHardShrBorrows, hmem, ↓reduceIte] at h
        injection h
        subst_vars
        exact ⟨rfl, hmem⟩
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | box => simp [Value.endHardShrBorrows] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at h
      | some inner => simp [Value.endHardShrBorrows] at h
  | adt => simp [Value.endHardShrBorrows] at h

theorem Value.AllValidLifetimes.endHardShrBorrows
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value}
    (hvalid : v.AllValidLifetimes Γ) :
    (v.endHardShrBorrows Alpha).AllValidLifetimes Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        trivial
    | var name inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid rfl
    | tuple vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        exact Values.AllValidLifetimes.of_get (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hiSource
              omega)
              (Values.AllValidLifetimes.get hvalid i hiSource) rfl)
    | mutLoan =>
        exact hvalid
    | mutBorrow ℓ α₀ α τ_p current =>
        exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
          ih (sizeOf current) (by
            simp at hsize ⊢
            omega) hvalid.2.2.2 rfl⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
              ih (sizeOf inner) (by
                simp at hsize ⊢
                omega) hvalid.2.2.2 rfl⟩
    | virtualMutLoan α₀ α inner τ_f τs =>
        exact ⟨hvalid.1, hvalid.2.1,
          ih (sizeOf inner) (by
            simp at hsize ⊢
            omega) hvalid.2.2.1 rfl,
          hvalid.2.2.2⟩
    | fakeMutLoan α inner =>
        exact ⟨hvalid.1, ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid.2 rfl⟩
    | shrLoan ℓ α inner =>
        exact ⟨hvalid.1, ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid.2 rfl⟩
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hmem : α₀ ∈ Alpha
        · simpa [Value.endHardShrBorrows, hmem] using
            (show (Value.deadShrBorrow none τ none).AllValidLifetimes Γ
              from ⟨trivial, hvalid.2.2.2⟩)
        · simpa [Value.endHardShrBorrows, hmem] using hvalid
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ⟨hvalid.1, hvalid.2.1,
              ih (sizeOf inner) (by
                simp at hsize ⊢
                omega) hvalid.2.2 rfl⟩
    | box inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hvalid rfl
    | bot inner τ =>
        cases inner with
        | none => exact hvalid
        | some inner =>
            exact ih (v := inner) (sizeOf inner) (by
              simp at hsize ⊢
              omega) hvalid rfl
    | adt T n? cons αs τs βs τs' vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        refine ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1,
          hvalid.2.2.2.1, ?_⟩
        exact Values.AllValidLifetimes.of_get (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            ih (sizeOf vs[i]) (by
              have hlt := Values.getElem_sizeOf_lt vs i hiSource
              simp at hsize
              omega)
              (Values.AllValidLifetimes.get hvalid.2.2.2.2 i hiSource) rfl)

theorem Value.Endable.endHardShrBorrows {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {hidden : Bool} {v : Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed (Γ.killSet Alpha))
    (hdead : ∀ α ∈ Alpha,
      BC.LftDead (Γ.killSet Alpha) (some α))
    (hwf : v.WellFormed D Δ (Γ.killSet Alpha))
    (hend : v.Endable D Δ Γ Alpha hidden) :
    (v.endHardShrBorrows Alpha).Endable D Δ Γ Alpha hidden := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v hidden with
  | h n ih =>
    cases v with
    | lit =>
        trivial
    | var name inner =>
        obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
        have heq :=
          Value.Frozen.endHardShrBorrows_eq hΓ hdead hfrozen
        change inner.endHardShrBorrows Alpha = inner at heq
        simpa only [Value.endHardShrBorrows, Value.Endable, heq] using hend
    | mutLoan =>
        exact hend
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hmem : α₀ ∈ Alpha
        · simp [Value.endHardShrBorrows,
            Value.Endable, hmem]
        · simp [Value.endHardShrBorrows,
            Value.Endable, hmem]
    | tuple vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        simp only [Value.Endable] at hend ⊢
        exact Values.Endable.of_get (fun i hi => by
          have hiSource : i < vs.length := by simpa using hi
          simpa only [List.getElem_map] using
            ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hiSource
              omega)
              (Values.WellFormed.get hwf i hiSource)
              (by
                exact Values.Endable.get hend i hiSource)
              rfl)
    | mutBorrow ℓ α₀ α τ_p current =>
        change (Value.mutBorrow ℓ α₀ α τ_p
          (current.endHardShrBorrows Alpha)).Endable
            D Δ Γ Alpha hidden
        cases hidden with
        | true =>
            exact Value.Endable.hidden
        | false =>
            by_cases hpending :
                α = none ∨ BC.LftMem α Alpha
            · have hsourceTyped :
                  HasType D Δ (Γ.killSet Alpha) current τ_p := by
                simpa [Value.Endable, hpending] using hend
              obtain ⟨τ_c, hto_c, hcurrent⟩ := hsourceTyped
              have hresult :=
                Value.endHardShrBorrows_result hD
                  hΓ hdead hwf.2.2.1
              have hback :
                  BC.Subtype D Δ.toBC (Γ.killSet Alpha)
                    (current.endHardShrBorrows Alpha).toBC τ_c := by
                simpa [hto_c.toBC_eq] using hresult.subtypeBack
              have htyped :
                  HasType D Δ (Γ.killSet Alpha)
                    (current.endHardShrBorrows Alpha) τ_p :=
                ⟨_, ToBC.total (v := _) (by have h' := Value.WellFormed.consIndexed _ hresult.wellFormed; exact h'),
                  BC.Subtype.trans hD hresult.wellFormed.toBC
                    hback hcurrent⟩
              simpa [Value.Endable, hpending] using htyped
            · have hcurrentEndable :
                  current.Endable D Δ Γ Alpha false := by
                simpa [Value.Endable, hpending] using hend
              have hinner := ih (sizeOf current) (by
                  simp at hsize ⊢
                  omega) hwf.2.2.1 hcurrentEndable rfl
              simpa [Value.Endable, hpending] using hinner
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            simp [Value.endHardShrBorrows, Value.Endable]
        | some inner =>
            simp only [Value.Endable] at hend
            have hinnerWf : inner.WellFormed D Δ (Γ.killSet Alpha) :=
              hwf.2.2.2.2.1
            have hinnerEnd :
                inner.Endable D Δ Γ Alpha true := hend
            simpa only [Value.endHardShrBorrows,
              Value.Endable] using
              ih (v := inner) (hidden := true)
                (sizeOf inner) (by
              simp at hsize ⊢
              omega) hinnerWf hinnerEnd rfl
    | virtualMutLoan α₀ α inner τ_f τs =>
        simp only [Value.Endable] at hend
        have hinnerEnd :
            inner.Endable D Δ Γ Alpha true := hend.1
        simp only [Value.endHardShrBorrows, Value.Endable]
        exact ⟨ih (v := inner) (hidden := true)
              (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.1 hinnerEnd rfl,
            hend.2⟩
    | fakeMutLoan α inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf hend rfl
    | shrLoan ℓ α inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf hend rfl
    | box inner =>
        simp only [Value.Endable] at hend
        simpa only [Value.endHardShrBorrows,
          Value.Endable] using
          ih (v := inner) (sizeOf inner) (by
            simp at hsize ⊢
            omega) hwf hend rfl
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            simp [Value.endHardShrBorrows, Value.Endable]
        | some inner =>
            simp only [Value.Endable] at hend
            have hinnerEnd :
                inner.Endable D Δ Γ Alpha true := hend
            simpa only [Value.endHardShrBorrows,
              Value.Endable] using
              ih (v := inner) (hidden := true)
                (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.2.1 hinnerEnd rfl
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.endHardShrBorrows, Value.Endable]
        | some inner =>
            simp only [Value.Endable] at hend
            have hinnerEnd :
                inner.Endable D Δ Γ Alpha true := hend
            simpa only [Value.endHardShrBorrows,
              Value.Endable] using
              ih (v := inner) (hidden := true)
                (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.1 hinnerEnd rfl
    | adt T n? cons αs τs βs τs' vs =>
        rw [Value.endHardShrBorrows,
          Values.endHardShrBorrows_eq_map]
        simp only [Value.Endable] at hend ⊢
        refine ⟨hend.1, ?_⟩
        intro w hw
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        have hiSource : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using
          ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hiSource
            simp at hsize
            omega)
            (Values.WellFormed.get hwf.2.1 i hiSource)
            (hend.2 vs[i] (List.getElem_mem hiSource))
            rfl

theorem Env.SharedTransform.endHardShrBorrows {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ (some α))
    {Ω : Env} (hwf : Env.WellFormed D Δ Γ Ω) :
    Env.SharedTransform D Δ Γ Ω (Ω.endHardShrBorrows Alpha) := {
  sharedLoanTarget := by
    intro π ℓ α inner hread husable
    have htarget :=
      EnvRead.endHardShrBorrows (Alpha := Alpha) hread
    have hinnerWf :=
      hwf.wellFormed_read
        (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
    have hresult :=
      Value.endHardShrBorrows_result hwf.declsWf hΓ hdead hinnerWf
    exact ⟨π, α, inner.endHardShrBorrows Alpha,
      htarget, .refl rfl, hresult.shared⟩
  sharedBorrowOrigin := by
    intro π ℓ P α₀ τ₀ β τ hread
    obtain ⟨source, hsource, hvalue⟩ :=
      hread.endHardShrBorrows_inv
    have hinv :=
      source.endHardShrBorrows_shrBorrow_inv hvalue.symm
    rw [hinv.1] at hsource
    exact ⟨π, β, τ, hsource, .refl rfl, .refl rfl⟩
}

theorem Env.ReorgInvariant.endHardShrTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hendTarget : BC.Env.EndLifetimes D Alpha
      (Ω.endHardShrBorrows Alpha).toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r
      (Ω.endHardShrBorrows Alpha) := by
  let Γ' := Γ.killSet Alpha
  have hΓ' :
      LftCtxWellFormed Γ' :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.2.1 hinv.1
  have hdead : ∀ α ∈ Alpha, BC.LftDead Γ' (some α) :=
    fun α hα => BC.LftCtx.dead_killSet hα
  have hbindingSource : ∀ p' ∈
      (Ω.endHardShrBorrows Alpha).bindings,
      ∃ p ∈ Ω.bindings,
        p'.1 = p.1 ∧
        p'.2 = p.2.endHardShrBorrows Alpha := by
    intro p' hp'
    unfold Env.endHardShrBorrows at hp'
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hp'
    subst p'
    exact ⟨p, hp, rfl, rfl⟩
  have hbindingsWf :
      ∀ p ∈ (Ω.endHardShrBorrows Alpha).bindings,
        p.2.WellFormed D Δ Γ' := by
    intro p hp
    obtain ⟨source, hsource, hb, hv⟩ :=
      hbindingSource p hp
    rw [hv]
    exact (Value.endHardShrBorrows_result hinv.2.2.2.2.2.1.declsWf hΓ' hdead
      (hinv.2.2.2.2.2.1.bindingsWf source hsource)).wellFormed
  have hvalid :
      Env.AllValidLifetimes Γ
        (Ω.endHardShrBorrows Alpha) := by
    intro p hp
    obtain ⟨source, hsource, hb, hv⟩ :=
      hbindingSource p hp
    rw [hv]
    exact (hinv.2.2.2.1 source hsource).endHardShrBorrows
  have hendable :
      Endable D Δ Γ Alpha
        (Ω.endHardShrBorrows Alpha) := by
    intro p hp
    obtain ⟨source, hsource, hb, hv⟩ :=
      hbindingSource p hp
    rw [hb, hv]
    exact (hinv.2.2.1 source hsource).endHardShrBorrows
      hinv.2.2.2.2.2.1.declsWf hΓ' hdead
      (hinv.2.2.2.2.2.1.bindingsWf source hsource)
  have hdrop :
      Env.AnonDroppable D Δ Γ'
        (Ω.endHardShrBorrows Alpha) := by
    intro b v hp hb
    obtain ⟨source, hsource, hbinder, hvalue⟩ :=
      hbindingSource (b, v) hp
    obtain ⟨sourceBinder, sourceValue⟩ := source
    change b = sourceBinder at hbinder
    change v = sourceValue.endHardShrBorrows Alpha at hvalue
    subst b
    subst v
    have hsourceDrop :=
      hinv.2.2.2.2.2.2.1 hsource
        hb
    have hsourceWf :=
      hinv.2.2.2.2.2.1.bindingsWf
        (sourceBinder, sourceValue) hsource
    have hresult :=
      Value.endHardShrBorrows_result hinv.2.2.2.2.2.1.declsWf hΓ' hdead hsourceWf
    exact transportForgettableBackward hinv.2.2.2.2.2.1.declsWf
      hresult.wellFormed (ToBC.total (v := _) (by have h' := Value.WellFormed.consIndexed _ hresult.wellFormed; exact h'))
      (hresult.subtypeBack.forgettable_left hinv.2.2.2.2.2.1.declsWf
        hresult.wellFormed.toBC hsourceDrop.toBC)
  have hshared :=
    Env.SharedTransform.endHardShrBorrows
      hΓ' hdead hinv.2.2.2.2.2.1
  have hshrLive : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {P : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α α' : Option Lifetime} {τ τ' : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      EnvRead (Ω.endHardShrBorrows Alpha) π'
        (.shrBorrow ℓ P α₀ τ₀ α' τ') →
      BC.LftLive Γ' α₀ := by
    intro π π' ℓ P α₀ τ₀ α α' τ τ' hsource htarget
    have hvalidRead := hinv.2.2.2.1.read hsource
    obtain ⟨sourceValue, hsourceValue, hvalue⟩ :=
      htarget.endHardShrBorrows_inv
    have hinvValue :=
      sourceValue.endHardShrBorrows_shrBorrow_inv hvalue.symm
    exact ⟨hvalidRead.1, hinvValue.2⟩
  have hwfTarget : Env.WellFormed D Δ Γ'
      (Ω.endHardShrBorrows Alpha) := {
    declsWf := hinv.2.2.2.2.2.1.declsWf
    tyVarsConcrete := hinv.2.2.2.2.2.1.tyVarsConcrete
    tyVarsFrozen := hinv.2.2.2.2.2.1.tyVarsFrozen
    tyVarsCopy := hinv.2.2.2.2.2.1.tyVarsCopy
    tyVarsMove := hinv.2.2.2.2.2.1.tyVarsMove
    tyVarsForget := hinv.2.2.2.2.2.1.tyVarsForget
    bindingsWf := hbindingsWf
    mlToMb := by
      intro π_l ℓ α_l₀ α_l τ_f τs hloan
      obtain ⟨sourceLoan, hsourceLoan, hvalue⟩ :=
        hloan.endHardShrBorrows_inv
      have hloanInv :=
        sourceLoan.endHardShrBorrows_mutLoan_inv hvalue.symm
      subst sourceLoan
      obtain ⟨π_b, α_b₀, α_b, τ_p, current,
          hborrow, hdisj, hrelated⟩ :=
        hinv.2.2.2.2.2.1.mlToMb hsourceLoan
      exact ⟨π_b, α_b₀, α_b, τ_p,
        current.endHardShrBorrows Alpha,
        hborrow.endHardShrBorrows, hdisj, hrelated⟩
    mbToMl := by
      intro π_b ℓ α_b₀ α_b τ_p current hborrow
      obtain ⟨sourceBorrow, hsourceBorrow, hvalue⟩ :=
        hborrow.endHardShrBorrows_inv
      obtain ⟨sourceCurrent, hsourceEq, hcurrentEq⟩ :=
        sourceBorrow.endHardShrBorrows_mutBorrow_inv hvalue.symm
      subst sourceBorrow
      obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
          hloan, hdisj, hrelated⟩ :=
        hinv.2.2.2.2.2.1.mbToMl hsourceBorrow
      exact ⟨π_l, α_l₀, α_l, τ_f, τs,
        hloan.endHardShrBorrows, hdisj, hrelated⟩
    mlUnique := by
      intro π π' ℓ α₀ α α'₀ α' τ_f τ'_f τs τs'
        hread hread'
      obtain ⟨source, hsource, hvalue⟩ :=
        hread.endHardShrBorrows_inv
      obtain ⟨source', hsource', hvalue'⟩ :=
        hread'.endHardShrBorrows_inv
      have hinvSource :=
        source.endHardShrBorrows_mutLoan_inv hvalue.symm
      have hinvSource' :=
        source'.endHardShrBorrows_mutLoan_inv hvalue'.symm
      subst source
      subst source'
      exact hinv.2.2.2.2.2.1.mlUnique hsource hsource'
    mbUnique := by
      intro π π' ℓ α₀ α'₀ α α' τ_p τ'_p current current'
        hread hread'
      obtain ⟨source, hsource, hvalue⟩ :=
        hread.endHardShrBorrows_inv
      obtain ⟨source', hsource', hvalue'⟩ :=
        hread'.endHardShrBorrows_inv
      obtain ⟨sourceCurrent, hsourceEq, hcurrentEq⟩ :=
        source.endHardShrBorrows_mutBorrow_inv hvalue.symm
      obtain ⟨sourceCurrent', hsourceEq', hcurrentEq'⟩ :=
        source'.endHardShrBorrows_mutBorrow_inv hvalue'.symm
      subst source
      subst source'
      exact hinv.2.2.2.2.2.1.mbUnique hsource hsource'
    slUnique := by
      intro π π' ℓ α α' inner inner' hread hread'
      obtain ⟨source, hsource, hvalue⟩ :=
        hread.endHardShrBorrows_inv
      obtain ⟨source', hsource', hvalue'⟩ :=
        hread'.endHardShrBorrows_inv
      obtain ⟨sourceInner, hsourceEq, hinnerEq⟩ :=
        source.endHardShrBorrows_shrLoan_inv hvalue.symm
      obtain ⟨sourceInner', hsourceEq', hinnerEq'⟩ :=
        source'.endHardShrBorrows_shrLoan_inv hvalue'.symm
      subst source
      subst source'
      exact hinv.2.2.2.2.2.1.slUnique hsource hsource'
    sbToSl := hshared.sbToSl hΓ'
      hinv.2.2.2.2.2.1 hshrLive
  }
  have hacyc :
      (Ω.endHardShrBorrows Alpha).BorrowAcyclic := by
    apply hinv.2.2.2.2.2.2.2.of_direct_origin
    intro ℓ ℓ' hdep
    cases hdep with
    | @mutLoan π Q sourceId targetId α₀ α
        α'₀ α' τ_p τ'_f τs' current
        hs ht houter hinner =>
        subst sourceId
        subst targetId
        obtain ⟨sourceOuter, hsourceOuter, hvalue⟩ :=
          houter.endHardShrBorrows_inv
        obtain ⟨sourceCurrent, hsourceEq, hcurrentEq⟩ :=
          sourceOuter.endHardShrBorrows_mutBorrow_inv hvalue.symm
        subst sourceOuter
        rw [hcurrentEq] at hinner
        obtain ⟨sourceInner, hsourceInner, hinnerValue⟩ :=
          Read.endHardShrBorrows_inv Alpha hinner
        have hinnerInv :=
          sourceInner.endHardShrBorrows_mutLoan_inv hinnerValue.symm
        rw [hinnerInv] at hsourceInner
        exact Relation.TransGen.single
          (.mutLoan rfl rfl hsourceOuter hsourceInner)
    | @mutBorrow π Q sourceId targetId α₀ β₀ α β
        τ_p τ'_p current inner hs ht houter hinner =>
        subst sourceId
        subst targetId
        obtain ⟨sourceOuter, hsourceOuter, hvalue⟩ :=
          houter.endHardShrBorrows_inv
        obtain ⟨sourceCurrent, hsourceEq, hcurrentEq⟩ :=
          sourceOuter.endHardShrBorrows_mutBorrow_inv hvalue.symm
        subst sourceOuter
        rw [hcurrentEq] at hinner
        obtain ⟨sourceInner, hsourceInner, hinnerValue⟩ :=
          Read.endHardShrBorrows_inv Alpha hinner
        obtain ⟨sourceInnerCurrent, hsourceInnerEq, hcurrentInnerEq⟩ :=
          sourceInner.endHardShrBorrows_mutBorrow_inv hinnerValue.symm
        rw [hsourceInnerEq] at hsourceInner
        exact Relation.TransGen.single
          (.mutBorrow rfl rfl hsourceOuter hsourceInner)
  exact ⟨hinv.1, hinv.2.1, hendable, hvalid,
    ⟨(Ω.endHardShrBorrows Alpha).toBC, rfl, hendTarget⟩,
    hwfTarget, hdrop, hacyc⟩
end BorrowCheck.LLBCA
