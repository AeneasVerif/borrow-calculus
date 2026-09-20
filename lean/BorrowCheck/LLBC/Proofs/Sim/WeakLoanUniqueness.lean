module

public import BorrowCheck.LLBC.Proofs.Sim.WeakBorrowViews

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EnvSubtypeAux.sharedLoan_origin_or_fresh
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {es es' : List EnvElem} (h : EnvSubtypeAux D Δ Γ Λ es es')
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (hr : EnvRead (Env.mk es') π (.shrLoan vis ℓ α v)) :
    (∃ π₀ vis₀ β w, EnvRead (Env.mk es) π₀ (.shrLoan vis₀ ℓ β w) ∧
      π₀.pos = π.pos ∧ PathElems.branches π₀.projs = PathElems.branches π.projs) ∨
      ℓ ∉ Λ := by
  cases hr with
  | base hl hr =>
      obtain ⟨v₀, Λ', hv, hΛ, hs⟩ := h.lookup hl
      rcases hs.sharedLoanOriginOrFresh hr with ⟨P, vis₀, β, w, hp, hbranches⟩ | hf
      · exact .inl ⟨⟨π.pos, P⟩, vis₀, β, w, .base hv hp, rfl, hbranches⟩
      · exact .inr (fun hm => hf (hΛ hm))

private theorem tail_loanSet_subset (b : Binder) (v : Value) (es : List EnvElem) :
    (Env.mk es).loanSet ⊆ (Env.mk (.binding b v :: es)).loanSet := by
  intro ℓ hℓ
  simpa [Env.loanSet, Env.loans, Env.bindings, Value.loanSet] using
    (Or.inr hℓ : ℓ ∈ v.loanSet ∨ ℓ ∈ (Env.mk es).loanSet)

private theorem shared_read_loanSet {Ω : Env} {π : Path} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (hr : EnvRead Ω π (.shrLoan vis ℓ α v)) : ℓ ∈ Ω.loanSet :=
  hr.loanSet_subset (by simp [Value.loanSet, Value.loans])

private theorem shared_read_value_loanSet {v w : Value} {P : PathElems}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hr : Read v P (.shrLoan vis ℓ α w)) : ℓ ∈ v.loanSet := by
  have hm := hr.loans_subset ℓ (by simp [Value.loans])
  simpa [Value.loanSet] using hm

private theorem EnvSubtypeAux.sharedLoanUnique
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {es es' : List EnvElem} (h : EnvSubtypeAux D Δ Γ Λ es es')
    (hreserve : (Env.mk es).loanSet ⊆ Λ)
    (hunique : ∀ {i j v w P Q vis vis' ℓ α β u u'},
      (Env.mk es).lookup i = some v → (Env.mk es).lookup j = some w →
      Read v P (.shrLoan vis ℓ α u) → Read w Q (.shrLoan vis' ℓ β u') →
      j = i ∧ Q = P) :
    ∀ {i j v w P Q vis vis' ℓ α β u u'},
      (Env.mk es').lookup i = some v → (Env.mk es').lookup j = some w →
      Read v P (.shrLoan vis ℓ α u) → Read w Q (.shrLoan vis' ℓ β u') →
      j = i ∧ Q = P := by
  induction es generalizing es' Λ with
  | nil =>
      cases es' with
      | nil =>
          intro i j v w P Q vis vis' ℓ α β u u' hl hl' hr hr'
          simp [Env.lookup, Env.bindings] at hl
      | cons e es' =>
          cases e with
          | frame | binding b v => cases h
  | cons e es ih =>
      cases es' with
      | nil =>
          cases e with
          | frame | binding b v => cases h
      | cons e' es' =>
          cases e with
          | frame =>
              cases e' with
              | binding b v => cases h
              | frame =>
                  exact ih h hreserve hunique
          | binding b v =>
              cases e' with
              | frame => cases h
              | binding b' v' =>
                  obtain ⟨rfl, hv, ht⟩ := h
                  have htailReserve : (Env.mk es).loanSet ⊆ Λ :=
                    (tail_loanSet_subset b v es).trans hreserve
                  have htailUnique : ∀ {i j w w' P Q vis vis' ℓ α β u u'},
                      (Env.mk es).lookup i = some w → (Env.mk es).lookup j = some w' →
                      Read w P (.shrLoan vis ℓ α u) → Read w' Q (.shrLoan vis' ℓ β u') →
                      j = i ∧ Q = P := by
                    intro i j w w' P Q vis vis' ℓ α β u u' hl hl' hr hr'
                    have he := hunique (i := i + 1) (j := j + 1) hl hl' hr hr'
                    exact ⟨Nat.succ.inj he.1, he.2⟩
                  have hhead : v'.SharedLoanUnique :=
                    hv.sharedLoanUnique_of_retarget (fun hr hr' =>
                      (hunique (i := 0) (j := 0) rfl rfl hr hr').2)
                  have hcross : ∀ {P π vis vis' ℓ α β u u'},
                      Read v' P (.shrLoan vis ℓ α u) →
                      EnvRead (Env.mk es') π (.shrLoan vis' ℓ β u') → False := by
                    intro P π vis vis' ℓ α β u u' hr hr'
                    rcases ht.sharedLoan_origin_or_fresh hr' with
                      ⟨π₀, vis₀, γ, u₀, hs, hpos, hbranches⟩ | hf
                    · rcases hv.sharedLoanOriginOrFresh hr with
                        ⟨P₀, vis₁, δ, u₁, hs₀, hbranches₀⟩ | hf
                      · cases hs with
                        | base hl hs =>
                            have he := hunique (i := 0) (j := π₀.pos + 1) rfl hl hs₀ hs
                            omega
                      · exact hf (htailReserve (shared_read_loanSet hs))
                    · exact hf (Finset.mem_union_right Λ (shared_read_value_loanSet hr))
                  intro i j w w' P Q vis vis' ℓ α β u u' hl hl' hr hr'
                  cases i with
                  | zero =>
                      simp [Env.lookup, Env.bindings] at hl
                      subst w
                      cases j with
                      | zero =>
                          simp [Env.lookup, Env.bindings] at hl'
                          subst w'
                          exact ⟨rfl, hhead hr hr'⟩
                      | succ j =>
                          exact (hcross hr (EnvRead.base (π := ⟨j, Q⟩) hl' hr')).elim
                  | succ i =>
                      cases j with
                      | zero =>
                          simp [Env.lookup, Env.bindings] at hl'
                          subst w'
                          exact (hcross hr' (EnvRead.base (π := ⟨i, P⟩) hl hr)).elim
                      | succ j =>
                          have he := ih ht (htailReserve.trans Finset.subset_union_left)
                            @htailUnique hl hl' hr hr'
                          exact ⟨congrArg Nat.succ he.1, he.2⟩

theorem EnvSubtype.weak_sharedLoanUnique {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π π' : Path} {vis vis' : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {v v' : Value} (hr : EnvRead Ω' π (.shrLoan vis ℓ α v))
    (hr' : EnvRead Ω' π' (.shrLoan vis' ℓ β v')) : π' = π := by
  have hsource : ∀ {i j v w P Q vis vis' ℓ α β u u'},
      Ω.lookup i = some v → Ω.lookup j = some w →
      Read v P (.shrLoan vis ℓ α u) → Read w Q (.shrLoan vis' ℓ β u') →
      j = i ∧ Q = P := by
    intro i j v w P Q vis vis' ℓ α β u u' hl hl' hr hr'
    have h₀ : EnvRead Ω ⟨i, P⟩ (.shrLoan vis ℓ α u) := .base hl hr
    have h₁ : EnvRead Ω ⟨j, Q⟩ (.shrLoan vis' ℓ β u') := .base hl' hr'
    have he := hs.loanUnique h₀ h₁ rfl rfl
    exact ⟨congrArg Path.pos he, congrArg Path.projs he⟩
  cases hr with
  | base hl hr =>
      cases hr' with
      | base hl' hr' =>
          obtain ⟨hpos, hprojs⟩ := EnvSubtypeAux.sharedLoanUnique h
            (Finset.Subset.refl _) @hsource hl hl' hr hr'
          exact congrArg₂ Path.mk hpos hprojs

private theorem loan_read_loanSet {Ω : Env} {π : Path} {v : Value} {ℓ : LoanId}
    (hr : EnvRead Ω π v) (hid : v.loanId = some ℓ) : ℓ ∈ Ω.loanSet := by
  apply hr.loanSet_subset
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

private theorem EnvSubtype.loan_origin_or_fresh {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {v : Value}
    (hr : EnvRead Ω' π v) (hid : v.loanId = some ℓ) :
    (∃ π₀ v₀, EnvRead Ω π₀ v₀ ∧ v₀.loanId = some ℓ ∧
      (match v₀ with | .mutLoan .. => (1 : Nat) | .cyclicMutLoan .. => 2 | _ => 3) =
        (match v with | .mutLoan .. => (1 : Nat) | .cyclicMutLoan .. => 2 | _ => 3) ∧
      π₀.pos = π.pos ∧ PathElems.branches π₀.projs = PathElems.branches π.projs) ∨
    ((match v with | .mutLoan .. => (1 : Nat) | .cyclicMutLoan .. => 2 | _ => 3) = 3 ∧
      ℓ ∉ Ω.loanSet) := by
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩
  · obtain ⟨π₀, vis₀, β₀, β, ts₀, hr₀, hpos, hbranches⟩ := h.mutLoan_origin hr
    exact .inl ⟨π₀, _, hr₀, rfl, rfl, hpos, hbranches⟩
  · obtain ⟨π₀, vis₀, β, ts₀, hr₀, hpos, hbranches⟩ := h.cyclicLoan_origin hr
    exact .inl ⟨π₀, _, hr₀, rfl, rfl, hpos, hbranches⟩
  · rcases EnvSubtypeAux.sharedLoan_origin_or_fresh h hr with
      ⟨π₀, vis₀, β, w, hr₀, hpos, hbranches⟩ | hf
    · exact .inl ⟨π₀, _, hr₀, rfl, rfl, hpos, hbranches⟩
    · exact .inr ⟨rfl, hf⟩

theorem EnvSubtype.weak_loanUnique {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π π' : Path} {ℓ : LoanId} {v v' : Value}
    (hr : EnvRead Ω' π v) (hr' : EnvRead Ω' π' v')
    (hid : v.loanId = some ℓ) (hid' : v'.loanId = some ℓ) : π' = π := by
  rcases h.loan_origin_or_fresh hr hid with
    ⟨π₀, v₀, h₀, hid₀, hkind, hpos, hbranches⟩ | ⟨hkind, hf⟩
  · rcases h.loan_origin_or_fresh hr' hid' with
      ⟨π₀', v₀', h₀', hid₀', hkind', hpos', hbranches'⟩ | ⟨hkind', hf'⟩
    · have he := hs.loanUnique h₀ h₀' hid₀ hid₀'
      subst π₀'
      have he := h₀.det h₀'
      subst v₀'
      have hsame := hkind.symm.trans hkind'
      have htargetPos : π.pos = π'.pos := hpos.symm.trans hpos'
      have htargetBranches : PathElems.branches π.projs = PathElems.branches π'.projs :=
        hbranches.symm.trans hbranches'
      rcases Value.loanId_eq_some_iff.mp hid with
        ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', β₀, β, σ, ss, rfl⟩ | ⟨vis', β, σ, ss, rfl⟩ | ⟨vis', β, w, rfl⟩
        · exact EnvRead.mutLoan_paths_eq_of_branches hr hr' htargetPos htargetBranches
        · cases hsame
        · cases hsame
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', β₀, β, σ, ss, rfl⟩ | ⟨vis', β, σ, ss, rfl⟩ | ⟨vis', β, w, rfl⟩
        · cases hsame
        · exact EnvRead.cyclicMutLoan_paths_eq_of_branches hr hr' htargetPos htargetBranches
        · cases hsame
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', β₀, β, σ, ss, rfl⟩ | ⟨vis', β, σ, ss, rfl⟩ | ⟨vis', β, w, rfl⟩
        · cases hsame
        · cases hsame
        · exact h.weak_sharedLoanUnique hs hr hr'
    · exact (hf' (loan_read_loanSet h₀ hid₀)).elim
  · rcases h.loan_origin_or_fresh hr' hid' with
      ⟨π₀', v₀', h₀', hid₀', hkind', hpos', hbranches'⟩ | ⟨hkind', hf'⟩
    · exact (hf (loan_read_loanSet h₀' hid₀')).elim
    · rcases Value.loanId_eq_some_iff.mp hid with
        ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩
      · cases hkind
      · cases hkind
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', β₀, β, σ, ss, rfl⟩ | ⟨vis', β, σ, ss, rfl⟩ | ⟨vis', β, w, rfl⟩
        · cases hkind'
        · cases hkind'
        · exact h.weak_sharedLoanUnique hs hr hr'

theorem EnvSubtype.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ) :
    Ω'.WeakWellFormed D Δ Γ :=
  ⟨hs.declsWf, hs.tyVarsWf, h.weak_bindings hs.declsWf hs.bindingsWf,
    h.weak_loanUnique hs, h.weak_borrowUnique hs, h.weak_mlToMb hs, h.weak_mbToMl hs,
    h.weak_cmlToCmb hs, h.weak_cmbToCml hs⟩

end BorrowCheck.LLBCA

end
