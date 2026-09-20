module

public import BorrowCheck.LLBC.Proofs.Sim.WeakSubtypeReserve
public import BorrowCheck.LLBC.Proofs.Sim.WeakLoanUniqueness

@[expose] public section

namespace BorrowCheck.LLBCA

/- A package of actual canonical value-subtyping witnesses for corresponding
   binding indices. It does not assert an invariant or define an operational
   environment-subtyping rule. Ambient shared-loan sets may differ by root. -/
structure RootSubtypes (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop where
  lookup : ∀ {i w}, Ω'.lookup i = some w →
    ∃ v Α Λ, Ω.lookup i = some v ∧ Ω.loanSet ⊆ Λ ∧ Subtype D Δ Γ Α Λ v w
  lookup_source : ∀ {i v}, Ω.lookup i = some v →
    ∃ w Α Λ, Ω'.lookup i = some w ∧ Ω.loanSet ⊆ Λ ∧ Subtype D Δ Γ Α Λ v w

theorem RootSubtypes.bindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ) :
    ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ := by
  intro p hp
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
  have hl : Ω'.lookup i = some p.2 := by
    simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]
  obtain ⟨v, Α, Λ, hv, hΛ, hsub⟩ := h.lookup hl
  exact (hs.read (EnvRead.base (π := ⟨i, []⟩) hv (.base rfl rfl))).subtype hs.declsWf hsub

theorem RootSubtypes.mutLoan_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hr : EnvRead Ω' π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ π₀ vis₀ β₀ β τs₀, EnvRead Ω π₀ (.mutLoan vis₀ ℓ β₀ β τ_f τs₀) ∧
      π₀.pos = π.pos ∧ PathElems.branches π₀.projs = PathElems.branches π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Α, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      have hview := (hsub.mutLoanView_eq _).trans hr.mutLoanView
      obtain ⟨P, vis₀, β₀, β, ts, hread, hbranches⟩ := Value.mutLoanView_read hview
      exact ⟨⟨π.pos, P⟩, vis₀, β₀, β, ts, .base hv hread, rfl, hbranches⟩

theorem RootSubtypes.mutLoan_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hr : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ π' vis' β₀ β τs', EnvRead Ω' π' (.mutLoan vis' ℓ β₀ β τ_f τs') := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Α, Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      have hview := (hsub.mutLoanView_eq _).symm.trans hr.mutLoanView
      obtain ⟨P, vis', β₀, β, ts, hread, hbranches⟩ := Value.mutLoanView_read hview
      exact ⟨⟨π.pos, P⟩, vis', β₀, β, ts, .base hv' hread⟩

theorem RootSubtypes.cyclicLoan_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hr : EnvRead Ω' π (.cyclicMutLoan vis ℓ α τ_f τs)) :
    ∃ π₀ vis₀ β τs₀, EnvRead Ω π₀ (.cyclicMutLoan vis₀ ℓ β τ_f τs₀) ∧
      π₀.pos = π.pos ∧ PathElems.branches π₀.projs = PathElems.branches π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Α, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      obtain ⟨P, vis₀, β, ts, hread, hbranches⟩ := hsub.cyclicLinks.loanOrigin hr
      exact ⟨⟨π.pos, P⟩, vis₀, β, ts, .base hv hread, rfl, hbranches⟩

theorem RootSubtypes.cyclicLoan_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ α τ_f τs)) :
    ∃ π' vis' β τs', EnvRead Ω' π' (.cyclicMutLoan vis' ℓ β τ_f τs') := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Α, Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      obtain ⟨P, vis', β, ts, hread, hbranches⟩ := hsub.cyclicLinks.loanTarget hr
      exact ⟨⟨π.pos, P⟩, vis', β, ts, .base hv' hread⟩

theorem RootSubtypes.cyclicBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {α : Option Lifetime} {tp tc : BC.Value} {vc : Value}
    (hr : EnvRead Ω' π (.cyclicMutBorrow ℓ α tp tc vc)) :
    ∃ π₀ β tp₀ tc₀, EnvRead Ω π₀ (.cyclicMutBorrow ℓ β tp₀ tc₀ vc) ∧
      π₀.pos = π.pos ∧ PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Α, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      obtain ⟨P, β, tp₀, tc₀, hread, htrace⟩ := hsub.cyclicLinks.borrowOrigin hr
      exact ⟨⟨π.pos, P⟩, β, tp₀, tc₀, .base hv hread, rfl, htrace⟩

theorem RootSubtypes.cyclicBorrow_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {α : Option Lifetime} {tp tc : BC.Value} {vc : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ α tp tc vc)) :
    ∃ π' β tp' tc', EnvRead Ω' π' (.cyclicMutBorrow ℓ β tp' tc' vc) := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Α, Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      obtain ⟨P, β, tp', tc', hread, htrace⟩ := hsub.cyclicLinks.borrowTarget hr
      exact ⟨⟨π.pos, P⟩, β, tp', tc', .base hv' hread⟩

theorem RootSubtypes.mutBorrow_origin_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {u : Value} (hr : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ u)) :
    ∃ π₀ β₀ β σ w, EnvRead Ω π₀ (.mutBorrow ℓ β₀ β σ w) ∧ BC.Compat D σ τ := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Α, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      have hm : (ℓ, τ.shape) ∈ v.mutBorrowViews := by
        rw [hsub.mutBorrowViews_eq]
        exact hr.mem_mutBorrowViews
      obtain ⟨P, β₀, β, σ, w, hread, hshape⟩ := Value.mutBorrowViews_read hm
      have hw := hs.read (EnvRead.base (π := ⟨π.pos, []⟩) hv (.base rfl rfl))
      have hw' := hw.subtype hs.declsWf hsub
      exact ⟨⟨π.pos, P⟩, β₀, β, σ, w, .base hv hread,
        BC.Compat.ofShape (hw.read hread).2.2 (hw'.read hr).2.2 hshape⟩

theorem RootSubtypes.mutBorrow_target_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {u : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ u)) :
    ∃ π' β₀ β σ w, EnvRead Ω' π' (.mutBorrow ℓ β₀ β σ w) ∧ BC.Compat D τ σ := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Α, Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      have hm : (ℓ, τ.shape) ∈ v'.mutBorrowViews := by
        rw [← hsub.mutBorrowViews_eq]
        exact hr.mem_mutBorrowViews
      obtain ⟨P, β₀, β, σ, w, hread, hshape⟩ := Value.mutBorrowViews_read hm
      have hw := hs.read (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))
      have hw' := hw.subtype hs.declsWf hsub
      exact ⟨⟨π.pos, P⟩, β₀, β, σ, w, .base hv' hread,
        BC.Compat.ofShape (hw.read hr).2.2 (hw'.read hread).2.2 hshape.symm⟩

private theorem RootSubtypes.borrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {v : Value}
    (hr : EnvRead Ω' π v) (hid : v.mutBorrowId = some ℓ) :
    ∃ π₀ v₀, EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some ℓ ∧
      (match v₀ with | .mutBorrow .. => true | _ => false) =
        (match v with | .mutBorrow .. => true | _ => false) ∧
      π₀.pos = π.pos ∧ PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, tp, u, rfl⟩ | ⟨α, tp, tc, u, rfl⟩
  · cases hr with
    | base hl hr =>
        obtain ⟨root, Α, Λ, hroot, hΛ, hsub⟩ := h.lookup hl
        obtain ⟨P, β₀, β, tp', u', hr', htrace⟩ := hsub.mutBorrowOrigin hr
        exact ⟨⟨π.pos, P⟩, .mutBorrow ℓ β₀ β tp' u', .base hroot hr',
          rfl, rfl, rfl, htrace⟩
  · obtain ⟨π₀, β, tp', tc', hr', hpos, htrace⟩ := h.cyclicBorrow_origin hr
    exact ⟨π₀, .cyclicMutBorrow ℓ β tp' tc' u, hr', rfl, rfl, hpos, htrace⟩

theorem RootSubtypes.borrowUnique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π π' : Path} {ℓ : LoanId} {v v' : Value}
    (hr : EnvRead Ω' π v) (hr' : EnvRead Ω' π' v')
    (hid : v.mutBorrowId = some ℓ) (hid' : v'.mutBorrowId = some ℓ) : π' = π := by
  obtain ⟨π₀, v₀, h₀, hid₀, hkind, hpos, htrace⟩ := h.borrow_origin hr hid
  obtain ⟨π₀', v₀', h₀', hid₀', hkind', hpos', htrace'⟩ := h.borrow_origin hr' hid'
  have he := hs.borrowUnique h₀ h₀' hid₀ hid₀'
  subst π₀'
  have he := h₀.det h₀'
  subst v₀'
  have hsame := hkind.symm.trans hkind'
  have htargetPos := hpos.symm.trans hpos'
  have htargetTrace := htrace'.symm.trans htrace
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, tp, u, rfl⟩ | ⟨α, tp, tc, u, rfl⟩
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨β₀, β, tp', u', rfl⟩ | ⟨β, tp', tc', u', rfl⟩
    · exact EnvRead.mutBorrow_paths_eq_of_trace hr hr' htargetPos htargetTrace
    · simp at hsame
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨β₀, β, tp', u', rfl⟩ | ⟨β, tp', tc', u', rfl⟩
    · simp at hsame
    · exact EnvRead.cyclicMutBorrow_paths_eq_of_trace hr hr' htargetPos htargetTrace

private theorem RootSubtypes.loan_origin_or_fresh {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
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
  · cases hr with
    | base hl hr =>
        obtain ⟨root, Α, Λ, hroot, hΛ, hsub⟩ := h.lookup hl
        rcases hsub.sharedLoanOriginOrFresh hr with
          ⟨P, vis₀, β, w, hread, hbranches⟩ | hf
        · exact .inl ⟨⟨π.pos, P⟩, _, .base hroot hread, rfl, rfl, rfl, hbranches⟩
        · exact .inr ⟨rfl, fun hm => hf (hΛ hm)⟩

private theorem root_loan_mem {Ω : Env} {π : Path} {v : Value} {ℓ : LoanId}
    (hr : EnvRead Ω π v) (hid : v.loanId = some ℓ) : ℓ ∈ Ω.loanSet := by
  apply hr.loanSet_subset
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

theorem RootSubtypes.loanUnique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    (hshared : ∀ {π π' vis vis' ℓ α β v v'}, EnvRead Ω' π (.shrLoan vis ℓ α v) →
      EnvRead Ω' π' (.shrLoan vis' ℓ β v') → π' = π)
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
      have htargetPos := hpos.symm.trans hpos'
      have htargetBranches := hbranches.symm.trans hbranches'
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
        · exact hshared hr hr'
    · exact (hf' (root_loan_mem h₀ hid₀)).elim
  · rcases h.loan_origin_or_fresh hr' hid' with
      ⟨π₀', v₀', h₀', hid₀', hkind', hpos', hbranches'⟩ | ⟨hkind', hf'⟩
    · exact (hf (root_loan_mem h₀' hid₀')).elim
    · rcases Value.loanId_eq_some_iff.mp hid with
        ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩
      · cases hkind
      · cases hkind
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', β₀, β, σ, ss, rfl⟩ | ⟨vis', β, σ, ss, rfl⟩ | ⟨vis', β, w, rfl⟩
        · cases hkind'
        · cases hkind'
        · exact hshared hr hr'

theorem RootSubtypes.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    (hshared : ∀ {π π' vis vis' ℓ α β v v'}, EnvRead Ω' π (.shrLoan vis ℓ α v) →
      EnvRead Ω' π' (.shrLoan vis' ℓ β v') → π' = π) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, h.bindings hs, h.loanUnique hs hshared,
    h.borrowUnique hs, ?_, ?_, ?_, ?_⟩
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨π₀, vis₀, γ₀, γ, ts₀, hl, hpos, hbranches⟩ := h.mutLoan_origin hr
    obtain ⟨π_b, β₀, β, tp, vc, hb, hc⟩ := hs.mlToMb hl
    obtain ⟨π_b', δ₀, δ, tp', vc', hb', hcomp⟩ := h.mutBorrow_target_compat hs hb
    exact ⟨π_b', δ₀, δ, tp', vc', hb', hc.trans hcomp⟩
  · intro π ℓ β₀ β tp vc hr
    obtain ⟨π₀, γ₀, γ, tp₀, vc₀, hb, hcomp⟩ := h.mutBorrow_origin_compat hs hr
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl hb
    obtain ⟨π_l', vis', δ₀, δ, ts', hl'⟩ := h.mutLoan_target hl
    exact ⟨π_l', vis', δ₀, δ, tf, ts', hl', hc.trans hcomp⟩
  · intro π vis ℓ α tf ts hr
    obtain ⟨π₀, vis₀, γ, ts₀, hl, hpos, hbranches⟩ := h.cyclicLoan_origin hr
    obtain ⟨π_b, β, tp, tc, vc, hb, hc⟩ := hs.cmlToCmb hl
    obtain ⟨π_b', δ, tp', tc', hb'⟩ := h.cyclicBorrow_target hb
    exact ⟨π_b', δ, tp', tc', vc, hb', hc⟩
  · intro π ℓ β tp tc vc hr
    obtain ⟨π₀, γ, tp₀, tc₀, hb, hpos, htrace⟩ := h.cyclicBorrow_origin hr
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml hb
    obtain ⟨π_l', vis', δ, ts', hl'⟩ := h.cyclicLoan_target hl
    exact ⟨π_l', vis', δ, tf, ts', hl', hc⟩

theorem RootSubtypes.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v w : Value} {Α : BC.LftSet} {Λ : Finset LoanId}
    (hl : Ω.lookup i = some v) (hsub : Subtype D Δ Γ Α Λ v w) (hΛ : Ω.loanSet ⊆ Λ) :
    RootSubtypes D Δ Γ Ω (Ω.update i w) := by
  constructor
  · intro j u hu
    by_cases he : j = i
    · subst j
      rw [Env.lookup_update_self hl] at hu
      cases Option.some.inj hu
      exact ⟨v, Α, Λ, hl, hΛ, hsub⟩
    · rw [Env.lookup_update_ne (Ne.symm he)] at hu
      exact ⟨u, ∅, Ω.loanSet, hu, Finset.Subset.refl _, .refl rfl⟩
  · intro j u hu
    by_cases he : j = i
    · subst j
      have he := Option.some.inj (hu.symm.trans hl)
      subst u
      exact ⟨w, Α, Λ, Env.lookup_update_self hl, hΛ, hsub⟩
    · exact ⟨u, ∅, Ω.loanSet, (Env.lookup_update_ne (Ne.symm he)).trans hu,
        Finset.Subset.refl _, .refl rfl⟩

private theorem root_shared_unique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v w : Value} {Α : BC.LftSet} {Λ : Finset LoanId}
    (hs : Ω.WeakWellFormed D Δ Γ) (hl : Ω.lookup i = some v)
    (hsub : Subtype D Δ Γ Α Λ v w) (hΛ : Ω.loanSet ⊆ Λ) :
    ∀ {π π' vis vis' ℓ α β u u'},
      EnvRead (Ω.update i w) π (.shrLoan vis ℓ α u) →
      EnvRead (Ω.update i w) π' (.shrLoan vis' ℓ β u') → π' = π := by
  have hold : v.SharedLoanUnique := by
    intro P Q vis vis' ℓ α β u u' hp hq
    have he := hs.loanUnique (EnvRead.base (π := ⟨i, P⟩) hl hp)
      (EnvRead.base (π := ⟨i, Q⟩) hl hq) rfl rfl
    exact congrArg Path.projs he
  have hnew : w.SharedLoanUnique := hsub.sharedLoanUnique_of_retarget hold
  have read_outside : ∀ {π u}, π.pos ≠ i → EnvRead (Ω.update i w) π u → EnvRead Ω π u := by
    intro π u hne hr
    cases hr with
    | base hl' hr => exact .base ((Env.lookup_update_ne hne.symm).symm.trans hl') hr
  have read_root : ∀ {π u}, π.pos = i → EnvRead (Ω.update i w) π u → Read w π.projs u := by
    intro π u he hr
    cases hr with
    | base hl' hr =>
        rw [he, Env.lookup_update_self hl] at hl'
        cases Option.some.inj hl'
        exact hr
  have cross : ∀ {P π vis vis' ℓ α β u u'},
      Read w P (.shrLoan vis ℓ α u) → EnvRead Ω π (.shrLoan vis' ℓ β u') →
      π.pos ≠ i → False := by
    intro P π vis vis' ℓ α β u u' hp hq hne
    rcases hsub.sharedLoanOriginOrFresh hp with ⟨Q, vis₀, γ, z, hq₀, hbranches⟩ | hf
    · have he := hs.loanUnique (EnvRead.base (π := ⟨i, Q⟩) hl hq₀) hq rfl rfl
      exact hne (congrArg Path.pos he)
    · exact hf (hΛ (hq.loanSet_subset (by simp [Value.loanSet, Value.loans])))
  intro π π' vis vis' ℓ α β u u' hp hq
  by_cases hpi : π.pos = i
  · by_cases hpj : π'.pos = i
    · have he := hnew (read_root hpi hp) (read_root hpj hq)
      exact congrArg₂ Path.mk (hpj.trans hpi.symm) he
    · exact (cross (read_root hpi hp) (read_outside hpj hq) hpj).elim
  · by_cases hpj : π'.pos = i
    · exact (cross (read_root hpj hq) (read_outside hpi hp) hpi).elim
    · exact hs.loanUnique (read_outside hpi hp) (read_outside hpj hq) rfl rfl

theorem Env.WeakWellFormed.subtype_root
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v w : Value} {Α : BC.LftSet} {Λ : Finset LoanId}
    (hs : Ω.WeakWellFormed D Δ Γ) (hl : Ω.lookup i = some v)
    (hsub : Subtype D Δ Γ Α Λ v w) (hΛ : Ω.loanSet ⊆ Λ) :
    (Ω.update i w).WeakWellFormed D Δ Γ :=
  (RootSubtypes.update hl hsub hΛ).weak_preservation hs (root_shared_unique hs hl hsub hΛ)

end BorrowCheck.LLBCA

end
