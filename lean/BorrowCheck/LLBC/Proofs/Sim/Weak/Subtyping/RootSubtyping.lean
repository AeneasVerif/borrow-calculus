module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.Reserve
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.LoanUniqueness
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedTransport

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

theorem RootSubtypes.reservedRecordsRel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') : Env.ReservedRecordsRel D Δ Γ Ω Ω' := by
  intro i
  cases hl : Ω.lookup i with
  | none =>
      cases hl' : Ω'.lookup i with
      | none => exact .none
      | some v' =>
          obtain ⟨v, Α, Λ, hv, hΛ, hs⟩ := h.lookup hl'
          rw [hl] at hv
          cases hv
  | some v =>
      obtain ⟨v', Α, Λ, hv', hΛ, hs⟩ := h.lookup_source hl
      rw [hv']
      exact .some hs.reservedRecords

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
    (hr : EnvRead Ω' π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ π₀ vis₀ β τs₀, EnvRead Ω π₀ (.cyclicMutLoan vis₀ ℓ Α_c β τ_f τs₀) ∧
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
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ π' vis' β τs', EnvRead Ω' π' (.cyclicMutLoan vis' ℓ Α_c β τ_f τs') := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Α, Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      obtain ⟨P, vis', β, ts, hread, hbranches⟩ := hsub.cyclicLinks.loanTarget hr
      exact ⟨⟨π.pos, P⟩, vis', β, ts, .base hv' hread⟩

theorem RootSubtypes.cyclicBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {α : Option Lifetime} {tp₀ tp tc₀ tc : BC.Value} {vc : Value}
    (hr : EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc vc)) :
    ∃ π₀ β sp₀ sp sc₀ sc, EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c β sp₀ sp sc₀ sc vc) ∧
      π₀.pos = π.pos ∧ PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Α, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      obtain ⟨P, β, sp₀, sp, sc₀, sc, hread, htrace⟩ := hsub.cyclicLinks.borrowOrigin hr
      exact ⟨⟨π.pos, P⟩, β, sp₀, sp, sc₀, sc, .base hv hread, rfl, htrace⟩

theorem RootSubtypes.cyclicBorrow_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {α : Option Lifetime} {tp₀ tp tc₀ tc : BC.Value} {vc : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc vc)) :
    ∃ π' β tp'₀ tp' tc'₀ tc', EnvRead Ω' π' (.cyclicMutBorrow ℓ Α_c β tp'₀ tp' tc'₀ tc' vc) := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Α, Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      obtain ⟨P, β, tp'₀, tp', tc'₀, tc', hread, -⟩ := hsub.cyclicLinks.borrowTarget hr
      exact ⟨⟨π.pos, P⟩, β, tp'₀, tp', tc'₀, tc', .base hv' hread⟩

theorem RootSubtypes.mutBorrow_origin_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ₀ τ : BC.Value} {u : Value} (hr : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ₀ τ u)) :
    ∃ π₀ β₀ β σ₀ σ w, EnvRead Ω π₀ (.mutBorrow ℓ β₀ β σ₀ σ w) ∧ BC.Compat D σ τ := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Α, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      have hm : (false, ℓ, τ.shape) ∈ v.mutBorrowViews := by
        rw [hsub.mutBorrowViews_eq]
        exact hr.mem_mutBorrowViews
      obtain ⟨P, β₀, β, σ₀, σ, w, hread, hshape⟩ := Value.mutBorrowViews_read hm
      have hw := hs.read (EnvRead.base (π := ⟨π.pos, []⟩) hv (.base rfl rfl))
      have hw' := hw.subtype hs.declsWf hsub
      exact ⟨⟨π.pos, P⟩, β₀, β, σ₀, σ, w, .base hv hread,
        BC.Compat.ofShapeRec (hw.read hread).2.2.1.toL (hw'.read hr).2.2.1.toL
          (hw.read hread).2.2.1.closed (hw'.read hr).2.2.1.closed hshape⟩

theorem RootSubtypes.mutBorrow_target_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ₀ τ : BC.Value} {u : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ₀ τ u)) :
    ∃ π' β₀ β σ₀ σ w, EnvRead Ω' π' (.mutBorrow ℓ β₀ β σ₀ σ w) ∧ BC.Compat D τ σ := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Α, Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      have hm : (false, ℓ, τ.shape) ∈ v'.mutBorrowViews := by
        rw [← hsub.mutBorrowViews_eq]
        exact hr.mem_mutBorrowViews
      obtain ⟨P, β₀, β, σ₀, σ, w, hread, hshape⟩ := Value.mutBorrowViews_read hm
      have hw := hs.read (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))
      have hw' := hw.subtype hs.declsWf hsub
      exact ⟨⟨π.pos, P⟩, β₀, β, σ₀, σ, w, .base hv' hread,
        BC.Compat.ofShapeRec (hw.read hr).2.2.1.toL (hw'.read hread).2.2.1.toL
          (hw.read hr).2.2.1.closed (hw'.read hread).2.2.1.closed hshape.symm⟩

theorem RootSubtypes.pinnedMutBorrow_target_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ₀ τ τc : BC.Value} {u : Value} (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ₀ τ τc u)) :
    ∃ π' β₀ β'_c σ₀ σ σc w, EnvRead Ω' π' (.pinnedMutBorrow ℓ β₀ β'_c σ₀ σ σc w) ∧
      BC.Compat D τ σ := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Α, Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      have hm : (true, ℓ, τ.shape) ∈ v'.mutBorrowViews := by
        rw [← hsub.mutBorrowViews_eq]
        exact hr.mem_pinnedMutBorrowViews
      obtain ⟨P, β₀, β'_c, σ₀, σ, σc, w, hread, hshape⟩ := Value.pinnedMutBorrowViews_read hm
      have hw := hs.read (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))
      have hw' := hw.subtype hs.declsWf hsub
      exact ⟨⟨π.pos, P⟩, β₀, β'_c, σ₀, σ, σc, w, .base hv' hread,
        BC.Compat.ofShapeRec (hw.read hr).2.2.2.1.toL (hw'.read hread).2.2.2.1.toL
          (hw.read hr).2.2.2.1.closed (hw'.read hread).2.2.2.1.closed hshape.symm⟩

private theorem RootSubtypes.reservedBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') {π : Path} {v : Value}
    {d : ReservedDescriptor} (hr : EnvRead Ω' π v) (hd : v.reservedDescriptor = some d)
    (hside : d.Side false) :
    ∃ π₀ v₀, EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some d.loan ∧
      π₀.pos = π.pos ∧ π₀.projs.borrowTrace = π.projs.borrowTrace := by
  obtain ⟨ρ, source, d₀, hs, hd₀, hrel, hpos, ht⟩ := h.reservedRecordsRel.origin hr hd
  have hi := (Value.reservedDescriptor_sideId hd₀ (hrel.side hside)).trans
    (congrArg some hrel.loan)
  refine ⟨ρ, source, hs, ?_, hpos, ht⟩
  simpa only [Value.reservedSideId, Bool.false_eq_true, ↓reduceIte] using hi

private theorem RootSubtypes.borrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {v : Value}
    (hr : EnvRead Ω' π v) (hid : v.mutBorrowId = some ℓ) :
    ∃ π₀ v₀, EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some ℓ ∧
      π₀.pos = π.pos ∧ PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, tp₀, tp, u, rfl⟩ | ⟨A, α, _, tp, _, tc, u, rfl⟩ |
    ⟨res_b, α₀, α, p, ts, β₀, β, f₀, f, rfl⟩ | ⟨A, β₀, β, f₀, f, p, ts, rfl⟩ |
    ⟨α₀, _, tp₀, tp, tc, u, rfl⟩
  · cases hr with
    | base hl hr =>
        obtain ⟨root, Α, Λ, hroot, hΛ, hsub⟩ := h.lookup hl
        obtain ⟨P, β₀, β, tp', u', hr', htrace⟩ := hsub.mutBorrowOrigin hr
        exact ⟨⟨π.pos, P⟩, .mutBorrow ℓ β₀ β tp₀ tp' u', .base hroot hr',
          rfl, rfl, htrace⟩
  · obtain ⟨π₀, β, tp'₀, tp', tc'₀, tc', hr', hpos, htrace⟩ := h.cyclicBorrow_origin hr
    exact ⟨π₀, .cyclicMutBorrow ℓ A β tp'₀ tp' tc'₀ tc' u, hr', rfl, hpos, htrace⟩
  · exact h.reservedBorrow_origin hr rfl (by simp [ReservedDescriptor.Side])
  · exact h.reservedBorrow_origin hr rfl (by simp [ReservedDescriptor.Side])
  · cases hr with
    | base hl hr =>
        obtain ⟨root, Α, Λ, hroot, hΛ, hsub⟩ := h.lookup hl
        obtain ⟨P, β₀, β_c, σ_p, σ_c, w, hr', htrace⟩ := hsub.pinnedMutBorrowOrigin hr
        exact ⟨⟨π.pos, P⟩, .pinnedMutBorrow ℓ β₀ β_c tp₀ σ_p σ_c w, .base hroot hr',
          rfl, rfl, htrace⟩

theorem RootSubtypes.borrowUnique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π π' : Path} {ℓ : LoanId} {v v' : Value}
    (hr : EnvRead Ω' π v) (hr' : EnvRead Ω' π' v')
    (hid : v.mutBorrowId = some ℓ) (hid' : v'.mutBorrowId = some ℓ) : π' = π := by
  obtain ⟨π₀, v₀, h₀, hid₀, hpos, htrace⟩ := h.borrow_origin hr hid
  obtain ⟨π₀', v₀', h₀', hid₀', hpos', htrace'⟩ := h.borrow_origin hr' hid'
  have he := hs.borrowUnique h₀ h₀' hid₀ hid₀'
  subst π₀'
  have htargetPos := hpos.symm.trans hpos'
  have htargetTrace := htrace'.symm.trans htrace
  exact EnvRead.ownedBorrow_paths_eq_of_trace hr hr' hid hid' htargetPos htargetTrace

private theorem RootSubtypes.loan_origin_or_fresh {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {v : Value}
    (hr : EnvRead Ω' π v) (hid : v.loanId = some ℓ) :
    (∃ π₀ v₀, EnvRead Ω π₀ v₀ ∧ v₀.loanId = some ℓ ∧
      loanKind v₀ = loanKind v ∧
      π₀.pos = π.pos ∧ PathElems.branches π₀.projs = PathElems.branches π.projs) ∨
    (loanKind v = 3 ∧
      ℓ ∉ Ω.loanSet) := by
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, A, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩ |
    ⟨res, α₀, α, p, vc, vis, β₀, β, f, ts, rfl⟩ | ⟨vis, A, β₀, β, f, ts, vc, rfl⟩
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
  · obtain ⟨ρ, res₀, vis₀, α', p₀, c₀, β', ts₀, hs, hp, hpos, ht⟩ :=
      h.reservedRecordsRel.resLoan_origin hr
    exact .inl ⟨ρ, _, hs, rfl, rfl, hpos, PathElems.branches_eq_of_borrowTrace_eq ht⟩
  · obtain ⟨ρ, vis₀, β', ts₀, hs, hpos, ht⟩ := h.reservedRecordsRel.cyclicResLoan_origin hr
    exact .inl ⟨ρ, _, hs, rfl, rfl, hpos, PathElems.branches_eq_of_borrowTrace_eq ht⟩

theorem RootSubtypes.loanUnique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    (hshared : ∀ {π π' vis vis' ℓ α β v v'}, EnvRead Ω' π (.shrLoan vis ℓ α v) →
      EnvRead Ω' π' (.shrLoan vis' ℓ β v') → π' = π)
    {π π' : Path} {ℓ : LoanId} {v v' : Value}
    (hr : EnvRead Ω' π v) (hr' : EnvRead Ω' π' v')
    (hid : v.loanId = some ℓ) (hid' : v'.loanId = some ℓ) : π' = π :=
  hs.loanUnique_of_origins h.reservedRecordsRel hshared
    (fun hr hi => h.loan_origin_or_fresh hr hi) hr hr' hid hid'

theorem RootSubtypes.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : RootSubtypes D Δ Γ Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    (hshared : ∀ {π π' vis vis' ℓ α β v v'}, EnvRead Ω' π (.shrLoan vis ℓ α v) →
      EnvRead Ω' π' (.shrLoan vis' ℓ β v') → π' = π) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, h.bindings hs, h.loanUnique hs hshared,
    h.borrowUnique hs, ?_, ?_, ?_, ?_,
    h.reservedRecordsRel.weak_rlRbCompat hs (h.bindings hs),
    h.reservedRecordsRel.weak_crlCrbCompat hs (h.bindings hs)⟩
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨π₀, vis₀, γ₀, γ, ts₀, hl, hpos, hbranches⟩ := h.mutLoan_origin hr
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hb, hc⟩ := hs.mlToMb hl
    rcases hb with hb | ⟨τ_c, hb⟩
    · obtain ⟨π_b', δ₀, δ, tp₀', tp', vc', hb', hcomp⟩ := h.mutBorrow_target_compat hs hb
      exact ⟨π_b', δ₀, δ, tp₀', tp', vc', Or.inl hb', hc.trans hcomp⟩
    · obtain ⟨π_b', δ₀, δ, tp₀', tp', tc', vc', hb', hcomp⟩ :=
        h.pinnedMutBorrow_target_compat hs hb
      exact ⟨π_b', δ₀, δ, tp₀', tp', vc', Or.inr ⟨tc', hb'⟩, hc.trans hcomp⟩
  · intro π ℓ β₀ β tp₀ tp vc hr
    obtain ⟨π₀, γ₀, γ, tp₀', tp', vc₀, hb, hcomp⟩ := h.mutBorrow_origin_compat hs hr
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl hb
    obtain ⟨π_l', vis', δ₀, δ, ts', hl'⟩ := h.mutLoan_target hl
    exact ⟨π_l', vis', δ₀, δ, tf, ts', hl', hc.trans hcomp⟩
  · intro π vis ℓ A α tf ts hr
    obtain ⟨π₀, vis₀, γ, ts₀, hl, -⟩ := h.cyclicLoan_origin hr
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hc⟩ := hs.cmlToCmb hl
    obtain ⟨π_b', δ, tp'₀, tp', tc'₀, tc', hb'⟩ := h.cyclicBorrow_target hb
    exact ⟨π_b', δ, tp'₀, tp', tc'₀, tc', vc, hb', hc⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨π₀, γ, sp₀, sp, sc₀, sc, hb, -, -⟩ := h.cyclicBorrow_origin hr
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
