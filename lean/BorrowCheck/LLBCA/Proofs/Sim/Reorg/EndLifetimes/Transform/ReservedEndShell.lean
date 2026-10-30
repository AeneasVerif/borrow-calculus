module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.SharedReservedShell

@[expose] public section

namespace BorrowCheck.LLBCA

noncomputable def ReservedShell.childAlpha (Γ : BC.LftCtx) (s : ReservedShell)
    (Α : BC.LftSet) : BC.LftSet :=
  match s with
  | .loan _ _ α₀ .. => BC.LftSet.filterLe Γ (some α₀) Α
  | .cyclicLoan _ _ Α_c .. => Α_c
  | .activatedLoan .. | .activatedBorrow .. => Α

private theorem ReservedShell.child (s : ReservedShell) (v : Value) :
    (s.wrap v).childAt .loan = some v := by
  cases s with
  | loan | cyclicLoan | activatedLoan | activatedBorrow => rfl

private theorem ReservedShell.child_inv {s : ReservedShell} {v u : Value} {e : PathElem}
    (h : (s.wrap v).childAt e = some u) : e = .loan ∧ u = v := by
  cases s with
  | loan | cyclicLoan | activatedLoan | activatedBorrow =>
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => cases h

private theorem ReservedShell.read {s : ReservedShell} {v out : Value} {P : PathElems}
    (h : Read v P out) : Read (s.wrap v) (.loan :: P) out :=
  Read.cons_iff.mpr ⟨v, s.child v, h⟩

private theorem ReservedShell.readInner {s : ReservedShell} {v out : Value} {P : PathElems}
    (h : Read (s.wrap v) P out) (hn : out ≠ s.wrap v) :
    ∃ Q, P = .loan :: Q ∧ Read v Q out := by
  cases P with
  | nil => exact (hn (h.det (.base rfl rfl))).elim
  | cons e P =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      obtain ⟨rfl, rfl⟩ := ReservedShell.child_inv hc
      exact ⟨P, rfl, hr⟩

private theorem ReservedShell.notCyclic (s : ReservedShell) (v : Value) :
    (s.wrap v).NotCyclicRoot := by
  cases s with
  | loan | cyclicLoan | activatedLoan | activatedBorrow => trivial

theorem Value.EndTransform.reservedShell {D Δ Γ Α Λ source target}
    {s : ReservedShell}
    (h : Value.EndTransform D Δ Γ (s.childAlpha Γ Α) Λ source target)
    (hD : D.WellFormed)
    (hs : (s.wrap source).WellFormed D Δ Γ Α true)
    (ht : (s.wrap target).WellFormed D Δ Γ Α true)
    (htype : ∀ {τ_f : BC.Value}, HasType D Δ Γ ∅ source τ_f → HasType D Δ Γ ∅ target τ_f) :
    Value.EndTransform D Δ Γ Α Λ (s.wrap source) (s.wrap target) := by
  have hshared := (h.toSharedTransform hD).reservedShell s hD hs ht
  refine {
    sourceWf := hs
    targetWf := ht
    subtypeBack := ?_
    hiddenGrows := by
      cases s with
      | loan | cyclicLoan | activatedBorrow =>
          exact .wrap (by simp only [ReservedShell.wrap, Value.hiddenAdt])
            (by simp only [ReservedShell.wrap, Value.hiddenAdt])
            (by simp only [ReservedShell.wrap, Value.retained])
            (by simp only [ReservedShell.wrap, Value.retained]) h.hiddenGrows
      | activatedLoan => exact Value.HiddenGrows.activatedResLoan h.hiddenGrows
    sharedView := s.sharedView_of hD (s.shape (h.toSharedTransform hD)) source h.sharedView hs ht
    shcRev := by
      cases s with
      | loan res ℓ α₀ α p vis β₀ β f ts =>
          exact h.shcRev.resLoan res ℓ α₀ α p vis β₀ β f ts res ℓ α p vis β₀ β f ts
      | cyclicLoan vis ℓ Α_c β₀ β f ts =>
          exact Value.ShcRev.of_empty (fun _ m => by
            cases m with
            | sharedStrict | sharedExists | regular | fnptr =>
                simp [ReservedShell.wrap, Value.sharedHiddenConstraints])
      | activatedLoan α p c β f ηs =>
          exact h.shcRev.transparent
            (fun _ _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)
            (fun _ _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)
      | activatedBorrow α p β f =>
          exact h.shcRev.transparent
            (fun _ _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)
            (fun _ _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := Value.CyclicLinksR.wrap ReservedShell.child_inv ReservedShell.child_inv
      (s.child source) (s.child target) (s.notCyclic source) (s.notCyclic target) h.cyclicLinks
    reservedRecords := ?_
    sharedLoanUnique := ?_
    segLive := hshared.segLive
    borrowEdgeOrigin := ?_
  }
  · cases s with
    | loan res ℓ α₀ α p vis β₀ β f ts =>
        cases res with
        | false =>
            cases vis with
            | false => exact .refl (by simp only [ReservedShell.wrap, Value.toBC])
            | true => exact .refl (by simp only [ReservedShell.wrap, Value.toBC])
        | true =>
            /- `subtypeBack` is pinned at `∅`, which is where BC's `Subtype-ReservedLoan`
               subtypes the contents. -/
            simpa only [ReservedShell.wrap, Value.toBC] using
              BC.SubtypeM.resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (.refl rfl)
                h.subtypeBack.of_empty_alpha (.refl rfl)
    | cyclicLoan vis =>
        cases vis with
        | false | true => exact .refl (by simp only [ReservedShell.wrap, Value.toBC])
    | activatedLoan | activatedBorrow => exact .refl (by simp only [ReservedShell.wrap, Value.toBC])
  · intro Ω π π_out P capa out hp hk
    cases hp with
    | base hP hout =>
        subst out
        exact ⟨s.wrap target, π, .base hP rfl,
          fun _ => ⟨⟨Α, ht⟩, fun hm hsat hview =>
            s.sharedView_of hD (s.shape (h.toSharedTransform hD)) source h.sharedView hs ht hm
              (BC.Ctx.Le.refl Γ) hsat hview⟩⟩
    | enterReservedLoan hv hcap hi =>
        cases s with
        | loan =>
            cases hv
            obtain ⟨out', π', hp', hr⟩ := h.placeEval hi hk
            exact ⟨out', π', .enterReservedLoan rfl hcap hp', hr⟩
        | cyclicLoan | activatedLoan | activatedBorrow => cases hv
    | enterActivatedResLoan hv hi =>
        cases s with
        | activatedLoan =>
            cases hv
            obtain ⟨out', π', hp', hr⟩ := h.placeEval hi hk
            exact ⟨out', π', .enterActivatedResLoan rfl hp', hr⟩
        | loan | cyclicLoan | activatedBorrow => cases hv
    | enterGhost hv hi =>
        cases s with
        | loan | cyclicLoan | activatedLoan | activatedBorrow => cases hv
    | enterActivatedResBorrow hv hi =>
        cases s with
        | activatedBorrow =>
            cases hv
            obtain ⟨out', π', hp', hr⟩ := h.placeEval hi hk
            exact ⟨out', π', .enterActivatedResBorrow rfl hp', hr⟩
        | loan | cyclicLoan | activatedLoan => cases hv
    | cyclicResBorrow hv | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv | enterSharedLoan hv
    | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv
    | fieldTuple hv | fieldAdt hv | ifThenElse hv =>
        cases s with
        | loan | cyclicLoan | activatedLoan | activatedBorrow => cases hv
  · constructor
    intro P vis ℓ α₀ α f ts hr
    obtain ⟨Q, rfl, hi⟩ := ReservedShell.readInner hr (by
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
    obtain ⟨Q', vis', β, ts', hr', hb, hl, hf⟩ := h.mutLoanTargets.read hi
    exact ⟨.loan :: Q', vis', β, ts', ReservedShell.read hr', by simpa using hb, hl, hf⟩
  · constructor
    intro P vis ℓ α₀ α f ts hr
    obtain ⟨Q, rfl, hi⟩ := ReservedShell.readInner hr (by
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
    obtain ⟨Q', vis', β, ts', hr', hb, hl, hf⟩ := h.mutLoanOrigins.read hi
    exact ⟨.loan :: Q', vis', β, ts', ReservedShell.read hr', by simpa using hb, hl, hf⟩
  · constructor
    intro P ℓ α₀ α p₀ p current hr
    obtain ⟨Q, rfl, hi⟩ := ReservedShell.readInner hr (by
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
    obtain ⟨Q', β, p', current', hr', hb, hl, hp⟩ := h.mutBorrowTargets.read hi
    exact ⟨.loan :: Q', β, p', current', ReservedShell.read hr', by simpa using hb, hl, hp⟩
  · constructor
    intro P ℓ α₀ α p₀ p current hr
    obtain ⟨Q, rfl, hi⟩ := ReservedShell.readInner hr (by
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
    obtain ⟨Q', β₀, β, p', current', hr', hb⟩ := h.mutBorrowOrigins.read hi
    exact ⟨.loan :: Q', β₀, β, p', current', ReservedShell.read hr', by simpa using hb⟩
  · constructor
    intro P vis ℓ α inner hr hu
    obtain ⟨Q, rfl, hi⟩ := ReservedShell.readInner hr (by
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
    obtain ⟨Q', vis', β, inner', hr', hb, hl, hv, hp⟩ := h.sharedLoanTargets.read hi hu
    exact ⟨.loan :: Q', vis', β, inner', ReservedShell.read hr', by simpa using hb, hl, hv, hp⟩
  · constructor
    intro P vis ℓ α inner hr
    obtain ⟨Q, rfl, hi⟩ := ReservedShell.readInner hr (by
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
    rcases h.sharedLoanOriginsOrFresh.read hi with ⟨Q', vis', β, inner', hr', hb⟩ | hn
    · exact .inl ⟨.loan :: Q', vis', β, inner', ReservedShell.read hr', by simpa using hb⟩
    · exact .inr hn
  · constructor
    intro P ℓ α₀ τ₀ α τ hr
    obtain ⟨Q, rfl, hi⟩ := ReservedShell.readInner hr (by
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
    obtain ⟨Q', β, σ, hr', hb, hl, ht⟩ := h.sharedBorrowOrigins.read hi
    exact ⟨.loan :: Q', β, σ, ReservedShell.read hr', by simpa using hb, hl, ht⟩
  · cases s with
    | loan =>
        exact List.Forall₂.cons ⟨rfl, rfl, BC.ExtSubtype.refl_ext _, .none, rfl⟩
          (ReservedRecords.relR_prefix h.reservedRecords .loan)
    | cyclicLoan =>
        exact List.Forall₂.cons ⟨rfl, rfl, BC.ExtSubtype.refl_ext _, .some (h.toRetainedTransform htype), rfl⟩
          (ReservedRecords.relR_prefix h.reservedRecords .loan)
    | activatedLoan | activatedBorrow => exact h.reservedRecords.wrap rfl rfl
  · intro hu P P' vis vis' ℓ α α' inner inner' hr hr'
    obtain ⟨Q, rfl, hi⟩ := ReservedShell.readInner hr (by
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
    obtain ⟨Q', rfl, hi'⟩ := ReservedShell.readInner hr' (by
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
    have hu_source : source.SharedLoanUnique := by
      intro Q Q' vis vis' ℓ α α' inner inner' hr hr'
      exact List.cons.inj (hu (ReservedShell.read hr) (ReservedShell.read hr')) |>.2
    exact congrArg (List.cons PathElem.loan) (h.sharedLoanUnique hu_source hi hi')
  · intro hu ℓ ℓ' he
    have hu_source : source.MutBorrowUnique := by
      intro Q Q' k α₀ α₀' α α' p₀ p₀' p p' current current' hr hr'
      exact List.cons.inj (hu (ReservedShell.read hr) (ReservedShell.read hr')) |>.2
    have hinner : target.BorrowEdge ℓ ℓ' := by
      cases he with
      | mutLoan hr hi =>
          obtain ⟨Q, hQ, hr'⟩ := ReservedShell.readInner hr (by
            cases s with
            | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
          exact .mutLoan hr' hi
      | mutBorrow hr hi =>
          obtain ⟨Q, hQ, hr'⟩ := ReservedShell.readInner hr (by
            cases s with
            | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap])
          exact .mutBorrow hr' hi
    cases h.borrowEdgeOrigin hu_source hinner with
    | mutLoan hr hi => exact .mutLoan (ReservedShell.read hr) hi
    | mutBorrow hr hi => exact .mutBorrow (ReservedShell.read hr) hi

end BorrowCheck.LLBCA

end
