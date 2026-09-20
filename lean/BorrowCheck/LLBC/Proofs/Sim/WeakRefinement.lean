module

public import BorrowCheck.LLBC.Proofs.Sim.WeakLoanUniqueness
public import BorrowCheck.LLBC.Proofs.Sim.WeakPreservation
public import BorrowCheck.LLBC.Proofs.Sim.Refinement

@[expose] public section

namespace BorrowCheck.LLBCA

theorem RawCyclicRepr.compatible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : RawCyclicRepr D v w)
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WeakWellFormed D Δ) : BC.Compat D v.toBC w.toBC := by
  obtain ⟨u, hu⟩ := ToLLBC.exists D Δ v
  exact (RefinementSimulation.raw_value h hD (Value.MemoryWf.of_weak hD hΔ hw)
    hw.cyclicBaseShape hu).compatible

theorem RawCyclicReprList.forall₂ {D : BC.DeclCtx} {vs ws : List Value}
    (h : RawCyclicReprList D vs ws) : List.Forall₂ (RawCyclicRepr D) vs ws := by
  induction vs generalizing ws with
  | nil =>
      cases ws with
      | nil => exact .nil
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws => exact .cons h.1 (ih h.2)

private theorem RawCyclicReprOpt.none {D : BC.DeclCtx} {w : Option Value}
    (h : RawCyclicReprOpt D none w) : w = none := by
  cases w with
  | none => rfl
  | some w => cases h

private theorem RawCyclicReprOpt.some {D : BC.DeclCtx} {v : Value} {w : Option Value}
    (h : RawCyclicReprOpt D (some v) w) : ∃ u, w = some u ∧ RawCyclicRepr D v u := by
  cases w with
  | none => cases h
  | some w => exact ⟨w, rfl, h⟩

mutual

theorem RawCyclicRepr.weak_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : RawCyclicRepr D v w)
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WeakWellFormed D Δ) : w.WeakWellFormed D Δ := by
  cases v with
  | lit lv | mutLoan vis ℓ α₀ α τ ts =>
      have he := h.invert
      dsimp at he
      subst w
      exact hw
  | var a v =>
      obtain ⟨u, rfl, hr⟩ := h.invert
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      exact ⟨τ, hl, ht, (hr.compatible hD hΔ hv).symm.trans hc,
        hr.weak_value hD hΔ hv⟩
  | tuple vs =>
      obtain ⟨ws, rfl, hr⟩ := h.invert
      exact hr.weak_values hD hΔ hw
  | box v | fakeMutLoan α v | shrLoan vis ℓ α v =>
      first
      | obtain ⟨u, rfl, hr⟩ := h.invert
        exact hr.weak_value hD hΔ hw
  | mutBorrow ℓ α₀ α τ v =>
      obtain ⟨u, rfl, hr⟩ := h.invert
      exact ⟨(hr.compatible hD hΔ hw.2.1).symm.trans hw.1,
        hr.weak_value hD hΔ hw.2.1, hw.2.2⟩
  | cyclicMutBorrow ℓ α tp tc v =>
      obtain ⟨u, rfl, hr⟩ := h.invert
      exact ⟨hw.1, (hr.compatible hD hΔ hw.2.2.1).symm.trans hw.2.1,
        hr.weak_value hD hΔ hw.2.2.1, hw.2.2.2⟩
  | virtualMutLoan α₀ α v τ ts =>
      obtain ⟨u, rfl, hr⟩ := h.invert
      exact ⟨hr.weak_value hD hΔ hw.1,
        (hr.compatible hD hΔ hw.1).symm.trans hw.2.1, hw.2.2⟩
  | deadMutBorrow α tp tc ov =>
      obtain ⟨ou, rfl, hr⟩ := h.invert
      cases ov with
      | none =>
          cases hr.none
          exact hw
      | some v =>
          obtain ⟨u, rfl, hsub⟩ := hr.some
          exact ⟨hw.1, (hsub.compatible hD hΔ hw.2.2.1).symm.trans hw.2.1,
            hsub.weak_value hD hΔ hw.2.2.1, hw.2.2.2⟩
  | deadShrBorrow α τ ov =>
      obtain ⟨ou, rfl, hr⟩ := h.invert
      cases ov with
      | none =>
          cases hr.none
          exact hw
      | some v =>
          obtain ⟨u, rfl, hsub⟩ := hr.some
          exact ⟨(hsub.compatible hD hΔ hw.2.1).symm.trans hw.1,
            hsub.weak_value hD hΔ hw.2.1, hw.2.2⟩
  | bot ov τ =>
      obtain ⟨ou, rfl, hr⟩ := h.invert
      cases ov with
      | none =>
          cases hr.none
          exact hw
      | some v =>
          obtain ⟨u, rfl, hsub⟩ := hr.some
          exact ⟨(hsub.compatible hD hΔ hw.2.1).symm.trans hw.1,
            hsub.weak_value hD hΔ hw.2.1, hw.2.2⟩
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      obtain ⟨τ', rfl, hc⟩ := h.invert
      exact ⟨hw.1.trans hc, hw.2.1, (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩
  | cyclicMutLoan vis ℓ α τ ts =>
      obtain ⟨τ', ts', rfl, hc, ht⟩ := h.invert
      have hw' := (BC.Compat.wellFormed_iff hD hc).mp hw.1
      exact ⟨hw', fun t hm => ⟨(BC.Compat.wellFormed_iff hD (ht t hm)).mp hw', ht t hm⟩⟩
  | adt T tag cons αs ts vs =>
      obtain ⟨cons', ws, rfl, hc, hr⟩ := h.invert
      obtain ⟨⟨Td, hd, hα, ht, hn, hf⟩, hvs, hheader⟩ := hw
      have hrel := hr.forall₂
      have hws := hr.weak_values hD hΔ hvs
      refine ⟨⟨Td, hd, hα, ht, hn, ?_⟩, hws, hheader⟩
      intro fields he
      obtain ⟨hlen, hfields⟩ := hf fields he
      refine ⟨hrel.length_eq.symm.trans hlen, ?_⟩
      intro i hi hif
      have hiv : i < vs.length := by rw [hrel.length_eq]; exact hi
      have hsub := hrel.get hiv hi
      have hv := hvs.get (List.getElem?_eq_getElem hiv)
      exact (hsub.compatible hD hΔ hv).symm.trans (hfields i hiv hif)
termination_by sizeOf v

theorem RawCyclicReprList.weak_values {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vs ws : List Value} (h : RawCyclicReprList D vs ws)
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : Values.WeakWellFormed D Δ vs) : Values.WeakWellFormed D Δ ws := by
  cases vs with
  | nil =>
      cases ws with
      | nil => trivial
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          exact ⟨h.1.weak_value hD hΔ hw.1, h.2.weak_values hD hΔ hw.2⟩
termination_by sizeOf vs

end

theorem RawCyclicReprList.getElem? {D : BC.DeclCtx} {vs ws : List Value}
    (h : RawCyclicReprList D vs ws) (i : Nat) :
    Option.Rel (RawCyclicRepr D) vs[i]? ws[i]? := by
  induction vs generalizing ws i with
  | nil =>
      cases ws with
      | nil => exact .none
      | cons w ws => cases h
  | cons v vs ih =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          cases i with
          | zero => exact .some h.1
          | succ i => exact ih h.2 i

theorem RawCyclicRepr.childAt {D : BC.DeclCtx} {v w : Value}
    (h : RawCyclicRepr D v w) (e : PathElem) :
    Option.Rel (RawCyclicRepr D) (v.childAt e) (w.childAt e) := by
  cases v with
  | lit lv | mutLoan vis ℓ α₀ α τ ts =>
      have he := h.invert
      dsimp at he
      subst w
      simp [Value.childAt]
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      obtain ⟨τ', rfl, hc⟩ := h.invert
      simp [Value.childAt]
  | cyclicMutLoan vis ℓ α τ ts =>
      obtain ⟨τ', ts', rfl, hc, hf⟩ := h.invert
      simp [Value.childAt]
  | var a v =>
      obtain ⟨u, rfl, hr⟩ := h.invert
      cases e with
      | var => exact .some hr
      | deref | loan | bot | cycle | field i => simp [Value.childAt]
  | box v | mutBorrow ℓ α₀ α τ v =>
      obtain ⟨u, rfl, hr⟩ := h.invert
      cases e with
      | deref => exact .some hr
      | var | loan | bot | cycle | field i => simp [Value.childAt]
  | cyclicMutBorrow ℓ α tp tc v =>
      obtain ⟨u, rfl, hr⟩ := h.invert
      cases e with
      | cycle => exact .some hr
      | var | deref | loan | bot | field i => simp [Value.childAt]
  | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v | shrLoan vis ℓ α v =>
      obtain ⟨u, rfl, hr⟩ := h.invert
      cases e with
      | loan => exact .some hr
      | var | deref | bot | cycle | field i => simp [Value.childAt]
  | deadMutBorrow α tp tc ov | deadShrBorrow α τ ov | bot ov τ =>
      obtain ⟨ou, rfl, hr⟩ := h.invert
      cases ov with
      | none =>
          cases hr.none
          simp [Value.childAt]
      | some v =>
          obtain ⟨u, rfl, hsub⟩ := hr.some
          cases e with
          | bot => exact .some hsub
          | var | deref | loan | cycle | field i => simp [Value.childAt]
  | tuple vs =>
      obtain ⟨ws, rfl, hr⟩ := h.invert
      cases e with
      | field i => exact hr.getElem? i
      | var | deref | loan | bot | cycle => simp [Value.childAt]
  | adt T n cons αs ts vs =>
      obtain ⟨cons', ws, rfl, hc, hr⟩ := h.invert
      cases e with
      | field i => exact hr.getElem? i
      | var | deref | loan | bot | cycle => simp [Value.childAt]

theorem RawCyclicRepr.ids {D : BC.DeclCtx} {v w : Value}
    (h : RawCyclicRepr D v w) :
    v.loanId = w.loanId ∧ v.mutBorrowId = w.mutBorrowId := by
  unfold RawCyclicRepr at h
  split at h
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8
  | h_9 | h_10 | h_11 | h_12 | h_13 | h_14 | h_15 | h_16 =>
      simp_all [Value.loanId, Value.mutBorrowId]
  case h_17 => cases h

theorem RawCyclicRepr.read {D : BC.DeclCtx} {v w u : Value} {P : PathElems}
    (h : RawCyclicRepr D v w) (hr : Read v P u) :
    ∃ u', Read w P u' ∧ RawCyclicRepr D u u' := by
  induction P generalizing v w with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact ⟨w, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨v₁, hv, hr⟩ := Read.cons_iff.mp hr
      have hc := h.childAt e
      rw [hv] at hc
      cases hw : w.childAt e with
      | none =>
          rw [hw] at hc
          cases hc
      | some w₁ =>
          rw [hw] at hc
          cases hc with
          | some hs =>
              obtain ⟨u', hr', hs'⟩ := ih hs hr
              exact ⟨u', Read.cons_iff.mpr ⟨w₁, hw, hr'⟩, hs'⟩

theorem RawCyclicRepr.read_back {D : BC.DeclCtx} {v w u : Value} {P : PathElems}
    (h : RawCyclicRepr D v w) (hr : Read w P u) :
    ∃ u₀, Read v P u₀ ∧ RawCyclicRepr D u₀ u := by
  induction P generalizing v w with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact ⟨v, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨w₁, hw, hr⟩ := Read.cons_iff.mp hr
      have hc := h.childAt e
      rw [hw] at hc
      cases hv : v.childAt e with
      | none =>
          rw [hv] at hc
          cases hc
      | some v₁ =>
          rw [hv] at hc
          cases hc with
          | some hs =>
              obtain ⟨u₀, hr₀, hs₀⟩ := ih hs hr
              exact ⟨u₀, Read.cons_iff.mpr ⟨v₁, hv, hr₀⟩, hs₀⟩

theorem RawCyclicRepr.mutLoan_back {D : BC.DeclCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ : BC.Value} {ts : List BC.Value}
    (h : RawCyclicRepr D v (.mutLoan vis ℓ α₀ α τ ts)) :
    v = .mutLoan vis ℓ α₀ α τ ts := by
  cases v with
  | mutLoan vis' k β₀ β σ ss =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
  | lit l | var a u | tuple vs | box u | mutBorrow k β₀ β tp u
  | deadMutBorrow β tp tc ov | cyclicMutBorrow k β tp tc u | virtualMutLoan β₀ β u tf ss
  | fakeMutLoan β u | shrLoan vis' k β u | shrBorrow k P β₀ σ₀ β σ
  | deadShrBorrow β σ ov | bot ov σ | adt T n cons αs ts vs | cyclicMutLoan vis' k β tf ss =>
      simp [RawCyclicRepr] at h

theorem RawCyclicRepr.mutBorrow_back {D : BC.DeclCtx} {v w : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ : BC.Value}
    (h : RawCyclicRepr D v (.mutBorrow ℓ α₀ α τ w)) :
    ∃ u, v = .mutBorrow ℓ α₀ α τ u ∧ RawCyclicRepr D u w := by
  cases v with
  | mutBorrow k β₀ β tp u =>
      obtain ⟨rfl, rfl, rfl, rfl, hr⟩ := h
      exact ⟨u, rfl, hr⟩
  | lit l | var a u | tuple vs | box u | mutLoan vis k β₀ β tf ss
  | deadMutBorrow β tp tc ov | cyclicMutBorrow k β tp tc u | virtualMutLoan β₀ β u tf ss
  | fakeMutLoan β u | shrLoan vis' k β u | shrBorrow k P β₀ σ₀ β σ
  | deadShrBorrow β σ ov | bot ov σ | adt T n cons αs ts vs | cyclicMutLoan vis' k β tf ss =>
      simp [RawCyclicRepr] at h

theorem RawCyclicRepr.cyclicLoan_back {D : BC.DeclCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ : BC.Value} {ts : List BC.Value}
    (h : RawCyclicRepr D v (.cyclicMutLoan vis ℓ α τ ts)) :
    ∃ σ ss, v = .cyclicMutLoan vis ℓ α σ ss ∧ BC.Compat D σ τ := by
  cases v with
  | cyclicMutLoan vis' k β tf ss =>
      obtain ⟨rfl, rfl, rfl, hc, hf⟩ := h
      exact ⟨tf, ss, rfl, hc⟩
  | lit l | var a u | tuple vs | box u | mutLoan vis k β₀ β tf ss
  | deadMutBorrow β tp tc ov | cyclicMutBorrow k β tp tc u | virtualMutLoan β₀ β u tf ss
  | fakeMutLoan β u | shrLoan vis' k β u | shrBorrow k P β₀ σ₀ β σ
  | deadShrBorrow β σ ov | bot ov σ | adt T n cons αs ts vs | mutBorrow k β₀ β tp u =>
      simp [RawCyclicRepr] at h

theorem RawCyclicRepr.cyclicBorrow_back {D : BC.DeclCtx} {v w : Value}
    {ℓ : LoanId} {α : Option Lifetime} {tp tc : BC.Value}
    (h : RawCyclicRepr D v (.cyclicMutBorrow ℓ α tp tc w)) :
    ∃ u, v = .cyclicMutBorrow ℓ α tp tc u ∧ RawCyclicRepr D u w := by
  cases v with
  | cyclicMutBorrow k β tp' tc' u =>
      obtain ⟨rfl, rfl, rfl, rfl, hr⟩ := h
      exact ⟨u, rfl, hr⟩
  | lit l | var a u | tuple vs | box u | mutLoan vis k β₀ β tf ss
  | deadMutBorrow β tp tc ov | mutBorrow k β₀ β tp u | virtualMutLoan β₀ β u tf ss
  | fakeMutLoan β u | shrLoan vis' k β u | shrBorrow k P β₀ σ₀ β σ
  | deadShrBorrow β σ ov | bot ov σ | adt T n cons αs ts vs | cyclicMutLoan vis' k β tf ss =>
      simp [RawCyclicRepr] at h

mutual

theorem RawCyclicRepr.refl_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WeakWellFormed D Δ) : RawCyclicRepr D v v := by
  cases v with
  | lit lv => rfl
  | var a v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      exact ⟨rfl, RawCyclicRepr.refl_weak hv⟩
  | tuple vs => exact RawCyclicReprList.refl_weak hw
  | box v => exact RawCyclicRepr.refl_weak (v := v) hw
  | mutLoan vis ℓ α₀ α τ ts => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | mutBorrow ℓ α₀ α τ v => exact ⟨rfl, rfl, rfl, rfl, RawCyclicRepr.refl_weak hw.2.1⟩
  | cyclicMutBorrow ℓ α tp tc v => exact ⟨rfl, rfl, rfl, rfl, RawCyclicRepr.refl_weak hw.2.2.1⟩
  | virtualMutLoan α₀ α v τ ts => exact ⟨rfl, rfl, rfl, rfl, RawCyclicRepr.refl_weak hw.1⟩
  | fakeMutLoan α v => exact ⟨rfl, RawCyclicRepr.refl_weak (v := v) hw⟩
  | shrLoan vis ℓ α v => exact ⟨rfl, rfl, rfl, RawCyclicRepr.refl_weak (v := v) hw⟩
  | shrBorrow ℓ P α₀ τ₀ α τ => exact ⟨rfl, rfl, rfl, rfl, rfl, .refl rfl⟩
  | cyclicMutLoan vis ℓ α τ ts =>
      exact ⟨rfl, rfl, rfl, .refl rfl, fun t ht => (hw.2 t ht).2⟩
  | deadMutBorrow α tp tc ov =>
      cases ov with
      | none => exact ⟨rfl, rfl, rfl, trivial⟩
      | some v => exact ⟨rfl, rfl, rfl, RawCyclicRepr.refl_weak hw.2.2.1⟩
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => exact ⟨rfl, rfl, trivial⟩
      | some v => exact ⟨rfl, rfl, RawCyclicRepr.refl_weak hw.2.1⟩
  | bot ov τ =>
      cases ov with
      | none => exact ⟨rfl, trivial⟩
      | some v => exact ⟨rfl, RawCyclicRepr.refl_weak hw.2.1⟩
  | adt T n cons αs ts vs =>
      exact ⟨rfl, rfl, rfl, rfl, .inl rfl, RawCyclicReprList.refl_weak hw.2.1⟩
termination_by sizeOf v

theorem RawCyclicReprList.refl_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (hw : Values.WeakWellFormed D Δ vs) : RawCyclicReprList D vs vs := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨RawCyclicRepr.refl_weak hw.1, RawCyclicReprList.refl_weak hw.2⟩
termination_by sizeOf vs

end

theorem EnvRead.raw_repr {D : BC.DeclCtx} {Ω Ω' : Env}
    (hR : ∀ i, Option.Rel (RawCyclicRepr D) (Ω.lookup i) (Ω'.lookup i))
    {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧ RawCyclicRepr D v w := by
  cases hr with
  | base hl hr =>
      have h := hR π.pos
      rw [hl] at h
      cases hl' : Ω'.lookup π.pos with
      | none =>
          rw [hl'] at h
          cases h
      | some w =>
          rw [hl'] at h
          cases h with
          | some hs =>
              obtain ⟨u, hu, hrel⟩ := hs.read hr
              exact ⟨u, .base hl' hu, hrel⟩

theorem EnvRead.raw_repr_back {D : BC.DeclCtx} {Ω Ω' : Env}
    (hR : ∀ i, Option.Rel (RawCyclicRepr D) (Ω.lookup i) (Ω'.lookup i))
    {π : Path} {w : Value} (hr : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ RawCyclicRepr D v w := by
  cases hr with
  | base hl hr =>
      have h := hR π.pos
      rw [hl] at h
      cases hl' : Ω.lookup π.pos with
      | none =>
          rw [hl'] at h
          cases h
      | some v =>
          rw [hl'] at h
          cases h with
          | some hs =>
              obtain ⟨u, hu, hrel⟩ := hs.read_back hr
              exact ⟨u, .base hl' hu, hrel⟩

theorem Env.WeakWellFormed.raw_repr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hs : Ω.WeakWellFormed D Δ Γ)
    (hR : ∀ i, Option.Rel (RawCyclicRepr D) (Ω.lookup i) (Ω'.lookup i)) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
    have hl : Ω'.lookup i = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]
    obtain ⟨v, hv, hr⟩ :=
      (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl)).raw_repr_back hR
    exact hr.weak_value hs.declsWf hs.tyVarsWf (hs.read hv)
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    obtain ⟨v₁, h₁, hR₁⟩ := hr'.raw_repr_back hR
    exact hs.loanUnique h₀ h₁ (hR₀.ids.1.trans hid) (hR₁.ids.1.trans hid')
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    obtain ⟨v₁, h₁, hR₁⟩ := hr'.raw_repr_back hR
    exact hs.borrowUnique h₀ h₁ (hR₀.ids.2.trans hid) (hR₁.ids.2.trans hid')
  · intro π vis ℓ α₀ α τ ts hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    cases hR₀.mutLoan_back
    obtain ⟨π_b, β₀, β, tp, vc, hb, hc⟩ := hs.mlToMb h₀
    obtain ⟨vb, hb', hRb⟩ := hb.raw_repr hR
    obtain ⟨vc', rfl, hchild⟩ := hRb.invert
    exact ⟨π_b, β₀, β, tp, vc', hb', hc⟩
  · intro π ℓ β₀ β tp vc hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    obtain ⟨vc₀, rfl, hchild⟩ := hR₀.mutBorrow_back
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    obtain ⟨vl, hl', hRl⟩ := hl.raw_repr hR
    have he := hRl.invert
    dsimp at he
    subst vl
    exact ⟨π_l, vis, α₀, α, tf, ts, hl', hc⟩
  · intro π vis ℓ α tf ts hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    obtain ⟨tf₀, ts₀, rfl, htf⟩ := hR₀.cyclicLoan_back
    obtain ⟨π_b, β, tp, tc, vc, hb, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨vb, hb', hRb⟩ := hb.raw_repr hR
    obtain ⟨vc', rfl, hchild⟩ := hRb.invert
    have hcomp := hchild.compatible hs.declsWf hs.tyVarsWf (hs.read hb).2.2.1
    exact ⟨π_b, β, tp, tc, vc', hb', hcomp.symm.trans (hc.trans htf)⟩
  · intro π ℓ β tp tc vc hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
    obtain ⟨vc₀, rfl, hchild⟩ := hR₀.cyclicBorrow_back
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨vl, hl', hRl⟩ := hl.raw_repr hR
    obtain ⟨tf', ts', rfl, htf, hts⟩ := hRl.invert
    have hcomp := hchild.compatible hs.declsWf hs.tyVarsWf (hs.read h₀).2.2.1
    exact ⟨π_l, vis, α, tf', ts', hl', hcomp.symm.trans (hc.trans htf)⟩

theorem Env.ClosedCycles.raw_repr {D : BC.DeclCtx} {Ω Ω' : Env}
    (hs : Ω.ClosedCycles)
    (hR : ∀ i, Option.Rel (RawCyclicRepr D) (Ω.lookup i) (Ω'.lookup i)) :
    Ω'.ClosedCycles := by
  intro π vis ℓ α tf ts hr
  obtain ⟨v₀, h₀, hR₀⟩ := hr.raw_repr_back hR
  obtain ⟨tf₀, ts₀, rfl, htf⟩ := hR₀.cyclicLoan_back
  obtain ⟨π_b, β, tp, tc, vc, hb, hpre⟩ := hs h₀
  obtain ⟨vb, hb', hRb⟩ := hb.raw_repr hR
  obtain ⟨vc', rfl, hchild⟩ := hRb.invert
  exact ⟨π_b, β, tp, tc, vc', hb', hpre⟩

theorem Env.WeakWellFormed.raw_update_relation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {v w : Value} (hs : Ω.WeakWellFormed D Δ Γ)
    (hl : Ω.lookup i = some v) (hr : RawCyclicRepr D v w) :
    ∀ j, Option.Rel (RawCyclicRepr D) (Ω.lookup j) ((Ω.update i w).lookup j) := by
  intro j
  by_cases he : j = i
  · subst j
    rw [Env.lookup_update_self hl, hl]
    exact .some hr
  · rw [Env.lookup_update_ne (Ne.symm he)]
    cases hj : Ω.lookup j with
    | none => exact .none
    | some u =>
        exact .some (RawCyclicRepr.refl_weak
          (hs.read (EnvRead.base (π := ⟨j, []⟩) hj (.base rfl rfl))))

theorem RawCyclicReprList.set_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs : List Value} {i : Nat} {v w : Value}
    (hw : Values.WeakWellFormed D Δ vs) (hg : vs[i]? = some v)
    (hr : RawCyclicRepr D v w) : RawCyclicReprList D vs (vs.set i w) := by
  induction vs generalizing i with
  | nil => simp at hg
  | cons u us ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst v
          exact ⟨hr, RawCyclicReprList.refl_weak hw.2⟩
      | succ i =>
          exact ⟨RawCyclicRepr.refl_weak hw.1, ih hw.2 hg⟩

theorem Write.raw_repr {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out old new : Value} {P : PathElems}
    (h : Write v P new out) (hw : v.WeakWellFormed D Δ)
    (hr : Read v P old) (hnew : RawCyclicRepr D old new) :
    RawCyclicRepr D v out := by
  induction h generalizing old with
  | base hP hout =>
      subst hP; subst hout
      have he := hr.det (.base rfl rfl)
      subst old
      exact hnew
  | var hv hP hout h ih =>
      subst hv; subst hP; subst hout
      obtain ⟨τ, hl, ht, hc, hwc⟩ := hw
      exact ⟨rfl, ih hwc (hr.after_child rfl) hnew⟩
  | derefBox hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ih hw (hr.after_child rfl) hnew
  | derefMutBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ⟨rfl, rfl, rfl, rfl, ih hw.2.1 (hr.after_child rfl) hnew⟩
  | cyclicMutBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ⟨rfl, rfl, rfl, rfl, ih hw.2.2.1 (hr.after_child rfl) hnew⟩
  | deadMutBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ⟨rfl, rfl, rfl, ih hw.2.2.1 (hr.after_child rfl) hnew⟩
  | deadShrBorrow hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ⟨rfl, rfl, ih hw.2.1 (hr.after_child rfl) hnew⟩
  | virtualMutLoan hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ⟨rfl, rfl, rfl, rfl, ih hw.1 (hr.after_child rfl) hnew⟩
  | fakeMutLoan hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ⟨rfl, ih hw (hr.after_child rfl) hnew⟩
  | shrLoan hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ⟨rfl, rfl, rfl, ih hw (hr.after_child rfl) hnew⟩
  | bot hv hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ⟨rfl, ih hw.2.1 (hr.after_child rfl) hnew⟩
  | fieldTuple hv hg hP hout h ih =>
      subst hv; subst hP; subst hout
      exact RawCyclicReprList.set_weak hw hg
        (ih (hw.get hg) (hr.after_child (by simp [Value.childAt, hg])) hnew)
  | fieldAdt hv hg hP hout h ih =>
      subst hv; subst hP; subst hout
      exact ⟨rfl, rfl, rfl, rfl, .inl rfl, RawCyclicReprList.set_weak hw.2.1 hg
        (ih (hw.2.1.get hg) (hr.after_child (by simp [Value.childAt, hg])) hnew)⟩

theorem EnvSubtype.update_lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v w : Value} (hl : Ω.lookup i = some v)
    (hsub : Subtype D Δ Γ ∅ Ω.loanSet v w) : EnvSubtype D Δ Γ Ω (Ω.update i w) := by
  simp only [Env.lookup] at hl
  obtain ⟨⟨b, v₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
  dsimp at he
  subst v₀
  exact EnvSubtypeAux.update Ω.elems Ω.loanSet i b v w hget hsub
    (fun _ hp => Env.loanSet_subset_of_mem_bindings hp)

theorem RawDirectRefine.physical_preservation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {v w : Value} (hl : Ω.lookup i = some v)
    (hsub : Subtype D Δ Γ ∅ Ω.loanSet v w) (hw : EnvWrite Ω ⟨i, []⟩ w Ω')
    (hs : LLBC.SimInv D Δ Γ Ω) : LLBC.SimInv D Δ Γ Ω' := by
  have he := hw.det (.base hl (.base rfl rfl) rfl)
  subst Ω'
  have henv := EnvSubtype.update_lookup hl hsub
  exact ⟨henv.weak_preservation hs.1, henv.closedCycles hs.2⟩

theorem RawDirectRefine.cyclic_preservation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {v w : Value} (hl : Ω.lookup i = some v)
    (hr : RawCyclicRepr D v w) (hw : EnvWrite Ω ⟨i, []⟩ w Ω')
    (hs : LLBC.SimInv D Δ Γ Ω) : LLBC.SimInv D Δ Γ Ω' := by
  have he := hw.det (.base hl (.base rfl rfl) rfl)
  subst Ω'
  have hR := hs.1.raw_update_relation hl hr
  exact ⟨hs.1.raw_repr hR, Env.ClosedCycles.raw_repr hs.2 hR⟩

theorem RawDirectRefine.current_preservation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {v w : Value} {P : PathElems} {ℓ : LoanId} {Q : Projs}
    {α₀ : Lifetime} {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    (hl : Ω.lookup i = some v) (hr : Read v P (.shrBorrow ℓ Q α₀ τ₀ α τ))
    (hc : BC.Compat D τ τ')
    (hw : Write v P (.shrBorrow ℓ Q α₀ τ₀ α τ') w)
    (he : EnvWrite Ω ⟨i, []⟩ w Ω') (hs : LLBC.SimInv D Δ Γ Ω) :
    LLBC.SimInv D Δ Γ Ω' := by
  have hv := hs.1.read (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))
  have hR := hw.raw_repr hv hr ⟨rfl, rfl, rfl, rfl, rfl, hc⟩
  exact RawDirectRefine.cyclic_preservation hl hR he hs

end BorrowCheck.LLBCA

end
