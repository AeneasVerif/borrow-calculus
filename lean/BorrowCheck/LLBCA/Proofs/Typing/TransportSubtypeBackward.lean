module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `transportSubtypeSequenceBackward`, also exposing that the transport output hides
    no lifetime the transported value does not hide. -/
theorem transportSubtypeSequenceBackwardHidden {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ τs)
    (hfree : ∀ σ ∈ τ :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.hiddenAdt ⊆ v.hiddenAdt ∧ v'.retained = v.retained := by
  obtain ⟨v', hs, he, hw, hv, hc, hh, -, hr⟩ := (transportSubtypeBackwardCore hD hΛ hwf hvalid hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) (hfree τ List.mem_cons_self)
    (hfree τ List.mem_cons_self) hdist hhidΓ).2 hΛ₀ hallτs hseq
    (fun σ hσ => hfree σ (List.mem_cons_of_mem _ hσ))
  exact ⟨v', hs, he, hw, hv, hc, hh, hr⟩

theorem transportSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ τs)
    (hfree : ∀ σ ∈ τ :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.retained = v.retained := by
  obtain ⟨v', hs, he, hw, hv, hc, -, hr⟩ := transportSubtypeSequenceBackwardHidden hD hΛ₀ hΛ hwf
    hto hvalid hallτs hseq hfree hdist hhidΓ
  exact ⟨v', hs, he, hw, hv, hc, hr⟩

/-- `transportSubtypeSequenceBackward`, additionally keeping frozen lifetimes
    under a condition `P` that makes the source frozen up to hidden shared
    loans and the target views frozen or hidden (`Γ.frozenOrHidden`). Under `P` the transport runs with split
    validity: visible occurrences in `Γ.frozenOnly`, hidden ones in `Γ`. -/
theorem transportSubtypeSequenceBackwardFrozen {Δ : TyVarCtx}
    {Γk Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value} {P : Prop}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γk Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ σ)
    (hfrozen : P → Value.FrozenLifetimes Γ v ∧
      ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ.frozenOrHidden σ)
    (hseq : subtypeSequence D Δ (.ext Γk) Α τ τs)
    (hfree : ∀ σ ∈ τ :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γk.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γk) Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γk Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γk (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      (P → Value.FrozenLifetimes Γ v') ∧ v'.retained = v.retained := by
  by_cases hP : P
  · obtain ⟨hfv, hfτs⟩ := hfrozen hP
    have hl : ∀ α, BC.LftLive Γ.frozenOrHidden α → BC.LftLive Γ α := by
      intro α h
      rcases Finset.mem_union.mp h with h | h
      · exact Γ.frozenLive h
      · exact Γ.hiddenLive h
    have hH := Value.AllValidLifetimesH.of_frozen hvalid hfv
    obtain ⟨v', hs, he, hw, hv, hc, -, hr⟩ := (transportSubtypeBackwardCoreH
      (Γ' := LftCtx.ofBC Γ.frozenOrHidden) (Γh := LftCtx.ofBC Γ) hD hΛ hwf hH hl
      hto (toBC_allLiveH (hwf.weak hD) hH hto) (BC.Subtype.refl' τ) (hfree τ List.mem_cons_self) (hfree τ List.mem_cons_self) hdist hhidΓ).2 hΛ₀ hfτs hseq
        (fun σ hσ => hfree σ (List.mem_cons_of_mem _ hσ))
    exact ⟨v', hs, he, hw, hv.toValid hl, hc, fun _ => hv.frozenLifetimes, hr.2⟩
  · obtain ⟨v', hs, he, hw, hv, hc, hr⟩ :=
      transportSubtypeSequenceBackward hD hΛ₀ hΛ hwf hto hvalid hallτs hseq hfree hdist hhidΓ
    exact ⟨v', hs, he, hw, hv, hc, fun h => absurd h hP, hr⟩

/-- The no-hard specialization of `transportSubtypeSequenceBackwardFrozen`:
    hard-count bounds at every dead lifetime set, exactly as in
    `transportNoHardSubtypeSequenceBackward`. -/
theorem transportNoHardSubtypeSequenceBackwardFrozen {Δ : TyVarCtx}
    {Γk Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value} {P : Prop}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γk Α allowDead)
    (hnh : v.NoHardPendingIn Γk)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ σ)
    (hfrozen : P → Value.FrozenLifetimes Γ v ∧
      ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ.frozenOrHidden σ)
    (hseq : subtypeSequence D Δ (.ext Γk) Α τ τs)
    (hfree : ∀ σ ∈ τ :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γk.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γk) Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γk Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γk (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      (P → Value.FrozenLifetimes Γ v') ∧ v'.retained = v.retained := by
  obtain ⟨v', hs, he, hw, hv, hc, hf, hr⟩ :=
    transportSubtypeSequenceBackwardFrozen hD hΛ₀ hΛ hwf hto hvalid hallτs hfrozen hseq hfree hdist
      hhidΓ
  have hlive := Value.hardCountIn_eq_zero.mp (Value.hardCountIn_eq_zero_iff_noHard.mpr hnh)
  refine ⟨v', hs, he, hw, hv, ?_, hf, hr⟩
  intro Alpha hdead
  have hz : v.hardCount Alpha = 0 := by
    rw [Value.hardCount_eq_countP, List.countP_eq_zero]
    intro a ha
    simp only [decide_eq_true_eq]
    intro hmem
    exact (hdead a hmem).not_live (hlive a ha)
  have hb := hc Alpha hdead
  rw [hz] at hb
  exact Nat.le_trans hb (Nat.zero_le _)

theorem transportSubtypeSequenceBackwardIn {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : v.toBC = τ)
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ τs)
    (hfree : ∀ σ ∈ τ :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v τs v' ∧
      v'.toBC = latestFuture τ τs ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      v'.hardCountIn Γ ≤ v.hardCountIn Γ := by
  obtain ⟨v', hsub, hto', hwf', hvalid', hcount, -⟩ :=
    transportSubtypeSequenceBackward hD hΛ₀ hΛ hwf hto hvalid hallτs hseq hfree hdist hhidΓ
  exact ⟨v', hsub, hto', hwf', hvalid', Value.hardCountIn_le_of_forall hcount⟩

end BorrowCheck.LLBCA

end
