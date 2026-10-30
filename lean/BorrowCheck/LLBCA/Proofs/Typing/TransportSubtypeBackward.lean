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

/-- **Typed sequence transport** (split validity): `transportSubtypeSequenceBackward` whose head
    step is the (extended, possibly hidden-binding) typing `has_type(v, τ_f)` of the source instead
    of a binding-free step from its image: the head is retargeted by `Key′`
    (`transportTypedBackward`, with a reflexive trans-free step), the tail `τ_f ≤ τ⃗` by the
    sequence transport (`transportSubtypeBackwardCoreH`). Proof-only. -/
theorem transportTypedSequenceBackwardH {Δ : TyVarCtx}
    {Γ Γ' Γh : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimesH Γ' Γh)
    (hl : ∀ α, BC.LftLive Γ' α → BC.LftLive Γh α)
    (hallτs : ∀ σ ∈ τ_f :: τs, BC.Value.AllValidLifetimes Γ' σ)
    (ht : HasType D Δ Γ Α v τ_f)
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ_f τs)
    (hfree : ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v (τ_f :: τs) v' ∧
      (v'.toBC = (latestFuture τ_f τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimesH Γ' Γh ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained := by
  obtain ⟨v₁, hsub₁, hto₁, hwf₁, -, hvalid₁, hclean₁, -, hhid₁, hcyc₁, hret₁⟩ :=
    transportTypedBackward hD hl ht rfl rfl hΛ hwf.to_allowDead hvalid
      (hallτs τ_f List.mem_cons_self) (.refl rfl) (hfree τ_f List.mem_cons_self) hdist hhidΓ
  have hdist₁ : v₁.HiddenDistinct := by
    show v₁.hiddenAdtM.Nodup
    rw [hsub₁.hiddenAdtM_eq]
    exact hdist
  have hhid₁Γ : ∀ a ∈ v₁.hiddenOf, a ∈ Γ.hidden :=
    fun a ha => hhidΓ a (Multiset.mem_of_le (Value.hiddenOf_le hhid₁ hret₁.le) ha)
  have hfree₁ : ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes v₁.hiddenAdt :=
    fun σ hσ => Disjoint.mono subset_rfl hhid₁ (hfree σ hσ)
  obtain ⟨v_f, hrest, hto_f, hwf_f, hvalid_f, hclean_f, -, hcyc_f, hret_f⟩ :=
    (transportSubtypeBackwardCoreH (Λ := Λ ∪ v₁.loanSet) hD Finset.subset_union_right hwf₁
      hvalid₁ hl hto₁ (hallτs τ_f List.mem_cons_self)
      (BC.Subtype.refl' τ_f) (hfree₁ τ_f List.mem_cons_self) (hfree₁ τ_f List.mem_cons_self)
      hdist₁ hhid₁Γ).2 (Λ₀ := Λ₀ ∪ v.loanSet)
      (Finset.union_subset (hΛ₀.trans Finset.subset_union_left)
        (hΛ.trans Finset.subset_union_left))
      (fun σ hσ => hallτs σ (List.mem_cons_of_mem _ hσ)) hseq
      (fun σ hσ => hfree₁ σ (List.mem_cons_of_mem _ hσ))
  exact ⟨v_f, ⟨v₁, hsub₁.antiLoanSet hΛ₀, hto₁, ⟨Γh, hvalid₁.toValid hl⟩, hrest⟩, hto_f, hwf_f,
    hvalid_f, fun Alpha hdead => Nat.le_trans (hclean_f Alpha hdead) (hclean₁ Alpha hdead),
    hcyc_f.trans hcyc₁, hret_f.trans hret₁⟩

/-- **Typed sequence transport** (`transportTypedSequenceBackwardH` with one validity
    context). Proof-only. -/
theorem transportTypedSequenceBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τ_f :: τs, BC.Value.AllValidLifetimes Γ' σ)
    (ht : HasType D Δ Γ Α v τ_f)
    (hseq : subtypeSequence D Δ (.ext Γ) Α τ_f τs)
    (hfree : ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes v.hiddenAdt) (hdist : v.HiddenDistinct)
    (hhidΓ : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) :
    ∃ v', subtypedValSequence D Δ (.ext Γ) Α Λ₀ v (τ_f :: τs) v' ∧
      (v'.toBC = (latestFuture τ_f τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v'.cyclicSet ⊆ v.cyclicSet ∧ v'.retained = v.retained := by
  obtain ⟨v', hs, he, hw, hv, hc, hr⟩ := transportTypedSequenceBackwardH (Γh := Γ') hD hΛ₀ hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hallτs ht hseq hfree hdist hhidΓ
  exact ⟨v', hs, he, hw, hv.valid, hc, hr⟩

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
