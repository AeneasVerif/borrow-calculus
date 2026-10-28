/- Bounded paired normalization inside an already selected hard activation.
   Source certificates are derived before any returned sequence is requested. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReservedActivation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivateShared
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Value.activationMutLoan_hidden (vis : Bool) (ℓ : LoanId) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    (Value.activationMutLoan vis ℓ β₀ β τ_f τs).hiddenAdt = ∅ ∧
      (Value.activationMutLoan vis ℓ β₀ β τ_f τs).retained = 0 ∧
      (Value.activationMutLoan vis ℓ β₀ β τ_f τs).hiddenAdtM = 0 := by
  unfold Value.activationMutLoan Value.reservedFutureView
  split
  case isTrue =>
    simp only [Value.hiddenAdt, Value.retained, Value.hiddenAdtM, and_self]
  case isFalse =>
    simp only [Value.hiddenAdt, Value.retained, Value.hiddenAdtM, and_self]

/-- **`hidden(Ω) ⊆ Γ.hidden` and distinctness across a reserved activation** (two writes: the
    loan becomes an activated reserved loan or a ghost retaining `hidden(current)`, the borrow a
    mutable borrow holding `returned`), when `returned` has the ADT hidden lists of `current` and
    no retained lifetime outside `hidden(current)`. -/
theorem Env.ReorgHiddenInv.resBorrow_activation_hidden {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value}
    {ts_l ts_b : List BC.Value} {current returned : Value}
    (h : Env.ReorgHiddenInv Γ Alpha Ω)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hM : returned.hiddenAdtM = current.hiddenAdtM)
    (hret : returned.retained.toFinset ⊆ current.hiddenOf.toFinset)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    Ω₂.hiddenOf.toFinset ⊆ Γ.hidden ∧ Ω₂.HiddenListsDistinct := by
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  obtain ⟨hA₁, hA₂, hAM⟩ := Value.activationMutLoan_hidden vis ℓ β₀ β_l f_l ts_l
  have hcurSub : current.hiddenOf.toFinset ⊆ Γ.hidden := by
    have hc := hloan.hiddenOf_subset.trans h.hiddenSub
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hc
  have hnewL : (if res then Value.activatedResLoan α_l p_l current.toBC β_l
        (latestFuture f_l ts_l) (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
        current.hiddenOf.toList
      else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).hiddenOf =
        current.hiddenOf ∧
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l
        (latestFuture f_l ts_l) (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
        current.hiddenOf.toList
      else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).hiddenAdtM =
        0 := by
    cases res with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenOf, Value.hiddenAdt,
          Value.retained, hA₁, hA₂, Value.hiddenAdtM, hAM, Finset.empty_val, zero_add,
          Multiset.coe_toList, and_self]
    | true =>
        simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained, hA₁, hA₂,
          Value.hiddenAdtM, hAM, Finset.empty_val, zero_add, Multiset.coe_toList, and_self]
  have hnewB : (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).hiddenOf = returned.hiddenOf ∧
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).hiddenAdtM = returned.hiddenAdtM := by
    cases res_b with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenOf, Value.hiddenAdt,
          Value.retained, Value.hiddenAdtM, and_self]
    | true =>
        simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained,
          Value.hiddenAdtM, and_self]
  constructor
  case left =>
    refine hwLoan.hiddenOf_toFinset_subset₂ hloan hwBorrow hb₁ h.hiddenSub ?_ ?_
    case refine_1 =>
      rw [hnewL.1]
      exact hcurSub
    case refine_2 =>
      rw [hnewB.1]
      exact (Value.hiddenOf_toFinset_subset_of hM.le hret).trans hcurSub
  case right =>
    refine hwLoan.hiddenListsDistinct₂ hloan hwBorrow hb₁ h.hiddenDistinct ?_
    rw [hnewL.2, hnewB.2, hM]
    simp only [Value.hiddenAdtM, zero_add, add_zero, le_refl]

/-- Execute the existing paired activation with a supplied, physically proved
    sequence. This separates preservation from materialization. -/
theorem Env.ReorgInvariant.resBorrow_activate_from_sequence_checked
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω_r : BC.Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p_b)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_b f_l)
    (hs : subtypedValSequence D Δ (.ext (Γ.killSet Alpha))
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
      Ω.loanSet current (p_b :: ts_b) returned)
    (hw : returned.WellFormed D Δ (Γ.killSet Alpha)
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)) true)
    (hl : returned.AllValidLifetimes Γ)
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hmass : returned.hardCountIn (Γ.killSet Alpha) ≤ current.hardCountIn (Γ.killSet Alpha))
    (hretained : returned.retained = current.retained)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω₂ ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω₂ ∧
    Ω₂.NoHardShrBorrow (Γ.killSet Alpha) ∧
    Ω₂.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) := by
  classical
  have hD := hinv.wellFormed.declsWf
  have hwCurrent : current.WellFormed D Δ (Γ.killSet Alpha) ∅ true :=
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.2.2.1.to_empty_alpha
      (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
  have hlinks := subtypedValSequence.links hD
    (hwCurrent.mono_alpha (Finset.empty_subset _)) hs
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Γ.killSet Alpha) Ω ∅ π_src v_src P_src
          (Ω.alphaAt (Γ.killSet Alpha) π_b) π_b := by
    rcases Env.outerSharedLoans_alphaAt (Γ := Γ.killSet Alpha)
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hborrow hinv.wellFormed.declsWf with hwalk | hf
    · exact hwalk
    · exact (hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)).elim
  have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω₂ :=
    .resBorrowActivate hloan hborrow hdead hdisj hsrc houter
      hs rfl rfl rfl rfl rfl rfl rfl hwLoan hwBorrow
  have hnosb₂ : Ω₂.NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.resBorrow_activation_noHardShr hloan hlinks hwLoan hwBorrow hnosb
  have hlocal := hinv.resBorrow_activation_local hloan hborrow hdead hdisj hw hto hl
    hwLoan hwBorrow hs.hiddenAdtM_eq
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hlCurrentBC := toBC_allLive (hwCurrent.weak hD) hlLoan.2.2.2.2.1 rfl
  have hl₁ := hwLoan.allValid hinv.allValid hloan (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
  have hl₂ := hwBorrow.allValid hl₁ hb₁ (Value.resBorrow_activated_lifetimes hlBorrow hl)
  have hcurL : π_l.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hout
    exact hinv.frozenOrHidden_not_dead hhid hdead hf.1
  have hcurB : π_b.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hborrow hout
    exact hinv.frozenOrHidden_not_dead hhid hdead hf.1
  have hf₁ := hinv.outerFrozen.envWrite_of_lt hwLoan hcurL
  have hf₂ := hf₁.envWrite_of_lt hwBorrow (by rw [hwLoan.curFrame_bindings_length]; exact hcurB)
  have hlocal₁ := hinv.resBorrow_activation_loan_local hloan hdead hwLoan
  have hcontents : Ω₂.CyclicContents D Δ (Γ.killSet Alpha) := by
    -- TODO(exadt-w3): the content conjuncts of `Env.WellFormed` (P-SHV) after activating a
    -- reserved pair (two writes, at the loan and at the borrow): a retained value (of a cyclic
    -- mutable borrow / cyclic reserved loan) containing either endpoint is rewritten, and its
    -- typing at the loan's base future type / borrow's promised type needs a typing transport
    -- along the activation writes (`HasType.write_congr`, keeping the hidden lifetimes).
    sorry
  have hwf := Env.activateReserved_wellFormed hinv.wellFormed hloan hborrow hdisj hlinks
    hwLoan hwBorrow hlocal₁.bindingsWf hlocal.bindingsWf hdead hcurrent hfuture hs hw hto hnosb
    hcontents
  have hLoanImage :
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).toBC =
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
    | true => simp only [↓reduceIte, Value.toBC]
  have hBorrowImage :
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC := by
    cases res_b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
    | true => simp only [↓reduceIte, Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_some]
  obtain ⟨Ω_bc, heq, hend⟩ := hinv.bcEnd
  rw [← heq] at hend
  have he₁ := BC.Env.EndLifetimes.write_left_llbca hend hloan hwLoan
    (by intro target hold; simpa only [hLoanImage] using hold)
  have he₂ := BC.Env.EndLifetimes.write_left_llbca he₁ hb₁ hwBorrow
    (by intro target hold; simpa only [hBorrowImage] using hold)
  refine ⟨.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
    { group := hinv.group
      endable := hlocal.endable
      allValid := hl₂
      outerFrozen := hf₂
      bcEnd := ⟨Ω₂.toBC, rfl, he₂⟩
      wellFormed := hwf
      anonDroppable := hlocal.anonDroppable
      cyclicPairsSameFrame := hinv.cyclicPairsSameFrame.envWrite₂
        hinv.wellFormed hwf hwLoan hwBorrow (.inl ⟨hcurL, hcurB⟩)
      cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.transfer_two_writes
        hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan hwLoan hb₁ hwBorrow
        (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
          (fun hf => hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)))
        (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
          (fun hf => hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)))
        (by simp only [Value.activationMutLoan, Value.reservedFutureView,
              apply_ite Call.varPayloads, Call.varPayloads, ite_self])
        (by simp only [Call.varPayloads])
        (by simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
              using Call.sequence_varPayloads hs)
      borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
      hiddenInv := (by
          have hrestCov : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω₂ ∧
              Ω₂.TransportHiddenFree := by
            -- TODO(exadt-w3): after activating a reserved pair (two writes): (1) the cyclic-set
            -- coverage and (2) the transport hidden-freeness: the current value moves from `π_l ++
            -- [loan]` to `π_b ++ [deref]`, subtyped to the promised views (interior:
            -- `Env.HeadReadsBackFree`, HiddenInvSubtype, given the BC side `Value.HeadReadsBackFree
            -- … returned … current`); the new mutable pair's transport clause follows from clauses
            -- 4 and 7 of `Env.TransportHiddenFree`. Not handled by any invariant: the pairs whose
            -- content encloses `π_b ++ [deref]` gain `hidden_adt(current)`: by
            -- `Env.ViewsScoped.disjoint_of_not_below` (with `viewsScoped`, distinctness and the
            -- image of their new content lying in the old one) their views and content image avoid
            -- it unless their head lies inside `current`: the borrow cannot (the source and
            -- destination are disjoint), but that their *loan* is not inside `current` (no loan
            -- cycle through the moved value crossing an indirection) is given by no invariant
            -- (`Env.BorrowDepAcyclic` excludes only indirection-free cycles).
            exact sorry
          have hrest : returned.retained.toFinset ⊆ current.hiddenOf.toFinset ∧
              Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω₂ ∧ Ω₂.TransportHiddenFree := by
            refine ⟨?_, hrestCov⟩
            rw [hretained]
            exact Multiset.toFinset_subset.mpr (Multiset.subset_of_le (Multiset.le_add_left _ _))
          obtain ⟨hsub, hdistinct⟩ := hinv.hiddenInv.resBorrow_activation_hidden hloan hborrow
            hdisj hs.hiddenAdtM_eq hrest.1 hwLoan hwBorrow
          have hviews : Env.ViewsScoped Γ.hidden Ω₂ := by
            -- TODO(exadt-w3): `Env.ViewsScoped` after activating a reserved pair: the current value
            -- moves from `π_l ++ [loan]` to `π_b ++ [deref]`; the moved value's heads change place,
            -- so the ADT binders above them change: their old views / content images must not
            -- mention binders above the source place that are not above the destination, and the
            -- subtyped interior needs the binder correspondence that `Value.HeadReadsBackFree` does
            -- not record (see `Env.ReorgInvariant.preserve_end_write`); the pairs whose content
            -- encloses the destination keep their views, and their content image gains only
            -- lifetimes of the moved value's new image.
            exact sorry
          exact ⟨hsub, hdistinct, hrest.2.1, hrest.2.2, hviews⟩) }, hnosb₂, ?_⟩
  have hbalanceL := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hloan hwLoan
  have hbalanceB := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hb₁ hwBorrow
  have hn : ¬ BC.LftLive (Γ.killSet Alpha) α₀ := fun h => hdead.not_live h
  have hcountL :
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).hardCountIn
          (Γ.killSet Alpha) =
      (if ¬ BC.LftLive (Γ.killSet Alpha) β₀ then 1 else 0) +
        (if ¬ BC.LftLive (Γ.killSet Alpha) (β_l.getD β₀) then 1 else 0) := by
    cases res with
    | false => exact Value.activationMutLoan_hardCountIn
    | true =>
        rw [Value.hardCountIn_eq]
        exact Value.activationMutLoan_hardCountIn
  have hcountB :
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).hardCountIn (Γ.killSet Alpha) =
      (if ¬ BC.LftLive (Γ.killSet Alpha) β₀ then 1 else 0) +
        returned.hardCountIn (Γ.killSet Alpha) := by
    cases res_b with
    | false => exact Value.hardCountIn_mutBorrow
    | true =>
        rw [if_pos rfl, Value.hardCountIn_eq]
        exact Value.hardCountIn_mutBorrow
  rw [hcountL, Value.hardCountIn_eq _
    (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)] at hbalanceL
  rw [hcountB, Value.hardCountIn_eq _
    (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)] at hbalanceB
  dsimp only at hbalanceL hbalanceB
  rw [if_pos hn] at hbalanceL hbalanceB
  have hfallback := activationFuture_count_le (Γ.killSet Alpha) β₀ β_l
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.1
  omega

/-- Materialize the current from its actual no-hard certificate, then activate
    the selected pair without calling the unrestricted transport helper. -/
theorem Env.ReorgInvariant.resBorrow_activate_noHard_checked
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p_b)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_b f_l)
    (hnh : current.NoHardPendingIn (Γ.killSet Alpha)) :
    ∃ Ω₁ Ω₂ returned,
      subtypedValSequence D Δ (.ext (Γ.killSet Alpha))
        (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
        Ω.loanSet current (p_b :: ts_b) returned ∧
      returned.toBC = latestFuture p_b ts_b ∧
      returned.WellFormed D Δ (Γ.killSet Alpha)
        (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)) true ∧
      returned.AllValidLifetimes Γ ∧
      (∀ Α : Finset Lifetime, (∀ α ∈ Α, BC.LftDead (Γ.killSet Alpha) (some α)) →
        returned.hardCount Α ≤ current.hardCount Α) ∧
      SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet current returned ∧
      EnvWrite Ω π_l
        (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
          (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁ ∧
      EnvWrite Ω₁ π_b
        (if res_b then
          .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
        else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂ ∧
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω₂ ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω₂.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) := by
  have hD := hinv.wellFormed.declsWf
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hrCurrent := hloan.append (.resLoan rfl rfl (.base rfl rfl))
  have hcurWf : current.WellFormed D Δ (Γ.killSet Alpha) ∅ true :=
    hwLoan.2.2.2.1.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
  have hcurWfA := hcurWf.mono_alpha (Finset.empty_subset
    (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)))
  have hseq : subtypeSequence D Δ (.ext (Γ.killSet Alpha))
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
      current.toBC (p_b :: ts_b) :=
    ⟨(by
      -- TODO(exadt-w3): the head step of the restored sequence is the typing of the
      -- retained value (`has_type`, extended: it may bind hidden lifetimes of the value),
      -- while `subtypeSequence` starts in `ext(Γ)`; the backward sequence transport must
      -- start from a head in `⟨Γ, hidden(v), ∅⟩` (as the base premise of
      -- Subtype-VirtualMutableLoan).
      sorry),
      hwBorrow.2.2.2.2.1⟩
  obtain ⟨returned, hs, ht, hw, hl, hc, hret⟩ := transportNoHardSubtypeSequenceBackward hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet) Finset.Subset.rfl hrCurrent.loanSet_subset
    hcurWfA hnh rfl hlLoan.2.2.2.2.1
    (by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hlBorrow.2.2.2.2.1
      · exact hlBorrow.2.2.2.2.2.2.2 τ hτ) hseq
      (hinv.hiddenInv.transportFree.2.2.2.1 hloan hborrow)
  have hto : returned.toBC = latestFuture p_b ts_b := by simpa [latestFuture] using ht
  obtain ⟨Ω₁, hwL⟩ := hloan.write_exists
    (new := if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList)
  have hb₁ := (hwL.read_disjoint hdisj).mpr hborrow
  obtain ⟨Ω₂, hwB⟩ := hb₁.write_exists
    (new := if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
  obtain ⟨hsteps, hi, hn, hm⟩ := hinv.resBorrow_activate_from_sequence_checked hhid hnosb
    hloan hborrow hdead hdisj hcurrent hfuture hs hw hl hto
    (Value.hardCountIn_le_of_forall hc) hret hwL hwB
  exact ⟨Ω₁, Ω₂, returned, hs, hto, hw, hl, hc,
    subtypedValSequence.links hD hcurWfA hs, hwL, hwB, hsteps, hi, hn, hm⟩

private theorem EnvWrite.resLoan_current_read
    {Ω Ω' : Env} {π : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {old new : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α p old vis β₀ β f ts))
    (hw : EnvWrite Ω (π ++ [PathElem.loan]) new Ω') :
    EnvRead Ω' π (.resLoan res ℓ α₀ α p new vis β₀ β f ts) := by
  cases π with
  | mk pos projs =>
      obtain ⟨Ω_new, hparent⟩ := hr.write_exists
        (new := .resLoan res ℓ α₀ α p new vis β₀ β f ts)
      have hchild := EnvWrite.append hr (Write.resLoan rfl rfl rfl (.base rfl rfl)) hparent
      have he := hw.det hchild
      subst Ω_new
      exact hparent.read_written

/-- Normalize a hidden reserved current by activating its actual external
    partner. The selected outer endpoints are returned with updated reads;
    only the inner pair is changed. -/
theorem Env.ReorgInvariant.normalize_hidden_resLoan_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π_l π_b π_i : Path} {res res_b res_b_i vis : Bool} {ℓ k : LoanId}
    {α₀ α_b β₀ a₀ a_b b₀ : Lifetime}
    {β_l b_l α_l β_b a_l b_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b p_i f_i p_ib f_ib_0 f_ib : BC.Value}
    {ts_l ts_b ts_i ts_ib : List BC.Value} {current : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hloan : EnvRead Ω π_l
      (.resLoan res ℓ α₀ α_l p_l
        (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hinnerBorrow : EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib))
    (hinnerDead : BC.LftDead (Γ.killSet Alpha) (some a₀))
    (hpromise : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular p_i p_ib)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_ib f_i)
    (hnh : current.NoHardPendingIn (Γ.killSet Alpha))
    (houterPos : π_l.pos ≠ π_b.pos)
    (hinnerLoanPos : π_i.pos ≠ π_l.pos)
    (hinnerBorrowPos : π_i.pos ≠ π_b.pos) :
    ∃ Ω_n,
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω_n ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω_n ∧
      Ω_n.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω_n.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      EnvRead Ω_n π_l
        (.resLoan res ℓ α₀ α_l p_l
          (.ghost (.activationMutLoan true k b₀ b_l f_i ts_i) current.hiddenOf.toList)
          vis β₀ β_l f_l ts_l) ∧
      EnvRead Ω_n π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) := by
  have hinner := hloan.append (.resLoan rfl rfl (.base rfl rfl))
  have hwInner := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hinner hinv.wellFormed.declsWf
  have htyped : HasType D Δ (Γ.killSet Alpha) ∅ current p_ib := by
    exact (hwInner.2.2.2.2.2.2.2.1 rfl).2.1.trans_ext hpromise
  have hdisj : Path.Disjoint (π_l ++ [PathElem.loan]) π_i :=
    Path.disjoint_of_pos_ne (by simpa using hinnerLoanPos.symm)
  obtain ⟨Ω₁, Ω_n, returned, hs, ht, hw, hl, hc, hlinks,
      hwL, hwB, hsteps, hi, hn, hm⟩ :=
    hinv.resBorrow_activate_noHard_checked hhid hnosb hinner hinnerBorrow hinnerDead
      hdisj htyped hfuture hnh
  have hwL' : EnvWrite Ω (π_l ++ [PathElem.loan])
      (.ghost (.activationMutLoan true k b₀ b_l f_i ts_i) current.hiddenOf.toList) Ω₁ := by
    change EnvWrite Ω ⟨π_l.pos, π_l.projs ++ [PathElem.loan]⟩ _ _
    simpa only [Bool.false_eq_true, ↓reduceIte] using hwL
  have hrL := hwL'.resLoan_current_read hloan
  have hrB := (hwL'.read_disjoint
    (Path.disjoint_of_pos_ne (by simpa using houterPos))).mpr hborrow
  exact ⟨Ω_n, hsteps, hi, hn, hm,
    (hwB.read_disjoint (Path.disjoint_of_pos_ne hinnerLoanPos)).mpr hrL,
    (hwB.read_disjoint (Path.disjoint_of_pos_ne hinnerBorrowPos)).mpr hrB⟩

/-- Complete the selected hard activation after one paired normalization.
    Live future endpoints make the updated current no-hard; materialization
    is performed on that updated current, never on the old pending RL. -/
theorem Env.ReorgInvariant.resBorrow_activate_paired_checked
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π_l π_b π_i : Path} {res res_b res_b_i vis : Bool} {ℓ k : LoanId}
    {α₀ α_b β₀ a₀ a_b b₀ : Lifetime}
    {β_l b_l α_l β_b a_l b_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b p_i f_i p_ib f_ib_0 f_ib : BC.Value}
    {ts_l ts_b ts_i ts_ib : List BC.Value} {current : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hloan : EnvRead Ω π_l
      (.resLoan res ℓ α₀ α_l p_l
        (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hinnerBorrow : EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hinnerDead : BC.LftDead (Γ.killSet Alpha) (some a₀))
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅
      (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) p_b)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_b f_l)
    (hpromise_i : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular p_i p_ib)
    (hfuture_i : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_ib f_i)
    (hnh : current.NoHardPendingIn (Γ.killSet Alpha))
    (hb₀ : BC.LftLive (Γ.killSet Alpha) b₀)
    (hb_l : BC.LftLiveOpt (Γ.killSet Alpha) b_l)
    (houterPos : π_l.pos ≠ π_b.pos)
    (hinnerLoanPos : π_i.pos ≠ π_l.pos)
    (hinnerBorrowPos : π_i.pos ≠ π_b.pos) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω_r := by
  obtain ⟨Ω_n, hsteps_n, hi_n, hn_n, hm_n, hl_n, hb_n⟩ :=
    hinv.normalize_hidden_resLoan_current hhid hnosb hloan hborrow hinnerBorrow hinnerDead
      hpromise_i hfuture_i hnh houterPos hinnerLoanPos hinnerBorrowPos
  have htyped : HasType D Δ (Γ.killSet Alpha) ∅
      (.ghost (.activationMutLoan true k b₀ b_l f_i ts_i) current.hiddenOf.toList) p_b := by
    -- TODO(exadt-w3): `hcurrent` may bind lifetimes of `X ⊆ hidden(current)`, which do not
    -- occur in the common BC image (a mutable-loan type) of the reserved loan and of its
    -- activation; such bindable lifetimes can be dropped (`X = ∅`), which needs an
    -- extended-subtyping strengthening lemma for unused bindable lifetimes.
    exact sorry
  have hnh_n : (Value.ghost (.activationMutLoan true k b₀ b_l f_i ts_i)
      current.hiddenOf.toList).NoHardPendingIn (Γ.killSet Alpha) := by
    simpa only [Value.NoHardPendingIn] using Value.activationMutLoan_noHard hb₀ hb_l
  obtain ⟨Ω₁, Ω', returned, hs, ht, hw, hl, hc, hlinks,
      hwL, hwB, hsteps, hi, hn, hm⟩ :=
    hi_n.resBorrow_activate_noHard_checked hhid hn_n hl_n hb_n hdead
      (Path.disjoint_of_pos_ne houterPos) htyped hfuture hnh_n
  obtain ⟨Ω_bc, he, hend⟩ := hi.bcEnd
  rw [← he] at hend
  exact ⟨Ω', hsteps_n.trans hsteps, hi, hn, lt_trans hm hm_n, hend⟩

end BorrowCheck.LLBCA

end
