module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.CmbCount
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.RestoreCyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveDissolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolveShared
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

@[expose] public section

/-! # Dissolving broken cycles

`Env.ReorgInvariant.dissolve` applies `ReorgEnd-CyclicMutableBorrow` or
`ReorgEnd-CyclicReservedBorrow` to one broken cycle and `Env.dissolveRun`
iterates it to a fixed point.

The measure is `Env.cmbCount`, the number of cyclic mutable and reserved
borrows (`CmbCount.lean`): the step destroys the dissolved cyclic borrow and
transfers the retained current value through subtyping. No subtyping step
creates either kind of cyclic borrow (`subtypedValSequence.cmbCount_le`), so
the count falls by at least one. `Ω.loanSet.card` would *not* do: the backward
transport mints fresh shared-loan identifiers. -/

namespace BorrowCheck.LLBCA

open private ReturnObservation ReturnObservation.At Value.returnObservations
  Value.returnObservations_read SubtypeSteps.returnObservations EnvWrite.returnObservation_origin
  ReturnObservation.symbolic_at ReturnObservation.conditional_at
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

open scoped Classical

variable {D : BC.DeclCtx}

/-- The two writes and their whole-environment preservation consume an actual
    restored sequence, independently of how its source current was supported. -/
private theorem Env.ReorgInvariant.resolve_cyclicResBorrow_checked_of_sequence {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_b f_l)
    (hdisj : Path.Disjoint π_l π_b)
    {out : Value}
    (hsequence : subtypedValSequence D Δ (.ext (Γ.killSet Alpha))
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
      Ω.loanSet current (p :: ts_b) out)
    (hto : out.toBC = latestFuture p ts_b)
    (hwout : out.WellFormed D Δ (Γ.killSet Alpha)
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)) true)
    (hlout : out.AllValidLifetimes Γ)
    (hclean : ∀ Α : Finset Lifetime,
      (∀ α ∈ Α, BC.LftDead (Γ.killSet Alpha) (some α)) →
      out.hardCount Α ≤ current.hardCount Α)
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet current out)
    (hfrozen : ¬ π_b.pos < Ω.curFrame.bindings.length → Value.FrozenLifetimes Γ out)
    (hretained : out.retained = current.retained)
    (hnoVar : PathElem.var ∉ π_b.projs)
    (hcurNoHard : BC.LftLive (Γ.killSet Alpha) β₀ → current.NoHardPendingIn (Γ.killSet Alpha)) :
    ∃ Ω' out,
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      (Ω.AllNoHard (Γ.killSet Alpha) → Ω'.AllNoHard (Γ.killSet Alpha)) ∧
      Ω'.cmbCount < Ω.cmbCount ∧
      Ω'.hardCountIn (Γ.killSet Alpha) ≤ Ω.hardCountIn (Γ.killSet Alpha) ∧
      EnvRead Ω' (π_l ++ [PathElem.loan]) (.mutLoan vis ℓ β₀ β_l f_l ts_l) ∧
      EnvRead Ω' π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) ∧
      out.toBC = latestFuture p ts_b := by
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :=
    Env.outerSharedLoans_alphaAt_of_noVar hinv.wellFormed.bindingsWf
      hinv.wellFormed.cmbHasCml hborrow hnoVar hinv.wellFormed.declsWf
  obtain ⟨Ω₁, Ω₂, hwLoan, hwBorrow, hstep, hcount⟩ :=
    Env.cyclicResBorrow_step hloan hborrow hdisj hsrc houter hsequence
  have hrBorrow := (EnvWrite.read_disjoint hwLoan hdisj).mpr hborrow
  have hn₂ : Ω₂.NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.resolveReserved_noHardShrBorrow hloan hwLoan hwBorrow hlinks hnosb
  have hhard : Ω.AllNoHard (Γ.killSet Alpha) → Ω₂.AllNoHard (Γ.killSet Alpha) := by
    intro hhard
    have hhLoan := hhard.read hloan
    have hhBorrow := hhard.read hborrow
    have hhCurrent : current.NoHardPendingIn (Γ.killSet Alpha) := hhLoan.2.2
    have hhOut : out.NoHardPendingIn (Γ.killSet Alpha) := by
      rw [← Value.hardCountIn_eq_zero_iff_noHard]
      have hle := Value.hardCountIn_le_of_forall hclean
      have hz := Value.hardCountIn_eq_zero_iff_noHard.mpr hhCurrent
      omega
    have hhNewLoan : (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l)
        current.hiddenOf.toList).NoHardPendingIn (Γ.killSet Alpha) := by
      simpa only [Value.NoHardPendingIn] using
        (show (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).NoHardPendingIn (Γ.killSet Alpha) from
          ⟨hhLoan.1, hhLoan.2.1⟩)
    have hhNewBorrow : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b out).NoHardPendingIn (Γ.killSet Alpha) :=
      ⟨hhBorrow, hhOut⟩
    exact EnvWrite.allNoHard (EnvWrite.allNoHard hhard hloan hhNewLoan hwLoan)
      hrBorrow hhNewBorrow hwBorrow
  have hmass : Ω₂.hardCountIn (Γ.killSet Alpha) ≤ Ω.hardCountIn (Γ.killSet Alpha) := by
    have h₁ := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hloan hwLoan
    have h₂ := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hrBorrow hwBorrow
    have hle := Value.hardCountIn_le_of_forall hclean
    simp only [Value.hardCountIn_eq _ (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current),
      Value.hardCountIn_eq _ (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList),
      Value.hardCountIn_mutLoan] at h₁
    simp only [Value.hardCountIn_eq _ (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b),
      Value.hardCountIn_mutBorrow] at h₂
    omega
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hlNewLoan : (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l)
      current.hiddenOf.toList).AllValidLifetimes Γ := by
    simpa only [Value.AllValidLifetimes] using
      (show (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).AllValidLifetimes Γ from
        ⟨hlLoan.1, hlLoan.2.1, hlLoan.2.2.2.2.1, hlLoan.2.2.2.2.2⟩)
  have hlNewBorrow : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b out).AllValidLifetimes Γ :=
    ⟨hlBorrow.1, hlBorrow.2.1, hlBorrow.2.2.2.1, hlBorrow.2.2.2.2.1, hlout⟩
  have hl₁ : Env.AllValidLifetimes Γ Ω₁ := hwLoan.allValid hinv.allValid hloan hlNewLoan
  have hl₂ : Env.AllValidLifetimes Γ Ω₂ := hwBorrow.allValid hl₁ hrBorrow hlNewBorrow
  have hf₁ : Env.OuterFramesFrozen Γ Ω₁ :=
    hinv.outerFrozen.envWrite hloan hwLoan
      (fun h => ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
  have hf₂ : Env.OuterFramesFrozen Γ Ω₂ := by
    by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
    · exact hf₁.envWrite_of_lt hwBorrow (by rw [hwLoan.curFrame_bindings_length]; exact hcur)
    · exact hf₁.envWrite hrBorrow hwBorrow
        (fun h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, hfrozen hcur⟩)
  obtain ⟨Ω_bc, heq, hend⟩ := hinv.bcEnd
  rw [← heq] at hend
  have he₁ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca hend hloan hwLoan
      (by
        intro target hold
        cases vis with
        | false => simpa only [Value.toBC] using hold
        | true => simpa only [Value.toBC, BC.LftVar.ofOpt_some] using hold)
  have he₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca he₁ hrBorrow hwBorrow
      (by intro target hold; simpa only [Value.toBC, hto] using hold)
  have houtNoHard : BC.LftLive (Γ.killSet Alpha) β₀ → out.NoHardPendingIn (Γ.killSet Alpha) := by
    intro hβ₀
    rw [← Value.hardCountIn_eq_zero_iff_noHard]
    have hle := Value.hardCountIn_le_of_forall hclean
    have hz := Value.hardCountIn_eq_zero_iff_noHard.mpr (hcurNoHard hβ₀)
    omega
  have hgrowLoan : Value.HiddenGrows (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
      (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) :=
    .of_retained (by simp only [Value.hiddenAdt])
      (by simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.coe_toList,
        zero_add, le_refl])
  have hlocal := hinv.preserve_cyclicResBorrow_local hhid
    hloan hborrow hdisj hto hwout hwLoan hwBorrow hnoVar houtNoHard hlout hgrowLoan
    hsequence.hiddenAdtM_eq
  have hcontents : Ω₂.CyclicContents D Δ (Γ.killSet Alpha) := by
    -- TODO(exadt-w3): the content conjuncts of `Env.WellFormed` (P-SHV) after resolving a
    -- cyclic reserved pair (the loan becomes a ghost mutable loan, the borrow a mutable borrow
    -- holding `out`): a retained value (of a cyclic mutable borrow / cyclic reserved loan)
    -- containing either endpoint is rewritten, and its typing at the loan's base future type /
    -- borrow's promised type needs a typing transport along the two writes.
    sorry
  have hreserved := Env.resolveReserved_reservedPairs hinv.wellFormed
    hloan hborrow hdisj hwLoan hwBorrow hto hlinks hcontents
  have hmidOrigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω₁ ρ v → a.At v →
      ∃ σ w, EnvRead Ω σ w ∧ a.At w := by
    apply EnvWrite.returnObservation_origin hwLoan (fun hr ha => ⟨_, _, hr, ha⟩)
    intro a ha
    simp only [Value.returnObservations, List.not_mem_nil] at ha
  have horigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω₂ ρ v → a.At v →
      ∃ σ w, EnvRead Ω σ w ∧ a.At w := by
    apply EnvWrite.returnObservation_origin hwBorrow hmidOrigin
    intro a ha
    have ha' : a ∈ out.returnObservations := by
      simpa only [Value.returnObservations] using ha
    obtain ⟨Q, w, hr, ha⟩ := Value.returnObservations_read
      (SubtypeSteps.returnObservations hsequence.subtypeSteps ha')
    exact ⟨π_l ++ (.loan :: Q), w, hloan.append (.cyclicResLoan rfl rfl hr), ha⟩
  have hsymOrigin {ρ s visible lv} (hr : EnvRead Ω₂ ρ (.lit (some (s, visible)) lv)) :
      ∃ ρ₀ visible₀ lv₀, EnvRead Ω ρ₀ (.lit (some (s, visible₀)) lv₀) ∧ lv.lit = lv₀.lit := by
    obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .symbolic s lv.lit) hr ⟨rfl, rfl⟩
    obtain ⟨visible₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
    exact ⟨ρ₀, visible₀, lv₀, hs, he⟩
  have hcondOrigin {ρ s b child pin other} (hr : EnvRead Ω₂ ρ (.ifThenElse s b child pin other)) :
      ∃ ρ₀ child₀ pin₀ other₀, EnvRead Ω ρ₀ (.ifThenElse s b child₀ pin₀ other₀) := by
    obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .conditional s b) hr ⟨rfl, rfl⟩
    obtain ⟨child₀, pin₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha
    exact ⟨ρ₀, child₀, pin₀, other₀, hs⟩
  have hw₂ : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true :=
    { declsWf := hinv.wellFormed.declsWf
      tyVarsWf := hinv.wellFormed.tyVarsWf
      bindingsWf := hlocal.bindingsWf
      symbolicAgreement := fun hr hr' => by
        obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
        obtain ⟨ρ', visible', lv', hs', he'⟩ := hsymOrigin hr'
        exact he.trans ((hinv.wellFormed.symbolicAgreement hs hs').trans he'.symm)
      symbolicConditionalAgreement := fun hr hr' => by
        obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
        obtain ⟨ρ', child, pin, other, hs'⟩ := hcondOrigin hr'
        exact he.trans (hinv.wellFormed.symbolicConditionalAgreement hs hs')
      conditionalAgreement := fun hr hr' => by
        obtain ⟨ρ, child, pin, other, hs⟩ := hcondOrigin hr
        obtain ⟨ρ', child', pin', other', hs'⟩ := hcondOrigin hr'
        exact hinv.wellFormed.conditionalAgreement hs hs'
      mlToMb := Env.resolveReserved_mlToMb hinv.wellFormed
        hloan hborrow hdisj hfuture hwLoan hwBorrow hlinks
      mbToMl := Env.resolveReserved_mbToMl hinv.wellFormed
        hloan hborrow hdisj hfuture hwLoan hwBorrow hlinks
      cmlToCmb := Env.resolveReserved_cmlToCmb hinv.wellFormed
        hloan hborrow hdisj hwLoan hwBorrow hto hlinks hlocal.bindingsWf
      cmbToCml := Env.resolveReserved_cmbToCml hinv.wellFormed
        hloan hborrow hdisj hwLoan hwBorrow hto hlinks hlocal.bindingsWf
      rlToRb := hreserved.rlToRb
      rbToRl := hreserved.rbToRl
      crlToCrb := hreserved.crlToCrb
      crbToCrl := hreserved.crbToCrl
      cmbContent := hcontents.1
      crlContent := hcontents.2
      loanUnique := Env.resolveReserved_loanUnique hinv.wellFormed.loanUnique
        hloan hdisj hwLoan hwBorrow hsequence hlinks
      borrowUnique := Env.resolveReserved_borrowUnique hinv.wellFormed.borrowUnique
        hloan hborrow hdisj hwLoan hwBorrow hlinks
      sbToSl := Env.resolveReserved_sbToSl hinv.wellFormed
        hloan hborrow hdisj hwLoan hwBorrow hto hlinks hcurrent hsequence
        hlocal.bindingsWf hnosb }
  have hpairs : Env.CyclicPairsSameFrame Ω₂ := by
    have hsame := hinv.cyclicPairsSameFrame.2 hloan hborrow
    refine Env.CyclicPairsSameFrame.envWrite₂
      hinv.cyclicPairsSameFrame hinv.wellFormed hw₂ hwLoan hwBorrow ?_
    by_cases hcur : π_l.pos < Ω.curFrame.bindings.length
    · exact .inl ⟨hcur, hsame.mp hcur⟩
    · exact .inr ⟨hcur, fun hb => hcur (hsame.mpr hb)⟩
  exact ⟨Ω₂, out, ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
    { group := hinv.group
      endable := hlocal.endable
      allValid := hl₂
      outerFrozen := hf₂
      bcEnd := ⟨Ω₂.toBC, rfl, he₂⟩
      wellFormed := hw₂
      anonDroppable := hlocal.anonDroppable
      cyclicPairsSameFrame := hpairs
      cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.reserved_resolution
        hinv.cyclicResPairsUnderVar hinv.wellFormed hw₂
        hloan hborrow hdisj hwLoan hwBorrow hsequence hto hlinks
      borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
      hiddenInv := (by
          have hrestCov : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω₂ ∧
              Ω₂.TransportHiddenFree := by
            -- TODO(exadt-w3): after resolving a cyclic reservation
            -- (ReorgEnd-CyclicReservedBorrow): (1) the cyclic-set coverage and (2) the transport
            -- hidden-freeness: the current value moves from `π_l ++ [loan]` to `π_b ++ [deref]`,
            -- subtyped to the promised views (interior: `Env.HeadReadsBackFree` given the BC side,
            -- `Value.HeadReadsBackFree … out … current`); the new mutable pair's transport clause
            -- needs the loan's future views `f_l :: ts_l` free of `hidden_adt(current)` (clause 6
            -- of the cyclic reserved loan); not handled by any invariant: the pairs whose content
            -- encloses `π_b ++ [deref]` gain `hidden_adt(current)`, which their views / content
            -- image must avoid.
            exact sorry
          have hrest : out.retained.toFinset ⊆ current.hiddenOf.toFinset ∧
              Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω₂ ∧ Ω₂.TransportHiddenFree := by
            refine ⟨?_, hrestCov⟩
            rw [hretained]
            exact Multiset.toFinset_subset.mpr (Multiset.subset_of_le (Multiset.le_add_left _ _))
          have hcurSub : current.hiddenOf.toFinset ⊆ Γ.hidden := by
            have h := hloan.hiddenOf_subset.trans hinv.hiddenInv.hiddenSub
            simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using h
          have hsub : Ω₂.hiddenOf.toFinset ⊆ Γ.hidden := by
            refine hwLoan.hiddenOf_toFinset_subset₂ hloan hwBorrow hrBorrow
              hinv.hiddenInv.hiddenSub ?_ ?_
            case refine_1 =>
              intro x hx
              simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val,
                zero_add, Multiset.coe_toList] at hx
              exact hcurSub hx
            case refine_2 =>
              intro x hx
              have hx' : x ∈ out.hiddenOf.toFinset := by
                simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
              exact hcurSub (hsequence.hiddenOf_toFinset_subset hrest.1 hx')
          have hdistinct : Ω₂.HiddenListsDistinct := by
            refine hwLoan.hiddenListsDistinct₂ hloan hwBorrow hrBorrow
              hinv.hiddenInv.hiddenDistinct ?_
            simp only [Value.hiddenAdtM, hsequence.hiddenAdtM_eq, zero_add, add_zero, le_refl]
          exact ⟨hsub, hdistinct, hrest.2.1, hrest.2.2,
            (by
              have hcur : current.HiddenRBs (Γ.killSet Alpha) :=
                (hinv.hiddenInv.hiddenRBs.read hloan).of_read
                  (.cyclicResLoan rfl rfl (.base rfl rfl))
              have houtOk : out.RBsHiddenOk (Γ.killSet Alpha) := by
                -- TODO(exadt-w3): needs the future-view L-RB conjunct of hidden_wf (being added to the
                -- reference), at the reserved borrows of the latest stored view (`toBC` of the restored
                -- value); its reserved borrows at BC-hidden positions also need the transport to keep them.
                exact sorry
              have houtOkβ : out.RBsHiddenBorrowOk (Γ.killSet Alpha) := by
                -- TODO(exadt-w3): the borrow-lifetime clause of L-RB for the restored reserved borrows
                -- whose `α₀` is hidden (`Γ ⊢ dead(β') ∨ α₀ ≤ β'`): not given by the future-view L-RB
                -- conjunct (hidden-implication parts only); decision pending.
                exact sorry
              exact (hinv.hiddenInv.hiddenRBs.write
                (Value.HiddenRBs.ghost Value.HiddenRBs.mutLoan) hwLoan).write
                (Value.HiddenRBs.mutBorrow (hsequence.hiddenRBs hcur houtOk houtOkβ)) hwBorrow),
            -- TODO(exadt-w3): `ReorgHiddenInv.futureViews` after resolving a cyclic reservation: needs
            -- the restoration tracking (restored reserved borrows against the views).
            sorry⟩) },
    hn₂, hhard, hcount, hmass,
    ((hwBorrow.read_disjoint hdisj.symm).mpr hwLoan.read_written).append
      (.ghost rfl rfl (.base rfl rfl)),
    hwBorrow.read_written, hto⟩

/-- Resolve a disjoint cyclic reservation even while other hard obligations
    remain. Resolution preserves, but need not strictly decrease, hardCount. -/
theorem Env.ReorgInvariant.resolve_cyclicResBorrow_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_b f_l)
    (hdisj : Path.Disjoint π_l π_b) (hnoVar : PathElem.var ∉ π_b.projs)
    (hcurNoHard : BC.LftLive (Γ.killSet Alpha) β₀ → current.NoHardPendingIn (Γ.killSet Alpha)) :
    ∃ Ω' out,
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      (Ω.AllNoHard (Γ.killSet Alpha) → Ω'.AllNoHard (Γ.killSet Alpha)) ∧
      Ω'.cmbCount < Ω.cmbCount ∧
      Ω'.hardCountIn (Γ.killSet Alpha) ≤ Ω.hardCountIn (Γ.killSet Alpha) ∧
      EnvRead Ω' (π_l ++ [PathElem.loan]) (.mutLoan vis ℓ β₀ β_l f_l ts_l) ∧
      EnvRead Ω' π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) ∧
      out.toBC = latestFuture p ts_b := by
  obtain ⟨out, hs, ht, hw, hl, hc, hlinks, hf, hr⟩ :=
    hinv.restore_cyclicResBorrow_at hhid hloan hborrow hcurrent
  exact hinv.resolve_cyclicResBorrow_checked_of_sequence hhid hnosb hloan hborrow
    hcurrent hfuture hdisj hs ht hw hl hc hlinks hf hr hnoVar hcurNoHard

/-- No-hard current support discharges the restored sequence without generic
    ending transport; both same-ID updated reads and all preservation fields
    are supplied by the shared two-write construction. -/
theorem Env.ReorgInvariant.resolve_cyclicResBorrow_noHard_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_b f_l)
    (hdisj : Path.Disjoint π_l π_b)
    (hnh : current.NoHardPendingIn (Γ.killSet Alpha))
    (hnoVar : PathElem.var ∉ π_b.projs) :
    ∃ Ω' out,
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      (Ω.AllNoHard (Γ.killSet Alpha) → Ω'.AllNoHard (Γ.killSet Alpha)) ∧
      Ω'.cmbCount < Ω.cmbCount ∧
      Ω'.hardCountIn (Γ.killSet Alpha) ≤ Ω.hardCountIn (Γ.killSet Alpha) ∧
      EnvRead Ω' (π_l ++ [PathElem.loan]) (.mutLoan vis ℓ β₀ β_l f_l ts_l) ∧
      EnvRead Ω' π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) ∧
      out.toBC = latestFuture p ts_b := by
  obtain ⟨out, hs, ht, hw, hl, hc, hlinks, hf, hr⟩ :=
    hinv.restore_cyclicResBorrow_at_noHard hhid hloan hborrow hcurrent hnh
  exact hinv.resolve_cyclicResBorrow_checked_of_sequence hhid hnosb hloan hborrow
    hcurrent hfuture hdisj hs ht hw hl hc hlinks hf hr hnoVar (fun _ => hnh)

/-- A hard disjoint cyclic reservation first resolves, then gives back the
    resulting ordinary borrow. Only the second phase must decrease hardCount. -/
theorem Env.ReorgInvariant.end_cyclicResBorrow_disjoint_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular f_b f_l)
    (hdisj : Path.Disjoint π_l π_b)
    (hdead : BC.LftDead (Γ.killSet Alpha) (some β₀))
    (hreturn : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ (latestFuture p ts_b) f_b) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  obtain ⟨Ω₁, out, hresolve, hinv₁, hnosb₁, hhard, hcount, hmass, hloan₁, hborrow₁, hto⟩ :=
    hinv.resolve_cyclicResBorrow_checked hhid hnosb hloan hborrow hcurrent hfuture hdisj
      (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
        (fun hf => hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)))
      (fun hβ₀ => absurd hβ₀ hdead.not_live)
  have htyped : HasType D Δ (Γ.killSet Alpha) ∅ out f_l := by
    refine HasType.trans_ext (HasType.of_subtype ?_) hfuture
    rw [hto]
    exact hreturn
  have hfutureAny : ∀ {π : Path} {vis' : Bool} {α_l : Lifetime}
      {f : BC.Value} {ts : List BC.Value},
      EnvRead Ω₁ π (.mutLoan vis' ℓ β₀ α_l f ts) →
      HasType D Δ (Γ.killSet Alpha) ∅ out f := by
    intro π vis' α_l f ts hr
    have hpath := hinv₁.wellFormed.loanUnique hloan₁ hr rfl rfl
    subst π
    cases hloan₁.det hr
    exact htyped
  rcases hinv₁.end_mutBorrow_dead_checked hhid hborrow₁ hdead hfutureAny hnosb₁ with
    ⟨π_l', Ω₂, v, α, p₀', p', c₀', c', ηs, hsteps, hb, hl, hvalid, hlt, htarget, hinv₂,
      hnosb₂⟩ |
    ⟨Ω₂, k, p₀', p', c₀', c', v, hsteps, hb, hvalid, hlt, htarget, hinv₂, hnosb₂⟩
  · exact ⟨Ω₂, hresolve.trans hsteps, hinv₂, hnosb₂, lt_of_lt_of_le hlt hmass, htarget⟩
  · exact ⟨Ω₂, hresolve.trans hsteps, hinv₂, hnosb₂, lt_of_lt_of_le hlt hmass, htarget⟩

/-- **W7** — one dissolution step.

    The trimmed “kill” branch of `Env.ReorgInvariant.end_mutBorrow`: a broken
    cycle supplies a *disjoint* borrow/loan pair (`Env.brokenCycle_disjoint`),
    `Env.ReorgInvariant.restore_cyclicMutBorrow_at_noHard` supplies the value to write
    back, and `Env.ReorgInvariant.preserve_dissolve` carries the invariant
    across the two writes. -/
private theorem Env.ReorgInvariant.dissolve_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hhard : Ω.AllNoHard (Γ.killSet Alpha))
    (hpayloads : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hbroken : ¬ Ω.ClosedCycles) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.AllNoHard (Γ.killSet Alpha) ∧
      Ω'.cmbCount < Ω.cmbCount := by
  have hwf := hinv.wellFormed
  obtain ⟨π_l, π_b, vis₀, ℓ, Α₀, α₀, β, σ_f, τ_p_0, τ_p, τ_c_0, τ_c, σs, v_c,
      hloan₀, hborrow, _htype, hdisjRule⟩ :=
    Env.brokenCycle_disjoint hwf hbroken
  have hcurrentNoHard := hhard.read hborrow
  obtain ⟨π_l', vis, α_l, τ_f, τs, hloan, _hdichotomy,
      v_f, hsequence, hto_r, hwf_r, hvalid_r, hclean_r, hlinks_r,
      hfrozen_r, hretEq_r⟩ :=
    hinv.restore_cyclicMutBorrow_at_noHard hhid hborrow hcurrentNoHard
  /- The partner loan the no-hard restorer finds is the very loan whose
     cycle is broken: cyclic mutable loans are unique per identifier. -/
  have hloanPath : π_l' = π_l := hwf.cmlUnique hloan₀ hloan
  subst π_l'
  have hloanValue := EnvRead.det hloan₀ hloan
  injection hloanValue with _hvis _hℓ _hα _hτf _hτs
  subst vis₀
  subst α₀
  subst σ_f
  subst σs
  have hdisj : Path.Disjoint π_l π_b := ⟨hdisjRule.2, hdisjRule.1⟩
  have hborrowWf := Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf
  have hborrowValid := hinv.allValid.read hborrow
  have hloanValid := hinv.allValid.read hloan
  obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
  rw [← hto] at hend
  have hβPending : BC.LftDead (Γ.killSet Alpha) β := hborrowWf.2.1
  /- The two writes of `ReorgEnd-CyclicMutableBorrow`. -/
  obtain ⟨Ω₁, hwrite_b⟩ :=
    hborrow.write_exists (new := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c _)
  have hloan₁ : EnvRead Ω₁ π_l
      (.cyclicMutLoan vis ℓ Α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  obtain ⟨Ω₂, hwrite_l⟩ :=
    hloan₁.write_exists
      (new := if vis then Value.fakeMutLoan α_l v_f else v_f)
  /- `ReorgEnd-CyclicMutableBorrow` asks for the enclosing visible shared loans
     of the loan's position as an `OuterSharedLoans` walk; `Env.alphaAt` — the
     index `restore_cyclicMutBorrow_at_noHard` reports — is exactly what such a walk
     accumulates. A path crossing a type-variable wrapper would make the loan
     `Frozen`, and a cyclic mutable loan is never frozen. -/
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Γ.killSet Alpha) Ω ∅ π_src v_src P_src (Ω.alphaAt (Γ.killSet Alpha) π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := Γ.killSet Alpha)
        hwf.bindingsWf hwf.cmbHasCml hloan hwf.declsWf with hwalk | hfroz
    · exact hwalk
    · exact hfroz.elim
  have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω₂ :=
    .cyclicMutBorrow hborrow hloan hdisjRule hwrite_b hsrc houter
      hsequence hwrite_l
  /- Endability of the value written back. -/
  have hendable_r :
      (Value.cyclicMutLoan vis ℓ Α₀ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      v_f.Endable D Δ (Γ.killSet Alpha) := by
    intro hold
    simp only [Value.Endable] at hold
    exact Value.Endable.of_toBC hto_r
      (fun γ hmem => by
        change γ ∈ (Γ.killSet Alpha).frozen at hmem
        exact (Finset.mem_filter.mp hmem).1) (fun hγ => (Γ.killSet Alpha).hiddenLive hγ) hwf_r hinv.group hold hinv.wellFormed.declsWf
  /- Lifetime validity. -/
  have hdeadValid :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v_c.hiddenOf.toList).AllValidLifetimes Γ :=
    ⟨trivial, hborrowValid.2.2.1, hborrowValid.2.2.2.1, hborrowValid.2.2.2.2.1,
      hborrowValid.2.2.2.2.2.1⟩
  have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ :=
    hwrite_b.allValid hinv.allValid hborrow hdeadValid
  have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
    refine hwrite_l.allValid hvalid₁ hloan₁ ?_
    cases vis with
    | true =>
        show (Value.fakeMutLoan α_l v_f).AllValidLifetimes Γ
        exact ⟨hloanValid.1, hvalid_r⟩
    | false =>
        show v_f.AllValidLifetimes Γ
        exact hvalid_r
  /- The BC end point does not move: at `π_b` this is the same `End-MutableBorrow`
     step the give-back takes, and at `π_l` the BC image is literally unchanged
     because the restored value realizes the loan's latest future view. -/
  have htarget₁ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca
      hend hborrow hwrite_b (by
        intro target hold
        simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
          BC.Value.EndLifetimes.mutBorrow_none_left hβPending
            (by simpa only [Value.toBC] using hold))
  have htarget₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca
      htarget₁ hloan₁ hwrite_l (by
        intro target hold
        cases vis with
        | true =>
            show BC.Value.EndLifetimes D (Γ.killSet Alpha)
              (Value.fakeMutLoan α_l v_f).toBC target
            simp only [Value.toBC]
            rw [hto_r]
            simpa only [Value.toBC] using hold
        | false =>
            show BC.Value.EndLifetimes D (Γ.killSet Alpha) v_f.toBC target
            rw [hto_r]
            simpa only [Value.toBC] using hold)
  have hfrozen₁ : Env.OuterFramesFrozen Γ Ω₁ :=
    /- The `π_b` write is settled by the frame dichotomy: an outer-frame
       `CMB ℓ β τ_p_0 τ_p τ_c_0 τ_c v_c` has frozen types and pins, and the
       replacement `DMB ∅ τ_p_0 τ_p τ_c_0 τ_c` mentions nothing else. -/
    hinv.outerFrozen.envWrite hborrow hwrite_b
      (fun hold => ⟨trivial, hold.2.2.1, hold.2.2.2.1, hold.2.2.2.2.1,
        hold.2.2.2.2.2.1⟩)
  have hfrozen₂ : Env.OuterFramesFrozen Γ Ω₂ := by
    by_cases hcur : π_l.pos < Ω.curFrame.bindings.length
    case pos =>
      /- Inside the current frame the write is invisible to the invariant. -/
      exact hfrozen₁.envWrite_of_lt hwrite_l
        (by rw [hwrite_b.curFrame_bindings_length]; exact hcur)
    case neg =>
      /- Outside it, `restore_cyclicMutBorrow_at_noHard` reports the restored
         value as frozen: `Env.CyclicPairsSameFrame` puts the partner borrow
         outside the current frame too, so its retained value is frozen, and so
         are the loan's future views. -/
      refine hfrozen₁.envWrite hloan₁ hwrite_l (fun hold => ?_)
      cases vis with
      | true =>
          show Value.FrozenLifetimes Γ (Value.fakeMutLoan α_l v_f)
          exact ⟨hold.1, hfrozen_r hcur⟩
      | false =>
          show Value.FrozenLifetimes Γ v_f
          exact hfrozen_r hcur
  have hborrowNoHard := hhard.read hborrow
  have hretainedNoHard : v_c.NoHardPendingIn (Γ.killSet Alpha) := hborrowNoHard
  have hrestoredNoHard : v_f.NoHardPendingIn (Γ.killSet Alpha) := by
    rw [← Value.hardCountIn_eq_zero_iff_noHard]
    have hle := Value.hardCountIn_le_of_forall hclean_r
    have hzero : v_c.hardCountIn (Γ.killSet Alpha) = 0 :=
      Value.hardCountIn_eq_zero_iff_noHard.mpr hretainedNoHard
    omega
  obtain ⟨hinv₂, hnosb₂⟩ :=
    hinv.preserve_dissolve hhid hnosb hborrow hloan hdisj hwrite_b
      hsequence hto_r hwf_r hendable_r hrestoredNoHard hlinks_r hwrite_l
      hvalid₂ hfrozen₂ htarget₂ (by
        rw [hretEq_r]
        exact Multiset.toFinset_subset.mpr (Multiset.subset_of_le (Multiset.le_add_left _ _)))
  /- No hard obligation is reintroduced: the value written back carries no more
     of them than the retained value did, which carried none. -/
  have hdeadNoHard :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v_c.hiddenOf.toList).NoHardPendingIn (Γ.killSet Alpha) := trivial
  have hhard₁ : Ω₁.AllNoHard (Γ.killSet Alpha) :=
    EnvWrite.allNoHard hhard hborrow hdeadNoHard hwrite_b
  have hhard₂ : Ω₂.AllNoHard (Γ.killSet Alpha) := by
    refine EnvWrite.allNoHard hhard₁ hloan₁ ?_ hwrite_l
    cases vis with
    | true =>
        show (Value.fakeMutLoan α_l v_f).NoHardPendingIn (Γ.killSet Alpha)
        exact hrestoredNoHard
    | false =>
        show v_f.NoHardPendingIn (Γ.killSet Alpha)
        exact hrestoredNoHard
  /- The measure: two writes at disjoint paths, and `Env.cmbCount_write_balance`
     is an equality, so the bookkeeping closes by `omega`. -/
  have hbalance_b := Env.cmbCount_write_balance hborrow hwrite_b
  have hbalance_l := Env.cmbCount_write_balance hloan₁ hwrite_l
  have hborrowCount :
      (Value.cyclicMutBorrow ℓ Α₀ β τ_p_0 τ_p τ_c_0 τ_c v_c).cmbCount = 1 + v_c.cmbCount :=
    rfl
  have hdeadCount :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v_c.hiddenOf.toList).cmbCount = 0 := rfl
  have hloanCount :
      (Value.cyclicMutLoan vis ℓ Α₀ α_l τ_f τs).cmbCount = 0 := rfl
  have hgivenCount :
      (if vis then Value.fakeMutLoan α_l v_f else v_f).cmbCount
        = v_f.cmbCount := by
    cases vis with
    | true => rfl
    | false => rfl
  have hle : v_f.cmbCount ≤ v_c.cmbCount := hsequence.cmbCount_le
  rw [hborrowCount, hdeadCount] at hbalance_b
  rw [hloanCount, hgivenCount] at hbalance_l
  exact ⟨Ω₂, ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
    hinv₂, hnosb₂, hhard₂, by omega⟩
  case inr hpair =>
    obtain ⟨π_l, π_b, vis, ℓ, Α₁, β₀, β_l, β_b, f_l, f_b_0, f_b, p, ts_l, ts_b,
      current, hloan, hborrow, -, hfuture, hdisj⟩ := hpair
    have hcurrent := hinv.wellFormed.crlContent_hasType hloan hborrow
    obtain ⟨Ω₂, out, hsteps, hinv₂, hnosb₂, hhard₂, hcount, hmass, hloan₂, hborrow₂, hto⟩ :=
      hinv.resolve_cyclicResBorrow_noHard_checked hhid hnosb hloan hborrow hcurrent hfuture hdisj
        (hhard.read hloan).2.2
        (EnvRead.cyclicResBorrow_no_var_of_disjoint_closed_payloads
          hinv.wellFormed hpayloads hloan hborrow hdisj)
    exact ⟨Ω₂, hsteps, hinv₂, hnosb₂, hhard₂ hhard, hcount⟩

private theorem Env.ReorgInvariant.dissolve {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hhard : Ω.AllNoHard (Γ.killSet Alpha))
    (hpayloads : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hbroken : ¬ Ω.ClosedCycles) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.AllNoHard (Γ.killSet Alpha) ∧
      Ω'.cmbCount < Ω.cmbCount := by
  obtain ⟨Ω', hs, hi, hn, hh, hm⟩ := hinv.dissolve_checked hhid hnosb hhard hpayloads hbroken
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hh, hm⟩

/-- **W8** — the phase-3 loop: dissolve broken cycles until there are none.

    `Nat.strong_induction_on` on `Env.cmbCount`, branching on
    `Env.ClosedCycles`. No ordering discipline is needed: it does not matter
    whether a dissolve breaks further cycles, because the measure falls
    regardless. -/
theorem Env.dissolveRun_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hhard : Ω.AllNoHard (Γ.killSet Alpha))
    (hpayloads : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.AllNoHard (Γ.killSet Alpha) ∧
      Ω'.ClosedCycles := by
  induction hmeasure : Ω.cmbCount using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hclosed : Ω.ClosedCycles
    · exact ⟨Ω, Relation.ReflTransGen.refl, hinv, hnosb, hhard, hclosed⟩
    · obtain ⟨Ω₁, hstep, hinv₁, hnosb₁, hhard₁, hlt⟩ :=
        hinv.dissolve_checked hhid hnosb hhard hpayloads hclosed
      have hpayloads₁ : ∀ {π name payload},
          EnvRead Ω₁ π (.var name payload) → payload.ClosedCycles :=
        (hstep.var_payload_property hpayloads hpayloads
          Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
      obtain ⟨Ω', hrest, hinv', hnosb', hhard', hclosed'⟩ :=
        ih (Ω₁.cmbCount) (by omega) hinv₁ hnosb₁ hhard₁ hpayloads₁ rfl
      exact ⟨Ω', Relation.ReflTransGen.trans hstep hrest,
        hinv', hnosb', hhard', hclosed'⟩

theorem Env.dissolveRun {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hhard : Ω.AllNoHard (Γ.killSet Alpha))
    (hpayloads : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.AllNoHard (Γ.killSet Alpha) ∧
      Ω'.ClosedCycles := by
  obtain ⟨Ω', hs, hi, hn, hh, hc⟩ := Env.dissolveRun_checked hinv hhid hnosb hhard hpayloads
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hh, hc⟩

end BorrowCheck.LLBCA

end
