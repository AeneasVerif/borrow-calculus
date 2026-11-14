module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.VarFrozenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.CmbCount
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.RestoreCyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveDissolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolveShared
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_b f_l)
    (hdisj : Path.Disjoint π_l π_b)
    {out : Value}
    (hsequence : subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
      Ω.loanSet current (p :: ts_b) out)
    (hto : out.toBC = latestFuture p ts_b)
    (hwout : out.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b)) true)
    (hlout : out.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hclean : ∀ Α : Finset Lifetime,
      (∀ α ∈ Α, BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α)) →
      out.hardCount Α ≤ current.hardCount Α)
    (hlinks : SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet current out)
    (hac : current.ACKept out)
    (hnoVar : PathElem.var ∉ π_b.projs)
    (hcurNoHard : BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ → current.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω)) :
    ∃ Ω' out,
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      (Ω.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) → Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω)) ∧
      Ω'.cmbCount < Ω.cmbCount ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ≤ Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      EnvRead Ω' π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) ∧
      EnvRead Ω' π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) ∧
      out.toBC = latestFuture p ts_b := by
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :=
    Env.outerSharedLoans_alphaAt_of_noVar hinv.wellFormed.bindingsWf
      hinv.wellFormed.cmbHasCml hborrow hnoVar hinv.wellFormed.declsWf
  obtain ⟨Ω₁, Ω₂, hwLoan, hwBorrow, hstep, hcount⟩ :=
    Env.cyclicResBorrow_step hloan hborrow hdisj hsrc houter hsequence
  have hrBorrow := (EnvWrite.read_disjoint hwLoan hdisj).mpr hborrow
  have hn₂ : Ω₂.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω) :=
    Env.resolveReserved_noHardShrBorrow hloan hwLoan hwBorrow hlinks hnosb
  have hhard : Ω.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) → Ω₂.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) := by
    intro hhard
    have hhLoan := hhard.read hloan
    have hhBorrow := hhard.read hborrow
    have hhCurrent : current.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) := hhLoan.2.2
    have hhOut : out.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) := by
      rw [← Value.hardCountIn_eq_zero_iff_noHard]
      have hle := Value.hardCountIn_le_of_forall hclean
      have hz := Value.hardCountIn_eq_zero_iff_noHard.mpr hhCurrent
      omega
    have hhNewLoan : (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) :=
      ⟨hhLoan.1, hhLoan.2.1⟩
    have hhNewBorrow : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b out).NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) :=
      ⟨hhBorrow, hhOut⟩
    exact EnvWrite.allNoHard (EnvWrite.allNoHard hhard hloan hhNewLoan hwLoan)
      hrBorrow hhNewBorrow hwBorrow
  have hmass : Ω₂.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ≤ Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    have h₁ := Env.hardCount_write_balance (Γ := (Env.hctx (Γ.killSet Alpha) Ω)) hloan hwLoan
    have h₂ := Env.hardCount_write_balance (Γ := (Env.hctx (Γ.killSet Alpha) Ω)) hrBorrow hwBorrow
    have hle := Value.hardCountIn_le_of_forall hclean
    simp only [Value.hardCountIn_eq _ (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current),
      Value.hardCountIn_mutLoan] at h₁
    simp only [Value.hardCountIn_eq _ (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b),
      Value.hardCountIn_mutBorrow] at h₂
    omega
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  have hcontained : Env.ContainedStep (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω₂ :=
    .double hloan hwLoan hrBorrow hwBorrow (fun _ => ⟨trivial, fun _ => trivial⟩) fun hallC =>
      have h := hloan.anchorsContained hallC
      ⟨⟨(hsequence.anchors h.1).kill _, (hac h.1).2 h.2⟩, fun α => (hsequence.anchors h.1).kill α⟩
  obtain ⟨hhidMem, hhw₂⟩ :=
    Env.HiddenWfEnd.directReorgEnd_selfref_hctx hstep hcontained hinv.hiddenWf
  have hctx₂ : Env.hctx (Γ.killSet Alpha) Ω₂ = Env.hctx (Γ.killSet Alpha) Ω :=
    id (ReorgEnd.hctx_eq (.single hstep))
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.killSet Alpha) Ω).live :=
    fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
  have hwfH : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω true :=
    hinv.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
        (TyVarCtx.WellFormed.hctx_of_declsWf hinv.wellFormed.declsWf (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)
          hinv.wellFormed.tyVarsWf)
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hlNewLoan : (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).AllValidLifetimes (Γ.extend Ω.hidden []) :=
    ⟨hlLoan.1, hlLoan.2.1, hlLoan.2.2.2.2.1, hlLoan.2.2.2.2.2⟩
  have hlNewBorrow : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b out).AllValidLifetimes
      (Γ.extend Ω.hidden []) :=
    ⟨hlBorrow.1, hlBorrow.2.1, hlBorrow.2.2.2.1, hlBorrow.2.2.2.2.1, hlout⟩
  have hl₁ : ∀ q ∈ Ω₁.bindings, q.2.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    hwLoan.allValid_in (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hinv.allValid r hr)) hlNewLoan
  have hl₂ : Env.AllValidLifetimes Γ Ω₂ := by
    unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [BC.LftCtx.extend_nil_congr Γ hhidMem]
    exact hwBorrow.allValid_in hl₁ hlNewBorrow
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
  have houtNoHard : BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ → out.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    intro hβ₀
    rw [← Value.hardCountIn_eq_zero_iff_noHard]
    have hle := Value.hardCountIn_le_of_forall hclean
    have hz := Value.hardCountIn_eq_zero_iff_noHard.mpr (hcurNoHard hβ₀)
    omega
  obtain ⟨hlocal, hallΞ₂, hdropΞ₂⟩ := Env.preserve_cyclicResBorrow_local
    (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
    (Γh := Env.hctx (Γ.killSet Alpha) Ω) hinv.wellFormed.declsWf
    (fun α hα => by rw [hk0]; exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
    (by rw [hk0]; exact hinv.wellFormed.bindingsWf)
    (by rw [hk0]; exact hinv.endableOrNoHardΞ)
    (by rw [hk0]; exact hinv.anonDroppable) hinv.allValid
    hloan hborrow hdisj hto (by rw [hk0]; exact hwout) hwLoan hwBorrow hnoVar hlout
    (by rw [hk0]; exact hliveΞ)
    (by
      rw [hk0]
      intro η hη
      rw [hsequence.hidden_eq] at hη
      exact hloan.hiddenLive_hctx _ η hη)
    (by
      rw [hk0]
      exact hsequence.anchorsDead
        (Value.AnchorsDead.hctx_iff_hctx.mp (hloan.anchorsContained hinv.hiddenWf.2.2.2.2).1))
    houtNoHard
  rw [hk0] at hlocal hallΞ₂ hdropΞ₂
  have hreserved := Env.resolveReserved_reservedPairs hwfH
    hloan hborrow hdisj hwLoan hwBorrow hto hlinks (Env.hctx_idem _ _)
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
  have hΞ₂ : Env.hctx (Env.hctx (Γ.killSet Alpha) Ω) Ω₂ = Env.hctx (Γ.killSet Alpha) Ω :=
    Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep))
  have hw₂ : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω₂ true :=
    { declsWf := hwfH.declsWf
      tyVarsWf := hwfH.tyVarsWf
      bindingsWf := by simp only [hΞ₂]; exact hlocal
      symbolicAgreement := fun hr hr' => by
        obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
        obtain ⟨ρ', visible', lv', hs', he'⟩ := hsymOrigin hr'
        exact he.trans ((hwfH.symbolicAgreement hs hs').trans he'.symm)
      symbolicConditionalAgreement := fun hr hr' => by
        obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
        obtain ⟨ρ', child, pin, other, hs'⟩ := hcondOrigin hr'
        exact he.trans (hwfH.symbolicConditionalAgreement hs hs')
      conditionalAgreement := fun hr hr' => by
        obtain ⟨ρ, child, pin, other, hs⟩ := hcondOrigin hr
        obtain ⟨ρ', child', pin', other', hs'⟩ := hcondOrigin hr'
        exact hwfH.conditionalAgreement hs hs'
      mlToMbH := by
        simp only [hΞ₂]
        exact Env.resolveReserved_mlToMb hwfH (Env.hctx_le_of_eq (Env.hctx_idem _ _))
          hloan hborrow hdisj hfuture hwLoan hwBorrow hlinks
      mbToMlH := by
        simp only [hΞ₂]
        exact Env.resolveReserved_mbToMl hwfH (Env.hctx_le_of_eq (Env.hctx_idem _ _))
          hloan hborrow hdisj hfuture hwLoan hwBorrow hlinks
      cmlToCmbH := by
        simp only [hΞ₂]
        exact Env.resolveReserved_cmlToCmb hwfH (Env.hctx_le_of_eq (Env.hctx_idem _ _))
          hloan hborrow hdisj hwLoan hwBorrow hto hlinks
      cmbToCmlH := by
        simp only [hΞ₂]
        exact Env.resolveReserved_cmbToCml hwfH (Env.hctx_le_of_eq (Env.hctx_idem _ _))
          hloan hborrow hdisj hwLoan hwBorrow hto hlinks
      rlToRbH := by simp only [hΞ₂]; exact hreserved.rlToRb
      rbToRlH := by simp only [hΞ₂]; exact hreserved.rbToRl
      crlToCrbH := by simp only [hΞ₂]; exact hreserved.crlToCrb
      crbToCrlH := by simp only [hΞ₂]; exact hreserved.crbToCrl
      loanUnique := Env.resolveReserved_loanUnique hwfH.loanUnique
        hloan hdisj hwLoan hwBorrow hsequence hlinks
      borrowUnique := Env.resolveReserved_borrowUnique hwfH.borrowUnique
        hloan hborrow hdisj hwLoan hwBorrow hlinks
      sbToSlH := by
        simp only [hΞ₂]
        exact Env.resolveReserved_sbToSl hwfH (Env.hctx_idem _ _)
          hloan hborrow hdisj hwLoan hwBorrow hto hlinks hcurrent hsequence
          hlocal hnosb }
  have hX₂ : ∀ x ∈ Ω₂.hidden, x ∉ (Γ.killSet Alpha).live := fun x hx =>
    Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha x ((hhidMem x).1 hx)
  have hwk₂ : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true :=
    hw₂.congr_hctx ((Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep))).trans hctx₂.symm)
        hinv.wellFormed.tyVarsWf
  have hendable₂ : Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω₂)
      (Env.hctx (Γ.killSet Alpha) Ω₂) Ω₂ :=
    Env.EndableOrNoHard.of_hctx_eq hctx₂ hallΞ₂
  have hdrop₂ : Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω₂) Ω₂ := by
    rw [hctx₂]
    exact hdropΞ₂
  exact ⟨Ω₂, out, ReorgEnd.CheckedAt.single hwfH hinv.cyclicResPairsUnderVar hstep hinv,
    { group := hinv.group
      endable := hendable₂
      allValid := hl₂
      bcEnd := ⟨Ω₂.toBC, rfl, he₂⟩
      wellFormed := hwk₂
      anonDroppable := hdrop₂
      cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.reserved_resolution
        hinv.cyclicResPairsUnderVar hwfH hw₂
        hloan hborrow hdisj hwLoan hwBorrow hsequence hto hlinks
      borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
      hiddenWf := hhw₂
      pinnedLinks :=
        (Env.resolveReserved_pinnedLinksAt hloan hborrow hdisj hwLoan hwBorrow hto hlinks
          (Env.AnnotationsWf.of_wellFormed hwfH.bindingsWf) hwk₂.borrowUnique
          hinv.pinnedLinks.at_hctx).toPinnedLinks_of_hctx_eq hctx₂
      varFrozen := hinv.varFrozen.two_writes hloan hwLoan hwBorrow
        (fun hm => hnoVar ((hinv.cyclicResPairsUnderVar hloan hborrow).mp hm)) hnoVar
        (by simp only [Call.varPayloads])
        (by simpa only [Call.varPayloads] using Call.sequence_varPayloads hsequence)
      anchorsAcyclic := hstep.anchorsAcyclicW hinv.anchorsAcyclic },
    (by rw [hctx₂]; exact hn₂), hhard, hcount, hmass,
    (hwBorrow.read_disjoint hdisj.symm).mpr hwLoan.read_written,
    hwBorrow.read_written, hto⟩

/-- Resolve a disjoint cyclic reservation even while other hard obligations
    remain. Resolution preserves, but need not strictly decrease, hardCount. -/
theorem Env.ReorgInvariant.resolve_cyclicResBorrow_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_b f_l)
    (hdisj : Path.Disjoint π_l π_b) (hnoVar : PathElem.var ∉ π_b.projs)
    (hcurNoHard : BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ → current.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω)) :
    ∃ Ω' out,
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      (Ω.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) → Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω)) ∧
      Ω'.cmbCount < Ω.cmbCount ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ≤ Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      EnvRead Ω' π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) ∧
      EnvRead Ω' π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) ∧
      out.toBC = latestFuture p ts_b := by
  obtain ⟨out, hs, ht, hw, hl, hc, hlinks, hac⟩ :=
    hinv.restore_cyclicResBorrow_at hloan hborrow hcurrent
  exact hinv.resolve_cyclicResBorrow_checked_of_sequence hnosb hloan hborrow
    hcurrent hfuture hdisj hs ht hw hl hc hlinks hac hnoVar hcurNoHard

/-- No-hard current support discharges the restored sequence without generic
    ending transport; both same-ID updated reads and all preservation fields
    are supplied by the shared two-write construction. -/
theorem Env.ReorgInvariant.resolve_cyclicResBorrow_noHard_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_b f_l)
    (hdisj : Path.Disjoint π_l π_b)
    (hnh : current.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω))
    (hnoVar : PathElem.var ∉ π_b.projs) :
    ∃ Ω' out,
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      (Ω.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) → Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω)) ∧
      Ω'.cmbCount < Ω.cmbCount ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ≤ Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      EnvRead Ω' π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) ∧
      EnvRead Ω' π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) ∧
      out.toBC = latestFuture p ts_b := by
  obtain ⟨out, hs, ht, hw, hl, hc, hlinks, hac⟩ :=
    hinv.restore_cyclicResBorrow_at_noHard hloan hborrow hcurrent hnh
  exact hinv.resolve_cyclicResBorrow_checked_of_sequence hnosb hloan hborrow
    hcurrent hfuture hdisj hs ht hw hl hc hlinks hac hnoVar (fun _ => hnh)

/-- A hard disjoint cyclic reservation first resolves, then gives back the
    resulting ordinary borrow. Only the second phase must decrease hardCount. -/
theorem Env.ReorgInvariant.end_cyclicResBorrow_disjoint_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_b f_l)
    (hdisj : Path.Disjoint π_l π_b)
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β₀))
    (hreturn : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ (latestFuture p ts_b) f_b) :
    ∃ Ω',
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  obtain ⟨Ω₁, out, hresolve, hinv₁, hnosb₁, hhard, hcount, hmass, hloan₁, hborrow₁, hto⟩ :=
    hinv.resolve_cyclicResBorrow_checked hnosb hloan hborrow hcurrent hfuture hdisj
      (hinv.wellFormed.envRead_no_var_of_not_frozen_hctx hborrow
        (fun hf => hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1)))
      (fun hβ₀ => absurd hβ₀ hdead.not_live)
  have hctx₁ : Env.hctx (Γ.killSet Alpha) Ω₁ = Env.hctx (Γ.killSet Alpha) Ω :=
    id (ReorgEnd.hctx_eq hresolve.toReorgEnd)
  have htyped : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω₁) ∅ out f_l := by
    unfold HasType
    rw [hto, hctx₁]
    exact BC.Subtype.trans hreturn hfuture
  have hfutureAny : ∀ {π : Path} {vis' : Bool} {α_l : Lifetime}
      {f : BC.Value} {ts : List BC.Value},
      EnvRead Ω₁ π (.mutLoan vis' ℓ β₀ α_l f ts) →
      HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω₁) ∅ out f := by
    intro π vis' α_l f ts hr
    have hpath := hinv₁.wellFormed.loanUnique hloan₁ hr rfl rfl
    subst π
    cases hloan₁.det hr
    exact htyped
  rcases hinv₁.end_mutBorrow_dead_checked hborrow₁ (by rw [hctx₁]; exact hdead) hfutureAny
      hnosb₁ with
    ⟨π_l', Ω₂, v, α, p₀', p', c₀', c', hsteps, hb, hl, hvalid, hlt, htarget, hinv₂, hnosb₂⟩ |
    ⟨Ω₂, k, p₀', p', c₀', c', v, hsteps, hb, hvalid, hlt, htarget, hinv₂, hnosb₂⟩
  · rw [hctx₁] at hsteps hlt
    exact ⟨Ω₂, hresolve.trans hsteps, hinv₂, hnosb₂, lt_of_lt_of_le hlt hmass, htarget⟩
  · rw [hctx₁] at hsteps hlt
    exact ⟨Ω₂, hresolve.trans hsteps, hinv₂, hnosb₂, lt_of_lt_of_le hlt hmass, htarget⟩

/-- **W7** — one dissolution step.

    The trimmed “kill” branch of `Env.ReorgInvariant.end_mutBorrow`: a broken
    cycle supplies a *disjoint* borrow/loan pair (`Env.brokenCycle_disjoint`),
    `Env.ReorgInvariant.restore_cyclicMutBorrow_at_noHard` supplies the value to write
    back, and `Env.ReorgInvariant.preserve_dissolve` carries the invariant
    across the two writes. -/
private theorem Env.ReorgInvariant.dissolve_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hhard : Ω.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω))
    (hpayloads : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hbroken : ¬ Ω.ClosedCycles) :
    ∃ Ω',
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) ∧
      Ω'.cmbCount < Ω.cmbCount := by
  have hwf := hinv.wellFormed
  obtain ⟨π_l, π_b, vis₀, ℓ, Α₀, α₀, β, σ_f, τ_p_0, τ_p, τ_c_0, τ_c, σs, v_c,
      hloan₀, hborrow, _htype, hdisjRule⟩ :=
    Env.brokenCycle_disjoint
      (hwf.congr_hctx (Env.hctx_idem _ _).symm (TyVarCtx.WellFormed.hctx_of_declsWf hwf.declsWf
        (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha) hwf.tyVarsWf)) (Env.hctx_le_of_eq (Env.hctx_idem _ _)) hbroken
  have hcurrentNoHard := hhard.read hborrow
  obtain ⟨π_l', vis, α_l, τ_f, τs, hloan, _hdichotomy,
      v_f, hsequence, hto_r, hwf_r, hvalid_r, hclean_r, hlinks_r, hac_r⟩ :=
    hinv.restore_cyclicMutBorrow_at_noHard hborrow hcurrentNoHard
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
  have hβPending : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) β := hborrowWf.2.1
  /- The two writes of `ReorgEnd-CyclicMutableBorrow`. -/
  obtain ⟨Ω₁, hwrite_b⟩ :=
    hborrow.write_exists (new := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c)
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
        OuterSharedLoans (Env.hctx (Γ.killSet Alpha) Ω) Ω ∅ π_src v_src P_src (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := (Env.hctx (Γ.killSet Alpha) Ω))
        hwf.bindingsWf hwf.cmbHasCml hloan hwf.declsWf with hwalk | hfroz
    · exact hwalk
    · exact hfroz.elim
  have hstep : DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω₂ :=
    .cyclicMutBorrow hborrow hloan hdisjRule hwrite_b hsrc houter
      hsequence hwrite_l
  /- Endability of the value written back. -/
  have hendable_r :
      (Value.cyclicMutLoan vis ℓ Α₀ α_l τ_f τs).Endable D Δ (Env.hctx (Γ.killSet Alpha) Ω) →
      v_f.Endable D Δ (Env.hctx (Γ.killSet Alpha) Ω) := by
    intro hold
    simp only [Value.Endable] at hold
    have h := Value.Endable.of_toBC (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
      hto_r (subset_refl _) hwf_r
      (fun α hα => by
        rw [BC.LftCtx.killSet_empty]
        exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
      (by rw [BC.LftCtx.killSet_empty]; exact hold)
    rwa [BC.LftCtx.killSet_empty] at h
  have hhidMem : ∀ a, a ∈ Ω₂.hidden ↔ a ∈ Ω.hidden := fun _ => hstep.hidden_perm.mem_iff
  /- Lifetime validity. -/
  have hdeadValid :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).AllValidLifetimes (Γ.extend Ω.hidden []) :=
    ⟨trivial, hborrowValid.2.2.1, hborrowValid.2.2.2.1, hborrowValid.2.2.2.2.1,
      hborrowValid.2.2.2.2.2.1⟩
  have hvalid₁ : ∀ q ∈ Ω₁.bindings, q.2.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    hwrite_b.allValid_in (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hinv.allValid r hr)) hdeadValid
  have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
    unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [BC.LftCtx.extend_nil_congr Γ hhidMem]
    refine hwrite_l.allValid_in hvalid₁ ?_
    cases vis with
    | true =>
        show (Value.fakeMutLoan α_l v_f).AllValidLifetimes (Γ.extend Ω.hidden [])
        exact ⟨hloanValid.1, hvalid_r⟩
    | false =>
        show v_f.AllValidLifetimes (Γ.extend Ω.hidden [])
        exact hvalid_r
  /- The BC end point does not move: at `π_b` this is the same `End-MutableBorrow`
     step the give-back takes, and at `π_l` the BC image is literally unchanged
     because the restored value realizes the loan's latest future view. -/
  have htarget₁ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca
      hend hborrow hwrite_b (by
        intro target hold
        simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
          BC.Value.EndLifetimes.mutBorrow_none_left (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hβPending))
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
  have hborrowNoHard := hhard.read hborrow
  have hretainedNoHard : v_c.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) := hborrowNoHard
  have hrestoredNoHard : v_f.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    rw [← Value.hardCountIn_eq_zero_iff_noHard]
    have hle := Value.hardCountIn_le_of_forall hclean_r
    have hzero : v_c.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) = 0 :=
      Value.hardCountIn_eq_zero_iff_noHard.mpr hretainedNoHard
    omega
  obtain ⟨hinv₂, hnosb₂⟩ :=
    hinv.preserve_dissolve hnosb hborrow hloan hdisj hwrite_b
      hsequence hto_r hwf_r hendable_r hrestoredNoHard hlinks_r hwrite_l
      hstep hac_r hvalid₂ htarget₂
  /- No hard obligation is reintroduced: the value written back carries no more
     of them than the retained value did, which carried none. -/
  have hdeadNoHard :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) := trivial
  have hhard₁ : Ω₁.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) :=
    EnvWrite.allNoHard hhard hborrow hdeadNoHard hwrite_b
  have hhard₂ : Ω₂.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) := by
    refine EnvWrite.allNoHard hhard₁ hloan₁ ?_ hwrite_l
    cases vis with
    | true =>
        show (Value.fakeMutLoan α_l v_f).NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω)
        exact hrestoredNoHard
    | false =>
        show v_f.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω)
        exact hrestoredNoHard
  /- The measure: two writes at disjoint paths, and `Env.cmbCount_write_balance`
     is an equality, so the bookkeeping closes by `omega`. -/
  have hbalance_b := Env.cmbCount_write_balance hborrow hwrite_b
  have hbalance_l := Env.cmbCount_write_balance hloan₁ hwrite_l
  have hborrowCount :
      (Value.cyclicMutBorrow ℓ Α₀ β τ_p_0 τ_p τ_c_0 τ_c v_c).cmbCount = 1 + v_c.cmbCount :=
    rfl
  have hdeadCount :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).cmbCount = 0 := rfl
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
  exact ⟨Ω₂, ReorgEnd.CheckedAt.single
      (hinv.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
        (TyVarCtx.WellFormed.hctx_of_declsWf hinv.wellFormed.declsWf (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)
          hinv.wellFormed.tyVarsWf)) hinv.cyclicResPairsUnderVar hstep hinv,
    hinv₂, hnosb₂, hhard₂, by omega⟩
  case inr hpair =>
    obtain ⟨π_l, π_b, vis, ℓ, Α₁, β₀, β_l, β_b, f_l, f_b_0, f_b, p, ts_l, ts_b,
      current, hloan, hborrow, hcurrent, hfuture, hdisj⟩ := hpair
    obtain ⟨Ω₂, out, hsteps, hinv₂, hnosb₂, hhard₂, hcount, hmass, hloan₂, hborrow₂, hto⟩ :=
      hinv.resolve_cyclicResBorrow_noHard_checked hnosb hloan hborrow hcurrent hfuture hdisj
        (hhard.read hloan).2.2
        (EnvRead.cyclicResBorrow_no_var_of_disjoint_closed_payloads
          hinv.wellFormed hpayloads hloan hborrow hdisj)
    exact ⟨Ω₂, hsteps, hinv₂, hnosb₂, hhard₂ hhard, hcount⟩

private theorem Env.ReorgInvariant.dissolve {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hhard : Ω.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω))
    (hpayloads : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hbroken : ¬ Ω.ClosedCycles) :
    ∃ Ω',
      ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) ∧
      Ω'.cmbCount < Ω.cmbCount := by
  obtain ⟨Ω', hs, hi, hn, hh, hm⟩ := hinv.dissolve_checked hnosb hhard hpayloads hbroken
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hh, hm⟩

/-- **W8** — the phase-3 loop: dissolve broken cycles until there are none.

    `Nat.strong_induction_on` on `Env.cmbCount`, branching on
    `Env.ClosedCycles`. No ordering discipline is needed: it does not matter
    whether a dissolve breaks further cycles, because the measure falls
    regardless. -/
theorem Env.dissolveRun_checkedAt {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hhard : Ω.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω))
    (hpayloads : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles) :
    ∃ Ω',
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) ∧
      Ω'.ClosedCycles := by
  induction hmeasure : Ω.cmbCount using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hclosed : Ω.ClosedCycles
    · exact ⟨Ω, Relation.ReflTransGen.refl, hinv, hnosb, hhard, hclosed⟩
    · obtain ⟨Ω₁, hstep, hinv₁, hnosb₁, hhard₁, hlt⟩ :=
        hinv.dissolve_checked hnosb hhard hpayloads hclosed
      have hpayloads₁ : ∀ {π name payload},
          EnvRead Ω₁ π (.var name payload) → payload.ClosedCycles :=
        (hstep.toChecked.var_payload_property hinv.varFrozen_hctx hpayloads hpayloads
          Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
      have hctx₁ : Env.hctx (Γ.killSet Alpha) Ω₁ = Env.hctx (Γ.killSet Alpha) Ω :=
        id (ReorgEnd.hctx_eq hstep.toReorgEnd)
      obtain ⟨Ω', hrest, hinv', hnosb', hhard', hclosed'⟩ :=
        ih (Ω₁.cmbCount) (by omega) hinv₁ hnosb₁ (by rw [hctx₁]; exact hhard₁) hpayloads₁ rfl
      rw [hctx₁] at hrest hhard'
      exact ⟨Ω', Relation.ReflTransGen.trans hstep hrest,
        hinv', hnosb', hhard', hclosed'⟩

/-- `Env.dissolveRun_checkedAt`, forgetting the run's witness. -/
theorem Env.dissolveRun_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hhard : Ω.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω))
    (hpayloads : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) ∧
      Ω'.ClosedCycles := by
  obtain ⟨Ω', hs, hi, hn, hh, hc⟩ := Env.dissolveRun_checkedAt hinv hnosb hhard hpayloads
  exact ⟨Ω', hs.toChecked, hi, hn, hh, hc⟩

theorem Env.dissolveRun {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hhard : Ω.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω))
    (hpayloads : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles) :
    ∃ Ω',
      ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) ∧
      Ω'.ClosedCycles := by
  obtain ⟨Ω', hs, hi, hn, hh, hc⟩ := Env.dissolveRun_checkedAt hinv hnosb hhard hpayloads
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hh, hc⟩

end BorrowCheck.LLBCA

end
