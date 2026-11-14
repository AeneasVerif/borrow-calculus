/- Bounded paired normalization inside an already selected hard activation.
   Source certificates are derived before any returned sequence is requested. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.VarFrozenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReservedActivation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivateShared
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Preservation part of a reserved activation with a supplied, physically
    proved sequence: the step is checked and the invariant is re-established. -/
theorem Env.ReorgInvariant.resBorrow_activate_invariant
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω_r : BC.Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_b f_l)
    (hs : subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
      Ω.loanSet current (p_b :: ts_b) returned)
    (hw : returned.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b)) true)
    (hl : returned.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hac : current.ACKept returned)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω₂ ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω₂ ∧
    Ω₂.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω₂) := by
  classical
  have hD := hinv.wellFormed.declsWf
  have hwfH : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω true :=
    hinv.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
        (TyVarCtx.WellFormed.hctx_of_declsWf hinv.wellFormed.declsWf (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)
          hinv.wellFormed.tyVarsWf)
  have hwCurrent : current.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true :=
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hD).2.2.2.1.to_empty_alpha
      (hHL := (hloan.append (.resLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _)
      (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
  have hlinks := subtypedValSequence.links hD
    (hwCurrent.mono_alpha (Finset.empty_subset _)) hs
    ((hloan.append (.resLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _)
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  have hkillLive : ∀ {a : Lifetime}, BC.LftLive (Γ.killSet Alpha) a → BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) a :=
    fun h => (Env.hctx_live_mem_iff _ _ _).2 (Or.inl h)
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Env.hctx (Γ.killSet Alpha) Ω) Ω ∅ π_src v_src P_src
          (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b) π_b := by
    rcases Env.outerSharedLoans_alphaAt (Γ := (Env.hctx (Γ.killSet Alpha) Ω))
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hborrow hD with hwalk | hf
    · exact hwalk
    · exact (hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1)).elim
  have hstep : DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω₂ :=
    .resBorrowActivate hloan hborrow hdead hdisj hsrc houter
      hs rfl rfl rfl rfl rfl rfl rfl hwLoan hwBorrow
  have hcontained : Env.ContainedStep (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω₂ :=
    .double hloan hwLoan hb₁ hwBorrow
      (fun _ => ⟨by
          simp only [apply_ite (Value.AnchorsContained _), Value.AnchorsContained,
            Value.activationMutLoan, Value.reservedFutureView, ite_self],
        fun _ => by
          simp only [apply_ite (Value.AnchorsDead _), Value.AnchorsDead,
            Value.activationMutLoan, Value.reservedFutureView, ite_self]⟩)
      fun hallC => by
        have h := hloan.anchorsContained hallC
        have hd := h.1
        rw [BC.LftCtx.kill_eq_of_dead hdead] at hd
        have hrd := hs.anchors hd
        have hmb : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b returned).AnchorsContained
              (Env.hctx (Γ.killSet Alpha) Ω) ∧
            ∀ α : Option Lifetime, (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b returned).AnchorsDead
              ((Env.hctx (Γ.killSet Alpha) Ω).kill α) :=
          ⟨⟨hrd.kill _, (hac hd).2 h.2⟩, fun α => hrd.kill α⟩
        cases res_b with
        | true => exact hmb
        | false => exact hmb
  obtain ⟨hhidMem, hhw₂⟩ :=
    Env.HiddenWfEnd.directReorgEnd_selfref_hctx hstep hcontained hinv.hiddenWf
  have hctx₂ : Env.hctx (Γ.killSet Alpha) Ω₂ = Env.hctx (Γ.killSet Alpha) Ω :=
    id (ReorgEnd.hctx_eq (.single hstep))
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.killSet Alpha) Ω).live :=
    fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
  have hnosb₂ : Ω₂.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω) :=
    Env.resBorrow_activation_noHardShr hloan hlinks hwLoan hwBorrow hnosb
  have hrHL : returned.HiddenLive (Env.hctx (Γ.killSet Alpha) Ω) := by
    intro η hη
    rw [hs.hidden_eq] at hη
    exact (hloan.append (.resLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _ η hη
  have hrAD : returned.AnchorsDead (Env.hctx (Γ.killSet Alpha) Ω) :=
    hs.anchorsDead (Value.AnchorsDead.hctx_iff_hctx.mp (hloan.resLoan_anchorsDead hinv.hiddenWf.2.2.2.2
      (Iff.rfl.mp hdead)))
  have hlocal := hinv.resBorrow_activation_local hloan hborrow hdead hdisj hw hto hl
    hrHL hrAD hwLoan hwBorrow
  have hlocal₁ := hinv.resBorrow_activation_loan_local hloan hdead hwLoan
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hlCurrentBC := toBC_allLive (hwCurrent.weak hD) hlLoan.2.2.2.2.1 rfl
  have hl₁ := hwLoan.allValid_in (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hinv.allValid r hr))
    (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
  have hl₂ : Env.AllValidLifetimes Γ Ω₂ := by
    unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [BC.LftCtx.extend_nil_congr Γ hhidMem]
    exact hwBorrow.allValid_in hl₁ (Value.resBorrow_activated_lifetimes hlBorrow hl)
  have hwf₂H := Env.activateReserved_wellFormed hwfH (Env.hctx_idem _ _) hloan hborrow hdisj hlinks
    hwLoan hwBorrow hlocal₁ hlocal hdead hcurrent hfuture hs hw hto hnosb
    (Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep)))
  have hX₂ : ∀ x ∈ Ω₂.hidden, x ∉ (Γ.killSet Alpha).live := fun x hx =>
    Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha x ((hhidMem x).1 hx)
  have hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true :=
    hwf₂H.congr_hctx ((Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep))).trans hctx₂.symm)
        hinv.wellFormed.tyVarsWf
  obtain ⟨hallΞ₂, hdropΞ₂⟩ := hinv.resBorrow_activation_killSide hloan hborrow hdead hdisj hw hto hl
    hrHL hrAD hwLoan hwBorrow
  have hendable₂ : Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω₂)
      (Env.hctx (Γ.killSet Alpha) Ω₂) Ω₂ :=
    Env.EndableOrNoHard.of_hctx_eq hctx₂ hallΞ₂
  have hdrop₂ : Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω₂) Ω₂ := by
    rw [hctx₂]
    exact hdropΞ₂
  have hLoanImage :
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).toBC =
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
  refine ⟨.single hwfH hinv.cyclicResPairsUnderVar hstep hinv,
    { group := hinv.group
      endable := hendable₂
      allValid := hl₂
      bcEnd := ⟨Ω₂.toBC, rfl, he₂⟩
      wellFormed := hwf
      anonDroppable := hdrop₂
      cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.transfer_two_writes
        hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan hwLoan hb₁ hwBorrow
        ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
          (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
        ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hborrow
          (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
        (by simp only [Value.activationMutLoan, Value.reservedFutureView,
              apply_ite Call.varPayloads, Call.varPayloads, ite_self])
        (by simp only [Call.varPayloads])
        (by simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
              using Call.sequence_varPayloads hs)
      borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
      hiddenWf := hhw₂
      pinnedLinks :=
        (Env.activateReserved_pinnedLinksAt hloan hborrow hdisj hlinks hto hwLoan hwBorrow hwfH
          hwf.borrowUnique hinv.pinnedLinks.at_hctx).toPinnedLinks_of_hctx_eq hctx₂
      varFrozen := hinv.varFrozen.two_writes hloan hwLoan hwBorrow
        ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
          (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
        ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hborrow
          (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
        (by simp only [Value.activationMutLoan, Value.reservedFutureView,
              apply_ite Call.varPayloads, Call.varPayloads, ite_self])
        (by simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
              using Call.sequence_varPayloads hs)
      anchorsAcyclic := hstep.anchorsAcyclicW hinv.anchorsAcyclic }, by rw [hctx₂]; exact hnosb₂⟩

/-- Execute the existing paired activation with a supplied, physically proved
    sequence. This separates preservation from materialization. -/
theorem Env.ReorgInvariant.resBorrow_activate_from_sequence_checked
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω_r : BC.Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_b f_l)
    (hs : subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
      Ω.loanSet current (p_b :: ts_b) returned)
    (hw : returned.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b)) true)
    (hl : returned.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hto : returned.toBC = latestFuture p_b ts_b) (hac : current.ACKept returned)
    (hmass : returned.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ≤ current.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω₂ ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω₂ ∧
    Ω₂.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω₂) ∧
    Ω₂.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
  classical
  have hD := hinv.wellFormed.declsWf
  obtain ⟨hchk, hinv₂, hnosb₂⟩ := hinv.resBorrow_activate_invariant hnosb hloan hborrow hdead
    hdisj hcurrent hfuture hs hw hl hto hac hwLoan hwBorrow
  refine ⟨hchk, hinv₂, hnosb₂, ?_⟩
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  have hbalanceL := Env.hardCount_write_balance (Γ := Env.hctx (Γ.killSet Alpha) Ω) hloan hwLoan
  have hbalanceB := Env.hardCount_write_balance (Γ := Env.hctx (Γ.killSet Alpha) Ω) hb₁ hwBorrow
  have hn : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀ := fun h => hdead.not_live h
  have hcountL :
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).hardCountIn
          (Env.hctx (Γ.killSet Alpha) Ω) =
      (if ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ then 1 else 0) +
        (if ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) (β_l.getD β₀) then 1 else 0) := by
    cases res with
    | false => exact Value.activationMutLoan_hardCountIn
    | true =>
        rw [Value.hardCountIn_eq]
        exact Value.activationMutLoan_hardCountIn
  have hcountB :
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) =
      (if ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ then 1 else 0) +
        returned.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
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
  have hfallback := activationFuture_count_le (Env.hctx (Γ.killSet Alpha) Ω) β₀ β_l
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hD).2.1
  omega

/-- Materialize the current from its actual no-hard certificate, then activate
    the selected pair without calling the unrestricted transport helper. -/
theorem Env.ReorgInvariant.resBorrow_activate_noHard_checked
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_b f_l)
    (hnh : current.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω)) :
    ∃ Ω₁ Ω₂ returned,
      subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
        Ω.loanSet current (p_b :: ts_b) returned ∧
      returned.toBC = latestFuture p_b ts_b ∧
      returned.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b)) true ∧
      returned.AllValidLifetimes (Γ.extend Ω.hidden []) ∧
      (∀ Α : Finset Lifetime, (∀ α ∈ Α, BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α)) →
        returned.hardCount Α ≤ current.hardCount Α) ∧
      SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet current returned ∧
      EnvWrite Ω π_l
        (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
          (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁ ∧
      EnvWrite Ω₁ π_b
        (if res_b then
          .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
        else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂ ∧
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω₂ ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω₂) ∧
      Ω₂.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
  have hD := hinv.wellFormed.declsWf
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hrCurrent := hloan.append (.resLoan rfl rfl (.base rfl rfl))
  have hcurWf : current.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true :=
    hwLoan.2.2.2.1.to_empty_alpha (hHL := hrCurrent.hiddenLive_hctx _) (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
  have hcurWfA := hcurWf.mono_alpha (Finset.empty_subset
    (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b)))
  have hseq : subtypeSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
      current.toBC (p_b :: ts_b) :=
    ⟨BC.Subtype.of_empty_alpha hcurrent, hwBorrow.2.2.2.2.1⟩
  obtain ⟨returned, hs, ht, hw, hl, hc, -, hac⟩ :=
    transportNoHardSubtypeSequenceBackwardRes (hHL := hrCurrent.hiddenLive_hctx _) hD
    (hAD := hloan.resLoan_anchorsDead hinv.hiddenWf.2.2.2.2 hdead)
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet) Finset.Subset.rfl hrCurrent.loanSet_subset
    hcurWfA hnh rfl hlLoan.2.2.2.2.1
    (by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hlBorrow.2.2.2.2.1
      · exact hlBorrow.2.2.2.2.2.2.2 τ hτ) hseq
  have hto : returned.toBC = latestFuture p_b ts_b := by simpa [latestFuture] using ht
  obtain ⟨Ω₁, hwL⟩ := hloan.write_exists
    (new := if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l)
  have hb₁ := (hwL.read_disjoint hdisj).mpr hborrow
  obtain ⟨Ω₂, hwB⟩ := hb₁.write_exists
    (new := if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
  obtain ⟨hsteps, hi, hn, hm⟩ := hinv.resBorrow_activate_from_sequence_checked hnosb
    hloan hborrow hdead hdisj hcurrent hfuture hs hw hl hto hac
    (Value.hardCountIn_le_of_forall hc) hwL hwB
  exact ⟨Ω₁, Ω₂, returned, hs, hto, hw, hl, hc,
    subtypedValSequence.links hD hcurWfA hs (hrCurrent.hiddenLive_hctx _), hwL, hwB, hsteps, hi, hn, hm⟩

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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π_l π_b π_i : Path} {res res_b res_b_i vis : Bool} {ℓ k : LoanId}
    {α₀ α_b β₀ a₀ a_b b₀ : Lifetime}
    {β_l b_l α_l β_b a_l b_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b p_i f_i p_ib f_ib_0 f_ib : BC.Value}
    {ts_l ts_b ts_i ts_ib : List BC.Value} {current : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hloan : EnvRead Ω π_l
      (.resLoan res ℓ α₀ α_l p_l
        (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hinnerBorrow : EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib))
    (hinnerDead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some a₀))
    (hpromise : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ p_i p_ib)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_ib f_i)
    (hnh : current.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω))
    (houterPos : π_l.pos ≠ π_b.pos)
    (hinnerLoanPos : π_i.pos ≠ π_l.pos)
    (hinnerBorrowPos : π_i.pos ≠ π_b.pos) :
    ∃ Ω_n,
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω_n ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω_n ∧
      Ω_n.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω_n) ∧
      Ω_n.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      EnvRead Ω_n π_l
        (.resLoan res ℓ α₀ α_l p_l (.activationMutLoan true k b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l) ∧
      EnvRead Ω_n π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) := by
  have hinner := hloan.append (.resLoan rfl rfl (.base rfl rfl))
  have hwInner := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hinner hinv.wellFormed.declsWf
  have htyped : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p_ib :=
    BC.Subtype.trans (hwInner.2.2.2.2.2.2.2.1 rfl).2.1 hpromise
  have hdisj : Path.Disjoint (π_l ++ [PathElem.loan]) π_i :=
    Path.disjoint_of_pos_ne (by simpa using hinnerLoanPos.symm)
  obtain ⟨Ω₁, Ω_n, returned, hs, ht, hw, hl, hc, hlinks,
      hwL, hwB, hsteps, hi, hn, hm⟩ :=
    hinv.resBorrow_activate_noHard_checked hnosb hinner hinnerBorrow hinnerDead
      hdisj htyped hfuture hnh
  have hwL' : EnvWrite Ω (π_l ++ [PathElem.loan]) (.activationMutLoan true k b₀ b_l f_i ts_i) Ω₁ := by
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π_l π_b π_i : Path} {res res_b res_b_i vis : Bool} {ℓ k : LoanId}
    {α₀ α_b β₀ a₀ a_b b₀ : Lifetime}
    {β_l b_l α_l β_b a_l b_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b p_i f_i p_ib f_ib_0 f_ib : BC.Value}
    {ts_l ts_b ts_i ts_ib : List BC.Value} {current : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hloan : EnvRead Ω π_l
      (.resLoan res ℓ α₀ α_l p_l
        (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hinnerBorrow : EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hinnerDead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some a₀))
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅
      (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) p_b)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_b f_l)
    (hpromise_i : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ p_i p_ib)
    (hfuture_i : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_ib f_i)
    (hnh : current.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω))
    (hb₀ : BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) b₀)
    (hb_l : BC.LftLiveOpt (Env.hctx (Γ.killSet Alpha) Ω) b_l)
    (houterPos : π_l.pos ≠ π_b.pos)
    (hinnerLoanPos : π_i.pos ≠ π_l.pos)
    (hinnerBorrowPos : π_i.pos ≠ π_b.pos) :
    ∃ Ω',
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω_r := by
  obtain ⟨Ω_n, hsteps_n, hi_n, hn_n, hm_n, hl_n, hb_n⟩ :=
    hinv.normalize_hidden_resLoan_current hnosb hloan hborrow hinnerBorrow hinnerDead
      hpromise_i hfuture_i hnh houterPos hinnerLoanPos hinnerBorrowPos
  have htyped : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ (.activationMutLoan true k b₀ b_l f_i ts_i) p_b := by
    simpa only [HasType, Value.toBC, Value.activationMutLoan_toBC, ↓reduceIte] using hcurrent
  have hnh_n : (Value.activationMutLoan true k b₀ b_l f_i ts_i).NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) :=
    Value.activationMutLoan_noHard hb₀ hb_l
  have hctx_n : Env.hctx (Γ.killSet Alpha) Ω_n = Env.hctx (Γ.killSet Alpha) Ω :=
    id (ReorgEnd.hctx_eq hsteps_n.toReorgEnd)
  rw [← hctx_n] at hdead hfuture htyped hnh_n
  obtain ⟨Ω₁, Ω', returned, hs, ht, hw, hl, hc, hlinks,
      hwL, hwB, hsteps, hi, hn, hm⟩ :=
    hi_n.resBorrow_activate_noHard_checked hn_n hl_n hb_n hdead
      (Path.disjoint_of_pos_ne houterPos) htyped hfuture hnh_n
  rw [hctx_n] at hsteps hm
  obtain ⟨Ω_bc, he, hend⟩ := hi.bcEnd
  rw [← he] at hend
  exact ⟨Ω', hsteps_n.trans hsteps, hi, hn, lt_trans hm hm_n, hend⟩

end BorrowCheck.LLBCA

end
