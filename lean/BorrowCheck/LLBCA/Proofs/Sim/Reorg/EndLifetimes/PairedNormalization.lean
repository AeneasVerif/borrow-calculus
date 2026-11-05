/- Bounded paired normalization inside an already selected hard activation.
   Source certificates are derived before any returned sequence is requested. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReservedActivation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivateShared
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward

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
    (hnosb : Ω.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω.hidden []))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ ((Γ.killSet Alpha).extend Ω.hidden []) ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC ((Γ.killSet Alpha).extend Ω.hidden []) ∅ f_b f_l)
    (hs : subtypedValSequence D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
      (BC.LftSet.filterLe ((Γ.killSet Alpha).extend Ω.hidden []) (some β₀) (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π_b))
      Ω.loanSet current (p_b :: ts_b) returned)
    (hw : returned.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
      (BC.LftSet.filterLe ((Γ.killSet Alpha).extend Ω.hidden []) (some β₀) (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π_b)) true)
    (hl : returned.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω₂ ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω₂ ∧
    Ω₂.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω₂.hidden []) := by
  classical
  have hD := hinv.wellFormed.declsWf
  have hwfH : Env.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω true :=
    (Env.WellFormed.extend_hidden_iff (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)).mpr
      hinv.wellFormed
  have hwCurrent : current.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) ∅ true :=
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hD).2.2.2.1.to_empty_alpha
      (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
  have hlinks := subtypedValSequence.links hD
    (hwCurrent.mono_alpha (Finset.empty_subset _)) hs
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  have hkillLive : ∀ {a : Lifetime}, BC.LftLive (Γ.killSet Alpha) a → BC.LftLive ((Γ.killSet Alpha).extend Ω.hidden []) a :=
    fun h => (BC.LftCtx.extend_nil_live _ _ _).2 (Or.inl h)
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans ((Γ.killSet Alpha).extend Ω.hidden []) Ω ∅ π_src v_src P_src
          (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π_b) π_b := by
    rcases Env.outerSharedLoans_alphaAt (Γ := ((Γ.killSet Alpha).extend Ω.hidden []))
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hborrow hD with hwalk | hf
    · exact hwalk
    · exact (hdead.not_live (((Γ.killSet Alpha).extend Ω.hidden []).frozenLive hf.1)).elim
  have hstep : DirectReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω₂ :=
    .resBorrowActivate hloan hborrow hdead hdisj hsrc houter
      hs rfl rfl rfl rfl rfl rfl rfl hwLoan hwBorrow
  obtain ⟨hhidMem, hhw₂⟩ := Env.HiddenWfEnd.reorgEnd_selfref (.single hstep) hinv.hiddenWf
  have hctx₂ : (Γ.killSet Alpha).extend Ω₂.hidden [] = ((Γ.killSet Alpha).extend Ω.hidden []) :=
    BC.LftCtx.extend_nil_congr _ hhidMem
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ ((Γ.killSet Alpha).extend Ω.hidden []).live :=
    fun x hx => (BC.LftCtx.extend_nil_live _ _ x).2 (Or.inr hx)
  have hnosb₂ : Ω₂.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω.hidden []) :=
    Env.resBorrow_activation_noHardShr hloan hlinks hwLoan hwBorrow hnosb
  have hlocal := hinv.resBorrow_activation_local hloan hborrow hdead hdisj hw hto hl
    hwLoan hwBorrow
  have hlocal₁ := hinv.resBorrow_activation_loan_local hloan hdead hwLoan
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hlCurrentBC := toBC_allLive (hwCurrent.weak hD) hlLoan.2.2.2.2.1 rfl
  have hl₁ := hwLoan.allValid_in hinv.allValid
    (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
  have hl₂ : Env.AllValidLifetimes Γ Ω₂ := by
    unfold Env.AllValidLifetimes
    rw [BC.LftCtx.extend_nil_congr Γ hhidMem]
    exact hwBorrow.allValid_in hl₁ (Value.resBorrow_activated_lifetimes hlBorrow hl)
  have hnotFrozen : ¬ BC.LftLive (Γ.frozenOnly.extend Ω.hidden []) α₀ := by
    intro h
    rcases (BC.LftCtx.extend_nil_live _ _ α₀).1 h with h | h
    · exact (BC.LftDead.of_extend_nil hdead).not_live
        (hinv.group.frozen_live (by simpa [BC.LftCtx.frozenOnly] using h))
    · exact hdead.not_live ((BC.LftCtx.extend_nil_live _ _ α₀).2 (Or.inr h))
  have hcurL : π_l.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    exact hnotFrozen (Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hout).1
  have hcurB : π_b.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    exact hnotFrozen (Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hborrow hout).1
  have hf₂ : Env.OuterFramesFrozen Γ Ω₂ := by
    refine hinv.outerFrozen.of_outFrames (fun q hq => ?_)
    have hcurB₁ : π_b.pos < Ω₁.curFrame.bindings.length := by
      rw [hwLoan.curFrame_bindings_length]
      exact hcurB
    cases hwBorrow with
    | base _ _ hΩ₂ =>
        subst hΩ₂
        rw [Env.outFrames_bindings_update_of_lt _ _ _ hcurB₁] at hq
        cases hwLoan with
        | base _ _ hΩ₁ =>
            subst hΩ₁
            rwa [Env.outFrames_bindings_update_of_lt _ _ _ hcurL] at hq
  have hwf₂H := Env.activateReserved_wellFormed hwfH hliveΞ hloan hborrow hdisj hlinks
    hwLoan hwBorrow hlocal₁ hlocal hdead hcurrent hfuture hs hw hto hnosb
    (fun x hx => hliveΞ x ((hhidMem x).1 hx))
  have hX₂ : ∀ x ∈ Ω₂.hidden, x ∉ (Γ.killSet Alpha).live := fun x hx =>
    Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha x ((hhidMem x).1 hx)
  have hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true :=
    (Env.WellFormed.extend_hidden_iff hX₂).mp (by rw [hctx₂]; exact hwf₂H)
  obtain ⟨hendable₂, hdrop₂⟩ := hinv.killSide_selfref hstep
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
  refine ⟨.single hwfH hinv.cyclicResPairsUnderVar hstep,
    { group := hinv.group
      endable := hendable₂
      allValid := hl₂
      outerFrozen := hf₂
      bcEnd := ⟨Ω₂.toBC, rfl, he₂⟩
      wellFormed := hwf
      anonDroppable := hdrop₂
      cyclicPairsSameFrame := hinv.cyclicPairsSameFrame.envWrite₂
        hinv.wellFormed hwf hwLoan hwBorrow (.inl ⟨hcurL, hcurB⟩)
      cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.transfer_two_writes
        hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan hwLoan hb₁ hwBorrow
        (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
          (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
        (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
          (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
        (by simp only [Value.activationMutLoan, Value.reservedFutureView,
              apply_ite Call.varPayloads, Call.varPayloads, ite_self])
        (by simp only [Call.varPayloads])
        (by simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
              using Call.sequence_varPayloads hs)
      borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
      hiddenWf := hhw₂ }, by rw [hctx₂]; exact hnosb₂⟩

/-- Execute the existing paired activation with a supplied, physically proved
    sequence. This separates preservation from materialization. -/
theorem Env.ReorgInvariant.resBorrow_activate_from_sequence_checked
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω_r : BC.Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω.hidden []))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ ((Γ.killSet Alpha).extend Ω.hidden []) ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC ((Γ.killSet Alpha).extend Ω.hidden []) ∅ f_b f_l)
    (hs : subtypedValSequence D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
      (BC.LftSet.filterLe ((Γ.killSet Alpha).extend Ω.hidden []) (some β₀) (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π_b))
      Ω.loanSet current (p_b :: ts_b) returned)
    (hw : returned.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
      (BC.LftSet.filterLe ((Γ.killSet Alpha).extend Ω.hidden []) (some β₀) (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π_b)) true)
    (hl : returned.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hmass : returned.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) ≤ current.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω₂ ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω₂ ∧
    Ω₂.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω₂.hidden []) ∧
    Ω₂.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) < Ω.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) := by
  classical
  have hD := hinv.wellFormed.declsWf
  obtain ⟨hchk, hinv₂, hnosb₂⟩ := hinv.resBorrow_activate_invariant hnosb hloan hborrow hdead
    hdisj hcurrent hfuture hs hw hl hto hwLoan hwBorrow
  refine ⟨hchk, hinv₂, hnosb₂, ?_⟩
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  have hbalanceL := Env.hardCount_write_balance (Γ := (Γ.killSet Alpha).extend Ω.hidden []) hloan hwLoan
  have hbalanceB := Env.hardCount_write_balance (Γ := (Γ.killSet Alpha).extend Ω.hidden []) hb₁ hwBorrow
  have hn : ¬ BC.LftLive ((Γ.killSet Alpha).extend Ω.hidden []) α₀ := fun h => hdead.not_live h
  have hcountL :
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).hardCountIn
          ((Γ.killSet Alpha).extend Ω.hidden []) =
      (if ¬ BC.LftLive ((Γ.killSet Alpha).extend Ω.hidden []) β₀ then 1 else 0) +
        (if ¬ BC.LftLive ((Γ.killSet Alpha).extend Ω.hidden []) (β_l.getD β₀) then 1 else 0) := by
    cases res with
    | false => exact Value.activationMutLoan_hardCountIn
    | true =>
        rw [Value.hardCountIn_eq]
        exact Value.activationMutLoan_hardCountIn
  have hcountB :
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) =
      (if ¬ BC.LftLive ((Γ.killSet Alpha).extend Ω.hidden []) β₀ then 1 else 0) +
        returned.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) := by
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
  have hfallback := activationFuture_count_le ((Γ.killSet Alpha).extend Ω.hidden []) β₀ β_l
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
    (hnosb : Ω.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω.hidden []))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ ((Γ.killSet Alpha).extend Ω.hidden []) ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC ((Γ.killSet Alpha).extend Ω.hidden []) ∅ f_b f_l)
    (hnh : current.NoHardPendingIn ((Γ.killSet Alpha).extend Ω.hidden [])) :
    ∃ Ω₁ Ω₂ returned,
      subtypedValSequence D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (BC.LftSet.filterLe ((Γ.killSet Alpha).extend Ω.hidden []) (some β₀) (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π_b))
        Ω.loanSet current (p_b :: ts_b) returned ∧
      returned.toBC = latestFuture p_b ts_b ∧
      returned.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (BC.LftSet.filterLe ((Γ.killSet Alpha).extend Ω.hidden []) (some β₀) (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π_b)) true ∧
      returned.AllValidLifetimes (Γ.extend Ω.hidden []) ∧
      (∀ Α : Finset Lifetime, (∀ α ∈ Α, BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some α)) →
        returned.hardCount Α ≤ current.hardCount Α) ∧
      SequenceLinks D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω.loanSet current returned ∧
      EnvWrite Ω π_l
        (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
          (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁ ∧
      EnvWrite Ω₁ π_b
        (if res_b then
          .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
        else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂ ∧
      ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω₂ ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω₂ ∧
      Ω₂.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω₂.hidden []) ∧
      Ω₂.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) < Ω.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) := by
  have hD := hinv.wellFormed.declsWf
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hrCurrent := hloan.append (.resLoan rfl rfl (.base rfl rfl))
  have hcurWf : current.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) ∅ true :=
    hwLoan.2.2.2.1.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
  have hcurWfA := hcurWf.mono_alpha (Finset.empty_subset
    (BC.LftSet.filterLe ((Γ.killSet Alpha).extend Ω.hidden []) (some β₀) (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π_b)))
  have hseq : subtypeSequence D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
      (BC.LftSet.filterLe ((Γ.killSet Alpha).extend Ω.hidden []) (some β₀) (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π_b))
      current.toBC (p_b :: ts_b) :=
    ⟨BC.Subtype.of_empty_alpha hcurrent, hwBorrow.2.2.2.2.1⟩
  obtain ⟨returned, hs, ht, hw, hl, hc⟩ := transportNoHardSubtypeSequenceBackward hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet) Finset.Subset.rfl hrCurrent.loanSet_subset
    hcurWfA (have h := hinv.anchorsDead_read_selfref hloan; h) hnh rfl hlLoan.2.2.2.2.1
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
    hloan hborrow hdead hdisj hcurrent hfuture hs hw hl hto
    (Value.hardCountIn_le_of_forall hc) hwL hwB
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π_l π_b π_i : Path} {res res_b res_b_i vis : Bool} {ℓ k : LoanId}
    {α₀ α_b β₀ a₀ a_b b₀ : Lifetime}
    {β_l b_l α_l β_b a_l b_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b p_i f_i p_ib f_ib_0 f_ib : BC.Value}
    {ts_l ts_b ts_i ts_ib : List BC.Value} {current : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω.hidden []))
    (hloan : EnvRead Ω π_l
      (.resLoan res ℓ α₀ α_l p_l
        (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hinnerBorrow : EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib))
    (hinnerDead : BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some a₀))
    (hpromise : BC.Subtype D Δ.toBC ((Γ.killSet Alpha).extend Ω.hidden []) ∅ p_i p_ib)
    (hfuture : BC.Subtype D Δ.toBC ((Γ.killSet Alpha).extend Ω.hidden []) ∅ f_ib f_i)
    (hnh : current.NoHardPendingIn ((Γ.killSet Alpha).extend Ω.hidden []))
    (houterPos : π_l.pos ≠ π_b.pos)
    (hinnerLoanPos : π_i.pos ≠ π_l.pos)
    (hinnerBorrowPos : π_i.pos ≠ π_b.pos) :
    ∃ Ω_n,
      ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω_n ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω_n ∧
      Ω_n.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω_n.hidden []) ∧
      Ω_n.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) < Ω.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) ∧
      EnvRead Ω_n π_l
        (.resLoan res ℓ α₀ α_l p_l (.activationMutLoan true k b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l) ∧
      EnvRead Ω_n π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) := by
  have hinner := hloan.append (.resLoan rfl rfl (.base rfl rfl))
  have hwInner := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hinner hinv.wellFormed.declsWf
  have htyped : HasType D Δ ((Γ.killSet Alpha).extend Ω.hidden []) ∅ current p_ib :=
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
    (hnosb : Ω.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω.hidden []))
    (hloan : EnvRead Ω π_l
      (.resLoan res ℓ α₀ α_l p_l
        (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hinnerBorrow : EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib))
    (hdead : BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some α₀))
    (hinnerDead : BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some a₀))
    (hcurrent : HasType D Δ ((Γ.killSet Alpha).extend Ω.hidden []) ∅
      (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) p_b)
    (hfuture : BC.Subtype D Δ.toBC ((Γ.killSet Alpha).extend Ω.hidden []) ∅ f_b f_l)
    (hpromise_i : BC.Subtype D Δ.toBC ((Γ.killSet Alpha).extend Ω.hidden []) ∅ p_i p_ib)
    (hfuture_i : BC.Subtype D Δ.toBC ((Γ.killSet Alpha).extend Ω.hidden []) ∅ f_ib f_i)
    (hnh : current.NoHardPendingIn ((Γ.killSet Alpha).extend Ω.hidden []))
    (hb₀ : BC.LftLive ((Γ.killSet Alpha).extend Ω.hidden []) b₀)
    (hb_l : BC.LftLiveOpt ((Γ.killSet Alpha).extend Ω.hidden []) b_l)
    (houterPos : π_l.pos ≠ π_b.pos)
    (hinnerLoanPos : π_i.pos ≠ π_l.pos)
    (hinnerBorrowPos : π_i.pos ≠ π_b.pos) :
    ∃ Ω',
      ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω'.hidden []) ∧
      Ω'.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) < Ω.hardCountIn ((Γ.killSet Alpha).extend Ω.hidden []) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω_r := by
  obtain ⟨Ω_n, hsteps_n, hi_n, hn_n, hm_n, hl_n, hb_n⟩ :=
    hinv.normalize_hidden_resLoan_current hnosb hloan hborrow hinnerBorrow hinnerDead
      hpromise_i hfuture_i hnh houterPos hinnerLoanPos hinnerBorrowPos
  have htyped : HasType D Δ ((Γ.killSet Alpha).extend Ω.hidden []) ∅ (.activationMutLoan true k b₀ b_l f_i ts_i) p_b := by
    simpa only [HasType, Value.toBC, Value.activationMutLoan_toBC, ↓reduceIte] using hcurrent
  have hnh_n : (Value.activationMutLoan true k b₀ b_l f_i ts_i).NoHardPendingIn ((Γ.killSet Alpha).extend Ω.hidden []) :=
    Value.activationMutLoan_noHard hb₀ hb_l
  have hctx_n : (Γ.killSet Alpha).extend Ω_n.hidden [] = (Γ.killSet Alpha).extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_congr _
      (Env.HiddenWfEnd.reorgEnd_selfref hsteps_n.toReorgEnd hinv.hiddenWf).1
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
