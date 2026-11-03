/- Bounded paired normalization inside an already selected hard activation.
   Source certificates are derived before any returned sequence is requested. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReservedActivation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivateShared
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The loan side of an activation has no hidden list. -/
theorem Value.activationLoan_hiddenLists (res vis : Bool) (ℓ : LoanId) (β₀ : Lifetime)
    (α_l β_l : Option Lifetime) (p_l c f_l : BC.Value) (f : BC.Value)
    (ts_l : List BC.Value) :
    (if res then Value.activatedResLoan α_l p_l c β_l f
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
      else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).hiddenLists = ∅ := by
  have hml : (Value.activationMutLoan vis ℓ β₀ β_l f_l ts_l).hiddenLists = ∅ := by
    unfold Value.activationMutLoan Value.reservedFutureView
    split
    · rw [Value.hiddenLists_fakeMutLoan]
      exact Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl⟩)))
    · exact Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl⟩)))
  cases res with
  | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hml
  | true => simpa only [↓reduceIte, Value.hiddenLists_activatedResLoan] using hml

/-- The loan side of a cyclic activation keeps the lists of the cut current. -/
theorem Value.ListsKept.activationCyclic_right {v cut : Value} (res vis : Bool) (ℓ : LoanId)
    (Α_c : BC.LftSet) (β₀ : Lifetime) (α_l β_l : Option Lifetime) (p_l c f_l f : BC.Value)
    (ts_l : List BC.Value) (hk : Value.ListsKept v cut) :
    Value.ListsKept v (if res then Value.activatedResLoan α_l p_l c β_l f
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) := by
  have hcr : Value.ListsKept v (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) := by
    unfold Value.activationCyclicResLoan Value.reservedFutureView
    split
    · exact (hk.cyclicResLoan_right _ _ _ _ _ _ _).fakeMutLoan_right none
    · exact hk.cyclicResLoan_right _ _ _ _ _ _ _
  cases res with
  | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hcr
  | true => simpa only [↓reduceIte] using hcr.activatedResLoan_right _ _ _ _ _

/-- Execute the existing paired activation with a supplied, physically proved
    sequence. This separates preservation from materialization. -/
theorem Env.ReorgInvariant.resBorrow_activate_from_sequence_checked
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω_r : BC.Env}
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ f_b f_l)
    (hs : subtypedValSequence D Δ (Γ.killSet Alpha).seal
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
      Ω.loanSet current (p_b :: ts_b) returned)
    (hw : returned.WellFormed D Δ (Γ.killSet Alpha)
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)) true)
    (hl : returned.AllValidLifetimes Γ)
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hmass : returned.hardCountIn (Γ.killSet Alpha) ≤ current.hardCountIn (Γ.killSet Alpha))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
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
    (hwCurrent.mono_alpha (Finset.empty_subset _)) hs.of_seal
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Γ.killSet Alpha) Ω ∅ π_src v_src P_src
          (Ω.alphaAt (Γ.killSet Alpha) π_b) π_b := by
    rcases Env.outerSharedLoans_alphaAt (Γ := Γ.killSet Alpha)
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hborrow hinv.wellFormed.declsWf with hwalk | hf
    · exact hwalk
    · exact (hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)).elim
  have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω₂ :=
    .resBorrowActivate hloan hborrow hdead hdisj hsrc houter
      hs rfl rfl rfl rfl rfl rfl rfl hwLoan hwBorrow
  have hnosb₂ : Ω₂.NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.resBorrow_activation_noHardShr hloan hlinks hwLoan hwBorrow hnosb
  have hlocal := hinv.resBorrow_activation_local hloan hborrow hdead hdisj hw hto hl
    hwLoan hwBorrow
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  have hlCurrentBC := toBC_allLive (hwCurrent.weak hD) hlLoan.2.2.2.2.1 rfl
  have hl₁ := hwLoan.allValid hinv.allValid hloan (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
  have hl₂ := hwBorrow.allValid hl₁ hb₁ (Value.resBorrow_activated_lifetimes hlBorrow hl)
  /- `ReorgEnd-ReservedBorrow-Activate` rewrites the reserved loan and borrow in place; both
     check the dying `α₀` in `inits_kept`, so both places are framing-rule write positions
     (`Env.framingWritePos_of_dying`), and the result lists only lists of the current. -/
  have hLoanLists := Value.activationLoan_hiddenLists res vis ℓ β₀ α_l β_l p_l current.toBC f_l
    (latestFuture f_l ts_l) ts_l
  have hposL : Env.FramingWritePos Ω π_l :=
    Env.framingWritePos_of_dying hinv.group hinv.hiddenKillLive hinv.outerKept
      hinv.hiddenListsWf hloan (fun _ hY => hY.resLoan_inv.1) hdead.not_live
  have hkept₁ : Env.OuterFramesInitsKept Γ Ω₁ :=
    hinv.outerKept.envWrite_framing hwLoan (by rw [hLoanLists]; exact Finset.empty_subset _)
      hposL
  have hhw₁ : Env.HiddenListsWf Γ Ω₁ :=
    ⟨hinv.hiddenListsWf.1, hinv.hiddenListsWf.2.write_empty hwLoan hLoanLists⟩
  have hposB : Env.FramingWritePos Ω₁ π_b :=
    Env.framingWritePos_of_dying hinv.group hinv.hiddenKillLive hkept₁ hhw₁ hb₁
      (fun _ hY => hY.resBorrow_inv.1) hdead.not_live
  have hcurRead : EnvRead Ω (π_l ++ [PathElem.loan]) current :=
    hloan.append (.resLoan rfl rfl (.base rfl rfl))
  have hretLists : returned.hiddenLists ⊆ Ω.hiddenLists :=
    ((hs.listsKept rfl) (hinv.hiddenListsWf.2.read hcurRead).1).2.trans
      hcurRead.hiddenLists_subset
  have hlists₂ : Ω₂.hiddenLists ⊆ Ω.hiddenLists := by
    intro η hη
    rcases Finset.mem_union.mp (hwBorrow.hiddenLists_subset hη) with h | h
    · rcases Finset.mem_union.mp (hwLoan.hiddenLists_subset h) with h' | h'
      · exact h'
      · rw [hLoanLists] at h'
        exact absurd h' (Finset.notMem_empty _)
    · cases res_b with
      | false =>
          rw [if_neg (by simp), Value.hiddenLists_mutBorrow] at h
          exact hretLists h
      | true =>
          rw [if_pos rfl, Value.hiddenLists_activatedResBorrow, Value.hiddenLists_mutBorrow] at h
          exact hretLists h
  have hlocal₁ := hinv.resBorrow_activation_loan_local hloan hdead hwLoan
  have hwf := Env.activateReserved_wellFormed hinv.wellFormed hloan hborrow hdisj hlinks
    hwLoan hwBorrow hlocal₁.bindingsWf hlocal.bindingsWf hdead hcurrent hfuture hs hw hto hnosb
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
  refine ⟨.single hinv hstep,
    { hiddenLive := hinv.hiddenLive
      hiddenKillLive := hinv.hiddenKillLive
      group := hinv.group
      endable := hlocal.endable
      allValid := hl₂
      outerView := hinv.outerView.envWrite₂_framing hwLoan hposL hwBorrow hposB hlists₂
      outerKept := hinv.outerKept.envWrite₂_framing hwLoan hposL hwBorrow hposB hlists₂
      bcEnd := ⟨Ω₂.toBC, rfl, he₂⟩
      wellFormed := hwf
      anonDroppable := hlocal.anonDroppable
      outerCycleTargetsUnkept :=
        (hinv.outerCycleTargetsUnkept.envWrite_framing hwLoan hposL).envWrite_framing
          hwBorrow hposB
      cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.transfer_two_writes
        hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan hwLoan hb₁ hwBorrow
        (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
          (fun hf => hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)))
        (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
          (fun hf => hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)))
        (by simp only [Value.activationMutLoan, Value.reservedFutureView,
              apply_ite Call.varPayloads, Call.varPayloads, ite_self])
        (by simp only [Call.varPayloads])
        (by simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
              using Call.sequence_varPayloads hs)
      borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
      hiddenListsWf := ⟨hinv.hiddenListsWf.1, hinv.hiddenListsWf.2.giveBack (π_b := π_l)
        (hloan.append (.resLoan rfl rfl (.base rfl rfl))) ⟨rfl, List.prefix_append _ _⟩
        hwLoan (Value.activationLoan_hiddenLists _ _ _ _ _ _ _ _ _ _ _) hwBorrow (by
          cases res_b with
          | false =>
              simpa only [Bool.false_eq_true, ↓reduceIte] using
                (hs.listsKept rfl).mutBorrow_right ℓ β₀ β_b f_b_0 f_b
          | true =>
              simpa only [↓reduceIte] using
                ((hs.listsKept rfl).mutBorrow_right ℓ β₀ β_b f_b_0 f_b).activatedResBorrow_right
                  _ _ _ _)⟩
      cmlSource := Env.CmlCoverSource.transfer_ghosts hinv.cmlSource hinv.wellFormed
        (Env.activateReserved_cmlGhostsFrom hloan hborrow hdisj hlinks hto hwLoan hwBorrow
          (hs.cmbGhostOrigins rfl)
          (fun q hq => (hinv.wellFormed.bindingsWf q hq).weak hinv.wellFormed.declsWf)) },
      hnosb₂, ?_⟩
  have hbalanceL := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hloan hwLoan
  have hbalanceB := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hb₁ hwBorrow
  have hn : ¬ BC.LftLive (Γ.killSet Alpha) α₀ := fun h => hdead.not_live h
  have hcountL :
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).hardCountIn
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
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ f_b f_l)
    (hnh : current.NoHardPendingIn (Γ.killSet Alpha)) :
    ∃ Ω₁ Ω₂ returned,
      subtypedValSequence D Δ (Γ.killSet Alpha).seal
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
          (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁ ∧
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
  have hseq : subtypeSequence D Δ (Γ.killSet Alpha)
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
      current.toBC (p_b :: ts_b) :=
    ⟨BC.Subtype.of_empty_alpha hcurrent, hwBorrow.2.2.2.2.1⟩
  obtain ⟨returned, hs, ht, hw, hl, hc⟩ := transportNoHardSubtypeSequenceBackward
    (Γ := (Γ.killSet Alpha).seal) hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet) Finset.Subset.rfl hrCurrent.loanSet_subset
    ((Value.WellFormed.seal_iff hD).mpr hcurWfA) hnh rfl hlLoan.2.2.2.2.1
    (by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hlBorrow.2.2.2.2.1
      · exact hlBorrow.2.2.2.2.2.2.2 τ hτ) (subtypeSequence.seal_iff.mpr hseq)
  have hw := (Value.WellFormed.seal_iff hD).mp hw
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
    (Value.hardCountIn_le_of_forall (Γ := (Γ.killSet Alpha).toLftCtx) hc) hwL hwB
  exact ⟨Ω₁, Ω₂, returned, hs, hto, hw, hl, hc,
    subtypedValSequence.links hD hcurWfA hs.of_seal, hwL, hwB, hsteps, hi, hn, hm⟩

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
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hloan : EnvRead Ω π_l
      (.resLoan res ℓ α₀ α_l p_l
        (.resLoan false k a₀ a_l p_i current true b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hinnerBorrow : EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib))
    (hinnerDead : BC.LftDead (Γ.killSet Alpha) (some a₀))
    (hpromise : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ p_i p_ib)
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ f_ib f_i)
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
        (.resLoan res ℓ α₀ α_l p_l (.activationMutLoan true k b₀ b_l f_i ts_i) vis β₀ β_l f_l ts_l) ∧
      EnvRead Ω_n π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) := by
  have hinner := hloan.append (.resLoan rfl rfl (.base rfl rfl))
  have hwInner := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hinner hinv.wellFormed.declsWf
  have htyped : HasType D Δ (Γ.killSet Alpha) ∅ current p_ib :=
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env}
    {π_l π_b π_i : Path} {res res_b res_b_i vis : Bool} {ℓ k : LoanId}
    {α₀ α_b β₀ a₀ a_b b₀ : Lifetime}
    {β_l b_l α_l β_b a_l b_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b p_i f_i p_ib f_ib_0 f_ib : BC.Value}
    {ts_l ts_b ts_i ts_ib : List BC.Value} {current : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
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
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ f_b f_l)
    (hpromise_i : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ p_i p_ib)
    (hfuture_i : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ f_ib f_i)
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
    hinv.normalize_hidden_resLoan_current hnosb hloan hborrow hinnerBorrow hinnerDead
      hpromise_i hfuture_i hnh houterPos hinnerLoanPos hinnerBorrowPos
  have htyped : HasType D Δ (Γ.killSet Alpha) ∅ (.activationMutLoan true k b₀ b_l f_i ts_i) p_b := by
    simpa only [HasType, Value.toBC, Value.activationMutLoan_toBC, ↓reduceIte] using hcurrent
  have hnh_n : (Value.activationMutLoan true k b₀ b_l f_i ts_i).NoHardPendingIn (Γ.killSet Alpha) :=
    Value.activationMutLoan_noHard hb₀ hb_l
  obtain ⟨Ω₁, Ω', returned, hs, ht, hw, hl, hc, hlinks,
      hwL, hwB, hsteps, hi, hn, hm⟩ :=
    hi_n.resBorrow_activate_noHard_checked hn_n hl_n hb_n hdead
      (Path.disjoint_of_pos_ne houterPos) htyped hfuture hnh_n
  obtain ⟨Ω_bc, he, hend⟩ := hi.bcEnd
  rw [← he] at hend
  exact ⟨Ω', hsteps_n.trans hsteps, hi, hn, lt_trans hm hm_n, hend⟩

end BorrowCheck.LLBCA

end
