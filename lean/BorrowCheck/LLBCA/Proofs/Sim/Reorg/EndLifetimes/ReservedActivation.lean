module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve
public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedFutureView
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableNative
public import BorrowCheck.LLBCA.Proofs.Typing.DeadLoanRaise

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EnvRead.resBorrow_disjoint_or_inside {Ω : Env} {π_l π_b : Path}
    {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {β_l α_l β_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)) :
    Path.Disjoint π_l π_b ∨
      ∃ P, π_b = π_l ++ (.loan :: P) ∧ Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) := by
  by_cases hp : Path.IsPrefix π_l π_b
  · obtain ⟨P, hπ, hr⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
      hloan hborrow hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    exact .inr ⟨P, hπ, hr⟩
  · refine .inl ⟨hp, ?_⟩
    intro hrev
    have he := (hborrow.leaf_prefix_eq hloan hrev
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    cases he

theorem Env.ReorgInvariant.resBorrow_activation_step {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value}
    {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p_b) :
    ∃ Ω₁ Ω₂ returned,
      subtypedValSequence D Δ (.ext (Γ.killSet Alpha))
        (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b))
        Ω.loanSet current (p_b :: ts_b) returned ∧
      returned.toBC = latestFuture p_b ts_b ∧
      returned.WellFormed D Δ (Γ.killSet Alpha)
        (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)) true ∧
      returned.AllValidLifetimes Γ ∧
      SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet current returned ∧
      returned.retained = current.retained ∧
      EnvWrite Ω π_l
        (if res then
          .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
            (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
        else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁ ∧
      EnvWrite Ω₁ π_b
        (if res_b then
          .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
        else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂ ∧
      DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω₂ ∧
      Ω₂.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r := by
  classical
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
  have hvalid : ∀ t ∈ p_b :: ts_b, t.AllValidLifetimes Γ := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hlBorrow.2.2.2.2.1
    · exact hlBorrow.2.2.2.2.2.2.2 t ht
  obtain ⟨returned, hs, ht, hw, hl, hclean, hret⟩ := transportSubtypeSequenceBackward hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet) Finset.Subset.rfl hrCurrent.loanSet_subset
    hcurWfA rfl hlLoan.2.2.2.2.1 hvalid hseq
      (hinv.hiddenInv.transportFree.2.2.2.1 hloan hborrow) (hinv.hiddenInv.hiddenDistinct.read hrCurrent)
      (fun a ha => LftCtx.hidden_subset_killSet hhid (hinv.hiddenInv.hiddenOf_hidden hrCurrent a ha))
  have hto : returned.toBC = latestFuture p_b ts_b := by simpa [latestFuture] using ht
  let loanNew := if res then
    Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
    else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
  let borrowNew := if res_b then
    Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
      (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
    else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned
  obtain ⟨Ω₁, hwLoan'⟩ := hloan.write_exists (new := loanNew)
  have hrBorrow := (hwLoan'.read_disjoint hdisj).mpr hborrow
  obtain ⟨Ω₂, hwBorrow'⟩ := hrBorrow.write_exists (new := borrowNew)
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
      hs rfl rfl rfl rfl rfl rfl rfl hwLoan' hwBorrow'
  have hmass := Value.hardCountIn_le_of_forall hclean
  have hbalanceL := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hloan hwLoan'
  have hbalanceB := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hrBorrow hwBorrow'
  have hn : ¬ BC.LftLive (Γ.killSet Alpha) α₀ := fun h => hdead.not_live h
  have hcountL : loanNew.hardCountIn (Γ.killSet Alpha) =
      (if ¬ BC.LftLive (Γ.killSet Alpha) β₀ then 1 else 0) +
        (if ¬ BC.LftLive (Γ.killSet Alpha) (β_l.getD β₀) then 1 else 0) := by
    cases res with
    | false =>
        dsimp only [loanNew]
        rw [Value.hardCountIn_eq]
        exact Value.activationMutLoan_hardCountIn
    | true =>
        dsimp only [loanNew]
        rw [Value.hardCountIn_eq]
        exact Value.activationMutLoan_hardCountIn
  have hcountB : borrowNew.hardCountIn (Γ.killSet Alpha) =
      (if ¬ BC.LftLive (Γ.killSet Alpha) β₀ then 1 else 0) +
        returned.hardCountIn (Γ.killSet Alpha) := by
    cases res_b with
    | false => exact Value.hardCountIn_mutBorrow
    | true =>
        dsimp only [borrowNew]
        rw [Value.hardCountIn_eq]
        exact Value.hardCountIn_mutBorrow
  rw [hcountL, Value.hardCountIn_eq _ (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)] at hbalanceL
  rw [hcountB, Value.hardCountIn_eq _ (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)] at hbalanceB
  dsimp only at hbalanceL hbalanceB
  rw [if_pos hn] at hbalanceL hbalanceB
  have hfallback := activationFuture_count_le (Γ.killSet Alpha) β₀ β_l hwLoan.2.1
  have hstrict : Ω₂.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) := by omega
  have hLoanImage : loanNew.toBC =
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => simp only [loanNew, Bool.false_eq_true, ↓reduceIte, Value.toBC,
            Value.activationMutLoan_toBC]
        | true => simp only [loanNew, Bool.false_eq_true, ↓reduceIte, Value.toBC,
            Value.activationMutLoan_toBC]
    | true => simp only [loanNew, ↓reduceIte, Value.toBC]
  have hBorrowImage : borrowNew.toBC = (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC := by
    cases res_b with
    | false => simp only [borrowNew, Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
    | true => simp only [borrowNew, ↓reduceIte, Value.toBC]; rfl
  obtain ⟨Ω_bc, heq, hend⟩ := hinv.bcEnd
  rw [← heq] at hend
  have he₁ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca hend hloan hwLoan'
      (by intro target hold; simpa only [hLoanImage] using hold)
  have he₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca he₁ hrBorrow hwBorrow'
      (by intro target hold; simpa only [hBorrowImage] using hold)
  exact ⟨Ω₁, Ω₂, returned, hs, hto, hw, hl,
    subtypedValSequence.links hD hcurWfA hs, hret, hwLoan', hwBorrow', hstep, hstrict, he₂⟩

theorem Value.resLoan_activated_lifetimes {Γ : BC.LftCtx} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime} {p_l f_l : BC.Value}
    {ts_l : List BC.Value} {current : Value}
    (hl : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).AllValidLifetimes Γ)
    (hc : current.toBC.AllValidLifetimes Γ) :
    (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
    else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).AllValidLifetimes Γ := by
  obtain ⟨ha₀, ha, hb₀, hb, hcurrent, hp, hf, hts⟩ := hl
  have hi : (Value.activationMutLoan vis ℓ β₀ β_l f_l ts_l).AllValidLifetimes Γ :=
    Value.activationMutLoan_allValid hb₀ hb hf hts
  cases res with
  | false => exact hi
  | true => exact ⟨ha, hb, hi, hp, hc, BC.Value.AllValidLifetimes.latestFuture hf hts⟩

theorem Value.resBorrow_activated_lifetimes {Γ : BC.LftCtx} {res_b : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime} {p_b f_b_0 f_b : BC.Value}
    {ts_b : List BC.Value} {returned : Value}
    (hl : (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).AllValidLifetimes Γ)
    (hr : returned.AllValidLifetimes Γ) :
    (if res_b then
      Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
    else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).AllValidLifetimes Γ := by
  obtain ⟨ha₀, ha, hb₀, hb, hp, hf₀, hf, hts⟩ := hl
  cases res_b with
  | false => exact ⟨hb₀, hb, hf₀, hf, hr⟩
  | true =>
    exact ⟨ha, hb, ⟨hb₀, hb, hf₀, hf, hr⟩, BC.Value.AllValidLifetimes.latestFuture hp hts, hf⟩

theorem Value.resLoan_cyclic_lifetimes {Γ : BC.LftCtx} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime} {p_l f_l : BC.Value}
    {ts_l : List BC.Value} {current cut : Value}
    (hl : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).AllValidLifetimes Γ)
    (hc : cut.AllValidLifetimes Γ) (hbc : cut.toBC.AllValidLifetimes Γ) :
    (if res then Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
    else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).AllValidLifetimes Γ := by
  obtain ⟨ha₀, ha, hb₀, hb, hcurrent, hp, hf, hts⟩ := hl
  have hi : (Value.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).AllValidLifetimes Γ :=
    Value.activationCyclicResLoan_allValid hb₀ hb (fun _ h => by simp at h) hc hf hts
  cases res with
  | false => exact hi
  | true => exact ⟨ha, hb, hi, hp, hbc, BC.Value.AllValidLifetimes.latestFuture hf hts⟩

theorem Value.resBorrow_cyclic_lifetimes {Γ : BC.LftCtx} {res_b : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime} {p_b f_b_0 f_b : BC.Value} {ts_b : List BC.Value}
    (hl : (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).AllValidLifetimes Γ) :
    (if res_b then
      Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b).AllValidLifetimes Γ := by
  obtain ⟨ha₀, ha, hb₀, hb, hp, hf₀, hf, hts⟩ := hl
  cases res_b with
  | false => exact ⟨hb₀, hb, fun _ h => by simp at h, hf₀, hf, hp, hts⟩
  | true =>
    exact ⟨ha, hb, ⟨hb₀, hb, fun _ h => by simp at h, hf₀, hf, hp, hts⟩,
      BC.Value.AllValidLifetimes.latestFuture hp hts, hf⟩

theorem Value.wrap_resBorrow_cyclic {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {current : Value} {P : PathElems}
    {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime}
    {p_b f_b_0 f_b : BC.Value} {ts_b : List BC.Value}
    (hD : D.WellFormed) (hw : current.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hr : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hd : BC.LftDead (Γ.killSet Alpha) (some α₀))
    {Γv : LftCtx} (hval : current.AllValidLifetimes Γv)
    (hsrcHidden : current.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden) :
    ∃ cut, Write current P
        (if res_b then
          .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
        else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) cut ∧
      Value.EndWritePreserves D Δ Γ ∅ Alpha true current cut true ∧ cut.toBC = current.toBC := by
  let borrowNew := if res_b then
    Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
      (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b
  have hmk : ∀ {Α : BC.LftSet},
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).WellFormed
        D Δ (Γ.killSet Alpha) Α true →
      borrowNew.WellFormed D Δ (Γ.killSet Alpha) Α true := by
    intro Α hb
    obtain ⟨-, hβ, -, -, hseq, hcompat, hpin, hwp, hwf, hwts⟩ := hb
    have hi : (Value.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b).WellFormed
        D Δ (Γ.killSet Alpha) Α true :=
      ⟨hβ, fun _ h => absurd h (Finset.notMem_empty _), hcompat.symm, hpin, hseq, hwf, hwp, hwts⟩
    cases res_b with
    | false => exact hi
    | true =>
        refine ⟨BorrowCheck.BC.Value.WellFormed.resBorrow_iff.mpr
          ⟨hcompat, BC.Value.WellFormed.latestFuture hwp hwts, hwf, trivial,
            lftVar_LC_bind β_b []⟩, hi, ?_⟩
        exact HasType.of_subtype (.refl (by simp only [Value.toBC]))
  have he : (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).Endable D Δ (Γ.killSet Alpha) →
      borrowNew.Endable D Δ (Γ.killSet Alpha) := by
    intro he
    cases res_b with
    | false =>
        simp only [borrowNew, Bool.false_eq_true, ↓reduceIte, Value.Endable,
          BC.LftVar.monadLift_eq_ofOpt] at he ⊢
        exact BC.Value.Endable_mutBorrow.mpr he.symm
    | true =>
        simp only [borrowNew, ↓reduceIte, Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
        exact BC.Value.Endable_resBorrow.mpr he
  have hf : (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).FrozenValue (Γ.killSet Alpha) →
      borrowNew.FrozenValue (Γ.killSet Alpha) := by
    intro hf
    exact (hd.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)).elim
  have hto : borrowNew.toBC =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC := by
    cases res_b with
    | false => simp only [borrowNew, Bool.false_eq_true, ↓reduceIte, Value.toBC]
    | true => simp only [borrowNew, ↓reduceIte, Value.toBC]; rfl
  have hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ borrowNew.toBC
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC := .refl hto
  have hnv : borrowNew.AllValidLifetimes Γv := Value.resBorrow_cyclic_lifetimes (hval.read hr)
  obtain ⟨cut, hwrite⟩ := read_write_exists hr borrowNew
  have hadtN : borrowNew.hiddenAdt =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).hiddenAdt := by
    cases res_b with
    | false => simp only [borrowNew, Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt]
    | true => simp only [borrowNew, ↓reduceIte, Value.hiddenAdt]
  have hretN : borrowNew.retained =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).retained := by
    cases res_b with
    | false => simp only [borrowNew, Bool.false_eq_true, ↓reduceIte, Value.retained]
    | true => simp only [borrowNew, ↓reduceIte, Value.retained]
  have hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha)
      (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) borrowNew := by
    obtain ⟨_, hbw⟩ := hw.read hr
    have h0' : (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).hiddenOf = 0 := by
      simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
    have h0 : borrowNew.hiddenOf = 0 := by
      rw [← h0']
      simp only [Value.hiddenOf, hadtN, hretN]
    refine Value.EndWriteLeaf.of_step hD (hbw.weak hD) (by rw [h0, h0'])
      (by
        rw [h0, h0', Multiset.sub_zero, Multiset.zero_sub]
        exact Multiset.zero_le _) trivial
      (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) (BCOriginStep.refl hto)
      (Value.newBC_of_subset (hto ▸ subset_rfl)) (fun {_} {_} {_} {_} {_} {_} _ _ hf => ?_)
    rw [h0, h0', Multiset.sub_zero, add_zero]
    exact ForgettableU.resBorrow_makeCyclic hf
  refine ⟨cut, hwrite, Value.endWrite_preserves_transport_side hD hw (fun h => by cases h)
    hr hwrite ?_ ?_ he hf hsub (BCOriginStep.refl hto) hval hnv
    (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))
    (Value.fresh_of_hiddenAdt_eq_empty (by
      cases res_b with
      | false => simp only [borrowNew, Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt]
      | true => simp only [borrowNew, ↓reduceIte, Value.hiddenAdt]))
    (Value.newBC_of_subset (hto ▸ subset_rfl)) hsrcHidden hleaf
    (Read.growAlong_of_congr hr hadtN hretN),
    hwrite.toBC_congr hr hto⟩
  · intro mode hm hold
    obtain rfl := hm rfl
    exact hmk hold
  · intro μ Α' Y Y' inside _ hsh _ _ hforget
    exact hforget.resBorrow_makeCyclic.mono_budget (hsh.mono (by
      simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val, add_zero]
      exact Multiset.zero_le _))

theorem Env.ReorgInvariant.resBorrow_cyclic_step {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_l : Path} {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value}
    {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀)) :
    ∃ Ω' cut,
      Write current P
        (if res_b then
          .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
        else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) cut ∧
      Value.EndWritePreserves D Δ Γ ∅ Alpha true current cut true ∧
      cut.toBC = current.toBC ∧
      EnvWrite Ω π_l
        (if res then
          .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
            (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
        else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) Ω' ∧
      DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  classical
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  obtain ⟨cut, hwrite, hlocal, hto⟩ :=
    Value.wrap_resBorrow_cyclic hinv.wellFormed.declsWf
      (hwLoan.2.2.2.1.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h))
      hborrow hdead (hinv.allValid.read hloan).2.2.2.2.1
      (Value.hiddenSub_child (hinv.read_hiddenOf_live hhid hloan) (e := .loan) rfl)
  let loanNew := if res then
    Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
    else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut
  obtain ⟨Ω', houterWrite⟩ := hloan.write_exists (new := loanNew)
  have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' :=
    .resBorrowCyclic hloan hborrow hdead rfl rfl hwrite rfl rfl rfl rfl rfl houterWrite
  have hcutMass : cut.hardCountIn (Γ.killSet Alpha) < current.hardCountIn (Γ.killSet Alpha) := by
    apply Value.hardCount_write_lt hborrow hwrite
    have hn : ¬ BC.LftLive (Γ.killSet Alpha) α₀ := fun h => hdead.not_live h
    have hcountBorrow :
        (if res_b then
          Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
        else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b).hardCountIn (Γ.killSet Alpha) =
          (if ¬ BC.LftLive (Γ.killSet Alpha) β₀ then 1 else 0) := by
      cases res_b with
      | false => exact Value.hardCountIn_eq _ _
      | true =>
          rw [if_pos rfl, Value.hardCountIn_eq]
          dsimp only
          exact Value.hardCountIn_eq _ _
    rw [hcountBorrow,
      Value.hardCountIn_eq _ (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)]
    dsimp only
    rw [if_pos hn]
    omega
  have hcountNew : loanNew.hardCountIn (Γ.killSet Alpha) =
      (if ¬ BC.LftLive (Γ.killSet Alpha) β₀ then 1 else 0) +
        (if ¬ BC.LftLive (Γ.killSet Alpha) (β_l.getD β₀) then 1 else 0) +
        cut.hardCountIn (Γ.killSet Alpha) := by
    cases res with
    | false => exact Value.activationCyclicResLoan_hardCountIn
    | true =>
        dsimp only [loanNew]
        rw [Value.hardCountIn_eq]
        exact Value.activationCyclicResLoan_hardCountIn
  have hstrict : Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) := by
    apply Env.hardCount_write_lt hloan houterWrite
    rw [hcountNew, Value.hardCountIn_eq _ (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)]
    dsimp only
    have hn : ¬ BC.LftLive (Γ.killSet Alpha) α₀ := fun h => hdead.not_live h
    rw [if_pos hn]
    have hfallback := activationFuture_count_le (Γ.killSet Alpha) β₀ β_l hwLoan.2.1
    omega
  have hImage : loanNew.toBC = (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => simp only [loanNew, Bool.false_eq_true, ↓reduceIte, Value.toBC,
            Value.activationCyclicResLoan_toBC]
        | true => simp only [loanNew, Bool.false_eq_true, ↓reduceIte, Value.toBC,
            Value.activationCyclicResLoan_toBC]
    | true => simp only [loanNew, ↓reduceIte, Value.toBC, hto]
  obtain ⟨Ω_bc, heq, hend⟩ := hinv.bcEnd
  rw [← heq] at hend
  refine ⟨Ω', cut, hwrite, hlocal, hto, houterWrite, hstep, hstrict, ?_⟩
  exact BC.Env.EndLifetimes.write_left_llbca hend hloan houterWrite
    (by intro target hold; simpa only [hImage] using hold)

private theorem EnvWrite.activation_noHardShr {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hΩ : Ω.NoHardShrBorrow Γ)
    (hnew : ∀ {Q k a₀ initial α t},
      Read new Q (.shrBorrow k a₀ initial α t) → BC.LftLive Γ a₀) :
    Ω'.NoHardShrBorrow Γ := by
  intro π' k a₀ initial α t hr
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨Q, he, hs⟩ | ⟨Q, he, hn, old, hs, hwrite⟩
  · exact hΩ hs
  · exact hnew hs
  · exact (hwrite.shrBorrow_not_ancestor hn).elim

private theorem Read.activation_leaf_eq {leaf out : Value} {P : PathElems}
    (hr : Read leaf P out) (hleaf : ∀ e, leaf.childAt e = none) : out = leaf := by
  cases P with
  | nil => exact hr.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

theorem Env.resBorrow_activation_noHardShr {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env} {π_l π_b : Path} {res res_b vis : Bool}
    {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {β_l α_l β_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value} {current returned : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current returned)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂)
    (hnosb : Ω.NoHardShrBorrow Γ) : Ω₂.NoHardShrBorrow Γ := by
  have hn₁ : Ω₁.NoHardShrBorrow Γ := by
    apply hwLoan.activation_noHardShr hnosb
    intro Q k a₀ initial α t hr
    obtain ⟨R, hQ, hi⟩ := Read.reservedLoanGhostActivation_payload
      (inner := .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l)
      hr (by intro he; cases he) (by intro he; cases he) (by intro he; cases he)
    have he := hi.activation_leaf_eq (by
      intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    cases he
  apply hwBorrow.activation_noHardShr hn₁
  intro Q k a₀ initial α t hr
  have hinner : ∃ R, Read (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) R
      (.shrBorrow k a₀ initial α t) := by
    cases res_b with
    | false => exact ⟨Q, hr⟩
    | true =>
        rcases hr.single_child (Value.single_child_of_equations (e := .loan)
            (inner := .mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
            (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
          ⟨hQ, he⟩ | ⟨R, hQ, hi⟩
        · cases he
        · exact ⟨R, hi⟩
  obtain ⟨R, hi⟩ := hinner
  rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
    ⟨hR, he⟩ | ⟨S, hR, hs⟩
  · cases he
  · obtain ⟨S₀, β, t₀, hs₀, ht, hle, hsub⟩ := hlinks.sharedBorrowOrigins.read hs
    exact hnosb (hloan.append (.resLoan rfl rfl hs₀))

theorem Env.resBorrow_cyclic_noHardShr {Γ : LftCtx} {Ω Ω' : Env}
    {π_l : Path} {P : PathElems} {res res_b vis : Bool}
    {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {β_l α_l β_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value} {current cut : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hcut : Write current P
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) cut)
    (hwrite : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) Ω')
    (hnosb : Ω.NoHardShrBorrow Γ) : Ω'.NoHardShrBorrow Γ := by
  apply hwrite.activation_noHardShr hnosb
  intro Q k a₀ initial α t hr
  have hcutSafe : ∀ {R}, Read cut R (.shrBorrow k a₀ initial α t) → BC.LftLive Γ a₀ := by
    intro R hr
    rcases hcut.read_cases hr with ⟨hd, hs⟩ | ⟨S, hR, hs⟩ | ⟨S, hR, hn, old, hs, hw⟩
    · exact hnosb (hloan.append (.resLoan rfl rfl hs))
    · have hinner : ∃ T, Read (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) T
          (.shrBorrow k a₀ initial α t) := by
        cases res_b with
        | false => exact ⟨S, hs⟩
        | true =>
            rcases hs.single_child (Value.single_child_of_equations (e := .loan)
                (inner := .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
                (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
              ⟨hS, he⟩ | ⟨T, hS, hi⟩
            · cases he
            · exact ⟨T, hi⟩
      obtain ⟨T, hi⟩ := hinner
      have he := hi.activation_leaf_eq (by
          intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      cases he
    · exact (hw.shrBorrow_not_ancestor hn).elim
  have hloanSafe : ∀ {R}, Read
      (.cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut) R
      (.shrBorrow k a₀ initial α t) → BC.LftLive Γ a₀ := by
    intro R hr
    rcases hr.single_child (Value.single_child_of_equations (e := .loan) (inner := cut)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hR, he⟩ | ⟨S, hR, hs⟩
    · cases he
    · exact hcutSafe hs
  obtain ⟨R, hQ, hi⟩ := Read.reservedLoanActivation_payload
    (inner := .cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut)
    hr (by intro he; cases he) (by intro he; cases he)
  exact hloanSafe hi

theorem EnvWrite.activation_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hD : D.WellFormed)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha)
    (hbindings : ∀ b ∈ Ω.bindings, b.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hr : EnvRead Ω π old)
    (hn : new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true)
    (hto : new.toBC = old.toBC)
    (hforget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Ω.alphaAt (Γ.killSet Alpha) π) Α' old →
      LftMultiset.ShiftLe Y Y' old.hiddenOf new.hiddenOf →
      Y.toFinset ⊆ (Γ.killSet Alpha).hidden →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside new)
    (hnotFrozen : ¬ old.FrozenValue (Γ.killSet Alpha))
    (hnoHard : ¬ old.HardHeadLive (Γ.killSet Alpha))
    {Γv : LftCtx} (hval : Env.AllValidLifetimes Γv Ω) (hnewVal : new.AllValidLifetimes Γv)
    (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ Ω.hiddenAdt → x ∈ old.hiddenAdt)
    (hΩHidden : Ω.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hnewLeaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hgrowP : ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Env.EndWritePreserves D Δ Γ Alpha Ω' true := by
  classical
  have ho := Env.wellFormed_read_at hbindings hr
  have he : old.Endable D Δ (Γ.killSet Alpha) → new.Endable D Δ (Γ.killSet Alpha) := by
    intro he
    exact Value.Endable.of_toBC hto (fun a ha => (Finset.mem_filter.mp ha).1)
      (fun hγ => (Γ.killSet Alpha).hiddenLive hγ) hn hgroup (he.toBC ho)
  exact hw.endWrite_preserves_transport_side hD hbindings hendable hdrop hr
    (fun {mode} hm _ => by
      have he : mode = true := hm rfl
      subst mode
      exact hn)
    (fun hside hsh _ hYH hf => hforget hside hsh hYH hf) he (fun h => (hnoHard h.hardHeadLive).elim)
    (fun h _ => (hnoHard h).elim)
    (fun hf => (hnotFrozen hf).elim) (.refl hto) (BCOriginStep.refl hto)
    hval hnewVal hnewHidden hnewFresh (Value.newBC_of_subset (hto ▸ subset_rfl)) hΩHidden
    hnewLeaf hgrowP

theorem Value.resBorrow_activated_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime}
    {p_b f_b_0 f_b : BC.Value} {ts_b : List BC.Value} {returned : Value}
    (hw : (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).WellFormed D Δ Γ Α true)
    (hr : returned.WellFormed D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) true)
    (hto : returned.toBC = latestFuture p_b ts_b) :
    (if res_b then
      Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
    else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).WellFormed D Δ Γ Α true := by
  obtain ⟨hα, hβ, hαβ, hres, hseq, hc, hpin, hwp, hwf, hwts⟩ := hw
  have hwl := BC.Value.WellFormed.latestFuture hwp hwts
  have hi : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b returned).WellFormed D Δ Γ Α true := by
    refine ⟨hβ, ?_, hpin, hr, hwf⟩
    change BC.Compat D returned.toBC f_b
    rw [hto]
    exact hc
  cases res_b with
  | false => exact hi
  | true =>
      exact ⟨BorrowCheck.BC.Value.WellFormed.resBorrow_iff.mpr
          ⟨hc, hwl, hwf, trivial, lftVar_LC_bind β_b []⟩, hi,
        HasType.of_subtype (.refl (by simp only [Value.toBC, hto]))⟩

theorem Value.resLoan_activated_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
    {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).WellFormed D Δ Γ Α true)
    (hd : BC.LftDead Γ (some α₀)) :
    (if res then
      Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
    else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).WellFormed D Δ Γ Α true := by
  have hparts := hw
  obtain ⟨hα, hβ, hαβ, hc, hcp, hpf, hseq, hhidden, hvis, hwp, hwf, hwts⟩ := hparts
  have hi : (Value.activationMutLoan vis ℓ β₀ β_l f_l ts_l).WellFormed D Δ Γ Α true :=
    Value.activationMutLoan_wellFormed hβ hvis hseq hwf hwts
  cases res with
  | false => exact hi
  | true =>
      refine ⟨.leDead hd hα, ?_, hi, ?_⟩
      · simpa only [Value.toBC] using (hw.weak hD).toBCWF
      · cases vis with
        | true =>
            exact HasType.of_subtype
              (.refl (by simp only [Value.activationMutLoan_toBC, ↓reduceIte]))
        | false =>
            refine HasType.of_subtype ?_
            simp only [Value.activationMutLoan_toBC, Bool.false_eq_true, ↓reduceIte]
            exact .mutLoanSame rfl rfl (.refl rfl)

/-- The value written at the loan by ReorgEnd-ReservedBorrow-Activate keeps the hidden
    lifetimes of the reserved loan (its ghost list / retained list is `hidden(current)`). -/
theorem Value.resLoan_activation_hiddenGrows {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value} :
    Value.HiddenGrows (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
      else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) := by
  have hadt : (Value.activationMutLoan vis ℓ β₀ β_l f_l ts_l).hiddenAdt = ∅ := by
    unfold Value.activationMutLoan Value.reservedFutureView
    split
    · simp only [Value.hiddenAdt]
    · simp only [Value.hiddenAdt]
  have hret : (Value.activationMutLoan vis ℓ β₀ β_l f_l ts_l).retained = 0 := by
    unfold Value.activationMutLoan Value.reservedFutureView
    split
    · simp only [Value.retained]
    · simp only [Value.retained]
  apply Value.HiddenGrows.of_retained
  · cases res with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt, hadt]
    | true => simp only [↓reduceIte, Value.hiddenAdt, hadt]
  · cases res with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.retained, hret, Value.hiddenOf,
          Value.hiddenAdt, Multiset.coe_toList, zero_add, le_refl]
    | true =>
        simp only [↓reduceIte, Value.retained, hret, Value.hiddenOf, Value.hiddenAdt,
          Multiset.coe_toList, zero_add, le_refl]

/-- The value written at the loan by ReorgEnd-ReservedBorrow-Activate has exactly the hidden
    lifetimes of the loan's content. -/
theorem Value.resLoan_activation_hiddenOf {res vis : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value} :
    (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
      else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).hiddenOf =
      current.hiddenOf := by
  have hadt : (Value.activationMutLoan vis ℓ β₀ β_l f_l ts_l).hiddenAdt = ∅ := by
    unfold Value.activationMutLoan Value.reservedFutureView
    split
    · simp only [Value.hiddenAdt]
    · simp only [Value.hiddenAdt]
  have hret : (Value.activationMutLoan vis ℓ β₀ β_l f_l ts_l).retained = 0 := by
    unfold Value.activationMutLoan Value.reservedFutureView
    split
    · simp only [Value.retained]
    · simp only [Value.retained]
  cases res with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained,
        hadt, hret, Finset.empty_val, zero_add, Multiset.coe_toList]
  | true =>
      simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained, hadt, hret,
        Finset.empty_val, zero_add, Multiset.coe_toList]

/-- The BC loan premises of a forgettable reserved loan, at its own lifetime `β_l` and at the
    lifetime `β_l.getD β₀` of the loan its activation creates (`β₀ ≤ β_l` by well-formedness:
    `β_l = ∅` forces `β₀` dead). -/
theorem Forgettable.resLoan_loanPremises {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value}
    {current : Value} (hle : BC.LftLe Γ (some β₀) β_l)
    (hf : Forgettable D Δ (.ext Γ) μ Α Y inside
      (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)) :
    chainForget D Δ (.ext Γ) μ Α Y inside (.mutLoan β_l (latestFuture f_l ts_l)) ∧
    chainForget D Δ (.ext Γ) μ Α Y inside
      (.mutLoan (some (β_l.getD β₀)) (latestFuture f_l ts_l)) := by
  have hext : chainForget D Δ (.ext Γ) μ Α Y inside
      (.mutLoan β_l (latestFuture f_l ts_l)) := by
    cases hf with
    | resLoan hv _ _ _ _ _ hbc =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.resLoan.inj hv
        exact hbc
    | var hv | lit hv | mutLoan hv | deadMutBorrow hv | cyclicMutLoan hv | cyclicMutBorrow hv
    | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
    | resBorrow hv | activatedResBorrow hv | cyclicResBorrow hv
    | activatedResLoan hv | cyclicResLoan hv | box hv | bot hv | fnPtr hv | tuple hv
    | mutBorrow hv | adt hv | ifThenElse hv | ghost hv => cases hv
  refine ⟨hext, ?_⟩
  cases β_l with
  | some b => exact hext
  | none =>
      -- prefix the chain by ExtSubtype-MutableLoan `mutLoan β₀ L ≤ mutLoan ∅ L` (`β₀ ≤ ∅`)
      obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := hext
      refine ⟨Y₁, X, τ', hY, hc, Chain.cons ?_ hch, hf⟩
      exact .mutLoan rfl rfl hle
        ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
        (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _)

/-- Forgettability of the value written at the loan by ReorgEnd-ReservedBorrow-Activate, from
    that of the reserved loan. -/
theorem Forgettable.resLoan_activation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value}
    {current : Value} (hle : BC.LftLe Γ (some β₀) β_l)
    (hf : Forgettable D Δ (.ext Γ) μ Α Y inside
      (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)) :
    Forgettable D Δ (.ext Γ) μ Α Y inside
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
      else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) := by
  obtain ⟨hext, hbeta⟩ := Forgettable.resLoan_loanPremises hle hf
  have hml :
      Forgettable D Δ (.ext Γ) μ Α Y inside (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) := by
    have hm : Forgettable D Δ (.ext Γ) μ Α Y inside
        (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l) := .mutLoan rfl hbeta
    unfold Value.activationMutLoan Value.reservedFutureView
    split
    · exact .fakeMutLoan rfl (.inr .empty) hm
    · exact hm
  cases res with
  | false => exact .ghost rfl hml
  | true => exact .activatedResLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _) hext hml

/-- Forgettability of the value written at the loan by ReorgEnd-ReservedBorrow-Cyclic, from
    that of the reserved loan. -/
theorem Forgettable.resLoan_cyclicActivation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value}
    {Α_c : BC.LftSet} {current cut : Value} (hle : BC.LftLe Γ (some β₀) β_l)
    (hf : Forgettable D Δ (.ext Γ) μ Α Y inside
      (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)) :
    Forgettable D Δ (.ext Γ) μ Α Y inside
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) := by
  obtain ⟨hext, hbeta⟩ := Forgettable.resLoan_loanPremises hle hf
  have hcl : Forgettable D Δ (.ext Γ) μ Α Y inside
      (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) := by
    have hc : Forgettable D Δ (.ext Γ) μ Α Y inside
        (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut) :=
      .cyclicResLoan rfl hbeta
    unfold Value.activationCyclicResLoan Value.reservedFutureView
    split
    · exact .fakeMutLoan rfl (.inr .empty) hc
    · exact hc
  cases res with
  | false => exact hcl
  | true => exact .activatedResLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _) hext hcl

/-- The loan premises of a forgettable reserved loan in a context reached by the growth
    write-backs (`LeafCtx`), with a binding budget of hidden lifetimes, at its own lifetime
    `β_l` and at the lifetime `β_l.getD β₀` of the loan its activation creates. When `β_l = ∅`,
    `β₀ ≤ ∅` is dead, hence neither hidden (`Γ.hiddenLive`), consumed nor bound, and the
    `chain_forget` of `&β₀ mut L` comes from that of `&∅ mut L` along the chain
    (`chainForget.deadLoanRaise_mutLoan`). -/
theorem ForgettableU.resLoan_leafLoanPremises {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {inside res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value}
    (hL : LeafCtx Γ.toLftCtx Γ.hidden Γ') (hU : U.toFinset ⊆ Γ.hidden)
    (hβ : BC.LftLe Γ.toLftCtx (some β₀) β_l) (hwL : (latestFuture f_l ts_l).WellFormed D Δ.toBC)
    (hf : ForgettableU D Δ Γ' μ Α Y U inside
      (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)) :
    chainForget D Δ Γ' μ Α U inside (.mutLoan β_l (latestFuture f_l ts_l)) ∧
    chainForget D Δ Γ' μ Α U inside
      (.mutLoan (some (β_l.getD β₀)) (latestFuture f_l ts_l)) := by
  have hext : chainForget D Δ Γ' μ Α U inside (.mutLoan β_l (latestFuture f_l ts_l)) := by
    cases hf with
    | resLoan hv _ _ _ _ _ hbc =>
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.resLoan.inj hv
        exact hbc
    | var hv | lit hv | mutLoan hv | deadMutBorrow hv | cyclicMutLoan hv | cyclicMutBorrow hv
    | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
    | resBorrow hv | activatedResBorrow hv | cyclicResBorrow hv
    | activatedResLoan hv | cyclicResLoan hv | box hv | bot hv | fnPtr hv | tuple hv
    | mutBorrow hv | adt hv | ifThenElse hv | ghost hv => cases hv
  refine ⟨hext, ?_⟩
  cases β_l with
  | some b => exact hext
  | none =>
      have hd : BC.LftDead Γ.toLftCtx (some β₀) := BC.LftDead.leDead .empty hβ
      have hnh : β₀ ∉ Γ.hidden := by
        intro hh
        cases hd with
        | mem hn => exact hn (Γ.hiddenLive hh)
      refine hext.deadLoanRaise_mutLoan hD (hL.2.1.lftDead hd) (fun hm => ?_)
        (fun hm => hnh (hU (Multiset.mem_toFinset.mpr hm))) hwL
      simp only [BC.ExtLftCtx.forbidden, hL.1, Finset.empty_union] at hm
      exact hnh (hL.2.2 hm)

/-- A lifetime dead in `Γ` is not forbidden in a context reached by the growth write-backs
    (`LeafCtx`), which consumes only hidden lifetimes. -/
theorem LeafCtx.notForbidden_of_dead {Γ : LftCtx} {Γ' : BC.ExtLftCtx}
    (hL : LeafCtx Γ.toLftCtx Γ.hidden Γ') {α : Option Lifetime}
    (hd : BC.LftDead Γ.toLftCtx α) : Γ'.NotForbidden α := by
  intro a ha hm
  subst ha
  simp only [BC.ExtLftCtx.forbidden, hL.1, Finset.empty_union] at hm
  cases hd with
  | mem hn => exact hn (Γ.hiddenLive (hL.2.2 hm))

/-- **The leaf obligations of a reserved loan replaced at its activation** by a value `new` with
    the same image (ReorgEnd-ReservedBorrow-Activate / -Cyclic): HasType-Exact / -Tail / -Bot as
    in `HasTypeY.leaf_of_step_le` (the leaf step is reflexivity); HasType-ReservedLoan (`res`)
    becomes HasType-Tail over HasType-Exact of `new` along the chain of the loan's typing
    (`HasTypeY.toChain_hidden`), whose binders lie in the binding budget and in `hidden(old)`,
    which `new` may bind. The hidden lifetimes `new` does not own are funded by its growth. -/
theorem Value.EndWriteLeaf.of_resLoan {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
    {p_l f_l : BC.Value} {ts_l : List BC.Value} {current new : Value}
    (hwf : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).WeakWellFormed D Δ)
    (hle : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf ≤ new.hiddenOf)
    (hoH : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf.toFinset ⊆
      Γ.hidden)
    (htoBC : new.toBC = (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC)
    (hown : new.hiddenOf - (new.own : Multiset Lifetime) ≤
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf -
        ((Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).own : Multiset Lifetime) +
        (new.hiddenOf - (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf))
    (hbind : res = true → ∃ ηs, new.Bindable ηs ∧
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf ≤ ηs ∧
      new.hiddenOf - (new.own : Multiset Lifetime) ≤
        new.hiddenOf - (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf)
    (hF : ∀ {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ.toLftCtx Γ.hidden Γ' →
      U.toFinset ⊆ Γ.hidden →
      ForgettableU D Δ Γ' μ Α Y U inside
        (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l) →
      ForgettableU D Δ Γ' μ Α (Y + (new.hiddenOf -
        (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf)) U inside new) :
    Value.EndWriteLeaf D Δ Γ (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l) new := by
  set old : Value := .resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l with hold
  have hS : new.hiddenOf = old.hiddenOf + (new.hiddenOf - old.hiddenOf) :=
    (add_tsub_cancel_of_le hle).symm
  have hleafStep : ∀ {Γ' : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ.toLftCtx Γ.hidden Γ' →
      Γ'.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ' Α .regular new.toBC old.toBC ∧ Γ'.NoForbidden new.toBC :=
    fun _ hnf => ⟨.refl htoBC rfl hnf, htoBC ▸ hnf⟩
  refine ⟨fun {Γ'} {Α} {Y} {U} {τ} hL hYH hUH hUY h => ?_, hF⟩
  generalize hv : old = w at h
  induction h with
  | exact htgt hY hnf =>
    subst hv htgt
    exact HasTypeY.leaf_exact_le hown hleafStep hL hY hnf
  | tail _ hch hY hU hU₁ hbind' hcons hnf ih =>
    subst hv
    exact HasTypeY.leaf_tail_le hYH hUH (fun h₁ h₂ => ih hL h₁ h₂ hU₁ rfl) hch hY hU hU₁
      (fun hne => by
        obtain ⟨ηs, hb, _⟩ := hbind' hne
        cases hb with
        | deadMutBorrow h =>
          rw [hold] at h
          cases h
        | activatedResLoan h =>
          rw [hold] at h
          cases h) hcons hnf
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    subst hv htgt
    exact HasTypeY.leaf_bot_le hD hwf hS hoH hleafStep hF hL hYH hUH hY hYh hc hch hxf
      hcompat hf hct hnf
  | @resLoan Γ'' Α' Y' U' Y_c U_c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsrc htgt ha hb hnf' hp hf'
      hnp hnp' hnl hnf'' hYc hUc hUcY hdisj hcont _ =>
    subst hv htgt
    have hres : res = true := by
      rw [hold] at hsrc
      simp only [Value.resLoan.injEq] at hsrc
      exact hsrc.1
    have hRL : HasTypeY D Δ Γ'' Α' Y' U' old _ :=
      .resLoan hsrc rfl ha hb hnf' hp hf' hnp hnp' hnl hnf'' hYc hUc hUcY hdisj hcont
    obtain ⟨W, hWU, hWH, hc, hvo, hτ⟩ := hRL.toChain_hidden hL.1
    obtain ⟨ηs, hbη, hηs, hownS⟩ := hbind hres
    have hWU' : W ≤ U' := hWU.trans (Multiset.filter_le _ _)
    refine .tail (Y₁ := new.hiddenOf - (new.own : Multiset Lifetime)) (U₁ := 0) (Y₂ := W)
      (.exact rfl le_rfl (htoBC ▸ hvo)) (htoBC ▸ hc) ?_ ?_ (Multiset.zero_le _)
      (fun _ => ⟨ηs, hbη, by rw [zero_add]; exact hWH.trans hηs⟩) ?_ hτ
    · rw [add_comm]
      exact add_le_add (hWU'.trans hUY) hownS
    · rw [zero_add]
      exact hWU'
    · exact Finset.subset_empty.mp (fun γ hγ => absurd (Finset.mem_inter.mp hγ).2
        (Multiset.mem_filter.mp (Multiset.mem_of_le hWU
          (Multiset.mem_toFinset.mp (Finset.mem_inter.mp hγ).1))).2)
  | tuple hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | cons hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | fold hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | mutBorrow hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | cyclicMutBorrow hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | shrLoanHidden hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | ghost hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | box hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | ifThenElseTrue hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | ifThenElseFalse hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc

/-- The forgettability half of the leaf of ReorgEnd-ReservedBorrow-Activate's loan write, in a
    context reached by the growth write-backs (`LeafCtx`): Forgettable-ReservedLoan gives the
    activated loan's forgettability (`ForgettableU.resLoan_leafLoanPremises`; the reserved
    loan's lifetime `α_l ≤ α₀` is dead, hence not forbidden). -/
theorem ForgettableU.resLoan_activation_leaf {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {inside res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value}
    (hL : LeafCtx Γ.toLftCtx Γ.hidden Γ') (hU : U.toFinset ⊆ Γ.hidden)
    (hαl : BC.LftDead Γ.toLftCtx α_l) (hβ : BC.LftLe Γ.toLftCtx (some β₀) β_l)
    (hwL : (latestFuture f_l ts_l).WellFormed D Δ.toBC)
    (hf : ForgettableU D Δ Γ' μ Α Y U inside
      (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)) :
    ForgettableU D Δ Γ' μ Α Y U inside
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
      else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) := by
  obtain ⟨hext, hbeta⟩ := ForgettableU.resLoan_leafLoanPremises hD hL hU hβ hwL hf
  have hml : ForgettableU D Δ Γ' μ Α Y U inside (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) := by
    have hm : ForgettableU D Δ Γ' μ Α Y U inside
        (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l) := .mutLoan rfl hbeta
    unfold Value.activationMutLoan Value.reservedFutureView
    split
    · exact .fakeMutLoan rfl (.inr .empty) hm
    · exact hm
  cases res with
  | false => exact .ghost rfl hml
  | true => exact .activatedResLoan rfl (hL.notForbidden_of_dead hαl) hext hml

/-- The forgettability half of the leaf of ReorgEnd-ReservedBorrow-Cyclic's loan write, in a
    context reached by the growth write-backs (`LeafCtx`), as
    `ForgettableU.resLoan_activation_leaf`. -/
theorem ForgettableU.resLoan_cyclicActivation_leaf {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {inside res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value} {Α_c : BC.LftSet}
    {current cut : Value}
    (hL : LeafCtx Γ.toLftCtx Γ.hidden Γ') (hU : U.toFinset ⊆ Γ.hidden)
    (hαl : BC.LftDead Γ.toLftCtx α_l) (hβ : BC.LftLe Γ.toLftCtx (some β₀) β_l)
    (hwL : (latestFuture f_l ts_l).WellFormed D Δ.toBC)
    (hf : ForgettableU D Δ Γ' μ Α Y U inside
      (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)) :
    ForgettableU D Δ Γ' μ Α Y U inside
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) := by
  obtain ⟨hext, hbeta⟩ := ForgettableU.resLoan_leafLoanPremises hD hL hU hβ hwL hf
  have hcl : ForgettableU D Δ Γ' μ Α Y U inside
      (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) := by
    have hc : ForgettableU D Δ Γ' μ Α Y U inside
        (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut) :=
      .cyclicResLoan rfl hbeta
    unfold Value.activationCyclicResLoan Value.reservedFutureView
    split
    · exact .fakeMutLoan rfl (.inr .empty) hc
    · exact hc
  cases res with
  | false => exact hcl
  | true => exact .activatedResLoan rfl (hL.notForbidden_of_dead hαl) hext hcl

/-- **The leaf obligations of ReorgEnd-ReservedBorrow-Activate's loan write**
    (`Value.EndWriteLeaf.of_resLoan`): the activated loan has the image of the reserved loan,
    owns the hidden lifetimes of its content (so that it needs no funding and may bind them),
    and is forgettable where the reserved loan is (`ForgettableU.resLoan_activation_leaf`). -/
theorem Value.EndWriteLeaf.resLoan_activation {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value}
    {current : Value}
    (hw : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).WellFormed D Δ Γ Α true)
    (hd : BC.LftDead Γ.toLftCtx (some α₀))
    (hoH : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf.toFinset ⊆
      Γ.hidden) :
    Value.EndWriteLeaf D Δ Γ (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
      else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) := by
  have hparts := hw
  obtain ⟨hα, hβ, -, -, -, -, -, -, -, -, hwf, hwts⟩ := hparts
  have hαl : BC.LftDead Γ.toLftCtx α_l := .leDead hd hα
  have hwL : (latestFuture f_l ts_l).WellFormed D Δ.toBC :=
    BC.Value.WellFormed.latestFuture hwf hwts
  have hold : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf =
      current.hiddenOf := by
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hown0 : (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
      else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).hiddenOf -
      ((if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
      else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).own :
        Multiset Lifetime) = 0 := by
    rw [Value.resLoan_activation_hiddenOf]
    ext x
    cases res with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.own, Multiset.coe_toList,
          Multiset.count_sub, Nat.sub_self, Multiset.count_zero]
    | true =>
        simp only [↓reduceIte, Value.own, Multiset.coe_toList, Multiset.count_sub, Nat.sub_self,
          Multiset.count_zero]
  refine Value.EndWriteLeaf.of_resLoan hD (hw.weak hD) Value.resLoan_activation_hiddenGrows.le hoH
    ?_ ?_ ?_ (fun hL hU hf =>
      (ForgettableU.resLoan_activation_leaf hD hL hU hαl hβ hwL hf).mono_budget
        (Multiset.le_add_right _ _) le_rfl)
  · cases res with
    | false =>
        cases vis with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
            Value.activationMutLoan_toBC]
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
            Value.activationMutLoan_toBC]
    | true => simp only [↓reduceIte, Value.toBC]
  · rw [hown0]
    exact Multiset.zero_le _
  · intro hres
    subst hres
    refine ⟨current.hiddenOf.toList, .activatedResLoan rfl, ?_, ?_⟩
    · rw [hold, Multiset.coe_toList]
    · rw [hown0]
      exact Multiset.zero_le _

theorem Env.ReorgInvariant.resBorrow_activation_loan_local
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_l : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
    {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁) :
    Env.EndWritePreserves D Δ Γ Alpha Ω₁ true := by
  have hwL := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlCurrentBC : current.toBC.AllValidLifetimes Γ :=
    toBC_allLive (hwL.2.2.2.1.weak hinv.wellFormed.declsWf) hlLoan.2.2.2.2.1 rfl
  exact hwLoan.activation_local hinv.wellFormed.declsWf hinv.group
    hinv.wellFormed.bindingsWf hinv.endable hinv.anonDroppable hloan
    (Value.resLoan_activated_wf hinv.wellFormed.declsWf hwL hdead)
    (by cases res with
        | false =>
            cases vis with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
            | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
        | true => simp only [↓reduceIte, Value.toBC])
    (fun _ hsh _ hf => (Forgettable.resLoan_activation hwL.2.1 hf).mono_budget
      (hsh.mono Value.resLoan_activation_hiddenGrows.le))
    (fun hf => hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1))
    (fun h => hdead.not_live h.1) hinv.allValid
    (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
    Value.resLoan_activation_hiddenGrows
    (Value.fresh_of_hiddenAdt_eq_empty (by
      cases res with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt, Value.activationMutLoan,
            Value.reservedFutureView, apply_ite Value.hiddenAdt, ite_self]
      | true =>
          simp only [↓reduceIte, Value.hiddenAdt, Value.activationMutLoan,
            Value.reservedFutureView, apply_ite Value.hiddenAdt, ite_self]))
    (hinv.hiddenOf_live hhid)
    (Value.EndWriteLeaf.resLoan_activation hinv.wellFormed.declsWf hwL hdead
      (hinv.read_hiddenOf_live hhid hloan))
    (EnvRead.growAlong_of_distinct hloan hwLoan hinv.hiddenInv.hiddenDistinct
      (by
        cases res with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM, Value.activationMutLoan,
              Value.reservedFutureView, apply_ite Value.hiddenAdtM, ite_self]
            exact Multiset.zero_le _
        | true =>
            simp only [↓reduceIte, Value.hiddenAdtM, Value.activationMutLoan,
              Value.reservedFutureView, apply_ite Value.hiddenAdtM, ite_self]
            exact Multiset.zero_le _)
      Value.resLoan_activation_hiddenGrows.le)

theorem Env.ReorgInvariant.resBorrow_activation_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀)) (hdisj : Path.Disjoint π_l π_b)
    (hr : returned.WellFormed D Δ (Γ.killSet Alpha)
      (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) (Ω.alphaAt (Γ.killSet Alpha) π_b)) true)
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hl : returned.AllValidLifetimes Γ)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂)
    (hretM : returned.hiddenAdtM = current.hiddenAdtM)
    (hretained : returned.retained = current.retained) :
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ := by
  have hlocal₁ := hinv.resBorrow_activation_loan_local hhid hloan hdead hwLoan
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  have hwB := Env.wellFormed_read_at hlocal₁.bindingsWf hb₁ hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hwCurrent := (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.2.2.1
  have hlCurrentBC : current.toBC.AllValidLifetimes Γ :=
    toBC_allLive (hwCurrent.weak hinv.wellFormed.declsWf) hlLoan.2.2.2.2.1 rfl
  have hl₁ := hwLoan.allValid hinv.allValid hloan
    (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
  have hretHid : returned.HiddenDistinct ∧ ∀ x ∈ returned.hiddenAdt, x ∉ Ω₁.hiddenAdt := by
    have hcur : current.HiddenDistinct :=
      (hinv.hiddenInv.hiddenDistinct.read hloan).read (.resLoan rfl rfl (.base rfl rfl))
    refine ⟨by
      show returned.hiddenAdtM.Nodup
      rw [hretM]
      exact hcur, fun x hx => ?_⟩
    have hxc : x ∈ current.hiddenAdt := by
      rw [← Value.mem_hiddenAdtM, ← hretM, Value.mem_hiddenAdtM]
      exact hx
    refine hwLoan.notMem_hiddenAdt_of_replaced hinv.hiddenInv.hiddenDistinct hloan
      (by simpa only [Value.hiddenAdt] using hxc) ?_
    cases res with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt, Value.activationMutLoan,
          Value.reservedFutureView, apply_ite Value.hiddenAdt, ite_self]
        simp
    | true =>
        simp only [↓reduceIte, Value.hiddenAdt, Value.activationMutLoan,
          Value.reservedFutureView, apply_ite Value.hiddenAdt, ite_self]
        simp
  have hlocal₂ := hwBorrow.activation_local hinv.wellFormed.declsWf hinv.group
    hlocal₁.bindingsWf hlocal₁.endable hlocal₁.anonDroppable hb₁
    (Value.resBorrow_activated_wf hwB
      (by rw [Env.alphaAt_write_disjoint hwLoan hdisj]; exact hr) hto)
    (by cases res_b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
        | true => simp only [↓reduceIte, Value.toBC]; rfl)
    (fun {μ Α' Y Y' _} hfside hsh hYH hf => by
      have hsum : returned.hiddenOf + Y ≤ Y' := by
        refine Multiset.le_iff_count.mpr fun γ => ?_
        have h1 := hsh γ
        cases res_b with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenOf, Value.hiddenAdt,
              Value.retained, Finset.empty_val, add_zero, Multiset.count_add,
              Multiset.count_zero] at h1 ⊢
            omega
        | true =>
            simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained,
              Finset.empty_val, add_zero, Multiset.count_add, Multiset.count_zero] at h1 ⊢
            omega
      have hwact := Value.resBorrow_activated_wf hwB
        (by rw [Env.alphaAt_write_disjoint hwLoan hdisj]; exact hr) hto
      have hwm : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b returned).WellFormed D Δ (Γ.killSet Alpha)
          (Ω₁.alphaAt (Γ.killSet Alpha) π_b) true := by
        cases res_b with
        | false => exact hwact
        | true => exact hwact.2.1
      have hret' : AlphaRetargetHidden (Γ.killSet Alpha) Y'.toFinset
          (Ω₁.alphaAt (Γ.killSet Alpha) π_b) Α' := by
        rcases hfside with h | hfr | hk
        case inl => exact h
        case inr.inl =>
          exact (hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfr.1)).elim
        case inr.inr => exact .of_kept hk
      have hcurH : current.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden :=
        Value.hiddenSub_child (hinv.read_hiddenOf_live hhid hloan) (e := .loan) rfl
      have hHH : ∀ a ∈ returned.hiddenOf, a ∈ (Γ.killSet Alpha).hidden := by
        intro a ha
        apply hcurH
        rw [Multiset.mem_toFinset]
        simp only [Value.hiddenOf, Multiset.mem_add, Finset.mem_val] at ha ⊢
        rcases ha with h | h
        case inl =>
          left
          rw [← Value.mem_hiddenAdtM, ← hretM, Value.mem_hiddenAdtM]
          exact h
        case inr =>
          right
          rw [← hretained]
          exact h
      -- the budget is hidden: supplied by the callback (`EndWritePreserves.forgettable`)
      have hYhid : ∀ γ ∈ Y, γ ∈ (Γ.killSet Alpha).hidden :=
        fun γ hγ => hYH (Multiset.mem_toFinset.mpr hγ)
      /- TODO(exadt-w4): the remaining side conditions of N3 at the mutable borrow
         (`Forgettable.mutBorrow_of_resBorrow`): the index `Α'` and `μ^?` not hidden
         (`HiddenBudget`; `μ^?` is not used by the mutable-borrow transport, which resets it to
         `β_b`, but the statement of `ChainTransportW` asks for it; `Α'` is used through
         `HiddenBudget.filterLe` at `β₀`) and `TransportSide` of the new mutable borrow (`β_b` and
         the lifetimes of the borrows / reserved loans / visible shared loans of `returned` not
         hidden). `Α'` and `μ^?` are those of an arbitrary Forgettable of the reserved borrow
         handed to the callback of `endWrite_preserves_transport_side`, which records nothing
         about them; `TransportSide` is not recorded for values below folded ADTs. -/
      have hsides : (∀ γ ∈ Α', ∀ a, γ = some a → a ∉ (Γ.killSet Alpha).hidden) ∧
          (∀ a, μ = some a → a ∉ (Γ.killSet Alpha).hidden) ∧
          TransportSide (Γ.killSet Alpha) (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) := sorry
      obtain ⟨hΑ', hμ, hside⟩ := hsides
      have hbud : HiddenBudget (Γ.killSet Alpha) μ Α' Y := ⟨hYhid, hΑ', hμ⟩
      exact (hf.resBorrow_activate hinv.wellFormed.declsWf hwm hto hretHid.1 le_rfl hret'
        (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hsum ha))
        (fun a ha => Multiset.mem_toFinset.mpr
          (Multiset.mem_of_le hsum (Multiset.mem_add.mpr (Or.inl ha))))
        hHH hbud hside).mono_budget hsum)
    (fun hf => hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1))
    (fun h => hdead.not_live h.1) hl₁
    (Value.resBorrow_activated_lifetimes (hinv.allValid.read hborrow) hl)
    (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))
    (fun x hx hΩ => absurd hΩ (hretHid.2 x (by
      cases res_b with
      | false => simpa only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt] using hx
      | true => simpa only [↓reduceIte, Value.hiddenAdt] using hx)))
    (hwLoan.hiddenOf_toFinset_subset hloan (hinv.hiddenOf_live hhid)
      (by
        rw [Value.resLoan_activation_hiddenOf]
        exact Value.hiddenSub_child (hinv.read_hiddenOf_live hhid hloan) (e := .loan) rfl))
    (by
      /- The written value has the reserved borrow's image, so the positional typings follow
         from `Value.EndWriteLeaf.of_step` (HasType-Exact funded by `hidden(returned)`). -/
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
      have h0 : (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).hiddenOf = 0 := by
        simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
      have hownNew : (if res_b then
            Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
              (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
          else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).own = [] := by
        cases res_b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.own]
        | true => simp only [↓reduceIte, Value.own]
      refine Value.EndWriteLeaf.of_step hinv.wellFormed.declsWf (hwB.weak hinv.wellFormed.declsWf)
        (by rw [h0]; exact Multiset.zero_le _)
        (by rw [h0, hownNew]; simp only [Multiset.coe_nil, tsub_zero, Multiset.zero_sub, zero_add]; exact le_rfl)
        trivial (by rw [h0]; simp) (BCOriginStep.refl hBorrowImage)
        (Value.newBC_of_subset (hBorrowImage ▸ subset_rfl)) ?_
      intro Γ' μ Α Y U inside _ _ hf
      have hchain := hf.resBorrow_mutBorrowImage
      /- TODO(exadt-w3): Forgettable-MutableBorrow of `MB(ℓ, β₀, β_b, τ_(f,0), τ_f, returned)` in
         the leaf context `Γ'` (consuming hidden lifetimes of `kill(Γ, Α)`), at the budget raised
         by `hidden(returned)`, from `hchain`, the `chain_forget` of the image
         `mutBorrow β_b τ_f latest(τ_p, τ⃗)` (and, when `res_b`, from the reserved borrow's chain
         `hf.resBorrow_inv.1` for ARB): invert the chain at the mutable-borrow head and transport
         the content's forgettability back to `returned` (`ChainTransportA.mutBorrow`,
         TransportChainForgetA.lean, as `Forgettable.mutBorrow_of_resBorrow` in `ext(Γ)`).
         Deferred until w4's `ChainTransportA` covers every value form and leaf contexts. -/
      exact (fun _ => sorry) hchain)
    (EnvRead.growAlong_of_envDistinct hb₁ hwBorrow
      (hwLoan.hiddenListsDistinct hloan hinv.hiddenInv.hiddenDistinct (by
        cases res with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM, Value.activationMutLoan,
              Value.reservedFutureView, apply_ite Value.hiddenAdtM, ite_self]
            exact Multiset.zero_le _
        | true =>
            simp only [↓reduceIte, Value.hiddenAdtM, Value.activationMutLoan,
              Value.reservedFutureView, apply_ite Value.hiddenAdtM, ite_self]
            exact Multiset.zero_le _))
      (EnvWrite.hiddenListsDistinct₂ hwLoan hloan hwBorrow hb₁ hinv.hiddenInv.hiddenDistinct (by
        cases res with
        | false =>
            cases res_b with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM,
                  Value.activationMutLoan, Value.reservedFutureView, apply_ite Value.hiddenAdtM,
                  ite_self, hretM, zero_add, add_zero, le_refl]
            | true =>
                simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM,
                  Value.activationMutLoan, Value.reservedFutureView, apply_ite Value.hiddenAdtM,
                  ite_self, hretM, zero_add, add_zero, le_refl]
        | true =>
            cases res_b with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM,
                  Value.activationMutLoan, Value.reservedFutureView, apply_ite Value.hiddenAdtM,
                  ite_self, hretM, zero_add, add_zero, le_refl]
            | true =>
                simp only [↓reduceIte, Value.hiddenAdtM,
                  Value.activationMutLoan, Value.reservedFutureView, apply_ite Value.hiddenAdtM,
                  ite_self, hretM, zero_add, add_zero, le_refl]))
      (by
        cases res_b with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenOf, Value.hiddenAdt,
              Value.retained, Finset.empty_val, add_zero]
            exact Multiset.zero_le _
        | true =>
            simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt,
              Value.retained, Finset.empty_val, add_zero]
            exact Multiset.zero_le _))
  exact ⟨hlocal₂.bindingsWf, hlocal₂.endable, hlocal₂.anonDroppable⟩

theorem Value.resLoan_cyclic_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α_c : BC.LftSet} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {β_l α_l : Option Lifetime}
    {p_l f_l : BC.Value} {ts_l : List BC.Value} {current cut : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).WellFormed D Δ Γ Α true)
    (hd : BC.LftDead Γ (some α₀)) (hc : cut.WellFormed D Δ Γ ∅ true)
    (hto : cut.toBC = current.toBC) (hforget : Forgettable₀ D Δ (.ext Γ) ∅ true cut) :
    (if res then
      Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
    else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).WellFormed D Δ Γ Α true := by
  have hparts := hw
  obtain ⟨hα, hβ, hαβ, hwc, hcp, hpf, hseq, hhidden, hvis, hwp, hwf, hwts⟩ := hparts
  have hi : (Value.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).WellFormed D Δ Γ Α true :=
    Value.activationCyclicResLoan_wellFormed hβ hvis hseq hc.of_empty_alpha
      (hforget.mono_alpha (Finset.empty_subset _)) hwf hwts
  cases res with
  | false => exact hi
  | true =>
      refine ⟨.leDead hd hα, ?_, hi, ?_⟩
      · simpa only [Value.toBC, hto] using (hw.weak hD).toBCWF
      · cases vis with
        | true =>
            exact HasType.of_subtype
              (.refl (by simp only [Value.activationCyclicResLoan_toBC, ↓reduceIte]))
        | false =>
            refine HasType.of_subtype ?_
            simp only [Value.activationCyclicResLoan_toBC, Bool.false_eq_true, ↓reduceIte]
            exact .mutLoanSame rfl rfl (.refl rfl)

/-- **The leaf obligations of ReorgEnd-ReservedBorrow-Cyclic's loan write**
    (`Value.EndWriteLeaf.of_resLoan`): the written value has the image of the reserved loan (the
    cut content has the image of the current one); the activated loan owns the hidden lifetimes
    of the current content and the cut content is funded by the growth; the written value is
    forgettable where the reserved loan is (`ForgettableU.resLoan_cyclicActivation_leaf`). -/
theorem Value.EndWriteLeaf.resLoan_cyclicActivation {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value}
    {Α_c : BC.LftSet} {current cut : Value}
    (hw : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).WellFormed D Δ Γ Α true)
    (hd : BC.LftDead Γ.toLftCtx (some α₀))
    (hoH : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf.toFinset ⊆
      Γ.hidden)
    (hto : cut.toBC = current.toBC) (hcut : current.hiddenOf ≤ cut.hiddenOf) :
    Value.EndWriteLeaf D Δ Γ (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) := by
  have hparts := hw
  obtain ⟨hα, hβ, -, -, -, -, -, -, -, -, hwf, hwts⟩ := hparts
  have hαl : BC.LftDead Γ.toLftCtx α_l := .leDead hd hα
  have hwL : (latestFuture f_l ts_l).WellFormed D Δ.toBC :=
    BC.Value.WellFormed.latestFuture hwf hwts
  have hold : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenOf =
      current.hiddenOf := by
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hownOld : ((Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).own :
      Multiset Lifetime) = 0 := by
    simp only [Value.own, Multiset.coe_nil]
  have hcl : (Value.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).hiddenOf =
      cut.hiddenOf ∧
      ((Value.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).own : Multiset Lifetime) =
        0 := by
    unfold Value.activationCyclicResLoan Value.reservedFutureView
    split
    · simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own, Multiset.coe_nil,
        and_self]
    · simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own, Multiset.coe_nil,
        and_self]
  have hcount := Multiset.le_iff_count.mp hcut
  refine Value.EndWriteLeaf.of_resLoan hD (hw.weak hD) ?_ hoH ?_ ?_ ?_ (fun hL hU hf =>
      (ForgettableU.resLoan_cyclicActivation_leaf hD hL hU hαl hβ hwL hf).mono_budget
        (Multiset.le_add_right _ _) le_rfl)
  · rw [hold]
    cases res with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hcl.1]
        exact hcut
    | true =>
        simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained,
          Multiset.coe_toList]
        simp only [Value.hiddenOf] at hcl
        rw [← add_assoc, hcl.1]
        exact Multiset.le_add_left _ _
  · cases res with
    | false =>
        cases vis with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
            Value.activationCyclicResLoan_toBC]
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
            Value.activationCyclicResLoan_toBC]
    | true => simp only [↓reduceIte, Value.toBC, hto]
  · rw [hold, hownOld]
    cases res with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hcl.1, hcl.2]
        exact Multiset.le_iff_count.mpr fun x => by
          have := hcount x
          simp only [Multiset.count_sub, Multiset.count_add, Multiset.count_zero]
          omega
    | true =>
        simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own,
          Multiset.coe_toList]
        simp only [Value.hiddenOf] at hcl
        rw [← add_assoc, hcl.1]
        exact Multiset.le_iff_count.mpr fun x => by
          simp only [Multiset.count_sub, Multiset.count_add, Multiset.count_zero]
          omega
  · intro hres
    subst hres
    refine ⟨current.hiddenOf.toList, .activatedResLoan rfl, ?_, ?_⟩
    · rw [hold, Multiset.coe_toList]
    · simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own,
        Multiset.coe_toList]
      simp only [Value.hiddenOf] at hcl
      rw [← add_assoc, hcl.1]

theorem Env.ReorgInvariant.resBorrow_cyclic_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_l : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value} {current cut : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hwCut : cut.WellFormed D Δ (Γ.killSet Alpha) ∅ true) (hto : cut.toBC = current.toBC)
    (hforgetCut : Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) ∅ true cut)
    (hlCut : cut.AllValidLifetimes Γ) (hadtCut : cut.hiddenAdt ⊆ current.hiddenAdt)
    (hwrite : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) Ω')
    (hhidCut : Value.HiddenGrows current cut) (hcutM : cut.hiddenAdtM ≤ current.hiddenAdtM)
    (hforgetNew : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
        (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l) →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
        (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
          (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
        else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)) :
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω' := by
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hlCutBC : cut.toBC.AllValidLifetimes Γ :=
    toBC_allLive (hwCut.weak hinv.wellFormed.declsWf) hlCut rfl
  have hgrowNew : Value.HiddenGrows (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
          (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) current.hiddenOf.toList
        else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) := by
      have hgrow : Value.HiddenGrows (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
          (Value.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) :=
        .wrap (by simp only [Value.hiddenAdt])
          (by simp only [apply_ite Value.hiddenAdt, Value.hiddenAdt, Value.activationCyclicResLoan,
            Value.reservedFutureView, ite_self])
          (by simp only [Value.retained])
          (by simp only [apply_ite Value.retained, Value.retained, Value.activationCyclicResLoan,
            Value.reservedFutureView, ite_self])
          hhidCut
      cases res with
      | false => exact hgrow
      | true =>
          refine hgrow.trans (.of_mono ?_ ?_)
          · simp only [↓reduceIte, Value.hiddenAdt, subset_refl]
          · simp only [↓reduceIte, Value.retained]
            exact Multiset.le_add_right _ _
  have hlocal := hwrite.activation_local hinv.wellFormed.declsWf hinv.group
    hinv.wellFormed.bindingsWf hinv.endable hinv.anonDroppable hloan
    (Value.resLoan_cyclic_wf hinv.wellFormed.declsWf hwLoan hdead hwCut hto hforgetCut)
    (by cases res with
        | false =>
            cases vis with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
                Value.activationCyclicResLoan_toBC]
            | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
                Value.activationCyclicResLoan_toBC]
        | true => simp only [↓reduceIte, Value.toBC, hto])
    (fun _ hsh _ hf => (hforgetNew hf).mono_budget (hsh.mono hgrowNew.le))
    (fun hf => hdead.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1))
    (fun h => hdead.not_live h.1) hinv.allValid
    (Value.resLoan_cyclic_lifetimes (hinv.allValid.read hloan) hlCut hlCutBC)
    hgrowNew
    (Value.fresh_of_hiddenAdt_subset (by
      cases res with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt, Value.activationCyclicResLoan,
            Value.reservedFutureView, apply_ite Value.hiddenAdt, ite_self]
          exact hadtCut
      | true =>
          simp only [↓reduceIte, Value.hiddenAdt, Value.activationCyclicResLoan,
            Value.reservedFutureView, apply_ite Value.hiddenAdt, ite_self]
          exact hadtCut))
    (hinv.hiddenOf_live hhid)
    (Value.EndWriteLeaf.resLoan_cyclicActivation hinv.wellFormed.declsWf hwLoan hdead
      (hinv.read_hiddenOf_live hhid hloan) hto hhidCut.le)
    (EnvRead.growAlong_of_distinct hloan hwrite hinv.hiddenInv.hiddenDistinct
      (by
        cases res with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM,
              Value.activationCyclicResLoan, Value.reservedFutureView, apply_ite Value.hiddenAdtM,
              ite_self]
            exact hcutM
        | true =>
            simp only [↓reduceIte, Value.hiddenAdtM, Value.activationCyclicResLoan,
              Value.reservedFutureView, apply_ite Value.hiddenAdtM, ite_self]
            exact hcutM)
      hgrowNew.le)
  exact ⟨hlocal.bindingsWf, hlocal.endable, hlocal.anonDroppable⟩

end BorrowCheck.LLBCA

end
