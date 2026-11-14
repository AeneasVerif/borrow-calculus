module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve
public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedFutureView
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value}
    {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p_b) :
    ∃ Ω₁ Ω₂ returned,
      subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
        Ω.loanSet current (p_b :: ts_b) returned ∧
      returned.toBC = latestFuture p_b ts_b ∧
      returned.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b)) true ∧
      returned.AllValidLifetimes (Γ.extend Ω.hidden []) ∧
      SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet current returned ∧
      current.ACKept returned ∧
      EnvWrite Ω π_l
        (if res then
          .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
            (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
        else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁ ∧
      EnvWrite Ω₁ π_b
        (if res_b then
          .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
        else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂ ∧
      DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω₂ ∧
      Ω₂.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r := by
  classical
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
  have hvalid : ∀ t ∈ p_b :: ts_b, t.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hlBorrow.2.2.2.2.1
    · exact hlBorrow.2.2.2.2.2.2.2 t ht
  obtain ⟨returned, hs, ht, hw, hl, hclean, hac⟩ := transportSubtypeSequenceBackward (hHL := hrCurrent.hiddenLive_hctx _) hD
    (hAD := hloan.resLoan_anchorsDead hinv.hiddenWf.2.2.2.2 hdead)
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet) Finset.Subset.rfl hrCurrent.loanSet_subset
    hcurWfA rfl hlLoan.2.2.2.2.1 hvalid hseq
  have hto : returned.toBC = latestFuture p_b ts_b := by simpa [latestFuture] using ht
  let loanNew := if res then
    Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
    else .activationMutLoan vis ℓ β₀ β_l f_l ts_l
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
        OuterSharedLoans (Env.hctx (Γ.killSet Alpha) Ω) Ω ∅ π_src v_src P_src
          (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b) π_b := by
    rcases Env.outerSharedLoans_alphaAt (Γ := (Env.hctx (Γ.killSet Alpha) Ω))
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hborrow hinv.wellFormed.declsWf with hwalk | hf
    · exact hwalk
    · exact (hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1)).elim
  have hstep : DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω₂ :=
    .resBorrowActivate hloan hborrow hdead hdisj hsrc houter
      hs rfl rfl rfl rfl rfl rfl rfl hwLoan' hwBorrow'
  have hmass := Value.hardCountIn_le_of_forall hclean
  have hbalanceL := Env.hardCount_write_balance (Γ := (Env.hctx (Γ.killSet Alpha) Ω)) hloan hwLoan'
  have hbalanceB := Env.hardCount_write_balance (Γ := (Env.hctx (Γ.killSet Alpha) Ω)) hrBorrow hwBorrow'
  have hn : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀ := fun h => hdead.not_live h
  have hcountL : loanNew.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) =
      (if ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ then 1 else 0) +
        (if ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) (β_l.getD β₀) then 1 else 0) := by
    cases res with
    | false =>
        dsimp only [loanNew]
        exact Value.activationMutLoan_hardCountIn
    | true =>
        dsimp only [loanNew]
        rw [Value.hardCountIn_eq]
        exact Value.activationMutLoan_hardCountIn
  have hcountB : borrowNew.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) =
      (if ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ then 1 else 0) +
        returned.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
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
  have hfallback := activationFuture_count_le (Env.hctx (Γ.killSet Alpha) Ω) β₀ β_l hwLoan.2.1
  have hstrict : Ω₂.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by omega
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
    subtypedValSequence.links hD hcurWfA hs (hrCurrent.hiddenLive_hctx _), hac, hwLoan', hwBorrow',
    hstep, hstrict, he₂⟩

theorem Value.resLoan_activated_lifetimes {Γ : BC.LftCtx} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime} {p_l f_l : BC.Value}
    {ts_l : List BC.Value} {current : Value}
    (hl : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).AllValidLifetimes Γ)
    (hc : current.toBC.AllValidLifetimes Γ) :
    (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
    else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).AllValidLifetimes Γ := by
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
      (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {current : Value} {P : PathElems}
    {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime}
    {p_b f_b_0 f_b : BC.Value} {ts_b : List BC.Value}
    (hD : D.WellFormed) (hw : current.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hr : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hd : BC.LftDead (Γ.killSet Alpha) (some α₀))
    {Γv : BC.LftCtx} (hval : current.AllValidLifetimes Γv)
    (hhid : ∀ η ∈ current.hidden, η ∈ (Γ.killSet Alpha).live) :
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
        exact .refl (by simp only [Value.toBC])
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
  have hf : (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).Frozen (Γ.killSet Alpha) →
      borrowNew.Frozen (Γ.killSet Alpha) := by
    intro hf
    exact (hd.not_live ((Γ.killSet Alpha).frozenLive hf.1)).elim
  have hto : borrowNew.toBC =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC := by
    cases res_b with
    | false => simp only [borrowNew, Bool.false_eq_true, ↓reduceIte, Value.toBC]
    | true => simp only [borrowNew, ↓reduceIte, Value.toBC]; rfl
  have hb := hw.read_at hr
  have hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ borrowNew.toBC
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC := .refl hto
  have hnv : borrowNew.AllValidLifetimes Γv := Value.resBorrow_cyclic_lifetimes (hval.read hr)
  obtain ⟨cut, hwrite⟩ := read_write_exists hr borrowNew
  refine ⟨cut, hwrite, Value.endWrite_preserves_transport_side hD (EndFieldCtx.self _) hw
    (fun h => by cases h) hr hwrite ?_ ?_ he hf (fun hΓe => hsub.mono hΓe.ctxLe) hval hnv hhid,
    hwrite.toBC_congr hr hto⟩
  · intro mode hm hold
    obtain rfl := hm rfl
    exact hmk hold
  · intro Γe hΓe Α' inside hside hforget
    have hnoHid : ∀ η ∈ borrowNew.hidden, False := by
      intro η hη
      cases res_b with | false | true => simp [borrowNew, Value.hidden] at hη
    have hHLb : ∀ Γ', borrowNew.HiddenLive Γ' := fun _ η hη => (hnoHid η hη).elim
    have hADb : borrowNew.AnchorsDead Γe := by
      cases res_b with | false | true => simp [borrowNew, Value.AnchorsDead]
    have hmono : ∀ {Α : BC.LftSet}, borrowNew.WellFormed D Δ (Γ.killSet Alpha) Α true →
        borrowNew.WellFormed D Δ Γe Α true := fun hn =>
      hn.mono hD hΓe.ctxLe (fun _ hx => by rw [hΓe.2.1]; exact hx)
        (fun _ _ hd => hΓe.dead_back hd) (fun η hη _ => (hnoHid η hη).elim)
    have hsubE := (hsub.mono hΓe.ctxLe).of_empty_alpha (Α := Α')
    rcases hside with hin | hfr | hret
    · subst hin
      have hn := hmono (hmk hb)
      exact (transportForgettableBackward (hHL := hHLb _) (hanc := hADb) hD hn hnv rfl
        (BC.Subtype.forgettable_leftRecCS (hsub.mono hΓe.ctxLe).of_empty_alpha
          ((hforget.change_alpha_inside).toBC_of_headers hb trivial))).change_alpha_inside
    · exact (hd.not_live ((Γ.killSet Alpha).frozenLive hfr.1)).elim
    · have hn := hmono ((hmk hb).change_alpha (hHL := hHLb _) hret)
      exact transportForgettableBackward (hHL := hHLb _) (hanc := hADb) hD hn hnv rfl
        (BC.Subtype.forgettable_leftRecCS hsubE (hforget.toBC_of_headers hb trivial))

theorem Env.ReorgInvariant.resBorrow_cyclic_step {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value}
    {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀)) :
    ∃ Ω' cut,
      Write current P
        (if res_b then
          .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
        else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b) cut ∧
      Value.EndWritePreserves D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ ∅ true current cut
        true ∧
      cut.toBC = current.toBC ∧
      EnvWrite Ω π_l
        (if res then
          .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
            (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)
        else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) Ω' ∧
      DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  classical
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  obtain ⟨cut, hwrite, hlocal, hto⟩ :=
    Value.wrap_resBorrow_cyclic (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
      hinv.wellFormed.declsWf
      (by
        rw [hk0]
        exact hwLoan.2.2.2.1.to_empty_alpha
          (hHL := (hloan.append (.resLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _)
          (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h))
      hborrow (by rw [hk0]; exact hdead) (hinv.allValid.read hloan).2.2.2.2.1
      (fun η h => by
        rw [hk0]
        exact (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hloan.hidden_subset η (by
          simp [Value.hidden]; tauto))))
  let loanNew := if res then
    Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)
    else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut
  obtain ⟨Ω', houterWrite⟩ := hloan.write_exists (new := loanNew)
  have hstep : DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' :=
    .resBorrowCyclic hloan hborrow hdead rfl rfl hwrite rfl rfl rfl rfl rfl houterWrite
  have hcutMass : cut.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < current.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    apply Value.hardCount_write_lt hborrow hwrite
    have hn : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀ := fun h => hdead.not_live h
    have hcountBorrow :
        (if res_b then
          Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
            (.cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b)
        else .cyclicResBorrow ℓ ∅ β₀ β_b f_b_0 f_b p_b ts_b).hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) =
          (if ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ then 1 else 0) := by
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
  have hcountNew : loanNew.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) =
      (if ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ then 1 else 0) +
        (if ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) (β_l.getD β₀) then 1 else 0) +
        cut.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    cases res with
    | false => exact Value.activationCyclicResLoan_hardCountIn
    | true =>
        dsimp only [loanNew]
        rw [Value.hardCountIn_eq]
        exact Value.activationCyclicResLoan_hardCountIn
  have hstrict : Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    apply Env.hardCount_write_lt hloan houterWrite
    rw [hcountNew, Value.hardCountIn_eq _ (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)]
    dsimp only
    have hn : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀ := fun h => hdead.not_live h
    rw [if_pos hn]
    have hfallback := activationFuture_count_le (Env.hctx (Γ.killSet Alpha) Ω) β₀ β_l hwLoan.2.1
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

private theorem EnvWrite.activation_noHardShr {Γ : BC.LftCtx} {Ω Ω' : Env}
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
    {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π_l π_b : Path} {res res_b vis : Bool}
    {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {β_l α_l β_b : Option Lifetime}
    {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value} {current returned : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current returned)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂)
    (hnosb : Ω.NoHardShrBorrow Γ) : Ω₂.NoHardShrBorrow Γ := by
  have hn₁ : Ω₁.NoHardShrBorrow Γ := by
    apply hwLoan.activation_noHardShr hnosb
    intro Q k a₀ initial α t hr
    obtain ⟨R, hQ, hi⟩ := Read.reservedLoanActivation_payload
      (inner := .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l)
      hr (by intro he; cases he) (by intro he; cases he)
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

theorem Env.resBorrow_cyclic_noHardShr {Γ : BC.LftCtx} {Ω Ω' : Env}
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
        (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)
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

/-- The hidden lifetimes after an environment write come from the environment or the written
    value. -/
private theorem EnvWrite.mem_hidden {Ω Ω' : Env} {π : Path} {nt : Value}
    (hw : EnvWrite Ω π nt Ω') : ∀ η ∈ Ω'.hidden, η ∈ Ω.hidden ∨ η ∈ nt.hidden := by
  cases hw with
  | base hl hw hΩ =>
      subst hΩ
      intro η hη
      rcases Env.mem_hidden_update η hη with h | h
      · exact Or.inl h
      · rcases hw.hidden_subset η h with h | h
        · exact Or.inl (Env.mem_hidden_of_lookup hl η h)
        · exact Or.inr h

/-- The mutable loan an activation leaves at a reserved loan is forgettable wherever the loan
    view of the reserved loan is (Forgettable-ReservedLoan's loan premise): a visible loan carries
    it, a hidden one is dead (`activationFuture_hidden`). -/
theorem Forgettable.activationMutLoan_of_bc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hβ : BC.LftLe Γ (some β₀) β) (hvis : vis = false → BC.LftDead Γ β)
    (hbc : BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan β (latestFuture τ_f τs))) :
    Forgettable D Δ Γ Α inside (Value.activationMutLoan vis ℓ β₀ β τ_f τs) := by
  have hlat : BC.Forgettable D Δ.toBC Γ Α inside (latestFuture τ_f τs) :=
    .subtype (.mutLoanRight rfl rfl (.refl rfl)) hbc
  have hml : Forgettable D Δ Γ Α inside
      (.mutLoan (vis && β.isSome) ℓ β₀ (β.getD β₀) τ_f τs) := by
    cases hv : (vis && β.isSome) with
    | true =>
        cases β with
        | none => simp at hv
        | some b => exact .mutLoan rfl (by simpa using hbc)
    | false =>
        exact .mutLoan rfl (.mutLoan rfl hlat (Or.inr (activationFuture_hidden hβ hvis hv)))
  unfold Value.activationMutLoan Value.reservedFutureView
  split
  · exact .fakeMutLoan rfl (Or.inr .empty) hml
  · exact hml

/-- `Forgettable.activationMutLoan_of_bc` for the cyclic reserved loan of a cyclic activation:
    Forgettable-CyclicReservedLoan asks only the loan view. -/
theorem Forgettable.activationCyclicResLoan_of_bc {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α Α_c : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    (hβ : BC.LftLe Γ (some β₀) β) (hvis : vis = false → BC.LftDead Γ β)
    (hbc : BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan β (latestFuture τ_f τs))) :
    Forgettable D Δ Γ Α inside (Value.activationCyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) := by
  have hlat : BC.Forgettable D Δ.toBC Γ Α inside (latestFuture τ_f τs) :=
    .subtype (.mutLoanRight rfl rfl (.refl rfl)) hbc
  have hcrl : Forgettable D Δ Γ Α inside
      (.cyclicResLoan (vis && β.isSome) ℓ Α_c β₀ (β.getD β₀) τ_f τs v_c) := by
    refine .cyclicResLoan rfl ?_
    cases hv : (vis && β.isSome) with
    | true =>
        cases β with
        | none => simp at hv
        | some b => simpa using hbc
    | false => exact .mutLoan rfl hlat (Or.inr (activationFuture_hidden hβ hvis hv))
  unfold Value.activationCyclicResLoan Value.reservedFutureView
  split
  · exact .fakeMutLoan rfl (Or.inr .empty) hcrl
  · exact hcrl

/-- **Forgettability across an activation of a reserved loan**, by inverting
    Forgettable-ReservedLoan: the activated reserved loan keeps the subtyping half of the
    reserved loan (Forgettable-ActivatedReservedLoan), and the loan `m` left in place is
    forgettable from the loan premise. No BC image of the content is used. -/
theorem Forgettable.resLoan_activation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {p f τ_c : BC.Value} {ts : List BC.Value} {current m : Value}
    (hf : Forgettable D Δ Γ Α inside (.resLoan res ℓ α₀ α p current vis β₀ β f ts))
    (hτ : τ_c = current.toBC)
    (hm : BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan β (latestFuture f ts)) →
      Forgettable D Δ Γ Α inside m) :
    Forgettable D Δ Γ Α inside
      (if res then .activatedResLoan α p τ_c β (latestFuture f ts) m else m) := by
  cases hf with
  | resLoan hv hsub _ hbc =>
      cases hv
      cases res with
      | false => exact hm hbc
      | true =>
          subst hτ
          exact .activatedResLoan rfl hsub (hm hbc)
  | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | var htarget => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget => simp at htarget
  | mutBorrow htarget => simp at htarget
  | deadMutBorrow htarget => simp at htarget
  | mutLoan htarget => simp at htarget
  | cyclicMutLoan htarget => simp at htarget
  | cyclicMutBorrow htarget => simp at htarget
  | pinnedMutBorrow htarget => simp at htarget
  | virtualMutLoan htarget => simp at htarget
  | fakeMutLoan htarget => simp at htarget
  | shrLoan htarget => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget => simp at htarget
  | adt htarget => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

/-- The forgettability side of `EnvWrite.activation_local` when the replaced value exposes no
    LLBCα content through its BC image (`Value.HeadersOk`, e.g. a reserved borrow, a leaf): the
    forgettability goes through the BC image (`Forgettable.toBC_of_headers`). -/
theorem EnvWrite.activation_forget_of_headers {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    (hbindings : ∀ b ∈ Ω.bindings, b.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hr : EnvRead Ω π old)
    (hn : new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true)
    (hto : new.toBC = old.toBC)
    (hnotFrozen : ¬ old.Frozen (Γ.killSet Alpha))
    {Γv : BC.LftCtx} (hnewVal : new.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidU : ∀ x ∈ Ω.hidden, x ∈ (Γ.killSet Alpha).live)
    (hnewHL : new.HiddenLive (Γ.killSet Alpha)) (hnewAD : new.AnchorsDead (Γ.killSet Alpha))
    (hhdr : ∀ (Γe : BC.LftCtx) (Α' : BC.LftSet) (inside : Bool), old.HeadersOk D Δ Γe Α' inside) :
    ∀ {Γe : BC.LftCtx},
      EndFieldCtx (Γ.killSet Alpha) (Γ.killSet Alpha) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.killSet Alpha) π) Α' inside old →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new := by
  have ho := Env.wellFormed_read_at hbindings hr
  intro Γe hΓe Α' inside hside hf
  have hoHL : old.HiddenLive (Γ.killSet Alpha) := fun η hη => hhidU η (hr.hidden_subset η hη)
  have hnHLe : new.HiddenLive Γe := fun η hη => hΓe.2.2.1 η (hnewHL η hη)
  have hnADe : new.AnchorsDead Γe := hnewAD.mono fun _ hd => by
    cases hd with
    | empty => exact .empty
    | mem hn => exact .mem fun hl => hn (hΓe.2.2.2 _ hl)
  have hmono : ∀ {Α : BC.LftSet}, new.WellFormed D Δ (Γ.killSet Alpha) Α true →
      new.WellFormed D Δ Γe Α true := fun hn =>
    hn.mono hD hΓe.ctxLe (fun _ hx => by rw [hΓe.2.1]; exact hx)
      (fun _ _ hd => hΓe.dead_back hd) (fun η _ hl => hΓe.2.2.1 η hl)
  rcases hside with hins | hfrozen | hretarget
  · subst hins
    have hfo : Forgettable D Δ Γe (Ω.alphaAt (Γ.killSet Alpha) π) true old :=
      hf.change_alpha_inside
    have hfn := transportForgettableBackward (hanc := hnADe) (hHL := hnHLe) hD (hmono hn) hnewVal hto (hfo.toBC_of_headers ho (hhdr _ _ _))
    exact hfn.change_alpha_inside
  · exact (hnotFrozen hfrozen).elim
  · have ho' := ho.change_alpha (fun a ha => hretarget a ha) hoHL
    have hn' := hmono (hn.change_alpha (hHL := hnewHL) (fun a ha => hretarget a ha))
    exact transportForgettableBackward (hHL := hnHLe) (hanc := hnADe) hD hn' hnewVal hto (hf.toBC_of_headers ho' (hhdr _ _ _))

/-- The loan written by `ReorgEnd-ReservedBorrow-Activate` hides no lifetime. -/
private theorem Value.activationLoan_hidden {res vis : Bool} {α β β' : Option Lifetime}
    {p c f τ_f : BC.Value} {τs : List BC.Value} {ℓ : LoanId} {β₀ : Lifetime} {x : Lifetime}
    (h : x ∈ (if res then Value.activatedResLoan α p c β f (.activationMutLoan vis ℓ β₀ β' τ_f τs)
      else .activationMutLoan vis ℓ β₀ β' τ_f τs).hidden) : False := by
  have hml : (Value.activationMutLoan vis ℓ β₀ β' τ_f τs).hidden = [] := by
    unfold Value.activationMutLoan Value.reservedFutureView
    split
    · rfl
    · rfl
  cases res with
  | true => simp [Value.hidden, hml] at h
  | false => simp [hml] at h

/-- The borrow written by `ReorgEnd-ReservedBorrow-Activate` hides what the returned value hides. -/
private theorem Value.activationBorrow_hidden {res_b : Bool} {α β β' : Option Lifetime}
    {p f f₀ f' : BC.Value} {ℓ : LoanId} {β₀ : Lifetime} {r : Value} :
    (if res_b then Value.activatedResBorrow α p β f (.mutBorrow ℓ β₀ β' f₀ f' r)
      else .mutBorrow ℓ β₀ β' f₀ f' r).hidden = r.hidden := by
  cases res_b with
  | true => simp only [↓reduceIte, Value.hidden]
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.hidden]

/-- The borrow written by `ReorgEnd-ReservedBorrow-Activate` has the returned value's anchors. -/
private theorem Value.activationBorrow_anchorsDead {res_b : Bool} {α β β' : Option Lifetime}
    {p f f₀ f' : BC.Value} {ℓ : LoanId} {β₀ : Lifetime} {r : Value} {Γa : BC.LftCtx} :
    (if res_b then Value.activatedResBorrow α p β f (.mutBorrow ℓ β₀ β' f₀ f' r)
      else .mutBorrow ℓ β₀ β' f₀ f' r).AnchorsDead Γa ↔ r.AnchorsDead Γa := by
  cases res_b with
  | true => simp only [↓reduceIte, Value.AnchorsDead]
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.AnchorsDead]

theorem EnvWrite.activation_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hD : D.WellFormed)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbindings : ∀ b ∈ Ω.bindings, b.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hr : EnvRead Ω π old)
    (hn : new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true)
    (hto : new.toBC = old.toBC)
    (hnotFrozen : ¬ old.Frozen (Γ.killSet Alpha))
    (hnoHard : ¬ old.HardHeadLive (Env.hctx (Γ.killSet Alpha) Ω))
    (hnewKill : old.KillStepCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) →
      new.HardCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω))
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidU : ∀ x ∈ Ω.hidden, x ∈ (Γ.killSet Alpha).live)
    (hforget : ∀ {Γe : BC.LftCtx},
      EndFieldCtx (Γ.killSet Alpha) (Γ.killSet Alpha) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.killSet Alpha) π) Α' inside old →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new) :
    Env.EndWritePreserves D Δ Γ Alpha (Env.hctx (Γ.killSet Alpha) Ω) Ω' true := by
  classical
  have ho := Env.wellFormed_read_at hbindings hr
  have he : old.Endable D Δ (Γ.killSet Alpha) → new.Endable D Δ (Γ.killSet Alpha) := by
    intro he
    exact Value.Endable.of_toBC hto (fun a ha => (Finset.mem_filter.mp ha).1)
      hn hgroup (he.toBC ho)
  exact hw.endWrite_preserves_transport_side hD (EndFieldCtx.self _) hbindings hendable hdrop hr
    (fun {mode} hm _ => by
      have he : mode = true := hm rfl
      subst mode
      exact hn)
    hforget he (fun h => (hnoHard h.hardHeadLive).elim) (fun h _ => (hnoHard h).elim)
    (.refl hto) (fun _ h => hnewKill h) (fun hf => (hnotFrozen hf).elim) (fun _ => .refl hto)
    hval hnewVal hhidU

/-- `EnvWrite.activation_local` with the hard heads of the written value given, in any `Γh`. -/
theorem EnvWrite.activation_preserves {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hD : D.WellFormed)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbindings : ∀ b ∈ Ω.bindings, b.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    {Γh : BC.LftCtx} (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Γh Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hr : EnvRead Ω π old)
    (hn : new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true)
    (hto : new.toBC = old.toBC)
    (hnotFrozen : ¬ old.Frozen (Γ.killSet Alpha))
    (hnewNoHard : old.NoHardPendingIn Γh → new.NoHardPendingIn Γh)
    (hnewCovered : old.HardHeadLive Γh →
      (∀ e c, old.childAt e = some c → old.forgetSourceAt e = none → c.HardCovered D Δ Γh) →
      new.HardCovered D Δ Γh)
    (hnewKill : ¬ old.HardHeadLive Γh → old.KillStepCovered D Δ Γh →
      new.HardCovered D Δ Γh)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidU : ∀ x ∈ Ω.hidden, x ∈ (Γ.killSet Alpha).live)
    (hforget : ∀ {Γe : BC.LftCtx},
      EndFieldCtx (Γ.killSet Alpha) (Γ.killSet Alpha) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.killSet Alpha) π) Α' inside old →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new) :
    Env.EndWritePreserves D Δ Γ Alpha Γh Ω' true := by
  classical
  have ho := Env.wellFormed_read_at hbindings hr
  have he : old.Endable D Δ (Γ.killSet Alpha) → new.Endable D Δ (Γ.killSet Alpha) := by
    intro he
    exact Value.Endable.of_toBC hto (fun a ha => (Finset.mem_filter.mp ha).1)
      hn hgroup (he.toBC ho)
  exact hw.endWrite_preserves_transport_side hD (EndFieldCtx.self _) hbindings hendable hdrop hr
    (fun {mode} hm _ => by
      have he : mode = true := hm rfl
      subst mode
      exact hn)
    hforget he hnewNoHard hnewCovered (.refl hto) hnewKill (fun hf => (hnotFrozen hf).elim)
    (fun _ => .refl hto)
    hval hnewVal hhidU

/-- The bindings' well-formedness part of `EnvWrite.activation_local`, without the source
    environment's endability and droppability. -/
theorem EnvWrite.activation_bindingsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hD : D.WellFormed)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbindings : ∀ b ∈ Ω.bindings, b.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hr : EnvRead Ω π old)
    (hn : new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true)
    (hto : new.toBC = old.toBC)
    (hnotFrozen : ¬ old.Frozen (Γ.killSet Alpha))
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidU : ∀ x ∈ Ω.hidden, x ∈ (Γ.killSet Alpha).live)
    (hforget : ∀ {Γe : BC.LftCtx},
      EndFieldCtx (Γ.killSet Alpha) (Γ.killSet Alpha) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.killSet Alpha) π) Α' inside old →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new) :
    ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true := by
  classical
  have ho := Env.wellFormed_read_at hbindings hr
  have he : old.Endable D Δ (Γ.killSet Alpha) → new.Endable D Δ (Γ.killSet Alpha) := by
    intro he
    exact Value.Endable.of_toBC hto (fun a ha => (Finset.mem_filter.mp ha).1)
      hn hgroup (he.toBC ho)
  exact hw.endWrite_bindingsWf hD (EndFieldCtx.self _) hbindings hr
    (fun {mode} hm _ => by
      have he : mode = true := hm rfl
      subst mode
      exact hn)
    hforget he (fun _ hf => (hnotFrozen hf).elim) (fun _ => .refl hto) hval hnewVal hhidU

theorem Value.resBorrow_activated_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
        .refl (by simp only [Value.toBC, hto])⟩

theorem Value.resLoan_activated_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
    {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).WellFormed D Δ Γ Α true)
    (hd : BC.LftDead Γ (some α₀)) :
    (if res then
      Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
    else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).WellFormed D Δ Γ Α true := by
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
        | true => exact .refl (by simp only [Value.activationMutLoan_toBC, ↓reduceIte])
        | false =>
            simp only [HasType, Value.activationMutLoan_toBC, Bool.false_eq_true, ↓reduceIte]
            exact .mutLoanRight rfl rfl (.refl rfl)

theorem Env.ReorgInvariant.resBorrow_activation_loan_local
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
    {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁) :
    ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true := by
  have hwL := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlCurrentBC : current.toBC.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    toBC_allLive (hwL.2.2.2.1.weak hinv.wellFormed.declsWf) hlLoan.2.2.2.2.1 rfl
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  have h := hwLoan.activation_bindingsWf (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
    hinv.wellFormed.declsWf
    (fun α hα => by rw [hk0]; exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
    (by rw [hk0]; exact hinv.wellFormed.bindingsWf) hloan
    (by rw [hk0]; exact Value.resLoan_activated_wf hinv.wellFormed.declsWf hwL hdead)
    (by cases res with
        | false =>
            cases vis with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
            | true =>
                simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
        | true => simp only [↓reduceIte, Value.toBC])
    (by
      rw [hk0]
      exact fun hf => hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1))
    hinv.allValid (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
    (fun x hx => by
      rw [hk0]
      exact (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
    (fun {_} hΓe {_} {_} _ hf => by
      have hle := hΓe.ctxLe_empty
      exact Forgettable.resLoan_activation hf rfl fun hbc =>
        Forgettable.activationMutLoan_of_bc (hle.lftLe hwL.2.1)
          (fun h => hle.lftDead (hwL.2.2.2.2.2.2.2.2.1 h)) hbc)
  rwa [hk0] at h

/-- The mutable loan an activation leaves at a reserved loan is covered when its initial
    lifetime is live: it has no child. -/
theorem Value.activationMutLoan_hardCovered {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (hβ : BC.LftLive Γh β₀) :
    (Value.activationMutLoan vis ℓ β₀ β τ_f τs).HardCovered D Δ Γh := by
  have hml : (Value.mutLoan (vis && β.isSome) ℓ β₀ (β.getD β₀) τ_f τs).HardCovered D Δ Γh :=
    .node hβ fun e c hc _ => by simp [Value.childAt] at hc
  unfold Value.activationMutLoan Value.reservedFutureView
  split
  · exact .node trivial fun e c hc _ => by
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hml
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · exact hml

/-- **The kill side of the loan write of `ReorgEnd-ReservedBorrow-Activate`**, in `Ξ`: the
    endability of the source lifted to `Ξ` (`Env.ReorgInvariant.endableOrNoHardΞ`) is transported
    through the write (`EnvWrite.activation_preserves`). The reserved loan's initial lifetime dies;
    a loan no longer reserved whose activation lifetime is live becomes a covered mutable loan. -/
theorem Env.ReorgInvariant.resBorrow_activation_loan_killSide
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
    {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁) :
    Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Env.hctx (Γ.killSet Alpha) Ω) Ω₁ ∧
      Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω₁ := by
  have hwL := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlCurrentBC : current.toBC.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    toBC_allLive (hwL.2.2.2.1.weak hinv.wellFormed.declsWf) hlLoan.2.2.2.2.1 rfl
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  have h := hwLoan.activation_preserves (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
    (Γh := Env.hctx (Γ.killSet Alpha) Ω)
    hinv.wellFormed.declsWf
    (fun α hα => by rw [hk0]; exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
    (by rw [hk0]; exact hinv.wellFormed.bindingsWf) (by rw [hk0]; exact hinv.endableOrNoHardΞ)
    (by rw [hk0]; exact hinv.anonDroppable) hloan
    (by rw [hk0]; exact Value.resLoan_activated_wf hinv.wellFormed.declsWf hwL hdead)
    (by cases res with
        | false =>
            cases vis with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
            | true =>
                simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
        | true => simp only [↓reduceIte, Value.toBC])
    (by
      rw [hk0]
      exact fun hf => hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1))
    (fun hnh => (hdead.not_live hnh.1).elim)
    (fun hh _ => by
      cases res with
      | true => exact (hdead.not_live (hh.1 rfl)).elim
      | false => exact Value.activationMutLoan_hardCovered hh.2)
    (fun _ hk => (hk.elim rfl).elim)
    hinv.allValid (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
    (fun x hx => by
      rw [hk0]
      exact (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
    (fun {_} hΓe {_} {_} _ hf => by
      have hle := hΓe.ctxLe_empty
      exact Forgettable.resLoan_activation hf rfl fun hbc =>
        Forgettable.activationMutLoan_of_bc (hle.lftLe hwL.2.1)
          (fun h => hle.lftDead (hwL.2.2.2.2.2.2.2.2.1 h)) hbc)
  have hall : Env.EndableOrNoHard D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω₁ := fun {_} {_} hm => h.endable hm
  have hdrop : Env.AnonDroppable D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) Ω₁ :=
    fun {_} {_} hm hb => h.anonDroppable hm hb
  rw [hk0] at hall hdrop
  exact ⟨hall, hdrop⟩

theorem Env.ReorgInvariant.resBorrow_activation_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀)) (hdisj : Path.Disjoint π_l π_b)
    (hr : returned.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b)) true)
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hl : returned.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hrHL : returned.HiddenLive (Env.hctx (Γ.killSet Alpha) Ω))
    (hrAD : returned.AnchorsDead (Env.hctx (Γ.killSet Alpha) Ω))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    ∀ p ∈ Ω₂.bindings, p.2.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true := by
  have hlocal₁ := hinv.resBorrow_activation_loan_local hloan hdead hwLoan
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  have hwB := Env.wellFormed_read_at hlocal₁ hb₁ hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hwCurrent := (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.2.2.1
  have hlCurrentBC : current.toBC.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    toBC_allLive (hwCurrent.weak hinv.wellFormed.declsWf) hlLoan.2.2.2.2.1 rfl
  have hl₁ : ∀ p ∈ Ω₁.bindings, p.2.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    hwLoan.allValid_in (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hinv.allValid r hr)) (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
  have hl₁' : Env.AllValidLifetimes (Γ.extend Ω.hidden []) Ω₁ := fun p hp =>
    Value.AllValidLifetimes.hctx_iff.mpr <|
      Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha) (hl₁ p hp)
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  have hhid₁ : ∀ x ∈ Ω₁.hidden, x ∈ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅).live := by
    intro x hx
    rw [hk0]
    refine (Env.hctx_live_mem_iff _ _ x).2 (Or.inr ?_)
    rcases hwLoan.mem_hidden x hx with h | h
    · exact h
    · exact (Value.activationLoan_hidden h).elim
  have hnewHL : ∀ η ∈ (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).hidden,
      η ∈ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅).live := by
    intro η hη
    rw [hk0]
    rw [Value.activationBorrow_hidden] at hη
    exact hrHL η hη
  have hnewAD : (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).AnchorsDead
        ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) := by
    rw [hk0, Value.activationBorrow_anchorsDead]
    exact hrAD
  have h := hwBorrow.activation_bindingsWf (Γ := Env.hctx (Γ.killSet Alpha) Ω)
    (Alpha := ∅) hinv.wellFormed.declsWf
    (fun α hα => by rw [hk0]; exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
    (by rw [hk0]; exact hlocal₁) hb₁
    (by
      rw [hk0]
      exact Value.resBorrow_activated_wf hwB
        (by rw [Env.alphaAt_write_disjoint hwLoan hdisj]; exact hr) hto)
    (by cases res_b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
        | true => simp only [↓reduceIte, Value.toBC]; rfl)
    (by
      rw [hk0]
      exact fun hf => hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1))
    hl₁'
    (Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha)
      (Value.resBorrow_activated_lifetimes (hinv.allValid.read hborrow) hl))
    hhid₁
    (EnvWrite.activation_forget_of_headers (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
      hinv.wellFormed.declsWf (by rw [hk0]; exact hlocal₁) hb₁
      (by
        rw [hk0]
        exact Value.resBorrow_activated_wf hwB
          (by rw [Env.alphaAt_write_disjoint hwLoan hdisj]; exact hr) hto)
      (by cases res_b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
          | true => simp only [↓reduceIte, Value.toBC]; rfl)
      (by
        rw [hk0]
        exact fun hf => hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1))
      (Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha)
        (Value.resBorrow_activated_lifetimes (hinv.allValid.read hborrow) hl))
      hhid₁ hnewHL hnewAD
      -- the replaced reserved borrow is a leaf: its BC image exposes no LLBCα content
      (fun _ _ _ => trivial))
  rwa [hk0] at h

/-- **The kill side of `ReorgEnd-ReservedBorrow-Activate`**, in `Ξ`: after the loan write
    (`resBorrow_activation_loan_killSide`), the borrow write. The reserved borrow's initial
    lifetime dies; its kill-step and the forgettability of its latest promise cover the mutable
    borrow it becomes and the returned value, whose BC view is that promise. -/
theorem Env.ReorgInvariant.resBorrow_activation_killSide {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀)) (hdisj : Path.Disjoint π_l π_b)
    (hr : returned.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b)) true)
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hl : returned.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hrHL : returned.HiddenLive (Env.hctx (Γ.killSet Alpha) Ω))
    (hrAD : returned.AnchorsDead (Env.hctx (Γ.killSet Alpha) Ω))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂) :
    Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Env.hctx (Γ.killSet Alpha) Ω) Ω₂ ∧
      Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω₂ := by
  obtain ⟨hall₁, hdrop₁⟩ := hinv.resBorrow_activation_loan_killSide hloan hdead hwLoan
  have hlocal₁ := hinv.resBorrow_activation_loan_local hloan hdead hwLoan
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  have hwB := Env.wellFormed_read_at hlocal₁ hb₁ hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hwCurrent := (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.2.2.1
  have hlCurrentBC : current.toBC.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    toBC_allLive (hwCurrent.weak hinv.wellFormed.declsWf) hlLoan.2.2.2.2.1 rfl
  have hl₁ : ∀ p ∈ Ω₁.bindings, p.2.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    hwLoan.allValid_in (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hinv.allValid r hr)) (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
  have hl₁' : Env.AllValidLifetimes (Γ.extend Ω.hidden []) Ω₁ := fun p hp =>
    Value.AllValidLifetimes.hctx_iff.mpr <|
      Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha) (hl₁ p hp)
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  have hmb : ∀ {hv : Value.KillStepCovered D Δ
      (Env.hctx (Γ.killSet Alpha) Ω)
      (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)},
      (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b returned).HardCovered D Δ
        (Env.hctx (Γ.killSet Alpha) Ω) := by
    intro hk
    rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, heq, hk, hf⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
    injection heq with _ _ _ _ hp hts hb₀ _ _ hf'
    subst hp hts hb₀ hf'
    exact .killStep rfl (by rw [hto]; exact hk) (.forgettable (by rw [hto]; exact hf))
  have hhid₁ : ∀ x ∈ Ω₁.hidden, x ∈ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅).live := by
    intro x hx
    rw [hk0]
    refine (Env.hctx_live_mem_iff _ _ x).2 (Or.inr ?_)
    rcases hwLoan.mem_hidden x hx with h | h
    · exact h
    · exact (Value.activationLoan_hidden h).elim
  have hnewHL : ∀ η ∈ (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).hidden,
      η ∈ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅).live := by
    intro η hη
    rw [hk0]
    rw [Value.activationBorrow_hidden] at hη
    exact hrHL η hη
  have hnewAD : (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
      else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).AnchorsDead
        ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) := by
    rw [hk0, Value.activationBorrow_anchorsDead]
    exact hrAD
  have h := hwBorrow.activation_preserves (Γ := Env.hctx (Γ.killSet Alpha) Ω)
    (Alpha := ∅) (Γh := Env.hctx (Γ.killSet Alpha) Ω) hinv.wellFormed.declsWf
    (fun α hα => by rw [hk0]; exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
    (by rw [hk0]; exact hlocal₁) (by rw [hk0]; exact hall₁) (by rw [hk0]; exact hdrop₁) hb₁
    (by
      rw [hk0]
      exact Value.resBorrow_activated_wf hwB
        (by rw [Env.alphaAt_write_disjoint hwLoan hdisj]; exact hr) hto)
    (by cases res_b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
        | true => simp only [↓reduceIte, Value.toBC]; rfl)
    (by
      rw [hk0]
      exact fun hf => hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1))
    (fun hnh => (hdead.not_live hnh.1).elim) (fun hh _ => (hdead.not_live hh.1).elim)
    (fun _ hk => by
      cases res_b with
      | false => exact hmb (hv := hk)
      | true =>
          exact .node trivial fun e c hc _ => by
            cases e with
            | loan =>
                simp only [↓reduceIte, Value.childAt, Option.some.injEq] at hc
                subst hc
                exact hmb (hv := hk)
            | var | deref | cycle | bot | field | ifThenElse =>
                simp [Value.childAt] at hc)
    hl₁'
    (Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha)
      (Value.resBorrow_activated_lifetimes (hinv.allValid.read hborrow) hl))
    hhid₁
    (EnvWrite.activation_forget_of_headers (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
      hinv.wellFormed.declsWf (by rw [hk0]; exact hlocal₁) hb₁
      (by
        rw [hk0]
        exact Value.resBorrow_activated_wf hwB
          (by rw [Env.alphaAt_write_disjoint hwLoan hdisj]; exact hr) hto)
      (by cases res_b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
          | true => simp only [↓reduceIte, Value.toBC]; rfl)
      (by
        rw [hk0]
        exact fun hf => hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1))
      (Value.AllValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha)
        (Value.resBorrow_activated_lifetimes (hinv.allValid.read hborrow) hl))
      hhid₁ hnewHL hnewAD
      -- the replaced reserved borrow is a leaf: its BC image exposes no LLBCα content
      (fun _ _ _ => trivial))
  have hall : Env.EndableOrNoHard D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω₂ := fun {_} {_} hm => h.endable hm
  have hdrop : Env.AnonDroppable D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) Ω₂ :=
    fun {_} {_} hm hb => h.anonDroppable hm hb
  rw [hk0] at hall hdrop
  exact ⟨hall, hdrop⟩

theorem Value.resLoan_cyclic_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α_c : BC.LftSet} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {β_l α_l : Option Lifetime}
    {p_l f_l : BC.Value} {ts_l : List BC.Value} {current cut : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).WellFormed D Δ Γ Α true)
    (hd : BC.LftDead Γ (some α₀)) (hc : cut.WellFormed D Δ Γ ∅ true)
    (hto : cut.toBC = current.toBC) (hforget : Forgettable D Δ Γ ∅ true cut) :
    (if res then
      Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut)
    else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).WellFormed D Δ Γ Α true := by
  have hparts := hw
  obtain ⟨hα, hβ, hαβ, hwc, hcp, hpf, hseq, hhidden, hvis, hwp, hwf, hwts⟩ := hparts
  have hi : (Value.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).WellFormed D Δ Γ Α true :=
    Value.activationCyclicResLoan_wellFormed hβ hvis hseq hc.of_empty_alpha hforget hwf hwts
  cases res with
  | false => exact hi
  | true =>
      refine ⟨.leDead hd hα, ?_, hi, ?_⟩
      · simpa only [Value.toBC, hto] using (hw.weak hD).toBCWF
      · cases vis with
        | true => exact .refl (by simp only [Value.activationCyclicResLoan_toBC, ↓reduceIte])
        | false =>
            simp only [HasType, Value.activationCyclicResLoan_toBC, Bool.false_eq_true, ↓reduceIte]
            exact .mutLoanRight rfl rfl (.refl rfl)

theorem Env.ReorgInvariant.resBorrow_cyclic_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value} {current cut : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hwCut : cut.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true) (hto : cut.toBC = current.toBC)
    (hforgetCut : Forgettable D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true cut)
    (hlCut : cut.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hwrite : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) Ω') :
    ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true := by
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hlCutBC : cut.toBC.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    toBC_allLive (hwCut.weak hinv.wellFormed.declsWf) hlCut rfl
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  have h := hwrite.activation_bindingsWf (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
    hinv.wellFormed.declsWf
    (fun α hα => by rw [hk0]; exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
    (by rw [hk0]; exact hinv.wellFormed.bindingsWf) hloan
    (by
      rw [hk0]
      exact Value.resLoan_cyclic_wf hinv.wellFormed.declsWf hwLoan hdead hwCut hto hforgetCut)
    (by cases res with
        | false =>
            cases vis with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
                Value.activationCyclicResLoan_toBC]
            | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
                Value.activationCyclicResLoan_toBC]
        | true => simp only [↓reduceIte, Value.toBC, hto])
    (by
      rw [hk0]
      exact fun hf => hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1))
    hinv.allValid
    (Value.resLoan_cyclic_lifetimes (hinv.allValid.read hloan) hlCut hlCutBC)
    (fun x hx => by
      rw [hk0]
      exact (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
    (fun {_} hΓe {_} {_} _ hf => by
      have hle := hΓe.ctxLe_empty
      exact Forgettable.resLoan_activation hf hto fun hbc =>
        Forgettable.activationCyclicResLoan_of_bc (hle.lftLe hwLoan.2.1)
          (fun h => hle.lftDead (hwLoan.2.2.2.2.2.2.2.2.1 h)) hbc)
  rwa [hk0] at h

/-- **The kill side of `ReorgEnd-ReservedBorrow-Cyclic`** (the loan write), in `Ξ`, as
    `resBorrow_activation_loan_killSide`: a no-longer-reserved loan with live activation lifetime
    becomes a cyclic reserved loan whose cut content is covered by its forgettability. -/
theorem Env.ReorgInvariant.resBorrow_cyclic_killSide {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value} {current cut : Value}
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hwCut : cut.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true) (hto : cut.toBC = current.toBC)
    (hforgetCut : Forgettable D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true cut)
    (hlCut : cut.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hwrite : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut) Ω') :
    Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Env.hctx (Γ.killSet Alpha) Ω) Ω' ∧
      Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω' := by
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hlCutBC : cut.toBC.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    toBC_allLive (hwCut.weak hinv.wellFormed.declsWf) hlCut rfl
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  have hcrl : BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ →
      (Value.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).HardCovered D Δ
        (Env.hctx (Γ.killSet Alpha) Ω) := by
    intro hβ
    have hc : (Value.cyclicResLoan (vis && β_l.isSome) ℓ ∅ β₀ (β_l.getD β₀) f_l ts_l cut).HardCovered
        D Δ (Env.hctx (Γ.killSet Alpha) Ω) :=
      -- the content of a cyclic reserved loan is a forgettability source
      .node hβ fun e c hc hs => by
        cases e with
        | loan => simp [Value.forgetSourceAt] at hs
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
    unfold Value.activationCyclicResLoan Value.reservedFutureView
    split
    · exact .node trivial fun e c hc' _ => by
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc'
            subst hc'
            exact hc
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'
    · exact hc
  have h := hwrite.activation_preserves (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
    (Γh := Env.hctx (Γ.killSet Alpha) Ω)
    hinv.wellFormed.declsWf
    (fun α hα => by rw [hk0]; exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
    (by rw [hk0]; exact hinv.wellFormed.bindingsWf) (by rw [hk0]; exact hinv.endableOrNoHardΞ)
    (by rw [hk0]; exact hinv.anonDroppable) hloan
    (by
      rw [hk0]
      exact Value.resLoan_cyclic_wf hinv.wellFormed.declsWf hwLoan hdead hwCut hto hforgetCut)
    (by cases res with
        | false =>
            cases vis with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
                Value.activationCyclicResLoan_toBC]
            | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC,
                Value.activationCyclicResLoan_toBC]
        | true => simp only [↓reduceIte, Value.toBC, hto])
    (by
      rw [hk0]
      exact fun hf => hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1))
    (fun hnh => (hdead.not_live hnh.1).elim)
    (fun hh _ => by
      cases res with
      | true => exact (hdead.not_live (hh.1 rfl)).elim
      | false => exact hcrl hh.2)
    (fun _ hk => (hk.elim rfl).elim)
    hinv.allValid
    (Value.resLoan_cyclic_lifetimes (hinv.allValid.read hloan) hlCut hlCutBC)
    (fun x hx => by
      rw [hk0]
      exact (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
    (fun {_} hΓe {_} {_} _ hf => by
      have hle := hΓe.ctxLe_empty
      exact Forgettable.resLoan_activation hf hto fun hbc =>
        Forgettable.activationCyclicResLoan_of_bc (hle.lftLe hwLoan.2.1)
          (fun h => hle.lftDead (hwLoan.2.2.2.2.2.2.2.2.1 h)) hbc)
  have hall : Env.EndableOrNoHard D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω' := fun {_} {_} hm => h.endable hm
  have hdrop : Env.AnonDroppable D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) Ω' :=
    fun {_} {_} hm hb => h.anonDroppable hm hb
  rw [hk0] at hall hdrop
  exact ⟨hall, hdrop⟩

end BorrowCheck.LLBCA

end
