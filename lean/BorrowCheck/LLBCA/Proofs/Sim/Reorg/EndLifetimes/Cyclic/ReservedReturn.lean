module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.RestoreCyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem twoLinkChain {R : Value → Value → Prop} {source middle target : Value}
    (h₀ : R source middle) (h₁ : R middle target) :
    ∀ i, i < 2 → R ([source, middle, target][i]?.getD default)
      ([source, middle, target][i + 1]?.getD default) := by
  intro i hi
  cases i with
  | zero => exact h₀
  | succ i =>
      have he : i = 0 := by omega
      subst i
      exact h₁

theorem SequenceLinks.compose {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Λ : Finset LoanId} {source middle target : Value}
    (h₀ : SequenceLinks D Δ Γ Λ source middle) (h₁ : SequenceLinks D Δ Γ Λ middle target) :
    SequenceLinks D Δ Γ Λ source target :=
  { mutLoanTargets := Value.MutLoanTargets.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.mutLoanTargets h₁.mutLoanTargets)
    mutLoanOrigins := Value.MutLoanOrigins.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.mutLoanOrigins h₁.mutLoanOrigins)
    mutBorrowTargets := Value.MutBorrowTargets.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.mutBorrowTargets h₁.mutBorrowTargets)
    mutBorrowOrigins := Value.MutBorrowOrigins.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.mutBorrowOrigins h₁.mutBorrowOrigins)
    sharedLoanTargets := Value.SharedLoanTargets.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.sharedLoanTargets h₁.sharedLoanTargets)
    sharedLoanOriginsOrFresh := Value.SharedLoanOriginsOrFresh.chain
      (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.sharedLoanOriginsOrFresh h₁.sharedLoanOriginsOrFresh)
    sharedBorrowOrigins := Value.SharedBorrowOrigins.chain
      (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.sharedBorrowOrigins h₁.sharedBorrowOrigins)
    cyclicLinks := Value.CyclicLinks.chain (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.cyclicLinks h₁.cyclicLinks)
    reservedRecords := ReservedRecords.rel_trans h₀.reservedRecords h₁.reservedRecords }

/-- Cutting the hard CRB inside its actual owner current is locally safe.
    In particular, a Frozen occurrence would freeze its dead real lifetime,
    so this cut does not use the generic opaque-resolution admission. -/
theorem Value.cut_cyclicResBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {current : Value} {P : PathElems} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : current.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hr : Read current P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Γ.killSet Alpha) (some β₀))
    {Γv : BC.LftCtx} (hval : current.AllValidLifetimes Γv)
    (hfree : current.ListsFree (Γ.killSet Alpha).toLftCtx) :
    ∃ cut, Write current P (.deadMutBorrow none f₀ f p (latestFuture p ts)) cut ∧
      Value.EndWritePreserves D Δ Γ ∅ Alpha true current cut true := by
  have hb := hw.read_at hr
  have hβ : BC.LftDead (Γ.killSet Alpha) β := .leDead hd hb.1
  have hn : (Value.deadMutBorrow none f₀ f p (latestFuture p ts)).WellFormed
      D Δ (Γ.killSet Alpha) ∅ true :=
    ⟨hb.2.2.1, .empty, hb.2.2.2.2.2.1,
      BC.Value.WellFormed.latestFuture hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2,
      hb.2.2.2.1,
      (hb.2.2.2.2.1.baseToLatest).toSharedRec,
      hb.2.2.2.2.2.2.1⟩
  have he : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).Endable D Δ (Γ.killSet Alpha) →
      (Value.deadMutBorrow none f₀ f p (latestFuture p ts)).Endable D Δ (Γ.killSet Alpha) := by
    intro he
    simp only [Value.Endable] at he ⊢
    rw [BC.LftVar.monadLift_eq_ofOpt] at he
    have he' := BC.Value.Endable_mutBorrow.mp he
    exact .mutBorrow (α := none) rfl (fun _ => he'.1 hβ) he'.2
  have hf : Value.FrozenStep (Γ.killSet Alpha)
        (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
        (Value.deadMutBorrow none f₀ f p (latestFuture p ts)) := by
    intro hf
    exact (hd.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)).elim
  have hs : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none f₀ f p (latestFuture p ts)).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hβ) (.refl rfl) (.refl rfl)
  obtain ⟨cut, hwrite⟩ := read_write_exists hr (.deadMutBorrow none f₀ f p (latestFuture p ts))
  have hbv := hval.read hr
  exact ⟨cut, hwrite, Value.endWrite_preserves hD hw (fun h => by cases h)
    hr hwrite hn he hf hs hval ⟨trivial, hbv.2.2.2.1, hbv.2.2.2.2.1, hbv.2.2.2.2.2.1,
      BC.Value.AllValidLifetimes.latestFuture hbv.2.2.2.2.2.1 hbv.2.2.2.2.2.2⟩ hfree
      (Value.ListsFree.of_hiddenLists_empty
        (Value.hiddenLists_leaf (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))⟩

/-- Prepare the actual two return sequences: the borrow's promise sequence
    uses the empty observer, then the owner's future sequence uses its ambient
    observer. The construction's availability set includes intermediate fresh
    loans while both resulting judgements retain the original loan set. -/
theorem Env.ReorgInvariant.prepare_cyclicResBorrow_return {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {P : PathElems} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Γ.killSet Alpha) ∅ current p)
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ f_b f_l)
    (hdead : BC.LftDead (Γ.killSet Alpha) (some β₀))
    (hreturn : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ (latestFuture p ts_b) f_b) :
    ∃ cut v_p v_f,
      Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b)) cut ∧
      Value.EndWritePreserves D Δ Γ ∅ Alpha true current cut true ∧
      subtypedValSequence D Δ (Γ.killSet Alpha).seal ∅ Ω.loanSet cut (p :: ts_b) v_p ∧
      subtypedValSequence D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) Ω.loanSet v_p (f_l :: ts_l) v_f ∧
      v_p.toBC = latestFuture p ts_b ∧ v_f.toBC = latestFuture f_l ts_l ∧
      v_f.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true ∧
      v_f.AllValidLifetimes Γ ∧
      SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet cut v_p ∧
      SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet v_p v_f ∧
      v_f.hardCountIn (Γ.killSet Alpha) ≤ cut.hardCountIn (Γ.killSet Alpha) ∧
      cut.hardCountIn (Γ.killSet Alpha) < current.hardCountIn (Γ.killSet Alpha) ∧
      Value.ListsKept current v_f ∧
      Value.CmbGhostOrigins D Δ.toBC (Γ.killSet Alpha).toLftCtx cut v_f := by
  have hD := hinv.wellFormed.declsWf
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hrBorrow := hloan.append (.cyclicResLoan rfl rfl hborrow)
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hrBorrow hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hrBorrow
  have hcurrentWf : current.WellFormed D Δ (Γ.killSet Alpha) ∅ true := by
    /- The retained content is well formed at the stored set `Α_c`. Every member
       of `Α_c` is dead: by the coverage conjunct of the cyclic reserved borrow it
       is dead or below a live member of `filterLe (some β₀) _`, and that filter
       has no live member once `β₀` is dead. -/
    refine hwLoan.2.2.2.1.change_alpha (fun γ hγ => .inl ?_)
    cases γ with
    | none => exact .empty
    | some g =>
        rcases hwBorrow.2.1 g hγ with hd | ⟨x, hx, -, hnd⟩
        · exact hd.2
        · exact absurd (BC.LftSet.dead_of_mem_filterLe hdead hx) hnd
  obtain ⟨cut, hwrite, hcut⟩ := Value.cut_cyclicResBorrow hD hcurrentWf hborrow hdead
    hlLoan.2.2.2.1
    (hinv.hiddenListsWf.listsFree_killSet Alpha (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))))
  have hlCut : cut.AllValidLifetimes Γ :=
    hlLoan.2.2.2.1.write hwrite ⟨trivial, hlBorrow.2.2.2.1, hlBorrow.2.2.2.2.1,
      hlBorrow.2.2.2.2.2.1,
      BC.Value.AllValidLifetimes.latestFuture hlBorrow.2.2.2.2.2.1 hlBorrow.2.2.2.2.2.2⟩
  have hseqP : subtypeSequence D Δ (Γ.killSet Alpha) ∅ cut.toBC (p :: ts_b) :=
    ⟨BC.Subtype.trans hcut.subtype hcurrent,
      hwBorrow.2.2.2.2.1.retarget_alpha
        (fun _ hγ => Or.inl (BC.LftSet.dead_of_mem_filterLe hdead hγ))⟩
  have hlP : ∀ t ∈ p :: ts_b, t.AllValidLifetimes Γ := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hlBorrow.2.2.2.2.2.1
    · exact hlBorrow.2.2.2.2.2.2 t ht
  obtain ⟨v_p, hsp, htp, hwp, hlp, hcp⟩ := transportSubtypeSequenceBackward
    (Γ := (Γ.killSet Alpha).seal) hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet ∪ cut.loanSet)
    Finset.subset_union_left Finset.subset_union_right
    ((Value.WellFormed.seal_iff hD).mpr hcut.wellFormed) rfl hlCut
    (hinv.hiddenListsWf.listsFree_killSet_of_kept Alpha
      (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
      (hwrite.listsKept_noAdt (Value.noAdt_deadMutBorrow _ _ _ _ _)))
    (hinv.hiddenListsWf.constraints_killSet Alpha) hlP
    (subtypeSequence.seal_iff.mpr hseqP)
  have hwp := (Value.WellFormed.seal_iff hD).mp hwp
  have htp' : v_p.toBC = latestFuture p ts_b := by simpa [latestFuture] using htp
  have htypeF : BC.Subtype D Δ.toBC (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) v_p.toBC f_l := by
    rw [htp']
    exact (BC.Subtype.trans hreturn hfuture).mono_alpha (Finset.empty_subset _)
  have hseqF : subtypeSequence D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) v_p.toBC (f_l :: ts_l) :=
    ⟨htypeF, hwLoan.2.2.1⟩
  have hlF : ∀ t ∈ f_l :: ts_l, t.AllValidLifetimes Γ := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hlLoan.2.2.2.2.1
    · exact hlLoan.2.2.2.2.2 t ht
  obtain ⟨v_f, hsfS, htf, hwfS, hlf, hcf⟩ := transportSubtypeSequenceBackward
    (Γ := (Γ.killSet Alpha).seal) hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet ∪ v_p.loanSet)
    Finset.subset_union_left Finset.subset_union_right
    ((Value.WellFormed.seal_iff hD).mpr hwp.of_empty_alpha) rfl hlp
    (hinv.hiddenListsWf.listsFree_killSet_of_kept Alpha
      (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
      ((hwrite.listsKept_noAdt (Value.noAdt_deadMutBorrow _ _ _ _ _)).trans (hsp.listsKept rfl)))
    (hinv.hiddenListsWf.constraints_killSet Alpha) hlF
    (subtypeSequence.seal_iff.mpr hseqF)
  have hsf := hsfS.of_seal
  have hwf := (Value.WellFormed.seal_iff hD).mp hwfS
  have htf' : v_f.toBC = latestFuture f_l ts_l := by simpa [latestFuture] using htf
  have hmass : v_f.hardCountIn (Γ.killSet Alpha) ≤ cut.hardCountIn (Γ.killSet Alpha) :=
    le_trans (Value.hardCountIn_le_of_forall hcf) (Value.hardCountIn_le_of_forall hcp)
  have hcutMass : cut.hardCountIn (Γ.killSet Alpha) < current.hardCountIn (Γ.killSet Alpha) := by
    apply Value.hardCount_write_lt hborrow hwrite
    have hn : ¬ BC.LftLive (Γ.killSet Alpha) β₀ := fun h => hdead.not_live h
    simp [Value.hardCountIn, Value.endingLifetimes, -LftCtx.toLftCtx_killSet, hn]
  exact ⟨cut, v_p, v_f, hwrite, hcut, hsp, hsf, htp', htf', hwf, hlf,
    subtypedValSequence.links hD hcut.wellFormed hsp.of_seal,
    subtypedValSequence.links hD hwp.of_empty_alpha hsf, hmass, hcutMass,
    ((hwrite.listsKept_noAdt (Value.noAdt_deadMutBorrow _ _ _ _ _)).trans
      (hsp.listsKept rfl)).trans (hsfS.listsKept rfl),
    (hsp.cmbGhostOrigins rfl).trans (hsfS.cmbGhostOrigins rfl)⟩

private theorem BC.Value.EndLifetimes.normalized_mutLoan_left
    {D : BC.DeclCtx} {Γ : BC.LftCtx} {β : Lifetime} {f target : BC.Value}
    (h : BC.Value.EndLifetimes D Γ (.mutLoan (some β) f) target) :
    BC.Value.EndLifetimes D Γ
      (.mutLoan (BC.LftVar.ofOpt (if BC.LftDead Γ (some β) then none else some β)) f)
        target := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | mutLoanDead hv ht hd hi =>
      injection hv with hα hf
      rw [BC.LftVar.some_free_eq_monadLift] at hα
      subst hα hf
      rw [if_pos hd]
      exact .mutLoanDead (α := none) rfl ht .empty hi
  | mutLoanLive hv ht hl hi =>
      injection hv with hα hf
      rw [BC.LftVar.some_free_eq_monadLift] at hα
      subst hα hf
      rw [if_neg hl.not_dead]
      exact .mutLoanLive (α := some β) rfl ht hl hi
  | var hv | lit hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv | shrBorrowDead hv
  | shrBorrowLive hv | shrLoanDead hv | shrLoanLive hv | resBorrow hv | resLoan hv
  | box hv | adt hv | cons hv | bot hv | fnPtr hv => cases hv

/-- Construct the nested reserved return from the prepared sequences. This
    gives the actual raw ending, pinned BC result, and strict runtime decrease;
    preservation of the complete target invariant is a separate obligation. -/
theorem Env.ReorgInvariant.cyclicResBorrow_return_step {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {P : PathElems} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current cut v_p v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some β₀))
    (hwrite : Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b)) cut)
    (hseqP : subtypedValSequence D Δ (Γ.killSet Alpha).seal ∅ Ω.loanSet cut (p :: ts_b) v_p)
    (hseqF : subtypedValSequence D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l)
      Ω.loanSet v_p (f_l :: ts_l) v_f)
    (hto : v_f.toBC = latestFuture f_l ts_l)
    (hmass : v_f.hardCountIn (Γ.killSet Alpha) < current.hardCountIn (Γ.killSet Alpha)) :
    ∃ Ω' β'_l,
      β'_l = (if BC.LftDead (Γ.killSet Alpha) (some β_l) then none else some β_l) ∧
      EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω' ∧
      DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  classical
  let β'_l := if BC.LftDead (Γ.killSet Alpha) (some β_l) then none else some β_l
  obtain ⟨Ω', houterWrite⟩ := hloan.write_exists (new := if vis then .fakeMutLoan β'_l v_f else v_f)
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Γ.killSet Alpha) Ω ∅ π_src v_src P_src (Ω.alphaAt (Γ.killSet Alpha) π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := Γ.killSet Alpha)
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hloan hinv.wellFormed.declsWf with hwalk | hf
    · exact hwalk
    · exact (hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)).elim
  have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' :=
    .cyclicResBorrowMutReturn hloan hborrow hdead hwrite
      (hseqP.mono_alpha (Finset.empty_subset _)) hsrc houter hseqF rfl rfl houterWrite
  have hbalance := Env.hardCount_write_balance (Γ := Γ.killSet Alpha) hloan houterWrite
  have hnewCount : (if vis then Value.fakeMutLoan β'_l v_f else v_f).hardCountIn (Γ.killSet Alpha) =
      v_f.hardCountIn (Γ.killSet Alpha) := by
    cases vis with
    | false => rfl
    | true => exact Value.hardCountIn_fakeMutLoan
  rw [hnewCount, Value.hardCountIn_eq _ (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)] at hbalance
  dsimp only at hbalance
  have hstrict : Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) := by omega
  obtain ⟨Ω_bc, heq, hend⟩ := hinv.bcEnd
  rw [← heq] at hend
  refine ⟨Ω', β'_l, rfl, houterWrite, hstep, hstrict, ?_⟩
  apply BC.Env.EndLifetimes.write_left_llbca hend hloan houterWrite
  intro target hold
  cases vis with
  | false => simpa only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] using hold
  | true =>
      simpa only [↓reduceIte, Value.toBC, hto, β'_l, BC.LftVar.monadLift_eq_ofOpt] using
        BC.Value.EndLifetimes.normalized_mutLoan_left (by simpa only [Value.toBC] using hold)

private theorem Write.cyclicResBorrowCut_shrBorrow_origin
    {current cut : Value} {P Q : PathElems} {f₀ f p₀ p : BC.Value}
    {k : LoanId} {a₀ : Lifetime} {initial t : BC.Value} {α : Option Lifetime}
    (hw : Write current P (.deadMutBorrow none f₀ f p₀ p) cut)
    (hr : Read cut Q (.shrBorrow k a₀ initial α t)) :
    ∃ Q', Read current Q' (.shrBorrow k a₀ initial α t) := by
  rcases hw.read_cases hr with ⟨hdisj, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, old, hs, hw⟩
  · exact ⟨Q, hs⟩
  · cases hs with
  | ifThenElse hv => cases hv
    | base hP hv => cases hv
    | var hv | derefBox hv | derefMutBorrow hv
    | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
    | resLoan hv | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv
    | bot hv | fieldTuple hv | fieldAdt hv => cases hv
  · exact (hw.shrBorrow_not_ancestor hn).elim

theorem Env.cyclicResBorrow_return_sharedBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {π_l : Path} {P : PathElems} {vis : Bool}
    {ℓ : LoanId} {β₀ β_l : Lifetime} {β'_l : Option Lifetime}
    {f_l f_b_0 f_b p₀ p : BC.Value} {ts_l : List BC.Value} {current cut v_p v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hcut : Write current P (.deadMutBorrow none f_b_0 f_b p₀ p) cut)
    (hlinksP : SequenceLinks D Δ Γ Ω.loanSet cut v_p)
    (hlinksF : SequenceLinks D Δ Γ Ω.loanSet v_p v_f)
    (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω') :
    ∀ {π k a₀ initial α t},
      EnvRead Ω' π (.shrBorrow k a₀ initial α t) →
      ∃ π₀ β t₀, EnvRead Ω π₀ (.shrBorrow k a₀ initial β t₀) := by
  intro π k a₀ initial α t hr
  rcases hwrite.read_cases hr with ⟨hdisj, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨π, α, t, hs⟩
  · obtain ⟨Q', hr⟩ : ∃ Q', Read v_f Q' (.shrBorrow k a₀ initial α t) := by
      cases vis with
      | false => exact ⟨Q, hs⟩
      | true =>
          rcases hs.single_child (Value.single_child_of_equations (e := .loan) (inner := v_f)
              (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
            ⟨hQ, he⟩ | ⟨Q', hQ, hi⟩
          · cases he
          · exact ⟨Q', hi⟩
    obtain ⟨Q_p, β_p, t_p, hr_p, ht_p, hle_p, hsub_p⟩ :=
      hlinksF.sharedBorrowOrigins.read hr
    obtain ⟨Q_c, β_c, t_c, hr_c, ht_c, hle_c, hsub_c⟩ :=
      hlinksP.sharedBorrowOrigins.read hr_p
    obtain ⟨Q₀, hr₀⟩ := hcut.cyclicResBorrowCut_shrBorrow_origin hr_c
    exact ⟨π_l ++ (.loan :: Q₀), β_c, t_c, hloan.append (.cyclicResLoan rfl rfl hr₀)⟩
  · exact (hw.shrBorrow_not_ancestor hn).elim

theorem Env.cyclicResBorrow_return_noHardShrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {π_l : Path} {P : PathElems} {vis : Bool}
    {ℓ : LoanId} {β₀ β_l : Lifetime} {β'_l : Option Lifetime}
    {f_l f_b_0 f_b p₀ p : BC.Value} {ts_l : List BC.Value} {current cut v_p v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hcut : Write current P (.deadMutBorrow none f_b_0 f_b p₀ p) cut)
    (hlinksP : SequenceLinks D Δ Γ Ω.loanSet cut v_p)
    (hlinksF : SequenceLinks D Δ Γ Ω.loanSet v_p v_f)
    (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω')
    (hnosb : Ω.NoHardShrBorrow Γ) : Ω'.NoHardShrBorrow Γ := by
  intro π k a₀ initial α t hr
  obtain ⟨π₀, β, t₀, hs⟩ :=
    Env.cyclicResBorrow_return_sharedBorrow_origin hloan hcut hlinksP hlinksF hwrite hr
  exact hnosb hs

private theorem Forgettable.cyclicResLoan_future {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {β₀ β : Lifetime} {f : BC.Value} {ts : List BC.Value} {current : Value}
    (hD : D.WellFormed) (hwf : f.WellFormed D Δ.toBC) (hts : ∀ τ ∈ ts, τ.WellFormed D Δ.toBC)
    (h : Forgettable D Δ Γ Α inside (.cyclicResLoan vis ℓ Α_c β₀ β f ts current)) :
    BC.Forgettable D Δ.toBC Γ Α inside (latestFuture f ts) ∧
      (inside = true ∨ BC.LftDead Γ (some β)) := by
  cases h with
  | ifThenElse hv => cases hv
  | cyclicResLoan hv hf =>
      cases hv
      exact bcForgettable_mutLoanLatest_inside_inv (α := some β) hD hwf hts hf
  | var hv | tuple hv | lit hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
  | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
  | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResBorrow hv
  | cyclicResBorrow hv | resLoan hv | activatedResLoan hv | box hv | bot hv | adt hv | fnPtr hv => cases hv

theorem Env.ReorgInvariant.preserve_cyclicResBorrow_return_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β'_l : Option Lifetime} {f_l : BC.Value} {ts_l : List BC.Value} {current v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hdead : BC.LftDead (Γ.killSet Alpha) (some β₀))
    (hβ : β'_l = (if BC.LftDead (Γ.killSet Alpha) (some β_l) then none else some β_l))
    (hto : v_f.toBC = latestFuture f_l ts_l)
    (hwf : v_f.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true)
    (hlF : v_f.AllValidLifetimes Γ) (hkept : Value.ListsKept current v_f)
    (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω') :
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω' := by
  classical
  have hD := hinv.wellFormed.declsWf
  have hfree := hinv.hiddenListsWf.listsFree_killSet_of_kept Alpha
    (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hkept
  have hfrozen : Value.FrozenStep (Γ.killSet Alpha)
        (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
        (if vis then Value.fakeMutLoan β'_l v_f else v_f) := by
    intro hf
    exact (hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)).elim
  have hnewWf :
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).WellFormed
        D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true := by
    cases vis with
    | false => exact hwf
    | true => exact hwf
  have hforget : ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.killSet Alpha) π_l) Α' inside
        (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside
        (if vis then Value.fakeMutLoan β'_l v_f else v_f) := by
    intro Α' inside hside hf
    have hloanWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hD
    obtain ⟨hinner, hallow⟩ :=
      hf.cyclicResLoan_future hD hloanWf.2.2.2.2.2.1 hloanWf.2.2.2.2.2.2
    have hvalue : Forgettable D Δ (Γ.killSet Alpha) Α' inside v_f := by
      rcases hside with hins | hfrozen | hretarget
      · subst hins
        have h₀ : Forgettable D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π_l) true v_f :=
          transportForgettableBackward_of_listsFree hD hwf hlF hfree hto hinner.change_alpha_inside
        exact h₀.change_alpha_inside
      · exact (hdead.not_live (LftCtx.killSet_hiddenFrozen_live hfrozen.1)).elim
      · exact transportForgettableBackward_of_listsFree hD
          (hwf.change_alpha (fun a ha => hretarget a ha)) hlF hfree hto hinner
    have hallow' : inside = true ∨ BC.LftDead (Γ.killSet Alpha) β'_l := by
      rcases hallow with hi | hd
      · exact .inl hi
      · rw [hβ, if_pos hd]
        exact .inr .empty
    cases vis with
    | false => exact hvalue
    | true => exact .fakeMutLoan rfl hallow' hvalue
  have hendable : (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).Endable D Δ (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).Endable D Δ (Γ.killSet Alpha) := by
    intro he
    simp only [Value.Endable] at he
    have hf : v_f.Endable D Δ (Γ.killSet Alpha) := Value.Endable.of_toBC hinv.wellFormed.declsWf hto
      (fun a ha => (Finset.mem_filter.mp ha).1) hwf hinv.group he
    cases vis with
    | false => exact hf
    | true => simpa only [↓reduceIte, Value.Endable] using hf
  have hback : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
    have hle : BC.LftLe (Γ.killSet Alpha) β'_l (some β_l) := by
      rw [hβ]
      split
      · exact .deadLe .empty
      · exact .refl rfl
    cases vis with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
        exact .refl rfl
    | true =>
        simp only [↓reduceIte, Value.toBC, hto]
        exact .mutLoan rfl rfl hle (.refl rfl)
  have hlLoan := hinv.allValid.read hloan
  have hlNew : (if vis then Value.fakeMutLoan β'_l v_f else v_f).AllValidLifetimes Γ := by
    cases vis with
    | false => exact hlF
    | true =>
        refine ⟨?_, hlF⟩
        rw [hβ]
        split
        · trivial
        · exact hlLoan.2.1
  have hlocal := hwrite.endWrite_preserves_transport_side hD
    hinv.wellFormed.bindingsWf hinv.endable hinv.anonDroppable hloan
    (fun {mode} hm _ => by
      have he : mode = true := hm rfl
      subst mode
      exact hnewWf)
    hforget hendable (fun h => absurd h.1 hdead.not_live) (fun h _ => absurd h.1 hdead.not_live)
    hfrozen hback hinv.allValid hlNew
    (fun _ hp => (hinv.hiddenListsWf.listsFree_of_mem hp).killSet Alpha)
    (by
      cases vis with
      | true => exact hfree.of_subset Value.hiddenLists_fakeMutLoan.le
      | false => exact hfree)
  exact ⟨hlocal.bindingsWf, hlocal.endable, hlocal.anonDroppable⟩

end BorrowCheck.LLBCA

end
