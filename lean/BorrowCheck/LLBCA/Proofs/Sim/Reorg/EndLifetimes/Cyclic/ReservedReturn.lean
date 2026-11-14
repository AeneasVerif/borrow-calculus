module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.RestoreCyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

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

theorem SequenceLinks.compose {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
    reservedRecords := ReservedRecords.rel_trans h₀.reservedRecords h₁.reservedRecords
    pinnedMutBorrowTargets := h₀.pinnedMutBorrowTargets.trans h₁.pinnedMutBorrowTargets
    pinnedMutBorrowOrigins := Value.PinnedMutBorrowOrigins.chain
      (vl := [source, middle, target]) (n := 2)
      rfl rfl (twoLinkChain h₀.pinnedMutBorrowOrigins h₁.pinnedMutBorrowOrigins) }

/-- Cutting the hard CRB inside its actual owner current is locally safe.
    In particular, a Frozen occurrence would freeze its dead real lifetime,
    so this cut does not use the generic opaque-resolution admission. -/
theorem Value.cut_cyclicResBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {current : Value} {P : PathElems} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : current.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hr : Read current P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Γ.killSet Alpha) (some β₀))
    {Γv : BC.LftCtx} (hval : current.AllValidLifetimes Γv)
    (hhid : ∀ η ∈ current.hidden, η ∈ (Γ.killSet Alpha).live) :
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
  have hf : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).Frozen (Γ.killSet Alpha) →
      (Value.deadMutBorrow none f₀ f p (latestFuture p ts)).Frozen (Γ.killSet Alpha) := by
    intro hf
    exact (hd.not_live ((Γ.killSet Alpha).frozenLive hf.1)).elim
  have hs : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none f₀ f p (latestFuture p ts)).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hβ) (.refl rfl) (.refl rfl)
  have hmbWf : (BC.Value.mutBorrow β f (latestFuture p ts)).WellFormed D Δ.toBC :=
    BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hb.2.2.1, hb.2.2.2.2.2.1,
      BC.Value.WellFormed.latestFuture hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2, lftVar_LC_bind _ _⟩
  /- Forgettable-DeadMutableBorrow keeps the subtyping half of the cyclic reserved borrow's
     Forgettable-MutableBorrow premise (its current lifetime `β` is dead). -/
  have hforgetDead : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.killSet Alpha) (Γ.killSet Alpha) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γe Α' inside (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
      Forgettable D Δ Γe Α' inside (.deadMutBorrow none f₀ f p (latestFuture p ts)) := by
    intro Γe hΓe Α' inside hfo
    generalize hy : Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts = y at hfo
    cases hfo with
    | cyclicResBorrow ht hbc =>
        rw [← hy] at ht
        cases ht
        have hsub := (BC.Forgettable.mutBorrow_inv hD hmbWf hbc).1
        rw [BC.LftCtx.kill_eq_of_dead (hΓe.ctxLe.lftDead hβ)] at hsub
        exact .deadMutBorrow rfl (by rw [BC.LftCtx.kill_eq_of_dead .empty]; exact hsub)
    | _ => subst_vars; simp_all
  obtain ⟨cut, hwrite⟩ := read_write_exists hr (.deadMutBorrow none f₀ f p (latestFuture p ts))
  have hbv := hval.read hr
  exact ⟨cut, hwrite, Value.endWrite_preserves hD hw (fun h => by cases h)
    hr hwrite hn he hf hs hforgetDead
    hval ⟨trivial, hbv.2.2.2.1, hbv.2.2.2.2.1, hbv.2.2.2.2.2.1,
      BC.Value.AllValidLifetimes.latestFuture hbv.2.2.2.2.2.1 hbv.2.2.2.2.2.2⟩ hhid⟩

/-- Prepare the actual two return sequences: the borrow's promise sequence
    uses the empty observer, then the owner's future sequence uses its ambient
    observer. The construction's availability set includes intermediate fresh
    loans while both resulting judgements retain the original loan set. -/
theorem Env.ReorgInvariant.prepare_cyclicResBorrow_return {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {P : PathElems} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p)
    (hfuture : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ f_b f_l)
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β₀))
    (hreturn : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ (latestFuture p ts_b) f_b) :
    ∃ cut v_p v_f,
      Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b)) cut ∧
      Value.EndWritePreserves D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ ∅ true current cut
        true ∧
      subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ Ω.loanSet cut (p :: ts_b) v_p ∧
      subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) Ω.loanSet v_p (f_l :: ts_l) v_f ∧
      v_p.toBC = latestFuture p ts_b ∧ v_f.toBC = latestFuture f_l ts_l ∧
      v_f.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true ∧
      v_f.AllValidLifetimes (Γ.extend Ω.hidden []) ∧
      SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet cut v_p ∧
      SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet v_p v_f ∧
      v_f.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ≤ cut.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      cut.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < current.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      cut.ACKept v_p ∧ v_p.ACKept v_f := by
  have hD := hinv.wellFormed.declsWf
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hrBorrow := hloan.append (.cyclicResLoan rfl rfl hborrow)
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hrBorrow hinv.wellFormed.declsWf
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hrBorrow
  have hcurrentWf : current.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true := by
    /- The retained content is well formed at the stored set `Α_c`. Every member
       of `Α_c` is dead: by the coverage conjunct of the cyclic reserved borrow it
       is dead or below a live member of `filterLe (some β₀) _`, and that filter
       has no live member once `β₀` is dead. -/
    refine hwLoan.2.2.2.1.change_alpha
      (hHL := (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _)
      (fun γ hγ => .inl ?_)
    cases γ with
    | none => exact .empty
    | some g =>
        rcases hwBorrow.2.1 g hγ with hd | ⟨x, hx, -, hnd⟩
        · exact hd.2
        · exact absurd (BC.LftSet.dead_of_mem_filterLe hdead hx) hnd
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  obtain ⟨cut, hwrite, hcut⟩ := Value.cut_cyclicResBorrow
    (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅) hD (by rw [hk0]; exact hcurrentWf)
    hborrow (by rw [hk0]; exact hdead) hlLoan.2.2.2.1
    (fun η h => by
      rw [hk0]
      exact (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hloan.hidden_subset η (by
        simpa [Value.hidden] using h))))
  have hcutSub : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ cut.toBC
      current.toBC := by
    have h := hcut.subtype
    rwa [hk0] at h
  have hcutWf : cut.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true := by
    have h := hcut.wellFormed
    rwa [hk0] at h
  have hcutHL : cut.HiddenLive (Env.hctx (Γ.killSet Alpha) Ω) := fun η hη => by
    rcases hwrite.hidden_subset η hη with h | h
    · exact (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _ η h
    · simp [Value.hidden] at h
  have hlCut : cut.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    hlLoan.2.2.2.1.write hwrite ⟨trivial, hlBorrow.2.2.2.1, hlBorrow.2.2.2.2.1,
      hlBorrow.2.2.2.2.2.1,
      BC.Value.AllValidLifetimes.latestFuture hlBorrow.2.2.2.2.2.1 hlBorrow.2.2.2.2.2.2⟩
  have hseqP : subtypeSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ cut.toBC (p :: ts_b) :=
    ⟨BC.Subtype.trans hcutSub hcurrent,
      hwBorrow.2.2.2.2.1.retarget_alpha
        (fun _ hγ => Or.inl (BC.LftSet.dead_of_mem_filterLe hdead hγ))⟩
  have hlP : ∀ t ∈ p :: ts_b, t.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hlBorrow.2.2.2.2.2.1
    · exact hlBorrow.2.2.2.2.2.2 t ht
  have hcutAD : cut.AnchorsDead (Env.hctx (Γ.killSet Alpha) Ω) :=
    hwrite.anchorsDead trivial (hloan.anchorsContained hinv.hiddenWf.2.2.2.2).1
  obtain ⟨v_p, hsp, htp, hwp, hlp, hcp, hap⟩ := transportSubtypeSequenceBackward (hHL := hcutHL)
    (hAD := hcutAD) hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet ∪ cut.loanSet)
    Finset.subset_union_left Finset.subset_union_right hcutWf rfl hlCut hlP hseqP
  have htp' : v_p.toBC = latestFuture p ts_b := by simpa [latestFuture] using htp
  have htypeF : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) v_p.toBC f_l := by
    rw [htp']
    exact (BC.Subtype.trans hreturn hfuture).mono_alpha (Finset.empty_subset _)
  have hseqF : subtypeSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) v_p.toBC (f_l :: ts_l) :=
    ⟨htypeF, hwLoan.2.2.1⟩
  have hlF : ∀ t ∈ f_l :: ts_l, t.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hlLoan.2.2.2.2.1
    · exact hlLoan.2.2.2.2.2 t ht
  obtain ⟨v_f, hsf, htf, hwf, hlf, hcf, haf⟩ := transportSubtypeSequenceBackward
    (hHL := fun η hη => hcutHL η (by rwa [hsp.hidden_eq] at hη))
    (hAD := hsp.anchorsDead hcutAD) hD
    (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet ∪ v_p.loanSet)
    Finset.subset_union_left Finset.subset_union_right hwp.of_empty_alpha
    rfl hlp hlF hseqF
  have htf' : v_f.toBC = latestFuture f_l ts_l := by simpa [latestFuture] using htf
  have hmass : v_f.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ≤ cut.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) :=
    le_trans (Value.hardCountIn_le_of_forall hcf) (Value.hardCountIn_le_of_forall hcp)
  have hcutMass : cut.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < current.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    apply Value.hardCount_write_lt hborrow hwrite
    have hn : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) β₀ := fun h => hdead.not_live h
    simp [Value.hardCountIn, Value.endingLifetimes, hn]
  exact ⟨cut, v_p, v_f, hwrite, hcut, hsp, hsf, htp', htf', hwf, hlf,
    subtypedValSequence.links hD hcutWf hsp hcutHL,
    subtypedValSequence.links hD hwp.of_empty_alpha hsf
      (fun η hη => hcutHL η (by rwa [hsp.hidden_eq] at hη)), hmass, hcutMass, hap, haf⟩

private theorem BC.Value.EndLifetimes.normalized_mutLoan_left
    {D : BC.DeclCtx} {Ξ Γ : BC.LftCtx} {β : Lifetime} {f target : BC.Value}
    (hΞ : ∀ a, BC.LftDead Ξ a → BC.LftDead Γ a)
    (h : BC.Value.EndLifetimes D Γ (.mutLoan (some β) f) target) :
    BC.Value.EndLifetimes D Γ
      (.mutLoan (BC.LftVar.ofOpt (if BC.LftDead Ξ (some β) then none else some β)) f)
        target := by
  by_cases hdΞ : BC.LftDead Ξ (some β)
  · rw [if_pos hdΞ]
    cases h with
    | symbolic hv | ifThenElse hv => cases hv
    | mutLoanDead hv ht hd hi =>
        injection hv with hα hf
        rw [BC.LftVar.some_free_eq_monadLift] at hα
        subst hα hf
        exact .mutLoanDead (α := none) rfl ht .empty hi
    | mutLoanLive hv ht hl hi =>
        injection hv with hα hf
        rw [BC.LftVar.some_free_eq_monadLift] at hα
        subst hα hf
        exact (hl.not_dead (hΞ _ hdΞ)).elim
    | var hv | lit hv | tuple hv | mutBorrowDead hv | mutBorrowLive hv | shrBorrowDead hv
    | shrBorrowLive hv | shrLoanDead hv | shrLoanLive hv | resBorrow hv | resLoan hv
    | box hv | adt hv | cons hv | bot hv | fnPtr hv => cases hv
  · rw [if_neg hdΞ]
    exact h

/-- Construct the nested reserved return from the prepared sequences. This
    gives the actual raw ending, pinned BC result, and strict runtime decrease;
    preservation of the complete target invariant is a separate obligation. -/
theorem Env.ReorgInvariant.cyclicResBorrow_return_step {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {P : PathElems} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current cut v_p v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β₀))
    (hwrite : Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b)) cut)
    (hseqP : subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ Ω.loanSet cut (p :: ts_b) v_p)
    (hseqF : subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l)
      Ω.loanSet v_p (f_l :: ts_l) v_f)
    (hto : v_f.toBC = latestFuture f_l ts_l)
    (hmass : v_f.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < current.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω)) :
    ∃ Ω' β'_l,
      β'_l = (if BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β_l) then none else some β_l) ∧
      EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω' ∧
      DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  classical
  let β'_l := if BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β_l) then none else some β_l
  obtain ⟨Ω', houterWrite⟩ := hloan.write_exists (new := if vis then .fakeMutLoan β'_l v_f else v_f)
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Env.hctx (Γ.killSet Alpha) Ω) Ω ∅ π_src v_src P_src (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := (Env.hctx (Γ.killSet Alpha) Ω))
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hloan hinv.wellFormed.declsWf with hwalk | hf
    · exact hwalk
    · exact (hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1)).elim
  have hstep : DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' :=
    .cyclicResBorrowMutReturn hloan hborrow hdead hwrite
      (hseqP.mono_alpha (Finset.empty_subset _)) hsrc houter hseqF rfl rfl houterWrite
  have hbalance := Env.hardCount_write_balance (Γ := (Env.hctx (Γ.killSet Alpha) Ω)) hloan houterWrite
  have hnewCount : (if vis then Value.fakeMutLoan β'_l v_f else v_f).hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) =
      v_f.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    cases vis with
    | false => rfl
    | true => exact Value.hardCountIn_fakeMutLoan
  rw [hnewCount, Value.hardCountIn_eq _ (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)] at hbalance
  dsimp only at hbalance
  have hstrict : Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by omega
  obtain ⟨Ω_bc, heq, hend⟩ := hinv.bcEnd
  rw [← heq] at hend
  refine ⟨Ω', β'_l, rfl, houterWrite, hstep, hstrict, ?_⟩
  apply BC.Env.EndLifetimes.write_left_llbca hend hloan houterWrite
  intro target hold
  cases vis with
  | false => simpa only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] using hold
  | true =>
      simpa only [↓reduceIte, Value.toBC, hto, β'_l, BC.LftVar.monadLift_eq_ofOpt] using
        BC.Value.EndLifetimes.normalized_mutLoan_left (fun _ h => BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp h))
          (by simpa only [Value.toBC] using hold)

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
    | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
    | resLoan hv | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv
    | bot hv | fieldTuple hv | fieldAdt hv => cases hv
  · exact (hw.shrBorrow_not_ancestor hn).elim

theorem Env.cyclicResBorrow_return_sharedBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {π_l : Path} {P : PathElems} {vis : Bool}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {π_l : Path} {P : PathElems} {vis : Bool}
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
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {vis : Bool} {ℓ : LoanId}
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
  | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
  | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResBorrow hv
  | cyclicResBorrow hv | resLoan hv | activatedResLoan hv | box hv | bot hv | adt hv | fnPtr hv => cases hv

theorem Env.ReorgInvariant.preserve_cyclicResBorrow_return_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β'_l : Option Lifetime} {f_l : BC.Value} {ts_l : List BC.Value} {current v_f : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β₀))
    (hβ : β'_l = (if BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β_l) then none
      else some β_l))
    (hto : v_f.toBC = latestFuture f_l ts_l)
    (hwf : v_f.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true)
    (hlF : v_f.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hfHL : v_f.HiddenLive (Env.hctx (Γ.killSet Alpha) Ω))
    (hfAD : v_f.AnchorsDead (Env.hctx (Γ.killSet Alpha) Ω))
    (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω') :
    (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true) ∧
      Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Env.hctx (Γ.killSet Alpha) Ω) Ω' ∧
      Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω' := by
  classical
  have hD := hinv.wellFormed.declsWf
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  have hnewWf :
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).WellFormed
        D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true := by
    cases vis with
    | false => exact hwf
    | true => exact hwf
  have hforget : ∀ {Γe : BC.LftCtx},
      EndFieldCtx ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅)
        ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide (Env.hctx (Γ.killSet Alpha) Ω) ∅
        (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) Α' inside
        (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) (Env.hctx (Γ.killSet Alpha) Ω) →
      Forgettable D Δ Γe Α' inside (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) →
      Forgettable D Δ Γe Α' inside (if vis then Value.fakeMutLoan β'_l v_f else v_f) := by
    intro Γe hΓe Α' inside hside hf
    have hle : BC.Ctx.Le (Env.hctx (Γ.killSet Alpha) Ω) Γe := hΓe.ctxLe_empty
    have hHLE : v_f.HiddenLive Γe := by
      have h := hΓe.hiddenLive (v := v_f)
      rw [hk0] at h
      exact h hfHL
    have hADE : v_f.AnchorsDead Γe := by
      have h := hΓe.anchorsDead (v := v_f)
      rw [hk0] at h
      exact h hfAD
    have hwfE := hwf.mono hD hle
      (fun _ hx => by rw [hΓe.2.1, hk0]; exact hx)
      (fun _ _ hd => by have h := hΓe.dead_back hd; rwa [hk0] at h)
      (fun η hη _ => hHLE η hη)
    have hloanWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hD
    obtain ⟨hinner, hallow⟩ :=
      hf.cyclicResLoan_future hD hloanWf.2.2.2.2.2.1 hloanWf.2.2.2.2.2.2
    have hvalue : Forgettable D Δ Γe Α' inside v_f := by
      rcases hside with hins | hfrozen | hretarget
      · subst hins
        have h₀ : Forgettable D Δ Γe
            (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true v_f :=
          transportForgettableBackward (hanc := hADE) (hHL := hHLE) hD hwfE hlF hto hinner.change_alpha_inside
        exact h₀.change_alpha_inside
      · rw [hk0] at hfrozen
        exact (hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hfrozen.1)).elim
      · exact transportForgettableBackward (hanc := hADE) (hHL := hHLE) hD
          (hwfE.change_alpha (hHL := hHLE) (fun β hβ => (hretarget β hβ).imp hle.lftDead
            fun ⟨γ, hγ, hl⟩ => ⟨γ, hγ, hle.lftLe hl⟩)) hlF hto hinner
    have hallow' : inside = true ∨ BC.LftDead Γe β'_l := by
      rcases hallow with hi | hd
      · exact .inl hi
      · have hd' := hΓe.dead_back hd
        rw [hk0] at hd'
        rw [hβ, if_pos hd']
        exact .inr .empty
    cases vis with
    | false => exact hvalue
    | true => exact .fakeMutLoan rfl hallow' hvalue
  have hendable : (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).Endable D Δ
        (Env.hctx (Γ.killSet Alpha) Ω) →
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).Endable D Δ
        (Env.hctx (Γ.killSet Alpha) Ω) := by
    intro he
    simp only [Value.Endable] at he
    have hf : v_f.Endable D Δ (Env.hctx (Γ.killSet Alpha) Ω) := by
      have h := Value.Endable.of_toBC (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
        hto (subset_refl _) hwf
        (fun α hα => by rw [hk0]; exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
        (by rw [hk0]; exact he)
      rwa [hk0] at h
    cases vis with
    | false => exact hf
    | true => simpa only [↓reduceIte, Value.Endable] using hf
  have hback : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅
      (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
    have hle : BC.LftLe (Env.hctx (Γ.killSet Alpha) Ω) β'_l (some β_l) := by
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
  have hlNew : (if vis then Value.fakeMutLoan β'_l v_f else v_f).AllValidLifetimes
      (Γ.extend Ω.hidden []) := by
    cases vis with
    | false => exact hlF
    | true =>
        refine ⟨?_, hlF⟩
        rw [hβ]
        split
        · trivial
        · exact hlLoan.2.1
  have hloanDying : ¬ (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).HardHeadLive
      (Env.hctx (Γ.killSet Alpha) Ω) := fun h => hdead.not_live h
  have h := hwrite.endWrite_preserves_transport_var (Γ := Env.hctx (Γ.killSet Alpha) Ω)
    (Alpha := ∅) (Γh := Env.hctx (Γ.killSet Alpha) Ω) hD
    (EndFieldCtx.self _)
    (by rw [hk0]; exact hinv.wellFormed.bindingsWf) (by rw [hk0]; exact hinv.endableOrNoHardΞ)
    (by rw [hk0]; exact hinv.anonDroppable) hloan
    (fun {mode} hm _ => by
      have he : mode = true := hm rfl
      subst mode
      rw [hk0]
      exact hnewWf)
    (by
      intro Γe hΓe Α' inside hside hf
      rw [hk0] at hside
      exact hforget hΓe hside hf)
    (by rw [hk0]; exact hendable)
    (fun h => (hloanDying h.hardHeadLive).elim) (fun h _ => (hloanDying h).elim) hback
    (fun _ hk => (hk.elim rfl).elim)
    (fun _ hf => by
      rw [hk0] at hf
      exact (hdead.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hf.1)).elim)
    (fun hΓe => hback.mono hΓe.ctxLe_empty) hinv.allValid hlNew
    (fun x hx => by
      rw [hk0]
      exact (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
  have hbw := h.bindingsWf
  have hall : Env.EndableOrNoHard D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω' := fun {_} {_} hm => h.endable hm
  have hdrop : Env.AnonDroppable D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) Ω' :=
    fun {_} {_} hm hb => h.anonDroppable hm hb
  rw [hk0] at hbw hall hdrop
  exact ⟨hbw, hall, hdrop⟩

end BorrowCheck.LLBCA

end
