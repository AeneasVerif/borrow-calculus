module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.CycleCreation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.PinnedEnd
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeSequence
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedCyclicActivation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedActivation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedReturn
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.EnlargeCycle
@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Env.resolveReserved_identity_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hto : current.toBC = latestFuture p ts_b)
    (hwl : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b current) Ω₂) :
    Ω₂.WeakWellFormed D Δ Γ := by
  have hlinks := identity_links D Δ Γ Ω.loanSet current
  have hlwf := hs.read hl
  have hbw := hs.read hb
  have hlatest := weak_latestFuture hbw.2.2.2.2.1.toL (fun _x _hx => ⟨(hbw.2.2.2.2.2 _x _hx).1.toL, (hbw.2.2.2.2.2 _x _hx).2⟩)
  have hcurrent : CompatType D current f_b := by
    change BC.Compat D current.toBC f_b
    rw [hto]
    exact hlatest.2.symm.trans hbw.1.symm
  have hnLoan : (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).WeakWellFormed D Δ := hlwf.2
  have hcLoan : BC.Compat D
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC
      (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).toBC := by
    cases vis with
    | false => exact .refl (by simp only [Value.toBC])
    | true => exact .refl (by simp only [Value.toBC]; rfl)
  have hnBorrow : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b current).WeakWellFormed D Δ :=
    ⟨hcurrent, hlwf.1, hbw.2.1, hbw.2.2.1, hbw.2.2.2.1⟩
  have hcBorrow : BC.Compat D (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).toBC
      (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b current).toBC :=
    .refl (by simp only [Value.toBC, hto])
  have hb₁ := (hwl.read_disjoint hdisj).mpr hb
  have hΩa : Ω.AnnotationsWf D Δ.toBC := Env.AnnotationsWf.of_weak hs.bindingsWf
  have hbindings₁ := hwl.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hnLoan hl hcLoan
  have hbindings₂ := hwb.weak_bindings hs.declsWf hs.tyVarsWf hbindings₁ hnBorrow hb₁ hcBorrow
  have hfuture := hs.crlCrbCompat hl hb
  refine ⟨hs.declsWf, hs.tyVarsWf, hbindings₂,
    Env.resolveReserved_loanUnique hs.loanUnique hl hdisj hwl hwb
      (views := []) (Αs := ∅) rfl hlinks,
    Env.resolveReserved_borrowUnique hs.borrowUnique hl hb hdisj hwl hwb hlinks,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π visible k a₀ a future suffix hr
    rcases Env.resolveReserved_mutLoan_origin hl hwl hwb hlinks hr with ⟨hpath, he⟩ |
      ⟨π₀, visible₀, a₁, suffix₀, ho⟩
    · cases he
      exact ⟨π_b, β₀, β_b, f_b_0, f_b, current, Or.inl hwb.readback, hfuture⟩
    · obtain ⟨ρ, b₀, b, p₀, p', c, hbr, hc⟩ := hs.mlToMb ho
      rcases hbr with hbr | ⟨τ_c, hbr⟩
      · obtain ⟨ρ', b', p'', c', hbr', hp⟩ :=
          Env.resolveReserved_mutBorrow_target hl hb hdisj hwl hwb hlinks hbr
        exact ⟨ρ', b₀, b', p₀, p'', c', Or.inl hbr',
          hc.trans (hp.toCompatRec hs.declsWf ((hbr'.weak_value hbindings₂).2.2.1).toL
            ((hbr'.weak_value hbindings₂).2.2.1).closed).symm⟩
      · obtain ⟨ρ', b', p'', τ'_c, c', hbr', hp⟩ :=
          Env.resolveReserved_pinnedMutBorrow_target hl hb hdisj hwl hwb hlinks hbr
        exact ⟨ρ', b₀, b', p₀, p'', c', Or.inr ⟨τ'_c, hbr'⟩,
          hc.trans (hp.toCompatRec hs.declsWf ((hbr'.weak_value hbindings₂).2.2.2.1).toL
            ((hbr'.weak_value hbindings₂).2.2.2.1).closed).symm⟩
  · intro π k b₀ b p₀ p' c hr
    rcases Env.resolveReserved_mutBorrow_origin hl hwl hwb hlinks hr with ⟨hpath, he⟩ |
      ⟨π₀, b', p'', c', ho, hp⟩
    · cases he
      exact ⟨π_l, vis, β₀, β_l, f_l, ts_l,
        (hwb.read_disjoint hdisj.symm).mpr hwl.readback, hfuture⟩
    · obtain ⟨ρ, visible, a₀, a, future, suffix, hl', hc⟩ := hs.mbToMl ho
      obtain ⟨ρ', visible', a', suffix', hl''⟩ :=
        Env.resolveReserved_mutLoan_target hl hb hdisj hwl hwb hlinks hl'
      exact ⟨ρ', visible', a₀, a', future, suffix', hl'',
        hc.trans (hp.toCompatRec hs.declsWf ((hr.weak_value hbindings₂).2.2.1).toL
          ((hr.weak_value hbindings₂).2.2.1).closed).symm⟩
  · intro π visible k A a future suffix hr
    obtain ⟨π₀, visible₀, a₀, suffix₀, ho⟩ :=
      Env.resolveReserved_cml_origin hl hwl hwb hlinks hr
    obtain ⟨ρ, b, p'₀, p', c₀, c, body, hbr, hc⟩ := hs.cmlToCmb ho
    obtain ⟨ρ', b', p''₀, p'', c'₀, c', body', hbr', ht⟩ :=
      Env.resolveReserved_cmb_target hl hb hdisj hwl hwb hto hlinks hbr hΩa
    exact ⟨ρ', b', p''₀, p'', c'₀, c', body', hbr',
      (ht.toCompatRec hs.declsWf (hbr'.weak_value hbindings₂).2.2.1.toBC
        (hbr'.weak_value hbindings₂).2.2.1.toBC_closed).trans hc⟩
  · intro π k A b p'₀ p' c₀ c body hr
    obtain ⟨π₀, b₀, q₀, q, d₀, d, body₀, ho, ht⟩ :=
      Env.resolveReserved_cmb_origin hl hb hdisj hwl hwb hto hlinks hr hΩa
    obtain ⟨ρ, visible, a, future, suffix, hl', hc⟩ := hs.cmbToCml ho
    obtain ⟨ρ', visible', a', suffix', hl''⟩ :=
      Env.resolveReserved_cml_target hl hb hdisj hwl hwb hlinks hl'
    exact ⟨ρ', visible', a', future, suffix', hl'',
      (ht.toCompatRec hs.declsWf (hr.weak_value hbindings₂).2.2.1.toBC
        (hr.weak_value hbindings₂).2.2.1.toBC_closed).trans hc⟩
  · intros; rename_i hl' hb'
    obtain ⟨ρ_l, vl, dl, hl₀, hdl, hrel_l, hne_l⟩ :=
      Env.resolveReserved_reserved_origin hs.loanUnique hs.borrowUnique
        hl hb hdisj hwl hwb hto hlinks hl' rfl hΩa
    obtain ⟨ρ_b, vb, db, hb₀, hdb, hrel_b, hne_b⟩ :=
      Env.resolveReserved_reserved_origin hs.loanUnique hs.borrowUnique
        hl hb hdisj hwl hwb hto hlinks hb' rfl hΩa
    have hheads_l := WeakHeads.reserved_transport hdl hrel_l.1 hrel_l.2.2.2
    have hheads_b := WeakHeads.reserved_transport hdb hrel_b.1 hrel_b.2.2.2
    have hwl' := hl'.weak_value hbindings₂
    have hwb' := hb'.weak_value hbindings₂
    exact hs.reserved_heads hl₀ hb₀ hheads_l.1 hheads_b.2 hwl'.2.2.2.2.1 hwb'.1 hwb'.2.2.1
  · intros; rename_i hl' hb'
    obtain ⟨ρ_l, vl, dl, hl₀, hdl, hrel_l, hne_l⟩ :=
      Env.resolveReserved_reserved_origin hs.loanUnique hs.borrowUnique
        hl hb hdisj hwl hwb hto hlinks hl' rfl hΩa
    obtain ⟨ρ_b, vb, db, hb₀, hdb, hrel_b, hne_b⟩ :=
      Env.resolveReserved_reserved_origin hs.loanUnique hs.borrowUnique
        hl hb hdisj hwl hwb hto hlinks hb' rfl hΩa
    have hheads_l := WeakHeads.reserved_transport hdl hrel_l.1 hrel_l.2.2.2
    have hheads_b := WeakHeads.reserved_transport hdb hrel_b.1 hrel_b.2.2.2
    have hwl' := hl'.weak_value hbindings₂
    have hwb' := hb'.weak_value hbindings₂
    exact hs.cyclic_reserved_heads hl₀ hb₀ hheads_l.1 hheads_b.2 hwl'.2.1 hwb'.1 hwb'.2.1

theorem DirectReorgEnd.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ) : Ω'.WeakWellFormed D Δ Γ := by
  cases h with
  | resBorrowKeep hr hd hl hw =>
      rename_i π res_b ℓ α₀ α β₀ β p f₀ f ts
      have hsource := hs.read hr
      have hnew := hsource
      simp only [Value.WeakWellFormed] at hnew
      apply hw.weak_runtime_metadata hr hs hnew
      · cases res_b with
        | false =>
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        | true =>
            simp only [Value.toBC]
            exact (BC.Compat.resBorrow (α := some α) (β := β) rfl
              (.mutBorrow (α := β) (β := none) rfl rfl (.refl rfl) (.refl rfl))).trans
              (BC.Compat.resBorrow (α := some α) (β := none) rfl (.refl rfl)).symm
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | cyclicResBorrowKeep hr hd hl hw =>
      have hnew := hs.read hr
      simp only [Value.WeakWellFormed] at hnew
      apply hw.weak_runtime_metadata hr hs hnew
      · simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | activatedResBorrow hr hα hβ hw =>
      rename_i π α α' β β' p f vb
      have hsource := hs.read hr
      have hnew : (Value.activatedResBorrow α' p β' f vb).WeakWellFormed D Δ := by
        refine ⟨?_, hsource.2.1, ?_⟩
        · obtain ⟨h₁, h₂, h₃, -, -⟩ := BC.Value.WellFormed.resBorrow_iff.mp hsource.1
          refine BC.Value.WellFormed.resBorrow_iff.mpr ⟨h₁, h₂, h₃, ?_, ?_⟩
          · cases α' with
            | none => trivial
            | some _ => trivial
          · cases β' with
            | none => trivial
            | some _ => trivial
        · exact hsource.2.2.trans (.mutBorrow rfl rfl (.refl rfl) (.refl rfl))
      apply hw.weak_runtime_metadata hr hs hnew
      · simp only [Value.toBC]
        exact (BC.Compat.resBorrow rfl
          (.mutBorrow rfl rfl (.refl rfl) (.refl rfl))).trans
          (BC.Compat.resBorrow rfl (.refl rfl)).symm
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | resLoanKeep hr hd hl hw =>
      rename_i π res vis ℓ α₀ β₀ α β p f ts vc
      have hsource := hs.read hr
      have hnew : (Value.resLoan res ℓ α₀ none p vc vis β₀ β f ts).WeakWellFormed D Δ := by
        simpa only [Value.WeakWellFormed] using hsource
      apply hw.weak_runtime_metadata hr hs hnew
      · apply BC.Compat.ofShapeRec hsource.toBC hnew.toBC hsource.toBC_closed hnew.toBC_closed
        cases res with
        | false =>
            cases vis with
            | false => simp [Value.toBC]
            | true => simp [Value.toBC]
        | true => simp [Value.toBC, BC.Value.shape]
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | activatedResLoan hr hα hβ hw =>
      rename_i π α α' β β' p c f vl
      have hsource := hs.read hr
      have hnew : (Value.activatedResLoan α' p c β' f vl).WeakWellFormed D Δ := by
        refine ⟨?_, hsource.2.1, ?_⟩
        · obtain ⟨h₁, h₂, h₃, h₄, h₅, -, -⟩ := BC.Value.WellFormed.resLoan_iff.mp hsource.1
          refine BC.Value.WellFormed.resLoan_iff.mpr ⟨h₁, h₂, h₃, h₄, h₅, ?_, ?_⟩
          · cases α' with
            | none => trivial
            | some _ => trivial
          · cases β' with
            | none => trivial
            | some _ => trivial
        · exact hsource.2.2.trans
            ((BC.Compat.mutLoan rfl (.refl rfl)).trans (BC.Compat.mutLoan rfl (.refl rfl)).symm)
      apply hw.weak_runtime_metadata hr hs hnew
      · apply BC.Compat.ofShapeRec hsource.toBC hnew.toBC hsource.toBC_closed hnew.toBC_closed
        simp [Value.toBC, BC.Value.shape]
      · intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl
      · exact ⟨rfl, rfl⟩
  | cyclicResBorrow hl hb hdisj hsrc houter hseq hwl hwb =>
      rename_i π_l π_b π_src vis ℓ Α_c β₀ β_l β_b f_l f_b_0 f_b p ts_l ts_b current returned v_src
        Ω₁ P_src Α_b
      obtain ⟨Ωprep, hparent⟩ := hl.write_exists
        (new := .cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l returned)
      have hinner : Write (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) [.loan] returned
          (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l returned) :=
        .cyclicResLoan rfl rfl rfl (.base rfl rfl)
      have hread := hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))
      have hwrite := EnvWrite.append hl hinner hparent
      have hprep := hseq.write_weak (Finset.Subset.refl _) hs hread hwrite
      exact Env.resolveReserved_identity_weak hprep hparent.readback
        ((hparent.read_disjoint hdisj).mpr hb) hdisj hseq.latest_toBC
        (hparent.replace hwl) hwb
  | resBorrowCyclic hl hb hd hbareEq hborrowEq hcut hβEq hVisEq hloanEq hfutureEq hwrapEq hwrite =>
      subst hbareEq
      subst hborrowEq
      subst hβEq
      subst hVisEq
      subst hloanEq
      subst hfutureEq
      subst hwrapEq
      exact Env.activateCyclic_weak hs hl hb hcut hwrite
  | resBorrowActivate hl hb hd hdisj hsrc houter hseq hbareEq hborrowEq hβEq hVisEq hloanEq hfutureEq hwrapEq hwl hwb =>
      subst hbareEq
      subst hborrowEq
      subst hβEq
      subst hVisEq
      subst hloanEq
      subst hfutureEq
      subst hwrapEq
      exact Env.activateReserved_weak hs hl hb hdisj hseq hwl hwb
  | cyclicResBorrowMutReturn hl hb hd hcut hsp hsrc houter hsf hβ hv hw =>
      subst hv
      exact Env.reservedReturn_weak hs hl hb hcut hsp hsf hw
  | deadMutBorrow hr hw => exact hw.weak_deadMutBorrow hs hr
  | deadShrBorrow hr hw => exact hw.weak_deadShrBorrow hs hr
  | shrBorrowKeep hr hd hl hw => exact hw.weak_shrBorrow_keep hs hr
  | shrBorrowKill hr hd hw => exact hw.weak_shrBorrow_kill hs hr
  | shrLoan hr hd hw => exact hw.weak_shrLoan_end hs hr
  | mutBorrowKeep hr hd hl hw => exact hw.weak_mutBorrow_keep hs hr
  | mutBorrowKill hb hl hdisj hd hα hwb hsrc houter hseq hwl =>
      exact hs.mutBorrow_giveBack hb hl hdisj hwb hseq hwl
  | mutBorrowCyclic hb hl hd hα hinner hw =>
      exact hs.create_cyclic_pair hb hl hinner hw
  | pinnedMutBorrowKill hb hl hdisj hd hα hwb hsrc houter hseq hwl =>
      exact hs.pinnedMutBorrow_giveBack hb hl hdisj hwb hseq hwl
  | pinnedMutBorrowCyclic hb hl hd hα hinner hw =>
      exact hs.create_cyclic_pair_pinned hb hl hinner hw
  | cyclicMutBorrow hb hl hdisj hwb hsrc houter hseq hwl =>
      exact hs.cyclicBorrow_giveBack hb hl hdisj hwb hseq hwl
  | cyclicMutBorrowKeep hr hw => exact hw.weak_cyclicMutBorrow_keep hs hr
  | pinnedMutBorrowReset hr hd hw => exact hw.weak_pinnedMutBorrow_reset hs hr
  | cyclicMutLoan hr hd hw => exact hw.weak_cyclicMutLoan_end hs hr
  | virtualMutLoan hr hd hα hsrc houter hseq hw =>
      exact hs.virtual_giveBack hr hseq hw
  | fakeMutLoan hr hd hw => exact hw.weak_fakeMutLoan_end hs hr
  | enlargeCyclicSets he => exact hs.enlargeCyclicSets he

theorem ReorgEnd.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : ReorgEnd D Δ Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ) : Ω'.WeakWellFormed D Δ Γ := by
  induction h with
  | refl => exact hs
  | tail hprefix hlast ih => exact hlast.weak_preservation ih

end BorrowCheck.LLBCA

end
