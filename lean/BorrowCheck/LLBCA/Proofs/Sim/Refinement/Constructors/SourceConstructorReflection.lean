module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorReflection

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem source_refines_symbolic_or_conditional_eq
    {D : BC.DeclCtx} {Γ : BC.LftCtx} {old new : BC.Value}
    (h : BC.SourceConstructorRefines D Γ old new)
    (hf : (∃ s l, old = .symbolic s l) ∨ (∃ s a b, old = .ifThenElse s a b)) :
    new = old := by
  induction h using BC.SourceConstructorRefines.shapeRec with
  | legacy h =>
      apply h.eq_of_not_head
      rcases hf with ⟨s, l, rfl⟩ | ⟨s, a, b, rfl⟩
      · simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead, not_false_eq_true]
      · simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead, not_false_eq_true]
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan
  | tuple_at | cons_at | resLoanFuture | resBorrowCurrent =>
      rcases hf with ⟨s, l, he⟩ | ⟨s, a, b, he⟩
      · cases he
      · cases he
  | trans h₀ h₁ ih₀ ih₁ =>
      have he := ih₀ hf
      subst he
      exact ih₁ hf

private theorem borrowCurrent_resolve (S : SymbolFacts) :
    (v : BC.Value) → {c : BC.Value} → v.borrowCurrent = some c →
      (S.resolve v).borrowCurrent = some (S.resolve c)
  | .mutBorrow _ _ _, _, h => by
      simp only [BC.Value.borrowCurrent, Option.some.injEq] at h
      subst h
      simp only [SymbolFacts.resolve, BC.Value.borrowCurrent]
  | .resBorrow _ _ _ _, _, h => by
      simp only [BC.Value.borrowCurrent, Option.some.injEq] at h
      subst h
      simp only [SymbolFacts.resolve, BC.Value.borrowCurrent]
  | .mutLoan _ c', _, h => by
      simp only [BC.Value.borrowCurrent] at h
      simpa only [SymbolFacts.resolve, BC.Value.borrowCurrent] using borrowCurrent_resolve S c' h
  | .shrLoan _ c', _, h => by
      simp only [BC.Value.borrowCurrent] at h
      simpa only [SymbolFacts.resolve, BC.Value.borrowCurrent] using borrowCurrent_resolve S c' h
  | .resLoan _ _ _ _ f', _, h => by
      simp only [BC.Value.borrowCurrent] at h
      simpa only [SymbolFacts.resolve, BC.Value.borrowCurrent] using borrowCurrent_resolve S f' h
  | .lit _, _, h | .var _, _, h | .tuple _, _, h | .shrBorrow _ _, _, h | .box _, _, h
  | .adt _ _ _, _, h | .cons _ _ _ _, _, h | .bot _, _, h | .symbolic _ _, _, h
  | .ifThenElse _ _ _, _, h => by cases h

private theorem snapshot_source_bound
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {bases : LoanId → BC.Value} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ S Α allow)
    (hv : v.AllValidLifetimes Γ) (hb : v.SnapshotBounds D Δ Γ bases) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC v.toBC :=
  Value.cyclicSnapshot_constructor_reflection hD hw hv (toBC_allLive (hw.weak hD) hv rfl)
    hb (.refl rfl) (hw.shared_toBC hD) (.refl D _)

mutual
theorem Value.source_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {bases : LoanId → BC.Value} {pre : Path} {v : Value} {τ₀ η : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hl : τ₀.AllValidLifetimes Γ)
    (hb : v.SnapshotBounds D Δ Γ bases)
    (himage : ResolvedSharedSubtype D Δ.toBC Γ S v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ S v η) (hcf : BC.SourceConstructorRefines D Γ τ₀ η) :
    ResolvedSharedSubtype D Δ.toBC Γ S (v.cyclicSnapshot bases true).toBC η := by
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hv := hwf.allLive_of_envRead hr
  have hcore := v.sharedCore_shared D Δ Γ hwf.declsWf hw
  have hcc : BC.AccessCoherent D Δ.toBC Γ v.sharedCore := hwf.accessCoherent hacyc hr hcore
  /- S-migration hole H-SRF: the BC constructor pullback consumes raw bounds
     `v.toBC ⊑ τ₀`, `v.sharedCore ⊑ v.toBC` and `v.sharedCore ⊑ η`; the image bound
     now arrives resolved (from the resolved cyclic-loan premise), and `Value.sharedCore_toBC`
     and `SharedSubtypeVT.sharedCore` now only give their resolved forms.  Same
     missing development as H-SCP (resolved-form `SourceConstructorRefines.pullback`). -/
  have himageRaw : BC.SharedSubtype D Δ.toBC Γ v.toBC τ₀ := sorry
  have himageCore : BC.SharedSubtype D Δ.toBC Γ v.sharedCore v.toBC := sorry
  have hnewCore : BC.SharedSubtype D Δ.toBC Γ v.sharedCore η := sorry
  obtain ⟨ζ, hc, hvζ, ht⟩ := hcf.pullback hwf.declsWf hw.toBC
    (toBC_allLive (hw.weak hwf.declsWf) hv rfl) hl (Value.sharedCore_allLive hv) hcc
    himageRaw himageCore hnewCore
  have hnew := hcore.trans hwf.declsWf hw hvζ
  have hζw : ζ.WellFormed D Δ.toBC :=
    (hvζ.wellFormed_iff hwf.declsWf).mp (hcore.wellFormed hwf.declsWf hw)
  exact (source_constructor_reflection_exact hwf hacyc hr hb hnew hc).trans_raw
    hwf.declsWf ht hζw
termination_by (sizeOf v, 1)
decreasing_by
  remove_invImage_assumptions
  exact Prod.Lex.right _ (by omega)

private theorem source_constructor_reflection_exact
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {bases : LoanId → BC.Value} {pre : Path} {v : Value} {η : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hb : v.SnapshotBounds D Δ Γ bases)
    (hs : SharedSubtypeVT D Δ Γ S v η) (hcf : BC.SourceConstructorRefines D Γ v.toBC η) :
    ResolvedSharedSubtype D Δ.toBC Γ S (v.cyclicSnapshot bases true).toBC η := by
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hv := hwf.allLive_of_envRead hr
  have hmax := hs.sharedCore hwf.declsWf hw (.refl _)
  have htov := toBC_allLive (hw.weak hwf.declsWf) hv rfl
  have htarget := hs.wellFormed hwf.declsWf hw
  have hsource : ResolvedSharedSubtype D Δ.toBC Γ S (v.cyclicSnapshot bases true).toBC v.toBC :=
    .of_sharedSubtype_target hwf.declsWf (snapshot_source_bound hwf.declsWf hw hv hb) hw.toBC
  have keep (ho : v.toBC.CurrentRefinementOpaque) :
      ResolvedSharedSubtype D Δ.toBC Γ S (v.cyclicSnapshot bases true).toBC η := by
    have he := hcf.eq_of_opaque ho
    rw [he]
    exact hsource
  cases v with
  | lit tag l =>
      cases tag with
      | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | some tag =>
          obtain ⟨s, visible⟩ := tag
          cases visible with
          | false => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
          | true =>
              have he := source_refines_symbolic_or_conditional_eq hcf
                (.inl ⟨s, l.toBC, by simp only [Value.toBC]⟩)
              rw [he]
              exact hsource
  | ifThenElse s b child other =>
      have he := source_refines_symbolic_or_conditional_eq hcf (by
        cases b with
        | false => exact .inr ⟨s, other, child.toBC, by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]⟩
        | true => exact .inr ⟨s, child.toBC, other, by simp only [Value.toBC, ↓reduceIte]⟩)
      rw [he]
      exact hsource
  | var a child => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | bot child τ => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | box child =>
      simp only [Value.toBC] at hcf
      obtain ⟨new, rfl, hc⟩ := hcf.box_inv
      simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
      obtain ⟨inner, he, hcurrent⟩ := hmax.box_source (by intros; simp)
        (by intros; simp) (by intros; simp)
      cases he
      have hcw : child.WellFormed D Δ Γ S (Ω.alphaAt pre) true := hw
      have hread : Read (.box child) [PathElem.deref] child := .derefBox rfl rfl (.base rfl rfl)
      have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf hcw
        (hwf.guardsKnown (hr.append hread)) (child.sharedCore_shared D Δ Γ hwf.declsWf hcw)
        hcurrent (BC.Value.WellFormed.box_iff.mp htarget)
      have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
        (hb.subread hread) hchild hc
      simp only [Value.cyclicSnapshot, Value.toBC, ResolvedSharedSubtype, SymbolFacts.resolve]
      exact .box rfl rfl hbound
  | mutBorrow ℓ a₀ α p child =>
      cases α with
      | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | some a =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.mutBorrow_inv
          simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
          obtain ⟨current, he, hcurrent⟩ := hmax.borrowCurrent hv.2.1
          simp only [BC.Value.borrowCurrent] at he
          cases Option.some.inj he
          have hread : Read (.mutBorrow ℓ a₀ (some a) p child) [PathElem.deref] child :=
            .derefMutBorrow rfl rfl (.base rfl rfl)
          have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf hw.2.2.1
            (hwf.guardsKnown (hr.append hread))
            (child.sharedCore_shared D Δ Γ hwf.declsWf hw.2.2.1) hcurrent
            (BC.Value.WellFormed.mutBorrow_iff.mp htarget).2.2
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            (hb.subread hread) hchild hc
          simp only [Value.cyclicSnapshot, Value.toBC, ResolvedSharedSubtype, SymbolFacts.resolve]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hbound
  | cyclicMutBorrow ℓ α p c child =>
      simpa only [Value.cyclicSnapshot, Value.toBC, Value.sharedCore] using hmax
  | shrBorrow ℓ P a₀ initial α current =>
      cases α with
      | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | some a =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.shrBorrow_inv
          simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
          obtain ⟨a, inner, he, hα, hcurrent⟩ := hmax.shrBorrow_source hv.2.2.1
            (by intros; simp) (by intros; simp) (by intros; simp)
          cases he
          simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte, ResolvedSharedSubtype,
            SymbolFacts.resolve]
          exact .shrBorrow rfl rfl (.refl rfl) hcurrent
  | mutLoan vis ℓ a₀ a f ts =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
      | true => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | cyclicResLoan vis ℓ b₀ β f ts child =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
      | true => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | virtualMutLoan a₀ a child f ts =>
      exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | deadMutBorrow α p c child =>
      have hd : BC.LftDead Γ α := by
        cases child with
        | none => exact hw.2.1
        | some => exact hw.2.1
      have hα : BC.LftLiveOpt Γ α := by
        cases child with
        | none => exact hv.1
        | some => exact hv.1
      cases α with
      | some α => exact (hd.not_live hα).elim
      | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | deadShrBorrow α τ child =>
      have hd : BC.LftDead Γ α := by
        cases child with
        | none => exact hw.1
        | some => exact hw.1
      have hα : BC.LftLiveOpt Γ α := by
        cases child with
        | none => exact hv.1
        | some => exact hv.1
      cases α with
      | some α => exact (hd.not_live hα).elim
      | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      obtain ⟨β, rfl, hβ⟩ := hw.2.1.live_right b₀ rfl hv.2.2.1
      have hvis : vis = true := by
        cases vis with
        | true => rfl
        | false => exact ((hw.2.2.2.2.2.2.2.2.1 rfl).not_live hβ).elim
      subst vis
      cases res with
      | false => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | true =>
          cases α with
          | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
          | some α =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.resLoan_some_inv
              simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
              have hbn : ¬ BC.LftDead Γ (some b₀) := fun hd => hd.not_live hv.2.2.1
              obtain ⟨hα, hβ, hp, hcurrent, hf⟩ := hmax.live_reserved_current hv.2.1 hbn
              have hread : Read (.resLoan true ℓ a₀ (some α) p child true b₀ β f ts) [PathElem.loan] child :=
                .resLoan rfl rfl (.base rfl rfl)
              have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf hw.2.2.2.1
                (hwf.guardsKnown (hr.append hread))
                (child.sharedCore_shared D Δ Γ hwf.declsWf hw.2.2.2.1) hcurrent
                (BC.Value.WellFormed.resLoan_iff.mp htarget).2.2.2.1
              have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
                (hb.subread hread) hchild hc
              simp only [Value.cyclicSnapshot, Value.toBC, ResolvedSharedSubtype, SymbolFacts.resolve]
              exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hbound (.refl rfl)
  | resBorrow res_b ℓ a₀ a p ts b₀ β f =>
      cases res_b with
      | false => exact ((hw.2.2.2.1 rfl).not_live hv.2.1).elim
      | true =>
          cases β with
          | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
          | some β =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.resBorrow_some_inv
              simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
              obtain ⟨hα, hβ, hf, hcurrent⟩ := hmax.resBorrow_components hv.2.2.2.1
              simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte, latestFuture_repeat_eq,
                ResolvedSharedSubtype, SymbolFacts.resolve]
              exact .resBorrow rfl rfl (.refl rfl) (.refl rfl) hcurrent (.refl rfl)
  | cyclicResBorrow ℓ b₀ β f p ts =>
      cases β with
      | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | some β =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.mutBorrow_inv
          simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
          obtain ⟨current, he, hcurrent⟩ := hmax.borrowCurrent hv.2.1
          simp only [BC.Value.borrowCurrent] at he
          cases Option.some.inj he
          simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte, latestFuture_repeat_eq,
            ResolvedSharedSubtype, SymbolFacts.resolve]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hcurrent
  | cyclicMutLoan vis ℓ α f ts =>
      obtain ⟨hbw, hbase⟩ := hb [] vis ℓ α f ts (.base rfl rfl)
      have hbs := ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S
        (hbase.toShared hwf.declsWf hbw) hbw
      simp only [ResolvedSharedSubtype] at hbs
      cases vis with
      | false =>
          simp only [Value.sharedCore, ResolvedSharedSubtype] at hmax
          simpa only [Value.cyclicSnapshot, Value.toBC, latestFuture_repeat_eq,
            ResolvedSharedSubtype] using BC.SharedSubtype.transRule hbs hmax
      | true =>
          cases α with
          | some α => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
          | none =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.mutLoan_none_inv
              simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
              have hn := BC.SharedSubtype.transRule hmax
                (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              simp only [Value.cyclicSnapshot, Value.toBC, latestFuture_repeat_eq,
                ResolvedSharedSubtype, SymbolFacts.resolve]
              exact .mutLoan rfl rfl (.refl rfl) (.transRule hbs hn)
  | fakeMutLoan α child =>
      cases α with
      | some α => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | none =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.mutLoan_none_inv
          simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
          have hn := BC.SharedSubtype.transRule hmax (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
          have hcw : child.WellFormed D Δ Γ S (Ω.alphaAt pre) true := hw
          have hread : Read (.fakeMutLoan none child) [PathElem.loan] child :=
            .fakeMutLoan rfl rfl (.base rfl rfl)
          have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf hcw
            (hwf.guardsKnown (hr.append hread)) (child.sharedCore_shared D Δ Γ hwf.declsWf hcw)
            hn (BC.Value.WellFormed.mutLoan_iff.mp htarget)
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            (hb.subread hread) hchild hc
          simp only [Value.cyclicSnapshot, Value.toBC, ResolvedSharedSubtype, SymbolFacts.resolve]
          exact .mutLoan rfl rfl (.refl rfl) hbound
  | shrLoan vis ℓ α child =>
      have hread : Read (.shrLoan vis ℓ α child) [PathElem.loan] child :=
        .shrLoan rfl rfl (.base rfl rfl)
      cases vis with
      | false =>
          simp only [Value.toBC] at hcf
          simp only [Value.sharedCore] at hmax
          have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf hw.2
            (hwf.guardsKnown (hr.append hread)) (child.sharedCore_shared D Δ Γ hwf.declsWf hw.2)
            hmax htarget
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            (hb.subread hread) hchild hcf
          simpa only [Value.cyclicSnapshot, Value.toBC] using hbound
      | true =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.shrLoan_inv
          simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
          have hn := BC.SharedSubtype.transRule hmax (.shrLoanLeft rfl rfl (.refl rfl))
          have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf hw.2
            (hwf.guardsKnown (hr.append hread)) (child.sharedCore_shared D Δ Γ hwf.declsWf hw.2)
            hn (BC.Value.WellFormed.shrLoan_iff.mp htarget)
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            (hb.subread hread) hchild hc
          simp only [Value.cyclicSnapshot, Value.toBC, ResolvedSharedSubtype, SymbolFacts.resolve]
          exact .shrLoan rfl rfl hbound
  | activatedResLoan α p c β f child =>
      cases α with
      | some α => exact (hw.1.not_live hv.1).elim
      | none =>
          cases β with
          | some β => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
          | none =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.resLoan_none_inv
              simp only [Value.sharedCore] at hmax
              have hn : ResolvedSharedSubtype D Δ.toBC Γ S child.sharedCore new := by
                simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hmax ⊢
                have hrw := S.wellFormed_resolve hwf.declsWf htarget
                simp only [SymbolFacts.resolve] at hrw
                exact BC.SharedSubtype.transRule hmax
                  ((BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hrw)
              have hread : Read (.activatedResLoan none p c none f child) [PathElem.loan] child :=
                .activatedResLoan rfl rfl (.base rfl rfl)
              have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf hw.2.2.1
                (hwf.guardsKnown (hr.append hread))
                (child.sharedCore_shared D Δ Γ hwf.declsWf hw.2.2.1) hn
                (BC.Value.WellFormed.resLoan_iff.mp htarget).2.2.2.2
              have hold : BC.SharedSubtype D Δ.toBC Γ child.toBC f :=
                .transRule (hw.2.2.2.toShared hwf.declsWf hw.2.2.1.toBC)
                  (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              have hbound := Value.source_constructor_reflection hwf hacyc (hr.append hread)
                hv.2.2.2.2.2 (hb.subread hread)
                (ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S hold hw.2.2.1.toBC) hchild hc
              simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone_none, ↓reduceIte,
                ResolvedSharedSubtype, SymbolFacts.resolve]
              simp only [ResolvedSharedSubtype] at hbound
              exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl) hbound
  | activatedResBorrow α p β f child =>
      cases β with
      | none => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | some β =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.resBorrow_some_inv
          have htargetLive := (hcf.initial_support hwf.declsWf hw.1).1 Γ
            (toBC_allLive (hw.weak hwf.declsWf) hv (by simp only [Value.toBC]))
          have htyped := hw.2.2.toShared hwf.declsWf hw.2.1.toBC
          have hhold := (hw.2.1.shared_toBC hwf.declsWf).trans hwf.declsWf hw.2.1 htyped
          have hread : Read (.activatedResBorrow α p (some β) f child) [PathElem.loan] child :=
            .activatedResBorrow rfl rfl (.base rfl rfl)
          have hchildRB := SharedSubtypeVT.trans_resolved hwf.declsWf hw.2.1
            (hwf.guardsKnown (hr.append hread)) (child.sharedCore_shared D Δ Γ hwf.declsWf hw.2.1)
            (by simpa only [Value.sharedCore] using hmax) htarget
          have hlold : (BC.Value.mutBorrow (some β) f p).AllValidLifetimes Γ :=
            ⟨hv.2.1, hv.2.2.2.2, hv.2.2.2.1⟩
          have hchild := SharedSubtypeVT.resBorrow_to_mutBorrow_of_live
            hwf.declsWf hw.2.1 hv.2.2.1 hhold hlold htargetLive hchildRB
          have hbound := Value.source_constructor_reflection hwf hacyc (hr.append hread)
            hlold (hb.subread hread)
            (ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S htyped hw.2.1.toBC) hchild
            (.mutBorrow hc)
          simp only [ResolvedSharedSubtype] at hbound
          rw [SymbolFacts.resolve] at hbound
          obtain ⟨current, he, hcurrent⟩ := hbound.borrowCurrent hv.2.1
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
            ↓reduceIte, ResolvedSharedSubtype, SymbolFacts.resolve]
          cases hbc : (child.cyclicSnapshot bases true).toBC.borrowCurrent with
          | some c =>
              rw [borrowCurrent_resolve S _ hbc] at he
              cases Option.some.inj he
              simp only [Option.getD_some]
              exact .resBorrow rfl rfl (.refl rfl) (.refl rfl) hcurrent (.refl rfl)
          | none =>
              -- S-migration hole H-SRF-3: the resolved bound exposes a current annotation of
              -- `S.resolve w.toBC`, but the unresolved snapshot child `w.toBC` has none (its loan
              -- spine passes through a guard-resolved `ifThenElse`), so the snapshot keeps the
              -- promise `p`. Relating `S.resolve p` to `S.resolve new` needs a guard-aware
              -- `borrowCurrent` commutation for resolved snapshots that is not yet available.
              sorry
  | tuple vs =>
      simp only [Value.toBC] at hcf
      obtain ⟨fields, rfl, hlen, hc⟩ := hcf.tuple_inv
      simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
      obtain ⟨coreFields, he, hlenCore, hfields⟩ := hmax.tuple_source
        (by intros; simp) (by intros; simp) (by intros; simp)
      cases he
      have hn : vs.length = fields.length := by simpa only [List.length_map] using hlen
      simp only [Value.cyclicSnapshot, Value.toBC, ResolvedSharedSubtype, SymbolFacts.resolve]
      refine .tuple rfl rfl (by simpa only [List.length_map, Values.cyclicSnapshot_length] using hn) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map, Values.cyclicSnapshot_length] using hi
      have hif : i < fields.length := by omega
      have hcurrent : ResolvedSharedSubtype D Δ.toBC Γ S vs[i].sharedCore fields[i] := by
        have hh := hfields i (by simpa only [List.length_map] using hiv)
        simp only [List.getElem_map] at hh
        exact hh
      have hread : Read (.tuple vs) [PathElem.field i] vs[i] :=
        .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
      have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf (Values.WellFormed.get hw i hiv)
        (hwf.guardsKnown (hr.append hread))
        (vs[i].sharedCore_shared D Δ Γ hwf.declsWf (Values.WellFormed.get hw i hiv)) hcurrent
        (BC.Value.WellFormed.tuple_iff.mp htarget _ (List.getElem_mem hif))
      have hcfchild : BC.SourceConstructorRefines D Γ vs[i].toBC fields[i] := by
        have hh := hc i (by simpa only [List.length_map] using hiv) hif
        simp only [List.getElem_map] at hh
        exact hh
      have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
        (hb.subread hread) hchild hcfchild
      simp only [List.getElem_map]
      rw [Values.cyclicSnapshot_get bases true vs i hiv]
      exact hbound
  | adt T n cons as args vs =>
      have hcoreW : (BC.Value.cons T n args (vs.map Value.sharedCore)).WellFormed D Δ.toBC := by
        simpa only [Value.sharedCore] using
          (Value.sharedCore_shared D Δ Γ _ hwf.declsWf hw).wellFormed hwf.declsWf hw
      have hcoreRW := S.wellFormed_resolve hwf.declsWf hcoreW
      simp only [SymbolFacts.resolve] at hcoreRW
      cases cons with
      | true =>
          simp only [Value.toBC] at hcf
          obtain ⟨fields, rfl, hlen, hc⟩ := hcf.cons_inv
          simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
          obtain ⟨_, _, hargs, hfields⟩ := hmax.cons_components hwf.declsWf hcoreRW
          have hn : vs.length = fields.length := by simpa only [List.length_map] using hlen
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_or, Bool.not_true, Bool.false_and,
            ResolvedSharedSubtype, SymbolFacts.resolve]
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
            (by simpa only [List.length_map, Values.cyclicSnapshot_length] using hn) ?_
          intro i hi
          have hiv : i < vs.length := by simpa only [List.length_map, Values.cyclicSnapshot_length] using hi
          have hif : i < fields.length := by omega
          have hcurrent : ResolvedSharedSubtype D Δ.toBC Γ S vs[i].sharedCore fields[i] := by
            simpa only [ResolvedSharedSubtype, List.get_eq_getElem, List.getElem_map] using
              hfields.get (i := i) (by simpa only [List.length_map] using hiv)
                (by simpa only [List.length_map] using hif)
          have hread : Read (.adt T n true as args vs) [PathElem.field i] vs[i] :=
            .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
          have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf
            (Values.WellFormed.get hw.2.1 i hiv) (hwf.guardsKnown (hr.append hread))
            (vs[i].sharedCore_shared D Δ Γ hwf.declsWf (Values.WellFormed.get hw.2.1 i hiv))
            hcurrent ((BC.Value.WellFormed.cons_iff.mp htarget).2.2 _ (List.getElem_mem hif))
          have hcfchild : BC.SourceConstructorRefines D Γ vs[i].toBC fields[i] := by
            have hh := hc i (by simpa only [List.length_map] using hiv) hif
            simp only [List.getElem_map] at hh
            exact hh
          have hbound := source_constructor_reflection_exact hwf hacyc (hr.append hread)
            (hb.subread hread) hchild hcfchild
          simp only [List.getElem_map]
          rw [Values.cyclicSnapshot_get bases true vs i hiv]
          exact hbound
      | false =>
          cases as with
          | none =>
              obtain ⟨⟨Td, hT, hshape, hrest⟩, htail⟩ := hw
              cases hshape.mpr rfl
          | some as =>
              simp only [Value.toBC] at hcf
              simp only [Value.toBC, BC.Value.AllValidLifetimes] at htov
              rcases hcf.adt_inv with he | ⟨c, fields, Td, he, hT, hidx, hlen, hc⟩
              · rw [he]
                simpa only [Value.toBC] using hsource
              · subst η
                simp only [Value.sharedCore, ResolvedSharedSubtype, SymbolFacts.resolve] at hmax
                obtain ⟨_, hn, hargs, hfields⟩ := hmax.cons_components hwf.declsWf hcoreRW
                subst c
                obtain ⟨⟨Td', hT', hshape, hαs, hτs, hidx', htyped⟩, hvalues, hhead⟩ := hw
                cases hT.unique hT'
                obtain ⟨hlenV, hcompat, htypes⟩ := htyped (Td.fieldTypes n as args) rfl
                have hn : vs.length = fields.length := hlenV.trans hlen
                simp only [Value.cyclicSnapshot, Value.toBC, Bool.false_or, Bool.not_false, Bool.true_and, ↓reduceIte,
                  ResolvedSharedSubtype, SymbolFacts.resolve]
                refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
                  (by simpa only [List.length_map, Values.cyclicSnapshot_length] using hn) ?_
                intro i hi
                have hiv : i < vs.length := by simpa only [List.length_map, Values.cyclicSnapshot_length] using hi
                have hib : i < (Td.fieldTypes n as args).length := by omega
                have hif : i < fields.length := by omega
                have hcurrent : ResolvedSharedSubtype D Δ.toBC Γ S vs[i].sharedCore fields[i] := by
                  simpa only [ResolvedSharedSubtype, List.get_eq_getElem, List.getElem_map] using
                    hfields.get (i := i) (by simpa only [List.length_map] using hiv)
                      (by simpa only [List.length_map] using hif)
                have hread : Read (.adt T n false (some as) args vs) [PathElem.field i] vs[i] :=
                  .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
                have hchild := SharedSubtypeVT.trans_resolved hwf.declsWf
                  (Values.WellFormed.get hvalues i hiv) (hwf.guardsKnown (hr.append hread))
                  (vs[i].sharedCore_shared D Δ Γ hwf.declsWf (Values.WellFormed.get hvalues i hiv))
                  hcurrent ((BC.Value.WellFormed.cons_iff.mp htarget).2.2 _ (List.getElem_mem hif))
                have hold := (htypes rfl i hiv hib).toShared hwf.declsWf
                  (Values.WellFormed.get hvalues i hiv).toBC
                have hlfield := BC.TypeDecl.fieldTypes_allLive htov.1 htov.2 _
                  (List.getElem_mem hib)
                have hbound := Value.source_constructor_reflection hwf hacyc (hr.append hread)
                  hlfield (hb.subread hread)
                  (ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S hold
                    (Values.WellFormed.get hvalues i hiv).toBC) hchild (hc i hib hif)
                simp only [List.getElem_map]
                rw [Values.cyclicSnapshot_get bases true vs i hiv]
                exact hbound
termination_by (sizeOf v, 0)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega
end

end BorrowCheck.LLBCA

end
