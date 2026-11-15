module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorReflection
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] private theorem map_toFree?_map_ofOpt (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = αs := by
  simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']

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

private theorem snapshot_source_bound
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {bases : SnapTable} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow)
    (hv : v.AllValidLifetimes Γ) (hb : v.SnapshotBounds D Δ Γ Α bases) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true Α).toBC v.toBC :=
  Value.cyclicSnapshot_constructor_reflection hD hw hv (toBC_allLive (hw.weak hD) hv rfl)
    hw.toBC_V.1 hb (.refl rfl) (hw.shared_toBC hD) (.refl D _)

/-- A folded value viewed as a constructor application has an empty hidden list
    (SharedSubtype-Cons requires a constructor without existential lifetimes). -/
private theorem SharedSubtypeVT.adt_cons_hidden_nil
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {T U : String} {n c : Nat} {αs : Option (List (Option Lifetime))} {τs σs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {fields : List BC.Value}
    (hw : (Value.adt T n false αs τs vs ηs τ_h_0?).WellFormed D Δ Γ Α allow)
    (hs : SharedSubtypeVT D Δ Γ (.adt T n false αs τs vs ηs τ_h_0?) (.cons U c σs fields)) :
    ηs = [] := by
  cases hs with
  | cons hv ht hlenτ hc hcx hlen hs =>
      cases hv
      rcases hcx with h | ⟨T_d', hT', hex⟩
      · cases h
      · obtain ⟨-, -, T_d, hT, -, -, -, -, hηs, -⟩ := hw
        cases hT.unique hT'
        rcases hηs with h | h
        · exact h
        · rw [hex] at h
          exact List.eq_nil_of_length_eq_zero h
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | shrLoanLeft hv | resBorrow hv | cyclicResBorrow hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | cyclicResLoan hv
  | activatedResLoan hv | activatedResLoanSkip hv | symbolicElim hv | symbolicSubtype hv
  | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv => cases hv
  | adt hv ht | adtExists hv ht => cases ht
  | bot ht | mutLoanRight ht | shrLoanRight ht | resBorrowRight ht | resLoanDeadRight ht =>
      cases ht

set_option maxRecDepth 4096

mutual
theorem Value.source_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {bases : SnapTable} {pre : Path} {v : Value} {τ₀ η : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hhid : Env.HiddenListsWf Γ Ω)
    (hr : EnvRead Ω pre v) (hl : τ₀.AllValidLifetimes Γ)
    (htable : Ω.SnapshotTable D Δ Γ bases)
    (himage : BC.SharedSubtype D Δ.toBC Γ v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ v η) (hcf : BC.SourceConstructorRefines D Γ τ₀ η) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true (Ω.alphaAt Γ pre)).toBC η := by
  have hctx := htable.ctx
  subst hctx
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
  have hv := hwf.allLive_of_envRead hr
  have hlc : τ₀.Closed := (himage.closed_iff hwf.declsWf).mp (hw.weak hwf.declsWf).toBC_closed
  obtain ⟨ζ, hc, hnew, ht⟩ := SharedSubtypeVT.source_constructor_pullback hwf hacyc hr
    (toBC_allLive (hw.weak hwf.declsWf) hv rfl) hl hlc himage hcf
    (hw.shared_toBC hwf.declsWf) hs
  exact .transRule (source_constructor_reflection_exact hwf hacyc hhid hr htable hnew hc) ht
termination_by (sizeOf v, 1)
decreasing_by
  remove_invImage_assumptions
  exact Prod.Lex.right _ (by omega)

private theorem source_constructor_reflection_exact
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {bases : SnapTable} {pre : Path} {v : Value} {η : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hhid : Env.HiddenListsWf Γ Ω)
    (hr : EnvRead Ω pre v) (htable : Ω.SnapshotTable D Δ Γ bases)
    (hs : SharedSubtypeVT D Δ Γ v η) (hcf : BC.SourceConstructorRefines D Γ v.toBC η) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true (Ω.alphaAt Γ pre)).toBC η := by
  have hctx := htable.ctx
  subst hctx
  have hD := hwf.declsWf
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
  have hηF : η.WellFormed D Δ.toBC := hs.wellFormedWF hD hw
  have hv := hwf.allLive_of_envRead hr
  have hb := hwf.toWellFormed.snapshot_bounds_read htable hr hv hwf.allLive
    (hhid.listsFree hr)
  have hmax := hs.toSharedCore hwf.declsWf hw
  have htov := toBC_allLive (hw.weak hwf.declsWf) hv rfl
  have keep (ho : v.toBC.CurrentRefinementOpaque) :
      BC.SharedSubtype D Δ.toBC bases.ctx
        (v.cyclicSnapshot bases true (Ω.alphaAt bases.ctx pre)).toBC η := by
    have he := hcf.eq_of_opaque ho
    rw [he]
    exact snapshot_source_bound hwf.declsWf hw hv hb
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
              exact snapshot_source_bound hwf.declsWf hw hv hb
  | ifThenElse s b child τ_i_0 other =>
      have he := source_refines_symbolic_or_conditional_eq hcf (by
        cases b with
        | false => exact .inr ⟨s, other, child.toBC, by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]⟩
        | true => exact .inr ⟨s, child.toBC, other, by simp only [Value.toBC, ↓reduceIte]⟩)
      rw [he]
      exact snapshot_source_bound hwf.declsWf hw hv hb
  | var a child => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | bot child τ => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | fnPtr f τs τ_fn =>
      cases τ_fn with
      | fnPtr | bot | var =>
          exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
      | lit | symbolic | ifThenElse | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
      | resBorrow | resLoan | box | adt | cons =>
          exact (hw.visibleFnPtr_foreign_absurd rfl).elim
  | box child =>
      simp only [Value.toBC] at hcf
      obtain ⟨new, rfl, hc⟩ := hcf.box_inv
      simp only [Value.sharedCore] at hmax
      obtain ⟨inner, he, hcurrent⟩ := hmax.box_source (by intros; simp)
        (by intros; simp) (by intros; simp)
      cases he
      have hcw : child.WellFormed D Δ bases.ctx (Ω.alphaAt bases.ctx pre) true := hw
      have hchild := (child.sharedCore_shared D Δ _ hcw).trans hwf.declsWf hcw hcurrent
      have hread : Read (.box child) [PathElem.deref] child := .derefBox rfl rfl (.base rfl rfl)
      have hbound := source_constructor_reflection_exact hwf hacyc hhid (hr.append hread)
        htable hchild hc
      rw [Env.alphaAt_append' hr] at hbound
      simp only [Value.alphaAt] at hbound
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .box rfl rfl hbound
  | mutBorrow ℓ a₀ α p₀ p child =>
      cases α with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
      | some a =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.mutBorrow_inv
          simp only [Value.sharedCore] at hmax
          obtain ⟨current, he, hcurrent⟩ := hmax.borrowCurrent hv.2.1
          simp only [BC.Value.borrowCurrent] at he
          cases Option.some.inj he
          have hchild := (child.sharedCore_shared D Δ _ hw.2.2.2.1).trans
            hwf.declsWf hw.2.2.2.1 hcurrent
          have hread : Read (.mutBorrow ℓ a₀ (some a) p₀ p child) [PathElem.deref] child :=
            .derefMutBorrow rfl rfl (.base rfl rfl)
          have hbound := source_constructor_reflection_exact hwf hacyc hhid (hr.append hread)
            htable hchild hc
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hbound.of_empty_alpha
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      cases α with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
      | some a => exact (hw.2.1.not_live hv.1).elim
  | shrBorrow ℓ a₀ initial α current =>
      cases α with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
      | some a =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.shrBorrow_inv
          simp only [Value.sharedCore] at hmax
          obtain ⟨a, inner, he, hα, hcurrent⟩ := hmax.shrBorrow_source (fun hd => hd.not_live hv.2.2.1)
            (by intros; simp) (by intros; simp) (by intros; simp)
          cases he
          simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
          exact .shrBorrow rfl rfl (.refl rfl) hcurrent
  | mutLoan vis ℓ a₀ a f ts =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
      | true => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            BC.LftVar.ofOpt_some])
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
      | true => exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | virtualMutLoan a₀ a child f ts =>
      exact keep (by simp only [Value.toBC, BC.Value.CurrentRefinementOpaque])
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      have hd : BC.LftDead bases.ctx α := hw.2.1
      have hα : BC.LftLiveOpt bases.ctx α := hv.1
      cases α with
      | some α => exact (hd.not_live hα).elim
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
  | deadShrBorrow α τ₀ τ =>
      have hd : BC.LftDead bases.ctx α := hw.1
      have hα : BC.LftLiveOpt bases.ctx α := hv.1
      cases α with
      | some α => exact (hd.not_live hα).elim
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      obtain ⟨β, rfl, hβ⟩ := LLBCA.LftLe.live_right_coe hw.2.1 b₀ rfl hv.2.2.1
      have hvis : vis = true := by
        cases vis with
        | true => rfl
        | false => exact ((hw.2.2.2.2.2.2.2.2.1 rfl).not_live hβ).elim
      subst vis
      cases res with
      | false => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some])
      | true =>
          cases α with
          | none => exact keep (by
              simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
                Option.pure_def, Option.bind_eq_bind, Option.bind_none, Option.bind_some])
          | some α =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.resLoan_some_inv
              simp only [Value.sharedCore] at hmax
              have hbn : ¬ BC.LftDead bases.ctx (some b₀) := fun hd => hd.not_live hv.2.2.1
              obtain ⟨hα, hβ, hp, hcurrent, hf⟩ :=
                hmax.live_reserved_current hD (α := some a₀) (β := some b₀) (β' := some β) hv.2.1
                    hbn
              have hchild := (child.sharedCore_shared D Δ _ hw.2.2.2.1).trans
                hwf.declsWf hw.2.2.2.1 hcurrent
              have hread : Read (.resLoan true ℓ a₀ (some α) p child true b₀ β f ts) [PathElem.loan] child :=
                .resLoan rfl rfl (.base rfl rfl)
              have hbound := source_constructor_reflection_exact hwf hacyc hhid (hr.append hread)
                htable hchild hc
              rw [Env.alphaAt_append' hr] at hbound
              simp only [Value.alphaAt] at hbound
              simp only [Value.cyclicSnapshot, Value.toBC]
              exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
                hbound.of_empty_alpha (.refl rfl)
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      cases res_b with
      | false => exact ((hw.2.2.2.1 rfl).not_live hv.2.1).elim
      | true =>
          cases β with
          | none => exact keep (by
              simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
                Option.pure_def, Option.bind_eq_bind, Option.bind_none])
          | some β =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.resBorrow_some_inv
              simp only [Value.sharedCore] at hmax
              obtain ⟨hα, hβ, hf, hcurrent⟩ :=
                hmax.resBorrow_components (α := some a₀) (β := some b₀) (α' := some a) hv.2.2.2.1
              simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
              exact .resBorrow (α' := some a) (β' := some β) rfl rfl (.refl rfl) (.refl rfl)
                (latestFuture_replicate_shared _
                  ((hb.rb (.base rfl rfl)).1.shared hwf.declsWf hw.2.2.2.2.2.2.2.1 bases.ctx)
                  hcurrent).of_empty_alpha
                (.refl rfl)
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      cases β with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_none])
      | some β =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.mutBorrow_inv
          simp only [Value.sharedCore] at hmax
          obtain ⟨current, he, hcurrent⟩ := hmax.borrowCurrent hv.2.1
          simp only [BC.Value.borrowCurrent] at he
          cases Option.some.inj he
          simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (latestFuture_replicate_shared _
              ((hb.crb (.base rfl rfl)).1.shared hwf.declsWf hw.2.2.2.2.2.2.1 bases.ctx)
                  hcurrent).of_empty_alpha
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      obtain ⟨hbw, hbase⟩ := hb [] vis ℓ Α_c α f ts (.base rfl rfl)
      have hfc : f.Closed := BC.Value.WellFormed.closed f hw.2.2.2.1
      have hbc := (hbase.closed_iff hwf.declsWf).mpr hfc
      have hbs := hbase.toSharedRec
      have hview := (hb.cmlView (.base rfl rfl)).1.shared hwf.declsWf hbw bases.ctx
      cases vis with
      | false =>
          simp only [Value.sharedCore] at hmax
          simpa only [Value.cyclicSnapshot, Value.toBC] using
            latestFuture_replicate_shared ts.length hview (BC.SubtypeM.transRule hbs hmax)
      | true =>
          cases α with
          | some α => exact keep (by
              simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
                Option.pure_def, Option.bind_eq_bind, Option.bind_some])
          | none =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.mutLoan_none_inv
              simp only [Value.sharedCore] at hmax
              have hn := BC.SubtypeM.transRule hmax
                (.mutLoanDeadLeft rfl rfl (by decide) .empty (.refl rfl))
              simp only [Value.cyclicSnapshot, Value.toBC]
              exact .mutLoan rfl rfl (.refl rfl)
                (latestFuture_replicate_shared _ hview (.transRule hbs hn))
  | fakeMutLoan α child =>
      cases α with
      | some α => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some])
      | none =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.mutLoan_none_inv
          simp only [Value.sharedCore] at hmax
          have hn := BC.SubtypeM.transRule hmax (.mutLoanDeadLeft rfl rfl (by decide) .empty (.refl
              rfl))
          have hcw : child.WellFormed D Δ bases.ctx (Ω.alphaAt bases.ctx pre) true := hw
          have hchild := (child.sharedCore_shared D Δ _ hcw).trans hwf.declsWf hcw hn
          have hread : Read (.fakeMutLoan none child) [PathElem.loan] child :=
            .fakeMutLoan rfl rfl (.base rfl rfl)
          have hbound := source_constructor_reflection_exact hwf hacyc hhid (hr.append hread)
            htable hchild hc
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .mutLoan rfl rfl (.refl rfl) hbound
  | shrLoan vis ℓ α child =>
      have hread : Read (.shrLoan vis ℓ α child) [PathElem.loan] child :=
        .shrLoan rfl rfl (.base rfl rfl)
      simp only [Value.sharedCore] at hmax
      cases vis with
      | false =>
          simp only [Value.toBC] at hcf
          have hchild := (child.sharedCore_shared D Δ _ hw.2).trans hwf.declsWf hw.2 hmax
          have hbound := source_constructor_reflection_exact hwf hacyc hhid (hr.append hread)
            htable hchild hcf
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          simpa only [Value.cyclicSnapshot, Value.toBC] using hbound
      | true =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.shrLoan_inv
          have hn := BC.SubtypeM.transRule hmax (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
          have hchild := (child.sharedCore_shared D Δ _ hw.2).trans hwf.declsWf hw.2 hn
          have hbound := source_constructor_reflection_exact hwf hacyc hhid (hr.append hread)
            htable hchild hc
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact BC.SubtypeM.shrLoan_shared hbound
  | activatedResLoan α p c β f child =>
      cases α with
      | some α => exact (hw.1.not_live hv.1).elim
      | none =>
          cases β with
          | some β => exact keep (by
              simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
                Option.pure_def, Option.bind_eq_bind, Option.bind_none,
                Option.bind_some])
          | none =>
              simp only [Value.toBC] at hcf
              obtain ⟨new, rfl, hc⟩ := hcf.resLoan_none_inv
              have htarget := hs.wellFormed hwf.declsWf hw
              simp only [Value.sharedCore] at hmax
              have hn := BC.SubtypeM.transRule hmax
                ((BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hηF)
              have hchild := (child.sharedCore_shared D Δ _ hw.2.2.1).trans hwf.declsWf hw.2.2.1 hn
              have hold : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC f :=
                .transRule (hw.2.2.2.toSharedRec)
                  (.mutLoanDeadLeft rfl rfl (by decide) .empty (.refl rfl))
              have hread : Read (.activatedResLoan none p c none f child) [PathElem.loan] child :=
                .activatedResLoan rfl rfl (.base rfl rfl)
              have hbound := Value.source_constructor_reflection hwf hacyc hhid (hr.append hread)
                hv.2.2.2.2.2 htable hold hchild hc
              rw [Env.alphaAt_append' hr] at hbound
              simp only [Value.alphaAt] at hbound
              have hcs := ((child.cyclicSnapshot_wellFormed true hwf.declsWf
                (hw.read_at hread).to_allowDead (hb.subread hread) (fun _ => rfl)).weak
                hwf.declsWf).toBCWF
              simp only [Value.alphaAt] at hcs
              simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone_none, ↓reduceIte]
              exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
                (.refl rfl)
                (.transRule ((htable.erase _ _ _).shared hwf.declsWf hcs _) hbound)
  | activatedResBorrow α p β f child =>
      cases β with
      | none => exact keep (by
          simp only [BC.Value.CurrentRefinementOpaque, Value.toBC,
            Option.pure_def, Option.bind_eq_bind,
            BC.LftVar.bind_free_eq_ofOpt, Option.bind_none])
      | some β =>
          simp only [Value.toBC] at hcf
          obtain ⟨new, rfl, hc⟩ := hcf.resBorrow_some_inv
          have htargetLive := (hcf.initial_supportRec hwf.declsWf
            (by simpa only [Value.toBC] using (hw.weak hwf.declsWf).toBCWF)).1 bases.ctx
            (toBC_allLive (hw.weak hwf.declsWf) hv (by simp only [Value.toBC]))
          have htyped := hw.2.2.toSharedRec
          have hhold := (hw.2.1.shared_toBC hwf.declsWf).trans hwf.declsWf hw.2.1 htyped
          simp only [Value.sharedCore] at hmax
          have hchildRB := (child.sharedCore_shared D Δ _ hw.2.1).trans hwf.declsWf hw.2.1 hmax
          have hlold : (BC.Value.mutBorrow (some β) f p).AllValidLifetimes bases.ctx :=
            (BC.Value.AllValidLifetimes.ofUnfoldStep
              ⟨BC.LftLiveOptV_free.mpr hv.2.1, hv.2.2.2.2, hv.2.2.2.1⟩)
          have hchild := SharedSubtypeVT.resBorrow_to_mutBorrow_of_live
            hwf.declsWf hw.2.1 hv.2.2.1 hhold hlold htargetLive hchildRB
          have hread : Read (.activatedResBorrow α p (some β) f child) [PathElem.loan] child :=
            .activatedResBorrow rfl rfl (.base rfl rfl)
          have hbound := Value.source_constructor_reflection hwf hacyc hhid (hr.append hread)
            hlold htable htyped hchild (.mutBorrow hc)
          rw [Env.alphaAt_append' hr] at hbound
          simp only [Value.alphaAt] at hbound
          obtain ⟨current, he, hcurrent⟩ := hbound.borrowCurrent hv.2.1
          have hcs := ((child.cyclicSnapshot_wellFormed true hwf.declsWf
            (hw.read_at hread).to_allowDead (hb.subread hread) (fun _ => rfl)).weak
            hwf.declsWf).toBCWF
          simp only [Value.alphaAt] at hcs
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
            ↓reduceIte, he, Option.map_some, Option.getD_some]
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (.transRule ((htable.erase _ _ _).shared hwf.declsWf
              (BC.Value.borrowCurrent_wellFormed hcs he) _).of_empty_alpha
                  hcurrent.of_empty_alpha) (.refl rfl)
  | tuple vs =>
      simp only [Value.toBC] at hcf
      obtain ⟨fields, rfl, hlen, hc⟩ := hcf.tuple_inv
      simp only [Value.sharedCore] at hmax
      obtain ⟨coreFields, he, hlenCore, hfields⟩ := hmax.tuple_source
        (by intros; simp) (by intros; simp) (by intros; simp)
      cases he
      have hn : vs.length = fields.length := by simpa only [List.length_map] using hlen
      simp only [Value.cyclicSnapshot, Value.toBC]
      refine .tuple rfl rfl (by simpa only [List.length_map, Values.cyclicSnapshot_length] using hn) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map, Values.cyclicSnapshot_length] using hi
      have hif : i < fields.length := by omega
      have hiκ : i < (vs.map (Value.sharedCore D)).length := by simp only [List.length_map]; omega
      have hcurrent : BC.SharedSubtype D Δ.toBC bases.ctx (vs[i].sharedCore D) fields[i] := by
        simpa only [List.getElem_map] using hfields i hiκ
      have hchild := (vs[i].sharedCore_shared D Δ _ (Values.WellFormed.get hw i hiv)).trans
        hwf.declsWf (Values.WellFormed.get hw i hiv) hcurrent
      have hcfchild : BC.SourceConstructorRefines D bases.ctx vs[i].toBC fields[i] := by
        have hh := hc i (by simpa only [List.length_map] using hiv) hif
        simp only [List.getElem_map] at hh
        exact hh
      have hread : Read (.tuple vs) [PathElem.field i] vs[i] :=
        .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
      have hbound := source_constructor_reflection_exact hwf hacyc hhid (hr.append hread)
        htable hchild hcfchild
      rw [Env.alphaAt_append' hr, Value.alphaAt_fieldTuple hiv] at hbound
      simp only [List.getElem_map]
      rw [Values.cyclicSnapshot_get bases true _ vs i hiv]
      exact hbound
  | adt T n cons as args vs ηs τ_h_0? =>
      have hcoreW := ((Value.adt T n cons as args vs ηs τ_h_0?).sharedCore_shared D Δ _ hw).wellFormed
        hwf.declsWf hw
      have hcoreCl := (hw.weak hwf.declsWf).sharedCore_closed
      have hcoreF := hw.sharedCore_wf hwf.declsWf
      cases cons with
      | true =>
          simp only [Value.sharedCore_adt_true] at hmax hcoreW hcoreCl hcoreF
          simp only [Value.toBC] at hcf
          obtain ⟨fields, rfl, hlen, hc⟩ := hcf.cons_inv
          obtain ⟨_, _, hargs, hfields⟩ := hmax.cons_components hwf.declsWf hcoreF
          have hn : vs.length = fields.length := by simpa only [List.length_map] using hlen
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_or, Bool.not_true, Bool.false_and,
            SnapTable.realizeFields_of_not bases _ (.inl rfl)]
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
            (by simpa only [List.length_map, Values.cyclicSnapshot_length] using hn) ?_
          intro i hi
          have hiv : i < vs.length := by simpa only [List.length_map, Values.cyclicSnapshot_length] using hi
          have hif : i < fields.length := by omega
          have hiκ : i < (vs.map (Value.sharedCore D)).length := by simp only [List.length_map]; omega
          have hcurrent : BC.SharedSubtype D Δ.toBC bases.ctx (vs[i].sharedCore D) fields[i] := by
            simpa only [List.get_eq_getElem, List.getElem_map] using hfields.get (i := i) hiκ hif
          have hchild := (vs[i].sharedCore_shared D Δ _ (Values.WellFormed.get hw.1 i hiv)).trans
            hwf.declsWf (Values.WellFormed.get hw.1 i hiv) hcurrent
          have hcfchild : BC.SourceConstructorRefines D bases.ctx vs[i].toBC fields[i] := by
            have hh := hc i (by simpa only [List.length_map] using hiv) hif
            simp only [List.getElem_map] at hh
            exact hh
          have hread : Read (.adt T n true as args vs ηs τ_h_0?) [PathElem.field i] vs[i] :=
            .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
          have hbound := source_constructor_reflection_exact hwf hacyc hhid (hr.append hread)
            htable hchild hcfchild
          rw [Env.alphaAt_append' hr, Value.alphaAt_fieldAdt hiv] at hbound
          simp only [List.getElem_map]
          rw [Values.cyclicSnapshot_get bases true _ vs i hiv]
          exact hbound
      | false =>
          cases as with
          | none =>
              obtain ⟨-, -, Td, hT, hshape, -⟩ := hw
              cases hshape.mpr rfl
          | some as =>
              simp only [Value.toBC, coeLft_eq_map] at hcf
              simp only [Value.toBC, coeLft_eq_map] at htov
              by_cases hηs : ηs = []
              · subst hηs
                simp only [Value.sharedCore_adt_nil] at hmax hcoreW hcoreCl hcoreF
                rcases hcf.adt_inv with he | ⟨c, fields, Td, he, hT, hidx, -, hlen, hc⟩
                · rw [he]
                  simpa only [Value.toBC, coeLft_eq_map] using snapshot_source_bound hwf.declsWf hw hv hb
                · subst η
                  obtain ⟨_, hn, hargs, hfields⟩ := hmax.cons_components hwf.declsWf hcoreF
                  subst c
                  simp only [map_toFree?_map_ofOpt] at hlen hc
                  have hsnap : ∀ i (hiv : i < vs.length),
                      (vs[i].cyclicSnapshot bases true (Ω.alphaAt bases.ctx pre)).toBC.WellFormed
                        D Δ.toBC := by
                    intro i hiv
                    have hread : Read (.adt T n false (some as) args vs [] τ_h_0?) [PathElem.field i]
                        vs[i] :=
                      .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
                    have h := ((vs[i].cyclicSnapshot_wellFormed true hD (hw.read_at hread).to_allowDead
                      (hb.subread hread) (fun _ => rfl)).weak hD).toBCWF
                    rwa [Value.alphaAt_fieldAdt hiv] at h
                  obtain ⟨hvalues, -, Td', hT', -, -, -, -, -, -, hlenf, -, htyped, -, -⟩ := hw
                  cases hT.unique hT'
                  have hlenV := length_eq_fieldTypes hlenf as args []
                  have hn : vs.length = fields.length := hlenV.trans hlen
                  simp only [Value.cyclicSnapshot, Value.toBC, Bool.false_or, Bool.not_false,
                    List.isEmpty_nil, Bool.not_true, Bool.and_true, ↓reduceIte]
                  refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
                    (by simpa only [List.length_map, SnapTable.realizeFields_length,
                      Values.cyclicSnapshot_length] using hn) ?_
                  intro i hi
                  have hiv : i < vs.length := by simpa only [List.length_map,
                    SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
                  have hib : i < (Td.fieldTypes n as args []).length := by omega
                  have hif : i < fields.length := by omega
                  have hiκ : i < (vs.map (Value.sharedCore D)).length := by
                    simp only [List.length_map]; omega
                  have hcurrent : BC.SharedSubtype D Δ.toBC bases.ctx (vs[i].sharedCore D)
                      fields[i] := by
                    simpa only [List.get_eq_getElem, List.getElem_map] using
                      hfields.get (i := i) hiκ hif
                  have hchild := (vs[i].sharedCore_shared D Δ _
                    (Values.WellFormed.get hvalues i hiv)).trans
                    hwf.declsWf (Values.WellFormed.get hvalues i hiv) hcurrent
                  have hold := (htyped as ⟨rfl, rfl⟩ i hiv hib).toSharedRec
                  have htov' := BC.Value.AllValidLifetimes_adt.mp htov
                  have hlfield := BC.TypeDecl.fieldTypes_allLive hwf.declsWf hT
                    (fun α hα => BC.LftLiveOptV_ofOpt.mp (htov'.1 _ (List.mem_map_of_mem hα)))
                    htov'.2 _ (fun _ h => absurd h List.not_mem_nil) (List.getElem_mem hib)
                  have hread : Read (.adt T n false (some as) args vs [] τ_h_0?) [PathElem.field i]
                      vs[i] :=
                    .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)
                  have hbound := Value.source_constructor_reflection hwf hacyc hhid (hr.append hread)
                    hlfield htable hold hchild (hc i hib hif)
                  rw [Env.alphaAt_append' hr, Value.alphaAt_fieldAdt hiv] at hbound
                  have hreal := bases.realizeAt_realized true (Ω.alphaAt bases.ctx pre) T n false
                    (some as) args i (vs[i].cyclicSnapshot bases true (Ω.alphaAt bases.ctx pre))
                  rw [hb.decls] at hreal
                  rw [List.getElem_map, SnapTable.realizeFields_getElem,
                    Values.cyclicSnapshot_get bases true _ vs i hiv]
                  exact .transRule (hreal.toBC_shared Δ.toBC hD (hsnap i hiv) bases.ctx) hbound
              · /- A folded value with a non-empty hidden list is only viewed through its
                   header: the source refinement keeps the folded image. -/
                rcases hcf.adt_inv with he | ⟨c, fields, Td, he, -, -, -, -, -⟩
                · rw [he]
                  simpa only [Value.toBC, coeLft_eq_map] using snapshot_source_bound hwf.declsWf hw hv hb
                · subst η
                  exact absurd (SharedSubtypeVT.adt_cons_hidden_nil hw hs) hηs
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
