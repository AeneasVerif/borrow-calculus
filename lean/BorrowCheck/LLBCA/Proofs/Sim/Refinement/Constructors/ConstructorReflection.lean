module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ObservationImage
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialProjectionStable
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialBorrowObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The constructor image of an actual ADT is below its old image. This is a
    type bound only, not permission to expose it by an operational step. -/
private theorem toFree?_some_free (a : Lifetime) :
    BC.LftVar.toFree? (some (.free a)) = some a := rfl

@[simp] private theorem map_toFree?_map_ofOpt (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = αs := by
  simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']

theorem Value.adt_constructor_image_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {values : List Value}
    (hη : ηs = [])
    (hw : (Value.adt T n cons αs τs values ηs ζ φ).WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ
      (.cons T n τs (values.map Value.toBC))
      (Value.adt T n cons αs τs values ηs ζ φ).toBC := by
  subst hη
  cases ζ with
  | some β =>
      obtain ⟨T_d, -, -, -, -, -, hc, hnc, -⟩ := hw
      cases cons with
      | true => cases (hc rfl).2.1
      | false => exact ((hnc rfl).2.2 (Option.some_ne_none β) rfl).elim
  | none =>
  cases cons with
  | true => simp only [Value.toBC]; exact .refl
  | false =>
      obtain ⟨T_d, hT, hshape, hαs, hτs, hc, -, hnc, hlen, -, htyped, -, -⟩ := hw
      have hex : T_d.ctorExists n = [] := List.length_eq_zero_iff.mp (hnc rfl).1.symm
      cases αs with
      | none => cases hshape.mpr rfl
      | some αs =>
          obtain ⟨αs, θ₀⟩ := αs
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
            List.map_nil] at hlen htyped
          simp only [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hlen htyped
          simp only [Value.toBC, coeLft_eq_map]
          refine .consAdtOld rfl rfl hT
            (by simpa using (hαs _ _ rfl).1) rfl
            (fun j hj => .refl) hc rfl
            (by simpa using hlen) ?_ hτs hex
          intro i hi
          have hiv : i < values.length := by simpa using hi
          simpa only [List.getElem_map, BC.LftCtx.killOpt] using
            BC.Subtype.toSharedRec (htyped trivial i hiv (by omega))

/-- The constructor image of a set of variants is below its image (it adds its
    other variants, `Subtype-Cons-Variants` then `Subtype-Variants`). -/
theorem Value.variants_constructor_image_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {T : String} {n : Nat} {τs : List BC.Ty}
    {values : List Value} {V : List (Option (List BC.Ty))}
    (hw : (Value.variants T n τs values V).WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ
      (.cons T n τs (values.map Value.toBC))
      (Value.variants T n τs values V).toBC := by
  obtain ⟨-, ⟨T_d, hT, hn, hbcV, -⟩, -⟩ := hw
  simp only [Value.toBC]
  exact BC.SubtypeM.cons_to_variants_set hbcV hT hn

/-- A latest future through a replicated suffix of a view below the base is below
    every shared supertype of the base. -/
theorem latestFuture_replicate_shared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {b r η : BC.Ty} (n : Nat) (hr : BC.SharedSubtype D Δ Γ r b)
    (hb : BC.SharedSubtype D Δ Γ b η) :
    BC.SharedSubtype D Δ Γ (latestFuture b (List.replicate n r)) η := by
  cases n with
  | zero => exact hb
  | succ n =>
      simp only [List.replicate_succ, latestFuture, latestFuture_repeat_eq]
      exact BC.SubtypeM.trans hr hb

/-- A dead-current CML's snapshot image recovers any supported future view.
    The base bound and the OLD ordinary chain are used explicitly. -/
theorem Value.cyclicSnapshot_cml_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
    {τ_f τ_view η : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).SnapshotBounds D Δ Γ Α bases)
    (hd : BC.LftDead Γ α) (hm : τ_view ∈ τ_f :: τs)
    (hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) η) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).cyclicSnapshot bases true A).toBC η := by
  obtain ⟨hbw, hbase⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
  have hmember := hw.2.2.1.mem_subtype hm
  have hbase' : BC.Subtype D Δ.toBC Γ Α (bases ℓ) τ_f :=
    hbase.mono_alpha (Finset.empty_subset Α)
  have hview := (hbase'.trans hmember).toSharedRec
  have hloan : BC.SharedSubtype D Δ.toBC Γ (bases ℓ) (.mutLoan β τ_view) :=
    .sharedMutLoanRightOld rfl rfl rfl (hview.mono (BC.Ctx.Le.kill_self Γ β))
  have hresult := latestFuture_replicate_shared τs.length
    ((hb.cmlView (.base rfl rfl)).1.shared hD hbw Γ) (BC.SubtypeM.trans hloan hs)
  cases vis with
  | false =>
      simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
  | true =>
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .mutLoanDeadLeftOld rfl rfl (by decide) hd hresult

private theorem Value.cyclicSnapshot_cml_observed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
    {τ_f τ_view τ₀ η : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).SnapshotBounds D Δ Γ Α bases)
    (ho : τ₀.ObservationHead) (hl : τ₀.ValidLifetimes Γ) (hlc : τ₀.Closed)
    (himage : BC.SharedSubtype D Δ.toBC Γ
      (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC τ₀)
    (hm : τ_view ∈ τ_f :: τs)
    (hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) η) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).cyclicSnapshot bases true A).toBC η := by
  have hd : BC.LftDead Γ α := by
    cases vis with
    | false => exact hw.1 rfl
    | true =>
        simp only [Value.toBC] at himage
        have h := himage.observation_source ho hl hlc
        simpa only [BC.LftVar.toFree?_monadLift] using h
  exact Value.cyclicSnapshot_cml_shared hD hw hb hd hm hs

/-- Local copy of the pre-open-binders `SharedSubtypeVT.pendingBorrow_initial_current`
    (removed upstream). -/
private theorem SharedSubtypeVT.pendingBorrow_initial_currentSim
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ γ : Lifetime} {β : Option Lifetime}
    {reservation : Option Lifetime}
    {p f₀ f promise future : BC.Ty} {ts : List BC.Ty}
    (hw : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ Γ Α allow)
    (hv : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).AllValidLifetimes Γ)
    (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeVT D Δ Γ (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f)
      (.resBorrow reservation promise (some γ) future)) :
    BC.SharedSubtype D Δ.toBC Γ p promise := by
  cases h with
  | resBorrow he hα hβ hm hf hs =>
      cases he
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec
      exact BC.SubtypeM.trans hp (hs.resBorrow_components hγ).2.2.2
  | resBorrowRight he hi =>
      injection he with h₁ h₂ h₃ h₄
      rw [BC.LftVar.some_free_eq_monadLift] at h₃
      subst h₂ h₃ h₄
      exact (hi.pendingBorrow_not_live_mutBorrow hv hγ).elim
  | lit he | var he | mutBorrow he | cyclicMutBorrow he | pinnedMutBorrow he | folded he
  | deadMutBorrow he
  | shrBorrow he | deadShrBorrow he
  | mutLoan he | virtualMutLoan he | cyclicMutLoan he | fakeMutLoan he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | cyclicResBorrow he
  | activatedResBorrow he | activatedResBorrowSkip he
  | resLoan he | cyclicResLoan he | activatedResLoan he | activatedResLoanSkip he
  | resLoanDeadRight he | box he | tuple he | botBot he | botEnter he | bot he
  | shrLoanLeft he | mutLoanRight he | shrLoanRight he
  | adt he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | fnPtr he
  | deadMutBorrowEnter he | deadShrBorrowEnter he | shrBorrowDeadRight he
  | mutBorrowDeadRight he | variants he | consVariants he | variantsAdt he
  | variantsCons he => cases he

/-- Local copy of the pre-open-binders `SharedSubtypeVT.cyclicBorrow_live_current`
    (removed upstream). -/
private theorem SharedSubtypeVT.cyclicBorrow_live_currentSim
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ γ : Lifetime} {β : Option Lifetime}
    {p f₀ f promise current : BC.Ty} {ts : List BC.Ty}
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ Γ Α allow)
    (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeVT D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
      (.mutBorrow (some γ) promise current)) :
    BC.SharedSubtype D Δ.toBC Γ p current := by
  cases h with
  | mutBorrowDeadRight ht hd hc =>
      injection ht with h₁
      rw [BC.LftVar.some_free_eq_monadLift] at h₁
      subst h₁
      exact (hd.not_live hγ).elim
  | cyclicResBorrow he ht hβ hm hf hs =>
      cases he
      injection ht with h₁ h₂ h₃
      rw [BC.LftVar.some_free_eq_monadLift] at h₁
      subst h₁ h₂ h₃
      exact BC.SubtypeM.trans ((hw.2.2.2.2.1.mem_subtype hm).toSharedRec) hs
  | lit he | var he | mutBorrow he | cyclicMutBorrow he | pinnedMutBorrow he | folded he
  | deadMutBorrow he
  | shrBorrow he | deadShrBorrow he
  | mutLoan he | virtualMutLoan he | cyclicMutLoan he | fakeMutLoan he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he
  | activatedResBorrow he | activatedResBorrowSkip he | resBorrowRight he
  | resLoan he | cyclicResLoan he | activatedResLoan he | activatedResLoanSkip he
  | resLoanDeadRight he | box he | tuple he | botBot he | botEnter he | bot he
  | shrLoanLeft he | mutLoanRight he | shrLoanRight he
  | adt he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | fnPtr he
  | deadMutBorrowEnter he | deadShrBorrowEnter he | shrBorrowDeadRight he | variants he
      | consVariants he | variantsAdt he
  | variantsCons he => cases he

private theorem SharedReservedRoot.not_observation
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {observe : Bool} {observer : Option Lifetime} {current τ : BC.Ty}
    (hr : SharedReservedRoot D Δ Γ observe observer current τ)
    (ho : τ.ObservationHead) (hl : τ.ValidLifetimes Γ) (hlc : τ.Closed) : False := by
  cases τ with
  | symbolic | ifThenElse => cases ho
  | box | tuple | adt | variants | cons =>
      simp only [SharedReservedRoot] at hr
  | mutBorrow α p c | shrBorrow α c =>
      cases α with
      | none => cases ho
      | some α =>
          exact BC.LftValidV.not_dead_toFree hl.unfoldStep.1
            (BC.LftVar.toFree?_ne_none_of_closed hlc.1) hr
  | lit | var | mutLoan | shrLoan | resLoan | resBorrow | bot | fnPtr => cases ho

private theorem Value.cyclicSnapshot_arb_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise old current : BC.Ty} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y))
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.mutBorrow (some γ) promise old))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some γ) promise current))
    (hγ : ¬ BC.LftDead Γ (some γ)) (hD : D.WellFormed)
    (hcw : (child.cyclicSnapshot bases true A).toBC.WellFormed D Δ.toBC) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.activatedResBorrow α p β f child).cyclicSnapshot bases true A).toBC
      (.mutBorrow (some γ) promise current) := by
  simp only [Value.toBC] at hsource
  obtain ⟨hα, hβ, hp, hc⟩ := hsource.resBorrow_viewVar hγ
  obtain ⟨c, hcurrent, hbelow⟩ := hchild.borrowCurrentVar hγ
  cases β with
  | none => exact (hγ ((BC.LftDead.emptyDead rfl).leDead hβ)).elim
  | some β =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
        ↓reduceIte, hcurrent, Option.map_some, Option.getD_some]
      exact BC.SubtypeM.trans (.resBorrowActivate rfl rfl (by decide) hα)
        (.mutBorrow rfl rfl hβ hp (BC.SubtypeM.trans ((herase _ _ _).shared hD
          (BC.Ty.borrowCurrent_wellFormed hcw hcurrent) Γ).of_empty_alpha hbelow.of_empty_alpha))

private theorem Value.cyclicSnapshot_arb_reserved
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime}
    {reservation : Option Lifetime} {observer : Lifetime} {p f old future current : BC.Ty} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y))
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.resBorrow reservation old (some observer) future))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some observer) future current))
    (hl : BC.LftLive Γ observer) (hD : D.WellFormed)
    (hcw : (child.cyclicSnapshot bases true A).toBC.WellFormed D Δ.toBC) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.activatedResBorrow α p β f child).cyclicSnapshot bases true A).toBC
      (.resBorrow reservation current (some observer) future) := by
  simp only [Value.toBC] at hsource
  obtain ⟨hα, hβ, hf, hp⟩ := hsource.resBorrow_components hl
  obtain ⟨c, hc, hcurrent⟩ := hchild.borrowCurrent hl
  cases β with
  | none => exact (((BC.LftDead.emptyDead rfl).leDead hβ).not_live hl).elim
  | some β =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
        ↓reduceIte, hc, Option.map_some, Option.getD_some]
      exact .resBorrow rfl rfl hα hβ
        (BC.SubtypeM.trans ((herase _ _ _).shared hD (BC.Ty.borrowCurrent_wellFormed hcw hc)
            Γ).of_empty_alpha
          hcurrent.of_empty_alpha) hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Reflect a supported constructor-only refinement into the retained snapshot
    image. The OLD image bound controls current lifetimes and own header
    arguments; shared support alone would not suffice. -/
theorem Value.cyclicSnapshot_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {v : Value} {τ₀ η : BC.Ty}
    (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (hl : τ₀.ValidLifetimes Γ) (hlc : τ₀.Closed) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (himage : BC.SharedSubtype D Δ.toBC Γ v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ v η) (hcf : BC.ConstructorRefines D τ₀ η) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true Α).toBC η := by
  have hctx := hb.ctx
  subst hctx
  classical
  have hvcl : v.toBC.Closed := (hw.weak hD).toBC_closed
  have hvF : v.toBC.WellFormed D Δ.toBC := (hw.weak hD).toBCWF
  have hτ₀F : τ₀.WellFormed D Δ.toBC := himage.wf_fwd hD hvF
  have hηF : η.WellFormed D Δ.toBC := hs.wellFormedWF hD hw
  by_cases heq : η = τ₀
  · subst η
    have hsw := v.cyclicSnapshot_wellFormed true hD hw.to_allowDead hb (fun _ => rfl)
    have hsr := v.cyclicSnapshot_repr true hD hw hb
    exact BC.SubtypeM.trans (hsr.toBC_sharedSubtype hD hw hsw) himage
  · have transparent {e : PathElem} {child : Value}
        (ho : τ₀.ObservationHead) (hr : v.preparationChild = some (e, child))
        (hc : SharedSubtypeVT D Δ bases.ctx child η) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      have hread := Value.preparationChild_read hr
      have hsize := Value.preparationChild_size hr
      have hcw := hw.read_at hread
      obtain ⟨hci, hparent⟩ :=
        Value.preparationChild_image hw hv ho hl hlc hr himage
      exact hparent η
        (Value.cyclicSnapshot_constructor_reflection hD hcw (hv.read hread) hl hlc
          (hb.subread hread) hci hc hcf)
    have reflect_arl {α β : Option Lifetime} {p c f : BC.Ty} {child : Value}
        (he : v = .activatedResLoan α p c β f child)
        (ho : τ₀.ObservationHead) (hc : SharedSubtypeVT D Δ bases.ctx child η) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      subst v
      simp only [Value.toBC] at himage
      cases β with
      | some β =>
          exact ((SharedReservedRoot.resLoan (fun hd => hd.not_live (BC.LftValid_some.mp (hv.2.1))) himage).not_observation ho hl hlc).elim
      | none =>
          have hhead := hw.2.1
          rw [BC.Ty.WellFormed.resLoan_iff] at hhead
          have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC τ₀ :=
            BC.SubtypeM.trans (hw.2.2.2.toSharedRec)
              (BC.SubtypeM.trans (.resLoanDeadRight rfl rfl (by decide) hw.1 hhead.1
                (hhead.1.symm.trans hhead.2.1)) himage)
          have hread : Read (.activatedResLoan α p c none f child) [.loan] child :=
            .activatedResLoan rfl rfl (.base rfl rfl)
          have hchild := Value.cyclicSnapshot_constructor_reflection hD hw.2.2.1 hv.2.2.1
            hl hlc (hb.subread hread) hi hc hcf
          have hw' := Value.cyclicSnapshot_wellFormed
            (.activatedResLoan α p c none f child) true hD hw.to_allowDead hb (fun _ => rfl)
          rw [Value.cyclicSnapshot] at hw'
          have hhead' := hw'.2.1
          simp only [Bool.true_and, Option.isNone, ↓reduceIte] at hhead'
          rw [BC.Ty.WellFormed.resLoan_iff] at hhead'
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone, ↓reduceIte]
          exact BC.SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl hw.1 hhead'.1
            (hhead'.1.symm.trans hhead'.2.1)) (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl)
              (BC.SubtypeM.trans ((hb.erase _ _ _).shared hD (hw'.2.2.1.weak hD).toBCWF _) hchild))
    have reflect_cons {T : String} {n : Nat}
        {τs olds news : List BC.Ty}
        (hη : η = .cons T n τs news)
        (ho : τ₀.ObservationHead)
        (hlold : BC.Tys.ValidLifetimes bases.ctx olds)
        (hlcold : ∀ i (hi : i < olds.length), olds[i].Closed)
        (hlen : olds.length = news.length)
        (hfields : ∀ i (hi : i < news.length) (hi' : i < olds.length),
          BC.ConstructorRefines D olds[i] news[i])
        (hbound : ∀ {αv : Option AdtHeader} {τv : List BC.Ty}
          {values : List Value} {cons : Bool} {ζ φ},
          v = .adt T n cons αv τv values [] ζ φ →
          BC.SharedSubtype D Δ.toBC bases.ctx (.cons T n τv (values.map Value.toBC))
            (.cons T n τs olds))
        (hboundV : ∀ {τv : List BC.Ty} {values : List Value} {V : List (Option (List BC.Ty))},
          v = .variants T n τv values V →
          BC.SharedSubtype D Δ.toBC bases.ctx (.cons T n τv (values.map Value.toBC))
            (.cons T n τs olds)) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      subst η
      cases hs with
      | pinnedMutBorrow he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | folded he hne hfs =>
          subst v
          exact (hw.foldedHidden.not_cons hne hfs).elim
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight
      | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | cons he ht hlenτ hh hlenV hcomponents =>
          subst v
          cases ht
          rename_i flag αv τv values φ
          have hci := Value.adt_constructor_image_shared rfl hw
          have hciw := hci.wf_bwd hD hvF
          have hcicl := (hci.closed_iff hD).mpr hvcl
          have hold := hbound rfl
          have holdlive : (BC.Ty.cons T n τs olds).ValidLifetimes bases.ctx :=
            BC.Ty.ValidLifetimes.ofUnfoldStep hlold
          obtain ⟨hname, hindex, hlenArgs, hhead, hlenOld, holdfields⟩ :=
            hold.structural_componentsRec hD hciw hcicl holdlive
          simp only [Value.cyclicSnapshot, List.isEmpty_nil, Bool.true_or, Bool.and_true,
            Bool.or_true, Value.toBC]
          refine .cons rfl rfl hlenArgs hhead
            (by simp only [List.length_map, SnapTable.realizeFields_length,
              Values.cyclicSnapshot_length, hlenV]) ?_
          intro i hi
          have hiValue : i < values.length := by simpa only [List.length_map,
            SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
          have hiNew : i < news.length := by omega
          have hiOld : i < olds.length := by omega
          have hread : Read (.adt T n flag αv τv values [] none φ) [.field i] values[i] :=
            .fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : BC.SharedSubtype D Δ.toBC bases.ctx values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD
            (hw.read_at hread) (hv.read hread)
            (BC.Tys.ValidLifetimes.getElem hlold i hiOld) (hlcold i hiOld)
            (hb.subread hread) himg (hcomponents i hiValue) (hfields i hiNew hiOld)
          have hsW := ((values[i].cyclicSnapshot_wellFormed true hD (hw.read_at hread).to_allowDead
            (hb.subread hread) (fun _ => rfl)).weak hD).toBCWF
          rw [Value.alphaAt_fieldAdt hiValue] at hresult hsW
          have hreal := bases.realizeAt_realized true Α T n flag αv τv i
            (values[i].cyclicSnapshot bases true Α)
          rw [hb.decls] at hreal
          rw [List.getElem_map, SnapTable.realizeFields_getElem,
            Values.cyclicSnapshot_get bases true Α values i hiValue]
          exact BC.SubtypeM.trans (hreal.toBC_shared Δ.toBC hD hsW bases.ctx) hresult
      | virtualMutLoanSkip he hc | deadMutBorrowEnter he hc | deadShrBorrowEnter he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl hlc himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | variantsCons he ht hlenτ hh hlenV hcomponents =>
          subst v
          cases ht
          rename_i τv V values
          have hci := Value.variants_constructor_image_shared hw
          have hciw := hci.wf_bwd hD hvF
          have hcicl := (hci.closed_iff hD).mpr hvcl
          have hold := hboundV rfl
          have holdlive : (BC.Ty.cons T n τs olds).ValidLifetimes bases.ctx :=
            BC.Ty.ValidLifetimes.ofUnfoldStep hlold
          obtain ⟨hname, hindex, hlenArgs, hhead, hlenOld, holdfields⟩ :=
            hold.structural_componentsRec hD hciw hcicl holdlive
          simp only [Value.cyclicSnapshot, ↓reduceIte, Value.toBC]
          refine .cons rfl rfl hlenArgs hhead
            (by simp only [List.length_map, Values.cyclicSnapshot_length, hlenV]) ?_
          intro i hi
          have hiValue : i < values.length := by
            simpa only [List.length_map, Values.cyclicSnapshot_length] using hi
          have hiNew : i < news.length := by omega
          have hiOld : i < olds.length := by omega
          have hread : Read (.variants T n τv values V) [.field i] values[i] :=
            .fieldVariants rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : BC.SharedSubtype D Δ.toBC bases.ctx values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD
            (hw.read_at hread) (hv.read hread)
            (BC.Tys.ValidLifetimes.getElem hlold i hiOld) (hlcold i hiOld)
            (hb.subread hread) himg (hcomponents i hiValue) (hfields i hiNew hiOld)
          rw [Value.alphaAt_fieldVariants hiValue] at hresult
          rw [List.getElem_map, Values.cyclicSnapshot_get bases true Α values i hiValue]
          exact hresult
      | lit he ht => cases ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | variants | consVariants
      | variantsAdt | bot
      | mutLoanRight | shrLoanRight
      | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    unfold BC.ConstructorRefines at hcf
    split at hcf
    case h_1 =>
      rename_i old new
      have ho : (BC.Ty.box old).ObservationHead := trivial
      cases hs with
      | pinnedMutBorrow he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | folded he hne hfs =>
          subst v
          obtain ⟨αs₀, τs₀, rfl⟩ := hw.pinnedHeader_adt
          exact absurd hfs.toShape (by simp [BC.Ty.shape])
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight
      | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | box he ht hc =>
          subst v
          cases ht
          rename_i child
          have hread : Read (.box child) [.deref] child :=
            .derefBox rfl rfl (.base rfl rfl)
          simp only [Value.toBC] at himage
          have hbcwf := hvF
          simp only [Value.toBC] at hbcwf hvcl
          have hchild := himage.structural_componentsRec hD hbcwf hvcl hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .box rfl rfl
            (Value.cyclicSnapshot_constructor_reflection (v := child) (τ₀ := old) (η := new)
              hD hw hv hl.unfoldStep hlc
              (hb.subread hread) hchild hc hcf)
      | virtualMutLoanSkip he hc | deadMutBorrowEnter he hc | deadShrBorrowEnter he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl hlc himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | lit he ht => cases ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | variants | consVariants | variantsAdt
          | variantsCons | cons | bot
      | mutLoanRight | shrLoanRight
      | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_2 =>
      obtain ⟨rfl, rfl, hcf⟩ := hcf
      rename_i old α promise new
      obtain ⟨α, rfl⟩ := BC.LftVar.free_of_LC_nil hlc.1
      have ho : (BC.Ty.mutBorrow (some α) promise old).ObservationHead := trivial
      have hcfWhole : BC.ConstructorRefines D (.mutBorrow (some α) promise old)
          (.mutBorrow (some α) promise new) := by
        simp only [BC.ConstructorRefines]
        exact ⟨trivial, trivial, hcf⟩
      cases hs with
      | pinnedMutBorrow he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | folded he hne hfs =>
          subst v
          obtain ⟨αs₀, τs₀, rfl⟩ := hw.pinnedHeader_adt
          exact absurd hfs.toShape (by simp [BC.Ty.shape])
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have himage' := himage
          simp only [Value.toBC] at himage'
          have hi := BC.SubtypeM.trans (hw.2.2.toSharedRec)
            (BC.SubtypeM.trans (.resBorrowRight rfl rfl) himage')
          have hchild := Value.cyclicSnapshot_constructor_reflection hD hw.2.1 hv.2.2.1
            hl hlc (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl))) hi hc hcfWhole
          exact Value.cyclicSnapshot_arb_shared hb.erase himage hchild
            (BC.LftValid.not_dead (BC.LftValid_some.mpr ((BC.LftValidV_free.mp hl.unfoldStep.1)))) hD
            ((Value.cyclicSnapshot_wellFormed _ true hD hw.2.1.to_allowDead
              (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
              (fun _ => rfl)).weak hD).toBCWF
      | cyclicResBorrow he ht hge hm hf hc =>
          subst v
          injection ht with h₁ h₂ h₃
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁ h₂ h₃
          have hbcwf := hvF
          simp only [Value.toBC] at himage hbcwf hvcl
          have hcurrent := (himage.structural_componentsRec hD hbcwf hvcl hl).1
          have hpromise := himage.mutBorrow_promise (BC.LftValid.not_dead (BC.LftValid_some.mpr ((BC.LftValidV_free.mp hl.unfoldStep.1))))
          have hbase := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec
          simp only [Value.cyclicSnapshot, ↓reduceIte, Value.toBC]
          exact .mutBorrow (β := some α) rfl rfl (by simpa only [BC.LftVar.toFree?_monadLift, toFree?_some_free] using hcurrent) hpromise
            (latestFuture_replicate_shared _
              ((hb.crb (.base rfl rfl)).1.shared hD hw.2.2.2.2.2.2.1 bases.ctx)
              (BC.SubtypeM.trans hbase hc)).of_empty_alpha
      | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | mutBorrow he ht hge hp hc =>
          subst v
          injection ht with h₁ h₂ h₃
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁ h₂ h₃
          rename_i ℓ α₀ current promisePin promiseValue child
          have hread : Read (.mutBorrow ℓ α₀ current promisePin promiseValue child) [.deref] child :=
            .derefMutBorrow rfl rfl (.base rfl rfl)
          simp only [Value.toBC] at himage
          have hbcwf := hvF
          simp only [Value.toBC] at hbcwf hvcl
          have hparts := himage.structural_componentsRec hD hbcwf hvcl hl
          have hpromise := himage.mutBorrow_promise (BC.LftValid.not_dead (BC.LftValid_some.mpr ((BC.LftValidV_free.mp hl.unfoldStep.1))))
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .mutBorrow (β := some α) rfl rfl (by simpa only [BC.LftVar.toFree?_monadLift, toFree?_some_free] using hparts.1) hpromise
            (Value.cyclicSnapshot_constructor_reflection hD hw.2.2.2.1 hv.2.2.2.2
              hl.unfoldStep.2.2 hlc.2.2 (hb.subread hread) hparts.2.2 hc hcf).of_empty_alpha
      | virtualMutLoanSkip he hc | deadMutBorrowEnter he hc | deadShrBorrowEnter he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl hlc himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc
      | cyclicMutBorrow he ht hge hp hc | deadMutBorrow he ht hge hp hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | lit he ht => cases ht
      | mutBorrowDeadRight ht hd hc =>
          injection ht with h₁
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁
          exact (hd.not_live (BC.LftValidV_free.mp hl.unfoldStep.1)).elim
      | var | tuple | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box
      | botBot | adt | variants | consVariants | variantsAdt | variantsCons | cons | bot
          | mutLoanRight | shrLoanRight
      | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_3 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      obtain ⟨α, rfl⟩ := BC.LftVar.free_of_LC_nil hlc.1
      have ho : (BC.Ty.shrBorrow (some α) old).ObservationHead := trivial
      cases hs with
      | pinnedMutBorrow he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | folded he hne hfs =>
          subst v
          obtain ⟨αs₀, τs₀, rfl⟩ := hw.pinnedHeader_adt
          exact absurd hfs.toShape (by simp [BC.Ty.shape])
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight
      | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | shrBorrow he ht hge hc =>
          subst v
          injection ht with h₁ h₂
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁ h₂
          simp only [Value.toBC] at himage
          have hbcwf := hvF
          simp only [Value.toBC] at hbcwf hvcl
          obtain ⟨hcurrent, hchild⟩ := himage.structural_componentsRec hD hbcwf hvcl hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .shrBorrow (β := some α) rfl rfl
            (by simpa only [BC.LftVar.toFree?_monadLift, toFree?_some_free] using hcurrent) hc
      | virtualMutLoanSkip he hc | deadMutBorrowEnter he hc | deadShrBorrowEnter he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl hlc himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc | deadShrBorrow he ht hge hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | lit he ht => cases ht
      | shrBorrowDeadRight ht hd hc =>
          injection ht with h₁
          rw [BC.LftVar.some_free_eq_monadLift] at h₁
          subst h₁
          exact (hd.not_live (BC.LftValidV_free.mp hl.unfoldStep.1)).elim
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | fakeMutLoan | shrLoan
      | box | botBot | adt | variants | consVariants | variantsAdt | variantsCons | cons | bot
          | mutLoanRight | shrLoanRight
      | mutBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_4 =>
      rename_i old new
      have hi := BC.SubtypeM.trans himage
        (BC.SubtypeM.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) .refl)
      have hv' := SharedSubtypeVT.trans hD hw hs
        (BC.SubtypeM.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) .refl)
      have hr := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.unfoldStep.2 hlc.2 hb hi hv' hcf
      exact .sharedMutLoanRightOld (α := none) rfl rfl rfl (hr.mono (BC.Ctx.Le.kill_self bases.ctx
          none))
    case h_5 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      have hi := BC.SubtypeM.trans himage
        (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
      have hv' := SharedSubtypeVT.trans hD hw hs
        (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
      have hr := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.unfoldStep.2 hlc.2 hb hi hv' hcf
      exact .shrLoanRightOld rfl rfl hr.of_empty_alpha
    case h_6 =>
      obtain ⟨hlen, hcf⟩ := hcf
      rename_i olds news
      have ho : (BC.Ty.tuple olds).ObservationHead := trivial
      cases hs with
      | pinnedMutBorrow he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | folded he hne hfs =>
          subst v
          obtain ⟨αs₀, τs₀, rfl⟩ := hw.pinnedHeader_adt
          exact absurd hfs.toShape (by simp [BC.Ty.shape])
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight
      | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | tuple he ht hlenV hcomponents =>
          subst v
          cases ht
          rename_i values
          simp only [Value.toBC] at himage
          have hbcwf := hvF
          simp only [Value.toBC] at hbcwf hvcl
          obtain ⟨hlenOld, holdfields⟩ := himage.structural_componentsRec hD hbcwf hvcl hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          refine .tuple rfl rfl (by simp [Values.cyclicSnapshot_length, hlenV]) ?_
          intro i hi
          have hiValue : i < values.length := by simpa only
            [List.length_map, Values.cyclicSnapshot_length] using hi
          have hiNew : i < news.length := by omega
          have hiOld : i < olds.length := by omega
          have hread : Read (.tuple values) [.field i] values[i] :=
            .fieldTuple rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : BC.SharedSubtype D Δ.toBC bases.ctx values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD
            (hw.read_at hread) (hv.read hread)
            (BC.Tys.ValidLifetimes.getElem hl.unfoldStep i hiOld)
            (BC.Tys.LC_iff.mp hlc _ (List.getElem_mem hiOld))
            (hb.subread hread) himg (hcomponents i hiValue) (hcf i hiNew hiOld)
          rw [Value.alphaAt_fieldTuple hiValue,
            ← Values.cyclicSnapshot_get bases true Α values i hiValue] at hresult
          simpa only [List.getElem_map] using hresult
      | virtualMutLoanSkip he hc | deadMutBorrowEnter he hc | deadShrBorrowEnter he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl hlc himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl hlc himage).elim
      | lit he ht => cases ht
      | var | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | variants | consVariants
          | variantsAdt | variantsCons | cons | bot
      | mutLoanRight | shrLoanRight
      | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, hcf⟩ := hcf
      rename_i olds T n τs news
      apply reflect_cons rfl trivial hl.unfoldStep
        (fun i hi => BC.Tys.LC_iff.mp hlc.2 _ (List.getElem_mem hi)) hlen hcf
      · intro αv τv values flag ζ φ he
        subst v
        have hci := Value.adt_constructor_image_shared rfl hw
        exact BC.SubtypeM.trans hci himage
      · intro τv values V he
        subst v
        exact BC.SubtypeM.trans (Value.variants_constructor_image_shared hw) himage
    case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hn, hex, hlen, hcf⟩ := hcf
      rename_i αs T n τs news
      obtain ⟨αs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hlc.1
      simp only [map_toFree?_map_ofOpt] at hlen hcf
      have holdw := (himage.wellFormedL_iff hD).mp hw.toBC
      have holdcl := (himage.closed_iff hD).mp hvcl
      obtain ⟨hbelow, htarget, hlift⟩ :=
        BC.SharedSubtype.constructor_common_refinement_of_subtype (.refl)
          (Γ := bases.ctx) (c := n) hD hT hn hex hτ₀F
      apply reflect_cons rfl trivial (hlift bases.ctx hl).unfoldStep
        (fun i hi => BC.TypeDecl.fieldTypes_closed_of_wellFormedV hD hT
          (himage.wf_fwd hD hw.toBC_V.toWF).toV i hi) hlen hcf
      · intro αv τv values flag ζ φ he
        subst v
        have hci := Value.adt_constructor_image_shared rfl hw
        exact BC.SharedSubtype.constructor_target (BC.SubtypeM.trans hci himage) hD hT hex
          (hci.wf_bwd hD hvF)
      · intro τv values V he
        subst v
        have hci := Value.variants_constructor_image_shared hw
        exact BC.SharedSubtype.constructor_target (BC.SubtypeM.trans hci himage) hD hT hex
          (hci.wf_bwd hD hvF)
    case h_9 =>
      obtain ⟨rfl, rfl, rfl, hcf⟩ := hcf
      rename_i old α p c new
      obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      have hiw : (BC.Ty.resLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) p c none
          old).WellFormedV D Δ.toBC :=
        (himage.wf_fwd hD hw.toBC_V.toWF).toV
      have hnw := hs.wellFormed hD hw
      have hOldDrop :=
        (BC.InitialLoanPath.resLoan (Γ := bases.ctx) (β := none) rfl (.emptyDead rfl)
          (.refl rfl)).toShared hτ₀F
      have hNewDrop :=
        (BC.InitialLoanPath.resLoan (Γ := bases.ctx) (β := none) rfl (.emptyDead rfl)
          (.refl rfl)).toShared hηF
      have hi := BC.SubtypeM.trans himage hOldDrop
      have hv' := SharedSubtypeVT.trans hD hw hs hNewDrop
      have hnew := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.unfoldStep.2.2.2.2 hlc.2.2.2.2
        hb hi hv' hcf
      have hsw := v.cyclicSnapshot_wellFormed true hD hw.to_allowDead hb (fun _ => rfl)
      have hsr := v.cyclicSnapshot_repr true hD hw hb
      have hdecr := hsr.toBC_sharedSubtype hD hw hsw
      have hold : BC.SharedSubtype _ _ _ _ _ := BC.SubtypeM.trans hdecr himage
      obtain ⟨f, hp, hf, rebuild⟩ := hold.resLoan_future_lens hD (hsw.weak hD).toBCWF hτ₀F hl
      have hcurrent := hcf.project_loan_pathRec hD (BC.Ty.WellFormed.resLoan_iff.mp hτ₀F).2.2.2.2.1
        hl.unfoldStep.2.2.2.2 hp (hsw.weak hD).toBCWF hf hnew
      exact rebuild new (hcf.sharedSubtypeRec hD (BC.Ty.WellFormed.resLoan_iff.mp hτ₀F).2.2.2.2.1)
        hcurrent
    case h_10 =>
      obtain ⟨rfl, rfl, rfl, hcf⟩ := hcf
      rename_i old α new β f
      obtain ⟨β, rfl⟩ := BC.LftVar.free_of_LC_nil hlc.2.2.1
      obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      have hiw : (BC.Ty.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old
          (some (.free β)) f).WellFormedV D Δ.toBC :=
        (himage.wf_fwd hD hw.toBC_V.toWF).toV
      have hcfWhole := hcf.resBorrow_current (α := (a₀ >>= fun x => pure (BC.LftVar.free x)))
        (β := .free β) (f := f)
      have hnewLive := (hcfWhole.initial_supportRec hD hiw).1 bases.ctx hl
      have hαSize : 0 < sizeOf (BC.LftVar.ofOpt a₀) := by
        cases a₀ with
        | none => simp [BC.LftVar.ofOpt]
        | some a => simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec]; omega
      by_cases hmutable : BC.SharedSubtype D Δ.toBC bases.ctx v.toBC (.mutBorrow (some β) f old)
      · have hold := SharedSubtypeVT.trans hD hw
          (hw.shared_toBC hD) hmutable
        have hlold : (BC.Ty.mutBorrow (some β) f old).ValidLifetimes bases.ctx :=
          (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩)
        have hview := SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw hv hold hlold hnewLive hs
        have hctor : BC.ConstructorRefines D (.mutBorrow (some β) f old) (.mutBorrow (some β) f new) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hcf⟩
        have hresult := Value.cyclicSnapshot_constructor_reflection hD hw hv hlold
          ⟨hlc.2.2.1, hlc.2.2.2, hlc.2.1⟩ hb hmutable hview hctor
        exact BC.SubtypeM.trans hresult (BC.SubtypeM.trans (.resBorrowRight (α := none) (β := some β) rfl rfl)
          (.resBorrow (α := none) (α' := a₀) (β := some β) (β' := some β) rfl rfl
            (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl)))
      · cases v with
        | ifThenElse s b child τ_i_0 other =>
            apply False.elim
            apply hmutable
            cases b with
            | false | true =>
                exact himage.resBorrow_nonloan_to_mutBorrow (BC.LftValidV_free.mp
                    hl.unfoldStep.2.1)
                  (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
                  (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
        | resBorrow res_b ℓ c₀ a p ts b₀ b future₀ future =>
            have hnew := hs.pendingBorrow_initial_currentSim hw hv (BC.LftValidV_free.mp
                hnewLive.unfoldStep.2.1)
            cases res_b with
            | false => exact ((hw.2.2.2.1 rfl).not_live hv.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                obtain ⟨hα, hβ, hf, hp⟩ := himage.resBorrow_components (α := some _)
                  (BC.LftValidV_free.mp hl.unfoldStep.2.1)
                simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
                exact .resBorrow rfl rfl hα hβ
                  (latestFuture_replicate_shared _
                    ((hb.rb (.base rfl rfl)).1.shared hD hw.2.2.2.2.2.2.2.1 bases.ctx)
                        hnew).of_empty_alpha hf
        | cyclicResBorrow ℓ Α_c b₀ b future₀ future p ts =>
            have hnew : BC.SharedSubtype D Δ.toBC bases.ctx p new := by
              cases hs with
              | symbolicElim he | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he => cases he
              | resBorrowRight ht hi =>
                  injection ht with h₁ h₂ h₃ h₄
                  rw [BC.LftVar.some_free_eq_monadLift] at h₃
                  subst h₂ h₃ h₄
                  exact hi.cyclicBorrow_live_currentSim hw
                    (BC.LftValidV_free.mp hnewLive.unfoldStep.2.1)
              | lit he ht => cases ht
              | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | pinnedMutBorrow he ht
              | deadMutBorrow he ht
              | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
              | cyclicResBorrow he ht | activatedResLoan he ht
              | box he ht | tuple he ht | botBot he ht | adt he ht | cons he ht | variants he ht
              | consVariants he ht | variantsAdt he ht | variantsCons he ht => cases ht
              | fnPtr he ht => cases he
              | resBorrow he | resLoan he | cyclicResLoan he | cyclicMutLoan he
              | mutLoan he | virtualMutLoan he | activatedResBorrow he
              | activatedResLoanSkip he | activatedResBorrowSkip he
              | virtualMutLoanSkip he
              | fakeMutLoanSkip he | botEnter he | shrLoanLeft he
              | deadMutBorrowEnter he | deadShrBorrowEnter he | folded he => cases he
              | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht
              | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht
            simp only [Value.toBC] at himage
            obtain ⟨hβ, hf, hp⟩ := himage.mutBorrow_resBorrow_components (BC.LftValidV_free.mp hl.unfoldStep.2.1)
            simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
            exact BC.SubtypeM.trans (.mutBorrow rfl rfl hβ hf
              (latestFuture_replicate_shared _
                ((hb.crb (.base rfl rfl)).1.shared hD hw.2.2.2.2.2.2.1 bases.ctx)
                    hnew).of_empty_alpha)
              (BC.SubtypeM.trans (.resBorrowRight (α := none) (β := some β) rfl rfl)
                (.resBorrow (α := none) (α' := a₀) (β := some β) (β' := some β) rfl rfl
                  (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl)))
        | pinnedMutBorrow ℓ a₀ β_c p₀ p c child =>
            simp only [Value.toBC] at himage
            obtain ⟨hβ, -, -⟩ := himage.mutBorrow_resBorrow_components (α := β_c)
              (BC.LftValidV_free.mp hl.unfoldStep.2.1)
            exact ((hw.2.2.2.2.2.2.leDead hβ).not_live
              (BC.LftValidV_free.mp hl.unfoldStep.2.1)).elim
        | cyclicMutLoan vis ℓ Α_c a future ts =>
            have hnew := hs.cml_constructor_base rfl hw hD hnewLive trivial
            obtain ⟨hbaseW, hbase⟩ := hb [] vis ℓ Α_c a future ts (.base rfl rfl)
            have hresult := latestFuture_replicate_shared ts.length
              ((hb.cmlView (.base rfl rfl)).1.shared hD hbaseW bases.ctx)
              (BC.SubtypeM.trans (hbase.toSharedRec) hnew)
            cases vis with
            | false =>
                simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
            | true =>
                simp only [Value.toBC] at himage
                have hd := himage.mutLoan_to_resBorrow_dead (BC.LftValidV_free.mp hl.unfoldStep.2.1)
                simp only [Value.cyclicSnapshot, Value.toBC]
                exact .mutLoanDeadLeftOld rfl rfl (by decide) hd hresult
        | activatedResBorrow a p b future child =>
            have himg := himage
            simp only [Value.toBC] at himg
            obtain ⟨hα, hβ, hf, hp⟩ := himg.resBorrow_components (BC.LftValidV_free.mp hl.unfoldStep.2.1)
            have hbLive : BC.LftLiveOpt bases.ctx b := by
              cases b with
              | none => exact (((BC.LftDead.emptyDead rfl).leDead hβ).not_live (BC.LftValidV_free.mp hl.unfoldStep.2.1)).elim
              | some b => exact BC.LftValid_some.mp hv.2.1
            have hchild := hs.activatedBorrow_reserved_current hD hw hv hbLive hnewLive
            have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC
                (.mutBorrow (some β) f old) :=
              BC.SubtypeM.trans (hw.2.2.toSharedRec) (.mutBorrow rfl rfl hβ hf hp.of_empty_alpha)
            have hctor : BC.ConstructorRefines D (.mutBorrow (some β) f old) (.mutBorrow (some β) f new) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, rfl, hcf⟩
            have hresult := Value.cyclicSnapshot_constructor_reflection
              (v := child) (τ₀ := .mutBorrow (some β) f old) (η := .mutBorrow (some β) f new)
              hD hw.2.1 hv.2.2.1
              (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) ⟨hlc.2.2.1, hlc.2.2.2, hlc.2.1⟩
              (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl))) hi hchild hctor
            exact Value.cyclicSnapshot_arb_reserved hb.erase himage hresult
              (BC.LftValidV_free.mp hl.unfoldStep.2.1) hD
              ((Value.cyclicSnapshot_wellFormed _ true hD hw.2.1.to_allowDead
              (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
              (fun _ => rfl)).weak hD).toBCWF
        | activatedResLoan a p c b future child =>
            have himg := himage
            simp only [Value.toBC] at himg
            have hd := himg.resLoan_to_resBorrow_dead (BC.LftValidV_free.mp hl.unfoldStep.2.1)
            cases b with
            | some b => exact (hd.not_live (BC.LftValid_some.mp (hv.2.1))).elim
            | none =>
                have hh := hw.2.1
                rw [BC.Ty.WellFormed.resLoan_iff] at hh
                have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC
                    (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old (some β) f) :=
                  BC.SubtypeM.trans (hw.2.2.2.toSharedRec)
                    (BC.SubtypeM.trans (.resLoanDeadRight rfl rfl (by decide) hw.1 hh.1
                      (hh.1.symm.trans hh.2.1)) himg)
                have hchild := hs.activatedResLoan_constructor hnewLive trivial (hs.wellFormedWF hD hw)
                have hresult := Value.cyclicSnapshot_constructor_reflection hD hw.2.2.1 hv.2.2.1
                  hl hlc (hb.subread (.activatedResLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
                have hw' := Value.cyclicSnapshot_wellFormed
                  (.activatedResLoan a p c none future child) true hD hw.to_allowDead hb
                  (fun _ => rfl)
                rw [Value.cyclicSnapshot] at hw'
                have hh' := hw'.2.1
                simp only [Bool.true_and, Option.isNone, ↓reduceIte] at hh'
                rw [BC.Ty.WellFormed.resLoan_iff] at hh'
                simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone, ↓reduceIte]
                exact BC.SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl hw.1 hh'.1 (hh'.1.symm.trans
                    hh'.2.1))
                  (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl)
                    (BC.SubtypeM.trans ((hb.erase _ _ _).shared hD (hw'.2.2.1.weak hD).toBCWF _)
                      hresult))
        | fakeMutLoan a child =>
            have himg := himage
            simp only [Value.toBC] at himg
            have hd := himg.mutLoan_to_resBorrow_dead (BC.LftValidV_free.mp hl.unfoldStep.2.1)
            have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC
                (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old (some β) f) :=
              BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) himg
            have hchild := hs.constructor_child rfl hw hv hnewLive (hs.closed hD hw) trivial
            have hresult := Value.cyclicSnapshot_constructor_reflection (v := child) hD hw hv.2
              hl hlc (hb.subread (.fakeMutLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
            simp only [Value.cyclicSnapshot, Value.toBC]
            exact .mutLoanDeadLeftOld rfl rfl (by decide) hd hresult
        | shrLoan vis ℓ a child =>
            have hchild := hs.constructor_child rfl hw hv hnewLive (hs.closed hD hw) trivial
            have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC
                (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) old (some β) f) := by
              cases vis with
              | false => simpa only [Value.toBC] using himage
              | true =>
                  exact BC.SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl)) (by simpa only [Value.toBC] using himage)
            have hresult := Value.cyclicSnapshot_constructor_reflection hD hw.2 hv.2 hl hlc
              (hb.subread (.shrLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
            cases vis with
            | false => simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
            | true =>
                simp only [Value.cyclicSnapshot, Value.toBC]
                exact .sharedShrLoanLeftOld rfl rfl rfl hresult
        | mutLoan vis ℓ a₀ a future ts =>
            cases vis with
            | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                exact ((himage.mutLoan_to_resBorrow_dead (BC.LftValidV_free.mp hl.unfoldStep.2.1)).not_live hv.2.1).elim
        | virtualMutLoan a₀ a child future ts =>
            simp only [Value.toBC] at himage
            exact ((himage.mutLoan_to_resBorrow_dead (BC.LftValidV_free.mp hl.unfoldStep.2.1)).not_live hv.2.1).elim
        | cyclicResLoan vis ℓ Α_c b₀ b future ts child =>
            cases vis with
            | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                exact ((himage.mutLoan_to_resBorrow_dead (BC.LftValidV_free.mp hl.unfoldStep.2.1)).not_live hv.2.1).elim
        | resLoan res ℓ a₀ a p child vis b₀ b future ts =>
            cases res with
            | false =>
                cases vis with
                | false => exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hv.2.2.1).elim
                | true =>
                    simp only [Value.toBC] at himage
                    exact (((himage.mutLoan_to_resBorrow_dead (BC.LftValidV_free.mp hl.unfoldStep.2.1)).leDead hw.2.1).not_live hv.2.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                exact (((himage.resLoan_to_resBorrow_dead (BC.LftValidV_free.mp hl.unfoldStep.2.1)).leDead hw.2.1).not_live hv.2.2.1).elim
        | lit tag lv =>
            have hshape := himage.toShape
            cases tag with
            | none => simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
            | some tag =>
                obtain ⟨s, visible⟩ := tag
                cases visible with
                | false => simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
                | true => simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
        | var | tuple | box | mutBorrow | cyclicMutBorrow | deadMutBorrow
        | shrBorrow | deadShrBorrow | bot =>
            apply False.elim
            apply hmutable
            exact himage.resBorrow_nonloan_to_mutBorrow (BC.LftValidV_free.mp hl.unfoldStep.2.1)
              (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
              (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
        | fnPtr f τs τ_fn =>
            apply False.elim
            apply hmutable
            refine himage.resBorrow_nonloan_to_mutBorrow (BC.LftValidV_free.mp hl.unfoldStep.2.1)
                ?_ ?_ ?_ ?_
            · intro α c he
              simp only [Value.toBC] at he
              subst he
              exact (hw.visibleFnPtr_foreign_absurd rfl).elim
            · intro α c he
              simp only [Value.toBC] at he
              subst he
              exact (hw.visibleFnPtr_foreign_absurd rfl).elim
            · intro α p c β f he
              simp only [Value.toBC] at he
              subst he
              exact (hw.visibleFnPtr_foreign_absurd rfl).elim
            · intro α p β f he
              simp only [Value.toBC] at he
              subst he
              exact (hw.visibleFnPtr_foreign_absurd rfl).elim
        | adt T n cons αs τs values =>
            have hshape := himage.toShape
            cases cons with
            | false =>
                cases αs with
                | none => simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
                | some αs =>
                    obtain ⟨αs, θ₀⟩ := αs
                    simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
            | true => simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
        | variants T n τs values V =>
            have hshape := himage.toShape
            simp only [Value.toBC, BC.Ty.shape, reduceCtorEq] at hshape
    case h_11 =>
      obtain ⟨rfl, rfl, σs, hσ, hlen, hcf⟩ := hcf
      have hmem := BC.Variants.lookup_mem hσ
      have hlcV := hlc
      simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Variants.LC_iff] at hlcV
      apply reflect_cons rfl trivial ((BC.Ty.ValidLifetimes_variants.mp hl) σs hmem)
        (fun i hi => hlcV.2 σs hmem _ (List.getElem_mem hi)) hlen hcf
      · intro αv τv values flag ζ φ he
        subst v
        have hci := Value.adt_constructor_image_shared rfl hw
        exact BC.SharedSubtype.cons_variants_select (BC.SubtypeM.trans hci himage) hD
          (hci.wf_bwd hD hvF) hσ
      · intro τv values W he
        subst v
        have hci := Value.variants_constructor_image_shared hw
        exact BC.SharedSubtype.cons_variants_select (BC.SubtypeM.trans hci himage) hD
          (hci.wf_bwd hD hvF) hσ
    case h_12 => exact (heq hcf).elim
termination_by (sizeOf η, sizeOf v)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

end BorrowCheck.LLBCA

end
