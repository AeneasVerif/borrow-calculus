module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ObservationImage
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialProjectionStable
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialBorrowObservation

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The constructor image of an actual ADT is below its old image. This is a
    type bound only, not permission to expose it by an operational step. -/
theorem Value.adt_constructor_image_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {values : List Value}
    (hD : D.WellFormed)
    (hw : (Value.adt T n cons αs τs values).WellFormed D Δ Γ Α allow) :
    BC.SharedSubtype D Δ.toBC Γ
      (.cons T n τs (values.map Value.toBC))
      (Value.adt T n cons αs τs values).toBC := by
  cases cons with
  | true => simp only [Value.toBC]; exact .refl rfl
  | false =>
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hc, hfields⟩, hvalues, hhead⟩ := hw
      cases αs with
      | none => cases hshape.mpr rfl
      | some αs =>
          obtain ⟨hlen, hcompat, htyped⟩ := hfields (T_d.fieldTypes n αs τs) rfl
          simp only [Value.toBC]
          refine .consAdt rfl rfl hT
            (by simpa [List.bind_eq_flatMap, List.pure_def] using hαs _ rfl) rfl
            (fun j hj => .refl rfl) hc rfl (by simpa using hlen) ?_
          intro i hi
          have hiv : i < values.length := by simpa using hi
          simpa only [List.getElem_map] using
            BC.Subtype.toSharedRec hD (htyped rfl i hiv (by omega))
              (Values.WellFormed.get hvalues i hiv).toBC

/-- A latest future through a replicated suffix of a view below the base is below
    every shared supertype of the base. -/
theorem latestFuture_replicate_shared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {b r η : BC.Value} (n : Nat) (hr : BC.SharedSubtype D Δ Γ r b)
    (hb : BC.SharedSubtype D Δ Γ b η) :
    BC.SharedSubtype D Δ Γ (latestFuture b (List.replicate n r)) η := by
  cases n with
  | zero => exact hb
  | succ n =>
      simp only [List.replicate_succ, latestFuture, latestFuture_repeat_eq]
      exact .transRule hr hb

/-- A dead-current CML's snapshot image recovers any supported future view.
    The base bound and the OLD ordinary chain are used explicitly. -/
theorem Value.cyclicSnapshot_cml_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option BC.LftVar}
    {τ_f τ_view η : BC.Value} {τs : List BC.Value}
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
  have hview := (hbase'.trans hmember).toSharedRec hD hbw
  have hloan : BC.SharedSubtype D Δ.toBC Γ (bases ℓ) (.mutLoan β τ_view) :=
    .mutLoanRight rfl rfl (hview.mono (BC.Ctx.Le.kill_self Γ β))
  have hresult := latestFuture_replicate_shared τs.length
    ((hb.cmlView (.base rfl rfl)).1.shared Γ) (.transRule hloan hs)
  cases vis with
  | false =>
      simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
  | true =>
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .mutLoanDeadLeft rfl rfl hd hresult

private theorem Value.cyclicSnapshot_cml_observed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option BC.LftVar}
    {τ_f τ_view τ₀ η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).SnapshotBounds D Δ Γ Α bases)
    (ho : τ₀.ObservationHead) (hl : τ₀.AllValidLifetimes Γ)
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
        exact (himage.observation_source ho hl).1
  exact Value.cyclicSnapshot_cml_shared hD hw hb hd hm hs

private theorem SharedReservedRoot.not_observation
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {observe : Bool} {observer : Option Lifetime} {current τ : BC.Value}
    (hr : SharedReservedRoot D Δ Γ observe observer current τ)
    (ho : τ.ObservationHead) (hl : τ.AllValidLifetimes Γ) : False := by
  cases τ with
  | symbolic | ifThenElse => cases ho
  | box | tuple | adt | cons =>
      simp only [SharedReservedRoot] at hr
  | mutBorrow α p c | shrBorrow α c =>
      cases α with
      | none => cases ho
      | some α =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | lit | var | mutLoan | shrLoan | resLoan | resBorrow | bot | fnPtr => cases ho

private theorem Value.cyclicSnapshot_arb_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime} {γ : BC.LftVar}
    {p f promise old current : BC.Value} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y))
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.mutBorrow (some γ) promise old))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some γ) promise current))
    (hγ : ¬ BC.LftDead Γ (some γ)) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.activatedResBorrow α p β f child).cyclicSnapshot bases true A).toBC
      (.mutBorrow (some γ) promise current) := by
  simp only [Value.toBC] at hsource
  obtain ⟨hα, hβ, hp, hc⟩ := hsource.resBorrow_viewVar hγ
  obtain ⟨c, hcurrent, hbelow⟩ := hchild.borrowCurrentVar hγ
  cases β with
  | none => exact (hγ (BC.LftDead.empty.leDead hβ)).elim
  | some β =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
        ↓reduceIte, hcurrent, Option.map_some, Option.getD_some]
      exact .transRule (.resBorrowActivate rfl rfl hα)
        (.mutBorrow rfl rfl hβ hp (.transRule ((herase _ _ _).shared (Δ := Δ.toBC) Γ) hbelow))

private theorem Value.cyclicSnapshot_arb_reserved
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : SnapTable} {A : BC.LftSet} {α β : Option Lifetime}
    {reservation : Option BC.LftVar} {observer : Lifetime} {p f old future current : BC.Value} {child : Value}
    (herase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y))
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.resBorrow reservation old (some observer) future))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true A).toBC (.mutBorrow (some observer) future current))
    (hl : BC.LftLive Γ observer) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.activatedResBorrow α p β f child).cyclicSnapshot bases true A).toBC
      (.resBorrow reservation current (some observer) future) := by
  simp only [Value.toBC] at hsource
  obtain ⟨hα, hβ, hf, hp⟩ := hsource.resBorrow_components hl
  obtain ⟨c, hc, hcurrent⟩ := hchild.borrowCurrent hl
  cases β with
  | none => exact ((BC.LftDead.empty.leDead hβ).not_live hl).elim
  | some β =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
        ↓reduceIte, hc, Option.map_some, Option.getD_some]
      exact .resBorrow rfl rfl hα hβ
        (.transRule ((herase _ _ _).shared (Δ := Δ.toBC) Γ) hcurrent) hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Reflect a supported constructor-only refinement into the retained snapshot
    image. The OLD image bound controls current lifetimes and own header
    arguments; shared support alone would not suffice. -/
theorem Value.cyclicSnapshot_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {v : Value} {τ₀ η : BC.Value}
    (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (hl : τ₀.AllValidLifetimes Γ) (hlc : τ₀.LCv []) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (himage : BC.SharedSubtype D Δ.toBC Γ v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ v η) (hcf : BC.ConstructorRefines D τ₀ η) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true Α).toBC η := by
  have hctx := hb.ctx
  subst hctx
  classical
  by_cases heq : η = τ₀
  · subst η
    have hsw := v.cyclicSnapshot_wellFormed true hD hw.to_allowDead hb (fun _ => rfl)
    have hsr := v.cyclicSnapshot_repr true hD hw hb
    exact BC.SharedSubtype.transRule (hsr.toBC_sharedSubtype hD hw hsw) himage
  · have transparent {e : PathElem} {child : Value}
        (ho : τ₀.ObservationHead) (hr : v.preparationChild = some (e, child))
        (hc : SharedSubtypeVT D Δ bases.ctx child η) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      have hread := Value.preparationChild_read hr
      have hsize := Value.preparationChild_size hr
      have hcw := hw.read_at hread
      obtain ⟨hci, hparent⟩ :=
        Value.preparationChild_image hw hv ho hl hr himage
      exact hparent η
        (Value.cyclicSnapshot_constructor_reflection hD hcw (hv.read hread) hl hlc
          (hb.subread hread) hci hc hcf)
    have reflect_arl {α β : Option Lifetime} {p c f : BC.Value} {child : Value}
        (he : v = .activatedResLoan α p c β f child)
        (ho : τ₀.ObservationHead) (hc : SharedSubtypeVT D Δ bases.ctx child η) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      subst v
      simp only [Value.toBC] at himage
      cases β with
      | some β =>
          exact ((SharedReservedRoot.resLoan (fun hd => hd.not_live hv.2.1) himage).not_observation ho hl).elim
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
    have reflect_cons {T : String} {n : Nat}
        {τs olds news : List BC.Value}
        (hη : η = .cons T n τs news)
        (ho : τ₀.ObservationHead)
        (hlold : BC.Values.AllValidLifetimes bases.ctx olds)
        (hlcold : ∀ i (hi : i < olds.length), olds[i].LCv [])
        (hlen : olds.length = news.length)
        (hfields : ∀ i (hi : i < news.length) (hi' : i < olds.length),
          BC.ConstructorRefines D olds[i] news[i])
        (hbound : ∀ {αv : Option (List (Option Lifetime))} {τv : List BC.Value}
          {values : List Value} {cons : Bool},
          v = .adt T n cons αv τv values →
          BC.SharedSubtype D Δ.toBC bases.ctx (.cons T n τv (values.map Value.toBC))
            (.cons T n τs olds)) :
        BC.SharedSubtype D Δ.toBC bases.ctx (v.cyclicSnapshot bases true Α).toBC η := by
      subst η
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | cons he ht hlenτ hh hlenV hcomponents =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
      | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    unfold BC.ConstructorRefines at hcf
    split at hcf
    case h_1 =>
      rename_i old new
      have ho : (BC.Value.box old).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | box he ht hc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | botBot | adt | cons | bot
      | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_2 =>
      obtain ⟨rfl, rfl, hcf⟩ := hcf
      rename_i old α promise new
      have ho : (BC.Value.mutBorrow (some α) promise old).ObservationHead := trivial
      have hcfWhole : BC.ConstructorRefines D (.mutBorrow (some α) promise old)
          (.mutBorrow (some α) promise new) := by
        simp only [BC.ConstructorRefines]
        exact ⟨trivial, trivial, hcf⟩
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | cyclicResBorrow he ht hge hm hf hc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | mutBorrow he ht hge hp hc =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc
      | cyclicMutBorrow he ht hge hp hc | deadMutBorrow he ht hge hp hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | var | tuple | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box
      | botBot | adt | cons | bot | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_3 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      have ho : (BC.Value.shrBorrow (some α) old).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | shrBorrow he ht hge hc =>
          subst v
          cases ht
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf
          obtain ⟨hcurrent, hchild⟩ := himage.structural_componentsRec hD hbcwf hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .shrBorrow rfl rfl hcurrent hc
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc | deadShrBorrow he ht hge hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | fakeMutLoan | shrLoan
      | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_4 =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    case h_5 =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    case h_6 =>
      obtain ⟨hlen, hcf⟩ := hcf
      rename_i olds news
      have ho : (BC.Value.tuple olds).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
          simp_all only [reduceCtorEq]
      | tuple he ht hlenV hcomponents =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | lit he ht => cases ht
      | var | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons | bot
      | mutLoanRight | shrLoanRight =>
          simp_all only [reduceCtorEq]
      | fnPtr he ht => cases ht
    case h_7 =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    case h_8 =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    case h_9 =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
    case h_10 =>
      obtain ⟨rfl, rfl, rfl, hcf⟩ := hcf
      rename_i old α new β f
      obtain ⟨β, rfl⟩ := BC.LftVar.free_of_LC_nil hlc.2.2.1
      have hiw : (BC.Value.resBorrow α old (some (.free β)) f).WellFormedV D Δ.toBC :=
        ⟨hlc, (himage.wellFormedL_iff hD).mp hw.toBC⟩
      have hcfWhole := hcf.resBorrow_current (α := α) (β := .free β) (f := f)
      have hnewLive := (hcfWhole.initial_supportRec hD hiw.2).1 bases.ctx hl
      have hαSize : 0 < sizeOf α := by
        cases α with
        | none => simp
        | some α => simp only [Option.some.sizeOf_spec]; omega
      by_cases hmutable : BC.SharedSubtype D Δ.toBC bases.ctx v.toBC (.mutBorrow (some β) f old)
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      · cases v with
        | ifThenElse s b child τ_i_0 other =>
            apply False.elim
            apply hmutable
            cases b with
            | false | true =>
              -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
              sorry
        | resBorrow res_b ℓ a₀ a p ts b₀ b future₀ future =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | cyclicResBorrow ℓ Α_c b₀ b future₀ future p ts =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | cyclicMutLoan vis ℓ Α_c a future ts =>
            have hnew := hs.cml_constructor_base rfl hw hD hnewLive trivial
            obtain ⟨hbaseW, hbase⟩ := hb [] vis ℓ Α_c a future ts (.base rfl rfl)
            have hresult := latestFuture_replicate_shared ts.length
              ((hb.cmlView (.base rfl rfl)).1.shared bases.ctx)
              (BC.SharedSubtype.transRule (hbase.toSharedRec hD hbaseW) hnew)
            cases vis with
            | false =>
                simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
            | true =>
              -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
              sorry
        | activatedResBorrow a p b future child =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | activatedResLoan a p c b future child =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | fakeMutLoan a child =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | shrLoan vis ℓ a child =>
            have hchild := hs.constructor_child rfl hw hv hnewLive trivial
            have hi : BC.SharedSubtype D Δ.toBC bases.ctx child.toBC
                (.resBorrow α old (some β) f) := by
              cases vis with
              | false => simpa only [Value.toBC] using himage
              | true =>
                  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) (by simpa only [Value.toBC] using himage)
            have hresult := Value.cyclicSnapshot_constructor_reflection hD hw.2 hv.2 hl hlc
              (hb.subread (.shrLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
            cases vis with
            | false => simpa only [Value.cyclicSnapshot, Value.toBC] using hresult
            | true =>
                simp only [Value.cyclicSnapshot, Value.toBC]
                exact .shrLoanLeft rfl rfl hresult
        | mutLoan vis ℓ a₀ a future ts =>
            cases vis with
            | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
            | true =>
              -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
              sorry
        | virtualMutLoan a₀ a child future ts =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | cyclicResLoan vis ℓ Α_c b₀ b future ts child =>
            cases vis with
            | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
            | true =>
              -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
              sorry
        | resLoan res ℓ a₀ a p child vis b₀ b future ts =>
            cases res with
            | false =>
                cases vis with
                | false => exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hv.2.2.1).elim
                | true =>
                  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
                  sorry
            | true =>
              -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
              sorry
        | lit tag lv =>
            have hshape := himage.toShape
            cases tag with
            | none => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
            | some tag =>
                obtain ⟨s, visible⟩ := tag
                cases visible with
                | false => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
                | true => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
        | var | tuple | box | mutBorrow | cyclicMutBorrow | deadMutBorrow
        | shrBorrow | deadShrBorrow | bot =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | fnPtr f τs τ_fn =>
          -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
          sorry
        | adt T n cons αs τs values =>
            have hshape := himage.toShape
            cases cons with
            | false =>
                cases αs with
                | none => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
                | some αs => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
            | true => simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
    case h_11 => exact (heq hcf).elim
termination_by (sizeOf η, sizeOf v)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

end BorrowCheck.LLBCA

end
