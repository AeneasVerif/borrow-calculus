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
    (hw : (Value.adt T n cons αs τs values).WellFormed D Δ Γ S Α allow) :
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
          refine .consAdt rfl rfl hT (hαs _ rfl) rfl
            (fun j hj => .refl rfl) hc rfl (by simpa using hlen) ?_
          intro i hi
          have hiv : i < values.length := by simpa using hi
          simpa only [List.getElem_map] using
            BC.Subtype.toShared hD (htyped rfl i hiv (by omega))
              (Values.WellFormed.get hvalues i hiv).toBC

private theorem latestFuture_replicate (τ : BC.Value) (n : Nat) :
    latestFuture τ (List.replicate n τ) = τ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- A dead-current CML's snapshot image recovers any supported future view.
    The base bound and the OLD ordinary chain are used explicitly. -/
theorem Value.cyclicSnapshot_cml_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_f τ_view η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ α τ_f τs).WellFormed D Δ Γ S Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ α τ_f τs).SnapshotBounds D Δ Γ bases)
    (hd : BC.LftDead Γ α) (hm : τ_view ∈ τ_f :: τs)
    (hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) η) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.cyclicMutLoan vis ℓ α τ_f τs).cyclicSnapshot bases true).toBC η := by
  obtain ⟨hbw, hbase⟩ := hb [] vis ℓ α τ_f τs (.base rfl rfl)
  have hmember := hw.2.1.mem_subtype hm
  have hbase' : BC.Subtype D Δ.toBC Γ Α (bases ℓ) τ_f :=
    hbase.mono_alpha (Finset.empty_subset Α)
  have hview := (hbase'.trans hmember).toShared hD hbw
  have hloan : BC.SharedSubtype D Δ.toBC Γ (bases ℓ) (.mutLoan β τ_view) :=
    .mutLoanRight rfl rfl (hview.mono (BC.Ctx.Le.kill_self Γ β))
  have hresult := BC.SharedSubtype.trans hD hbw hloan hs
  cases vis with
  | false =>
      simpa only [Value.cyclicSnapshot, Value.toBC, latestFuture_replicate] using hresult
  | true =>
      simp only [Value.cyclicSnapshot, Value.toBC, latestFuture_replicate]
      exact .mutLoanDeadLeft rfl rfl hd hresult

private theorem Value.cyclicSnapshot_cml_observed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_f τ_view τ₀ η : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicMutLoan vis ℓ α τ_f τs).WellFormed D Δ Γ S Α allow)
    (hb : (Value.cyclicMutLoan vis ℓ α τ_f τs).SnapshotBounds D Δ Γ bases)
    (ho : τ₀.ObservationHead) (hl : τ₀.AllValidLifetimes Γ)
    (himage : BC.SharedSubtype D Δ.toBC Γ
      (Value.cyclicMutLoan vis ℓ α τ_f τs).toBC τ₀)
    (hm : τ_view ∈ τ_f :: τs)
    (hsR : ResolvedSharedSubtype D Δ.toBC Γ S (.mutLoan β τ_view) η) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.cyclicMutLoan vis ℓ α τ_f τs).cyclicSnapshot bases true).toBC η := by
  -- S-MIGRATION HOLE (H-CR): `SharedSubtypeVT.cyclicMutLoan` now records only the
  -- resolved bound `hsR`; the raw bound required by the raw conclusion of
  -- `cyclicSnapshot_constructor_reflection` is not derivable from it (resolution may
  -- select a known `ifThenElse` branch inside `η`). Closing needs the reflection
  -- restated in resolved form.
  have hs : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) η := sorry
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
      | some α => exact hr.not_live hl.1
  | lit | var | mutLoan | shrLoan | resLoan | resBorrow | bot => cases ho

private theorem Value.cyclicSnapshot_arb_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : LoanId → BC.Value} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise old current : BC.Value} {child : Value}
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.mutBorrow (some γ) promise old))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true).toBC (.mutBorrow (some γ) promise current))
    (hγ : BC.LftLive Γ γ) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.activatedResBorrow α p β f child).cyclicSnapshot bases true).toBC
      (.mutBorrow (some γ) promise current) := by
  simp only [Value.toBC] at hsource
  obtain ⟨hα, hβ, hp, hc⟩ := hsource.resBorrow_view hγ
  obtain ⟨c, hcurrent, hbelow⟩ := hchild.borrowCurrent hγ
  cases β with
  | none => exact ((BC.LftDead.empty.leDead hβ).not_live hγ).elim
  | some β =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
        ↓reduceIte, hcurrent, Option.getD_some]
      exact .transRule (.resBorrowActivate rfl rfl hα)
        (.mutBorrow rfl rfl hβ hp hbelow)

private theorem Value.cyclicSnapshot_arb_reserved
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : LoanId → BC.Value} {α β reservation : Option Lifetime} {observer : Lifetime}
    {p f old future current : BC.Value} {child : Value}
    (hsource : BC.SharedSubtype D Δ.toBC Γ
      (Value.activatedResBorrow α p β f child).toBC (.resBorrow reservation old (some observer) future))
    (hchild : BC.SharedSubtype D Δ.toBC Γ
      (child.cyclicSnapshot bases true).toBC (.mutBorrow (some observer) future current))
    (hl : BC.LftLive Γ observer) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.activatedResBorrow α p β f child).cyclicSnapshot bases true).toBC
      (.resBorrow reservation current (some observer) future) := by
  simp only [Value.toBC] at hsource
  obtain ⟨hα, hβ, hf, hp⟩ := hsource.resBorrow_components hl
  obtain ⟨c, hc, hcurrent⟩ := hchild.borrowCurrent hl
  cases β with
  | none => exact ((BC.LftDead.empty.leDead hβ).not_live hl).elim
  | some β =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isSome_some,
        ↓reduceIte, hc, Option.getD_some]
      exact .resBorrow rfl rfl hα hβ hcurrent hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Reflect a supported constructor-only refinement into the retained snapshot
    image. The OLD image bound controls current lifetimes and own header
    arguments; shared support alone would not suffice. -/
theorem Value.cyclicSnapshot_constructor_reflection
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    {v : Value} {τ₀ η : BC.Value}
    (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ S Α allow) (hv : v.AllValidLifetimes Γ)
    (hl : τ₀.AllValidLifetimes Γ) (hb : v.SnapshotBounds D Δ Γ bases)
    (himage : BC.SharedSubtype D Δ.toBC Γ v.toBC τ₀)
    (hs : SharedSubtypeVT D Δ Γ S v η) (hcf : BC.ConstructorRefines D τ₀ η) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC η := by
  classical
  by_cases heq : η = τ₀
  · subst η
    have hsw := v.cyclicSnapshot_wellFormed true hD hw hb
    have hsr := v.cyclicSnapshot_repr true hD hw hb
    have hsub := hsr.toBC_subtype (Value.cyclicSnapshot_ordinaryBases true hb) hw hsw
    exact BC.SharedSubtype.trans hD hsw.toBC (hsub.toShared hD hsw.toBC) himage
  · have transparent {e : PathElem} {child : Value}
        (ho : τ₀.ObservationHead) (hr : v.preparationChild = some (e, child))
        (hc : SharedSubtypeVT D Δ Γ S child η) :
        BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC η := by
      have hread := Value.preparationChild_read hr
      have hsize := Value.preparationChild_size hr
      have hcw := hw.read_at hread
      obtain ⟨hci, hparent⟩ :=
        Value.preparationChild_image hD hw hv ho hl hr himage
      exact hparent η
        (Value.cyclicSnapshot_constructor_reflection hD hcw (hv.read hread) hl
          (hb.subread hread) hci hc hcf)
    have reflect_arl {α β : Option Lifetime} {p c f : BC.Value} {child : Value}
        (he : v = .activatedResLoan α p c β f child)
        (ho : τ₀.ObservationHead) (hc : SharedSubtypeVT D Δ Γ S child η) :
        BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC η := by
      subst v
      simp only [Value.toBC] at himage
      cases β with
      | some β =>
          exact ((SharedReservedRoot.resLoan (fun hd => hd.not_live hv.2.1) himage).not_observation ho hl).elim
      | none =>
          have hhead := hw.2.1
          simp only [BC.Value.WellFormed] at hhead
          have hi : BC.SharedSubtype D Δ.toBC Γ child.toBC τ₀ :=
            .transRule (hw.2.2.2.toShared hD hw.2.2.1.toBC)
              (.transRule (.resLoanDeadRight rfl rfl hw.1 hhead.1
                (hhead.1.symm.trans hhead.2.1)) himage)
          have hread : Read (.activatedResLoan α p c none f child) [.loan] child :=
            .activatedResLoan rfl rfl (.base rfl rfl)
          have hchild := Value.cyclicSnapshot_constructor_reflection hD hw.2.2.1 hv.2.2.1
            hl (hb.subread hread) hi hc hcf
          have hw' := Value.cyclicSnapshot_wellFormed
            (.activatedResLoan α p c none f child) true hD hw hb
          rw [Value.cyclicSnapshot] at hw'
          have hhead' := hw'.2.1
          simp only [Bool.true_and, Option.isNone, ↓reduceIte,
            BC.Value.WellFormed] at hhead'
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone, ↓reduceIte]
          exact .transRule (.resLoanActivate rfl rfl hw.1 hhead'.1
            (hhead'.1.symm.trans hhead'.2.1)) (.mutLoanDeadLeft rfl rfl .empty hchild)
    have reflect_cons {T : String} {n : Nat}
        {τs olds news : List BC.Value}
        (hη : η = .cons T n τs news)
        (ho : τ₀.ObservationHead)
        (hlold : BC.Values.AllValidLifetimes Γ olds)
        (hlen : olds.length = news.length)
        (hfields : ∀ i (hi : i < news.length) (hi' : i < olds.length),
          BC.ConstructorRefines D olds[i] news[i])
        (hbound : ∀ {αv : Option (List (Option Lifetime))} {τv : List BC.Value}
          {values : List Value} {cons : Bool},
          v = .adt T n cons αv τv values →
          BC.SharedSubtype D Δ.toBC Γ (.cons T n τv (values.map Value.toBC))
            (.cons T n τs olds)) :
        BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC η := by
      subst η
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | @ifThenElseElim Γ S₀ v child other η s b he hc hother =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | @ifThenElseKnownElim Γ S₀ v child other η s b he hg hc =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | cons he ht hlenτ hh hlenV hcomponents =>
          subst v
          cases ht
          rename_i flag αv τv values
          have hci := Value.adt_constructor_image_shared hD hw
          have hciw := (hci.wellFormed_iff hD).mpr hw.toBC
          have hold := hbound rfl
          have holdlive : (BC.Value.cons T n τs olds).AllValidLifetimes Γ := hlold
          obtain ⟨hname, hindex, hlenArgs, hhead, hlenOld, holdfields⟩ :=
            hold.structural_components hD hciw holdlive
          simp only [Value.cyclicSnapshot, Bool.or_true, Value.toBC]
          refine .cons rfl rfl hlenArgs hhead (by simp [Values.cyclicSnapshot_length, hlenV]) ?_
          intro i hi
          have hiValue : i < values.length := by simpa only
            [List.length_map, Values.cyclicSnapshot_length] using hi
          have hiNew : i < news.length := by omega
          have hiOld : i < olds.length := by omega
          have hread : Read (.adt T n flag αv τv values) [.field i] values[i] :=
            .fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : BC.SharedSubtype D Δ.toBC Γ values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD
            (hw.read_at hread) (hv.read hread)
            (BC.Values.AllValidLifetimes.getElem hlold i hiOld)
            (hb.subread hread) himg (hcomponents i hiValue) (hfields i hiNew hiOld)
          rw [← Values.cyclicSnapshot_get bases true values i hiValue] at hresult
          simpa only [List.getElem_map] using hresult
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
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
      | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
    unfold BC.ConstructorRefines at hcf
    split at hcf
    case h_1 =>
      rename_i old new
      have ho : (BC.Value.box old).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | @ifThenElseElim Γ S₀ v child other η s b he hc hother =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | @ifThenElseKnownElim Γ S₀ v child other η s b he hg hc =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | box he ht hc =>
          subst v
          cases ht
          rename_i child
          have hread : Read (.box child) [.deref] child :=
            .derefBox rfl rfl (.base rfl rfl)
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf
          have hchild := himage.structural_components hD hbcwf hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .box rfl rfl
            (Value.cyclicSnapshot_constructor_reflection (v := child) (τ₀ := old) (η := new)
              hD hw hv hl
              (hb.subread hread) hchild hc hcf)
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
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
      | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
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
      | @ifThenElseElim Γ S₀ v child other η s b he hc hother =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | @ifThenElseKnownElim Γ S₀ v child other η s b he hg hc =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have himage' := himage
          simp only [Value.toBC] at himage'
          have hα := (himage'.resBorrow_view hl.1).1
          have hi := BC.SharedSubtype.transRule (hw.2.2.toShared hD hw.2.1.toBC)
            (.transRule (.resBorrowDeadRight rfl rfl hα) himage')
          have hchild := Value.cyclicSnapshot_constructor_reflection hD hw.2.1 hv.2.2.1
            hl (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl))) hi hc hcfWhole
          exact Value.cyclicSnapshot_arb_shared himage hchild hl.1
      | cyclicResBorrow he ht hge hm hf hc =>
          subst v
          cases ht
          have hbcwf := hw.toBC
          simp only [Value.toBC] at himage hbcwf
          obtain ⟨hcurrent, hpromise, hold⟩ :=
            himage.structural_components hD hbcwf hl
          have hbase := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.1
          simp only [Value.cyclicSnapshot, ↓reduceIte, Value.toBC, latestFuture_repeat_eq]
          -- S-MIGRATION HOLE (H-CR): the VT premise now records only a resolved bound
          -- (`ResolvedSharedSubtype … S`); the raw bound needed by the raw reflection
          -- conclusion is not derivable. Needs the reflection restated in resolved form.
          exact .mutBorrow rfl rfl hcurrent hpromise (.transRule hbase sorry)
      | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | mutBorrow he ht hge hp hc =>
          subst v
          cases ht
          rename_i ℓ α₀ current promiseValue child
          have hread : Read (.mutBorrow ℓ α₀ current promiseValue child) [.deref] child :=
            .derefMutBorrow rfl rfl (.base rfl rfl)
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf
          obtain ⟨hcurrent, hpromise, hchild⟩ := himage.structural_components hD hbcwf hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .mutBorrow rfl rfl hcurrent hpromise
            (Value.cyclicSnapshot_constructor_reflection hD hw.2.2.1 hv.2.2.2
              hl.2.2 (hb.subread hread) hchild hc hcf)
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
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
      | mutBorrowDeadRight ht hd hc =>
          cases ht
          exact (hd.not_live hl.1).elim
      | lit he ht => cases ht
      | var | tuple | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box
      | botBot | adt | cons | bot | mutLoanRight | shrLoanRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
    case h_3 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      have ho : (BC.Value.shrBorrow (some α) old).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | @ifThenElseElim Γ S₀ v child other η s b he hc hother =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | @ifThenElseKnownElim Γ S₀ v child other η s b he hg hc =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | shrBorrow he ht hge hc =>
          subst v
          cases ht
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf
          obtain ⟨hcurrent, hchild⟩ := himage.structural_components hD hbcwf hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          -- S-MIGRATION HOLE (H-CR): the VT premise now records only a resolved bound
          -- (`ResolvedSharedSubtype … S`); the raw bound needed by the raw reflection
          -- conclusion is not derivable. Needs the reflection restated in resolved form.
          exact .shrBorrow rfl rfl hcurrent sorry
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
      | fakeMutLoanSkip he hc | botEnter he hc | shrLoanLeft he hc =>
          subst v
          exact transparent ho rfl hc
      | cyclicMutLoan he hm hc =>
          subst v
          exact Value.cyclicSnapshot_cml_observed hD hw hb ho hl himage hm hc
      | mutLoan he hle hm hc | virtualMutLoan he hle hm hc | deadShrBorrow he ht hge hc =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | shrBorrowDeadRight ht hd hc =>
          cases ht
          exact (hd.not_live hl.1).elim
      | lit he ht => cases ht
      | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | fakeMutLoan | shrLoan
      | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight | mutBorrowDeadRight =>
          simp_all only [reduceCtorEq]
    case h_4 =>
      rename_i old new
      have hi := BC.SharedSubtype.trans hD hw.toBC himage
        (BC.SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      have hv' := SharedSubtypeVT.trans hD hw hs
        (BC.SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      have hr := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.2 hb hi hv' hcf
      exact .mutLoanRight rfl rfl (hr.mono (BC.Ctx.Le.kill_self Γ none))
    case h_5 =>
      obtain ⟨rfl, hcf⟩ := hcf
      rename_i old α new
      have hi := BC.SharedSubtype.trans hD hw.toBC himage
        (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      have hv' := SharedSubtypeVT.trans hD hw hs
        (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      have hr := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.2 hb hi hv' hcf
      exact .shrLoanRight rfl rfl hr
    case h_6 =>
      obtain ⟨hlen, hcf⟩ := hcf
      rename_i olds news
      have ho : (BC.Value.tuple olds).ObservationHead := trivial
      cases hs with
      | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
          cases ht
      | @ifThenElseElim Γ S₀ v child other η s b he hc hother =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | @ifThenElseKnownElim Γ S₀ v child other η s b he hg hc =>
          subst v
          have hh := himage.observed_head ho hl
          cases b with
          | false | true => simp [Value.toBC, sharedAdtHead, BC.accessFields] at hh
      | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
      | resLoan he | resBorrow he | cyclicResLoan he =>
          subst v
          exact (Value.no_opaque_observation hw hv ho hl himage).elim
      | activatedResLoanSkip he hc =>
          exact reflect_arl he ho hc
      | activatedResBorrowSkip he hc =>
          subst v
          have hshape := (SharedSubtypeVT.toCompat hD hw (.activatedResBorrowSkip rfl hc)).toShape
          simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | tuple he ht hlenV hcomponents =>
          subst v
          cases ht
          rename_i values
          simp only [Value.toBC] at himage
          have hbcwf := hw.toBC
          simp only [Value.toBC] at hbcwf
          obtain ⟨hlenOld, holdfields⟩ := himage.structural_components hD hbcwf hl
          simp only [Value.cyclicSnapshot, Value.toBC]
          refine .tuple rfl rfl (by simp [Values.cyclicSnapshot_length, hlenV]) ?_
          intro i hi
          have hiValue : i < values.length := by simpa only
            [List.length_map, Values.cyclicSnapshot_length] using hi
          have hiNew : i < news.length := by omega
          have hiOld : i < olds.length := by omega
          have hread : Read (.tuple values) [.field i] values[i] :=
            .fieldTuple rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)
          have himg : BC.SharedSubtype D Δ.toBC Γ values[i].toBC olds[i] := by
            have hfield := holdfields i (by simpa using hiValue)
            rw [List.getElem_map] at hfield
            exact hfield
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
          have hresult := Value.cyclicSnapshot_constructor_reflection hD
            (hw.read_at hread) (hv.read hread)
            (BC.Values.AllValidLifetimes.getElem hl i hiOld)
            (hb.subread hread) himg (hcomponents i hiValue) (hcf i hiNew hiOld)
          rw [← Values.cyclicSnapshot_get bases true values i hiValue] at hresult
          simpa only [List.getElem_map] using hresult
      | deadMutBorrowSkip he hc | deadShrBorrowSkip he hc | virtualMutLoanSkip he hc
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
      | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
    case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, hcf⟩ := hcf
      rename_i olds T n τs news
      apply reflect_cons rfl trivial hl hlen hcf
      intro αv τv values flag he
      subst v
      have hci := Value.adt_constructor_image_shared hD hw
      have hciw := (hci.wellFormed_iff hD).mpr hw.toBC
      exact BC.SharedSubtype.trans hD hciw hci himage
    case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hn, hlen, hcf⟩ := hcf
      rename_i αs T n τs news
      have holdw := (himage.wellFormed_iff hD).mp hw.toBC
      obtain ⟨hbelow, htarget, hlift⟩ :=
        (BC.SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
          (Γ := Γ) (c := n) hD hT hn holdw
      apply reflect_cons rfl trivial (hlift Γ hl) hlen hcf
      intro αv τv values flag he
      subst v
      have hci := Value.adt_constructor_image_shared hD hw
      have hciw := (hci.wellFormed_iff hD).mpr hw.toBC
      exact (BC.SharedSubtype.trans hD hciw hci himage).constructor_target hD hT hciw
    case h_9 =>
      obtain ⟨rfl, rfl, rfl, hcf⟩ := hcf
      rename_i old α p c new
      have hiw := (himage.wellFormed_iff hD).mp hw.toBC
      have hnw := hs.wellFormed hD hw
      have hOldDrop := (BC.InitialLoanPath.resLoan (Γ := Γ) rfl .empty (.refl rfl)).toShared hiw
      have hNewDrop := (BC.InitialLoanPath.resLoan (Γ := Γ) rfl .empty (.refl rfl)).toShared hnw
      have hi := BC.SharedSubtype.transRule himage hOldDrop
      have hv' := SharedSubtypeVT.trans hD hw hs hNewDrop
      have hnew := Value.cyclicSnapshot_constructor_reflection hD hw hv hl.2.2.2.2 hb hi hv' hcf
      have hsw := v.cyclicSnapshot_wellFormed true hD hw hb
      have hsr := v.cyclicSnapshot_repr true hD hw hb
      have hdecr := (hsr.toBC_subtype (v.cyclicSnapshot_ordinaryBases true hb) hw hsw).toShared hD hsw.toBC
      have hold := BC.SharedSubtype.transRule hdecr himage
      obtain ⟨f, hp, hf, rebuild⟩ := hold.resLoan_future_lens hD hsw.toBC hiw hl
      have hcurrent := hcf.project_loan_path hD (BC.Value.WellFormed.resLoan_iff.mp hiw).2.2.2.2
        hl.2.2.2.2 hp hsw.toBC hf hnew
      exact rebuild new (hcf.sharedSubtype hD (BC.Value.WellFormed.resLoan_iff.mp hiw).2.2.2.2) hcurrent
    case h_10 =>
      obtain ⟨rfl, rfl, rfl, hcf⟩ := hcf
      rename_i old α new β f
      have hiw := (himage.wellFormed_iff hD).mp hw.toBC
      have hcfWhole := hcf.resBorrow_current (α := α) (β := β) (f := f)
      have hnewLive := (hcfWhole.initial_support hD hiw).1 Γ hl
      have hαSize : 0 < sizeOf α := by
        cases α with
        | none => simp
        | some α => simp only [Option.some.sizeOf_spec]; omega
      by_cases hmutable : BC.SharedSubtype D Δ.toBC Γ v.toBC (.mutBorrow (some β) f old)
      · have hold := SharedSubtypeVT.trans hD hw (hw.shared_toBC hD) hmutable
        have hlold : (BC.Value.mutBorrow (some β) f old).AllValidLifetimes Γ :=
          ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩
        have hview := SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hw hv hold hlold hnewLive hs
        have hctor : BC.ConstructorRefines D (.mutBorrow (some β) f old) (.mutBorrow (some β) f new) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hcf⟩
        have hresult := Value.cyclicSnapshot_constructor_reflection hD hw hv hlold hb hmutable hview hctor
        exact .transRule hresult (.transRule (.resBorrowDeadRight rfl rfl .empty)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
      · cases v with
        | ifThenElse s b child other =>
            apply False.elim
            apply hmutable
            cases b with
            | false | true =>
                exact himage.resBorrow_nonloan_to_mutBorrow hl.2.1
                  (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
                  (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
        | resBorrow res_b ℓ a₀ a p ts b₀ b future =>
            have hnewR := hs.pendingBorrow_initial_current hD hw hv hnewLive.2.1
            -- S-MIGRATION HOLE (H-CR): the VT premise now records only a resolved bound
            -- (`ResolvedSharedSubtype … S`); the raw bound needed by the raw reflection
            -- conclusion is not derivable. Needs the reflection restated in resolved form.
            have hnew : BC.SharedSubtype D Δ.toBC Γ p new := sorry
            cases res_b with
            | false => exact ((hw.2.2.2.1 rfl).not_live hv.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                obtain ⟨hα, hβ, hf, hp⟩ := himage.resBorrow_components hl.2.1
                simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte, latestFuture_repeat_eq]
                exact .resBorrow rfl rfl hα hβ hnew hf
        | cyclicResBorrow ℓ b₀ b future p ts =>
            have hnew : BC.SharedSubtype D Δ.toBC Γ p new := by
              cases hs with
              | symbolicElim he | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he
              | ifThenElseElim he | ifThenElseKnownElim he => cases he
              | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
              | resBorrowDeadRight ht hi =>
                  cases ht
                  have hnewR := hi.cyclicBorrow_live_current hD hw hl.2.1
                  -- S-MIGRATION HOLE (H-CR): the VT premise now records only a resolved bound
                  -- (`ResolvedSharedSubtype … S`); the raw bound needed by the raw reflection
                  -- conclusion is not derivable. Needs the reflection restated in resolved form.
                  sorry
              | lit he ht => cases ht
              | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
              | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
              | cyclicResBorrow he ht | activatedResLoan he ht
              | box he ht | tuple he ht | botBot he ht | adt he ht | cons he ht => cases ht
              | resBorrow he | resLoan he | cyclicResLoan he | cyclicMutLoan he
              | mutLoan he | virtualMutLoan he | activatedResBorrow he
              | activatedResLoanSkip he | activatedResBorrowSkip he
              | deadMutBorrowSkip he | deadShrBorrowSkip he | virtualMutLoanSkip he
              | fakeMutLoanSkip he | botEnter he | shrLoanLeft he => cases he
              | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht
              | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht
            simp only [Value.toBC] at himage
            obtain ⟨hβ, hf, hp⟩ := himage.mutBorrow_resBorrow_components hl.2.1
            simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte, latestFuture_repeat_eq]
            exact .transRule (.mutBorrow rfl rfl hβ hf hnew)
              (.transRule (.resBorrowDeadRight rfl rfl .empty)
                (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
        | cyclicMutLoan vis ℓ a future ts =>
            have hnewR := hs.cml_constructor_base rfl hw hD hnewLive trivial
            -- S-MIGRATION HOLE (H-CR): the VT premise now records only a resolved bound
            -- (`ResolvedSharedSubtype … S`); the raw bound needed by the raw reflection
            -- conclusion is not derivable. Needs the reflection restated in resolved form.
            have hnew : BC.SharedSubtype D Δ.toBC Γ future (.resBorrow α new (some β) f) := sorry
            obtain ⟨hbaseW, hbase⟩ := hb [] vis ℓ a future ts (.base rfl rfl)
            have hresult := BC.SharedSubtype.transRule (hbase.toShared hD hbaseW) hnew
            cases vis with
            | false =>
                simpa only [Value.cyclicSnapshot, Value.toBC, latestFuture_repeat_eq] using hresult
            | true =>
                simp only [Value.toBC] at himage
                have hd := himage.mutLoan_to_resBorrow_dead hl.2.1
                simp only [Value.cyclicSnapshot, Value.toBC, latestFuture_repeat_eq]
                exact .mutLoanDeadLeft rfl rfl hd hresult
        | activatedResBorrow a p b future child =>
            have himg := himage
            simp only [Value.toBC] at himg
            obtain ⟨hα, hβ, hf, hp⟩ := himg.resBorrow_components hl.2.1
            have hbLive : BC.LftLiveNonempty Γ b := by
              cases b with
              | none => exact ((BC.LftDead.empty.leDead hβ).not_live hl.2.1).elim
              | some b => exact hv.2.1
            have hchild := hs.activatedBorrow_reserved_current hD hw hv hbLive hnewLive
            have hi : BC.SharedSubtype D Δ.toBC Γ child.toBC (.mutBorrow (some β) f old) :=
              .transRule (hw.2.2.toShared hD hw.2.1.toBC) (.mutBorrow rfl rfl hβ hf hp)
            have hctor : BC.ConstructorRefines D (.mutBorrow (some β) f old) (.mutBorrow (some β) f new) := by
              rw [BC.ConstructorRefines]
              exact ⟨rfl, rfl, hcf⟩
            have hresult := Value.cyclicSnapshot_constructor_reflection
              (v := child) (τ₀ := .mutBorrow (some β) f old) (η := .mutBorrow (some β) f new)
              hD hw.2.1 hv.2.2.1
              ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩
              (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl))) hi hchild hctor
            exact Value.cyclicSnapshot_arb_reserved himage hresult hl.2.1
        | activatedResLoan a p c b future child =>
            have himg := himage
            simp only [Value.toBC] at himg
            have hd := himg.resLoan_to_resBorrow_dead hl.2.1
            cases b with
            | some b => exact (hd.not_live hv.2.1).elim
            | none =>
                have hh := hw.2.1
                simp only [BC.Value.WellFormed] at hh
                have hi : BC.SharedSubtype D Δ.toBC Γ child.toBC (.resBorrow α old (some β) f) :=
                  .transRule (hw.2.2.2.toShared hD hw.2.2.1.toBC)
                    (.transRule (.resLoanDeadRight rfl rfl hw.1 hh.1 (hh.1.symm.trans hh.2.1)) himg)
                have hchild := hs.activatedResLoan_constructor hnewLive trivial (hs.wellFormed hD hw)
                have hresult := Value.cyclicSnapshot_constructor_reflection hD hw.2.2.1 hv.2.2.1
                  hl (hb.subread (.activatedResLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
                have hw' := Value.cyclicSnapshot_wellFormed (.activatedResLoan a p c none future child) true hD hw hb
                rw [Value.cyclicSnapshot] at hw'
                have hh' := hw'.2.1
                simp only [Bool.true_and, Option.isNone, ↓reduceIte, BC.Value.WellFormed] at hh'
                simp only [Value.cyclicSnapshot, Value.toBC, Bool.true_and, Option.isNone, ↓reduceIte]
                exact .transRule (.resLoanActivate rfl rfl hw.1 hh'.1 (hh'.1.symm.trans hh'.2.1))
                  (.mutLoanDeadLeft rfl rfl .empty hresult)
        | fakeMutLoan a child =>
            have himg := himage
            simp only [Value.toBC] at himg
            have hd := himg.mutLoan_to_resBorrow_dead hl.2.1
            have hi : BC.SharedSubtype D Δ.toBC Γ child.toBC (.resBorrow α old (some β) f) :=
              .transRule (.mutLoanRight rfl rfl (.refl rfl)) himg
            have hchild := hs.constructor_child rfl hw hv hnewLive trivial
            have hresult := Value.cyclicSnapshot_constructor_reflection (v := child) hD hw hv.2 hl
              (hb.subread (.fakeMutLoan rfl rfl (.base rfl rfl))) hi hchild hcfWhole
            simp only [Value.cyclicSnapshot, Value.toBC]
            exact .mutLoanDeadLeft rfl rfl hd hresult
        | shrLoan vis ℓ a child =>
            have hchild := hs.constructor_child rfl hw hv hnewLive trivial
            have hi : BC.SharedSubtype D Δ.toBC Γ child.toBC (.resBorrow α old (some β) f) := by
              cases vis with
              | false => simpa only [Value.toBC] using himage
              | true =>
                  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) (by simpa only [Value.toBC] using himage)
            have hresult := Value.cyclicSnapshot_constructor_reflection hD hw.2 hv.2 hl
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
                simp only [Value.toBC] at himage
                exact ((himage.mutLoan_to_resBorrow_dead hl.2.1).not_live hv.2.1).elim
        | virtualMutLoan a₀ a child future ts =>
            simp only [Value.toBC] at himage
            exact ((himage.mutLoan_to_resBorrow_dead hl.2.1).not_live hv.2.1).elim
        | cyclicResLoan vis ℓ b₀ b future ts child =>
            cases vis with
            | false => exact ((hw.2.1 rfl).not_live hv.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                exact ((himage.mutLoan_to_resBorrow_dead hl.2.1).not_live hv.2.1).elim
        | resLoan res ℓ a₀ a p child vis b₀ b future ts =>
            cases res with
            | false =>
                cases vis with
                | false => exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hv.2.2.1).elim
                | true =>
                    simp only [Value.toBC] at himage
                    exact (((himage.mutLoan_to_resBorrow_dead hl.2.1).leDead hw.2.1).not_live hv.2.2.1).elim
            | true =>
                simp only [Value.toBC] at himage
                exact (((himage.resLoan_to_resBorrow_dead hl.2.1).leDead hw.2.1).not_live hv.2.2.1).elim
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
            apply False.elim
            apply hmutable
            exact himage.resBorrow_nonloan_to_mutBorrow hl.2.1
              (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
              (by intros; simp [Value.toBC]) (by intros; simp [Value.toBC])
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
