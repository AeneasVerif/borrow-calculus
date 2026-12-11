module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SharedConstructorAgreement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialProjectionStable
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialBorrowObservation
public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsSharedViews
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

@[expose] public section

namespace BorrowCheck.BC

theorem SharedSubtype.exposed_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs υs fields : List Ty}
    (h : SharedSubtype D Δ Γ (.adt T (αs.map LftVar.ofOpt) τs) (.cons T c υs fields))
    (hD : D.WellFormed) (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hT : D.HasTypeDecl T T_d) :
    SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c υs fields) := by
  obtain ⟨_, Td, hd, _, rfl, -, hargs, hfields⟩ := h.folded_cons_components hD hw
  cases hd.unique hT
  exact .cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfields.length_eq
    (fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi))

private theorem SharedSubtype.common_cons_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Ty}
    {T : String} {c : Nat}
    {τs υs initialFields targetFields : List Ty}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hold : SharedSubtype D Δ Γ source (.cons T c τs initialFields))
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields))
    (hinh : NoEmptyView D Δ Γ source) :
    ∃ sourceFields : List Ty,
      (∃ hlen : sourceFields.length = initialFields.length,
        ∀ i (hi : i < sourceFields.length),
          SharedSubtype D Δ Γ sourceFields[i] initialFields[i]) ∧
      (∃ hlen : sourceFields.length = targetFields.length,
        ∀ i (hi : i < sourceFields.length),
          SharedSubtype D Δ Γ sourceFields[i] targetFields[i]) ∧
      (∀ newFields (hlen : sourceFields.length = newFields.length),
        (∀ i (hi : i < sourceFields.length),
          SharedSubtype D Δ Γ sourceFields[i] newFields[i]) →
        SharedSubtype D Δ Γ source (.cons T c τs newFields)) := by
  obtain ⟨fs, hs, hs', hrebuild⟩ :=
    SharedSubtype.cons_source_fields hD hw hold hnew hinh
  refine ⟨fs, ⟨hs.length_eq, fun i hi => hs.get hi (by simpa only [hs.length_eq] using hi)⟩,
    ⟨hs'.length_eq, fun i hi => hs'.get hi (by simpa only [hs'.length_eq] using hi)⟩, ?_⟩
  intro newFields hlen hfields
  exact hrebuild newFields (SharedSubtype.list_of_get hlen hfields)

private theorem SharedSubtype.lift_cons_pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Ty}
    {T : String} {c : Nat}
    {τs υs initialFields targetFields : List Ty}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hold : SharedSubtype D Δ Γ source (.cons T c τs initialFields))
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields))
    (hlenτ : τs.length = υs.length)
    (hheader : ∀ j (hj : j < τs.length), Compat D τs[j] υs[j])
    (hco : AccessCoherent D Δ Γ source) (hlt : Tys.ValidLifetimes Γ targetFields)
    (hfields : ∀ i (hi : i < initialFields.length) (hi' : i < targetFields.length)
      (field : Ty), SharedSubtype D Δ Γ field initialFields[i] →
      SharedSubtype D Δ Γ field targetFields[i] → field.WellFormed D Δ →
      AccessCoherent D Δ Γ field →
      ∃ ζ, ConstructorRefines D initialFields[i] ζ ∧ ResStable D Γ initialFields[i] ζ ∧
        SharedSubtype D Δ Γ field ζ ∧ SharedSubtype D Δ Γ ζ targetFields[i]) :
    ∃ ηs, ConstructorRefines D (.cons T c τs initialFields) (.cons T c τs ηs) ∧
      ResStable D Γ (.cons T c τs initialFields) (.cons T c τs ηs) ∧
      SharedSubtype D Δ Γ source (.cons T c τs ηs) ∧
      SharedSubtype D Δ Γ (.cons T c τs ηs) (.cons T c υs targetFields) := by
  obtain ⟨sourceFields, ⟨hlen₀, hs₀⟩, ⟨hlen₁, hs₁⟩, hrebuild⟩ :=
    hold.common_cons_fields hD hw hnew hco.noEmptyView
  have hwf := Ty.WellFormed.cons_iff.mp
    ((hrebuild sourceFields rfl (fun _ _ => .refl)).wf_fwd hD hw)
  have hresult (i : Fin sourceFields.length) :
      ∃ ζ, ConstructorRefines D initialFields[i.val] ζ ∧
        ResStable D Γ initialFields[i.val] ζ ∧
        SharedSubtype D Δ Γ sourceFields[i.val] ζ ∧
        SharedSubtype D Δ Γ ζ targetFields[i.val] :=
    hfields i.val (by omega) (by omega) sourceFields[i.val] (hs₀ i.val i.isLt) (hs₁ i.val i.isLt)
      (hwf.2.2 _ (List.getElem_mem i.isLt))
      (AccessCoherent.cons_field_target i.isLt hlen₁ hco hrebuild hs₁ hlt)
  choose values hctor hstable hsource htarget using hresult
  let newFields := List.ofFn values
  have hlenNew : sourceFields.length = newFields.length := by simp [newFields]
  have hcr : ConstructorRefines D (.cons T c τs initialFields)
      (.cons T c τs newFields) := by
    rw [ConstructorRefines]
    refine ⟨rfl, rfl, rfl, hlen₀.symm.trans hlenNew, ?_⟩
    intro i hi hi'
    have hiSource : i < sourceFields.length := by omega
    simpa only [newFields, List.getElem_ofFn] using hctor ⟨i, hiSource⟩
  have hrs : ResStable D Γ (.cons T c τs initialFields) (.cons T c τs newFields) := by
    simp only [ResStable]
    intro i hi hi'
    have hiSource : i < sourceFields.length := by omega
    simpa only [newFields, List.getElem_ofFn] using hstable ⟨i, hiSource⟩
  refine ⟨_, hcr, hrs, hrebuild newFields hlenNew ?_, ?_⟩
  · intro i hi
    simpa only [newFields, List.getElem_ofFn] using hsource ⟨i, hi⟩
  · refine .cons rfl rfl hlenτ hheader (hlenNew.symm.trans hlen₁) ?_
    intro i hi
    have hiSource : i < sourceFields.length := by omega
    simpa only [newFields, List.getElem_ofFn] using htarget ⟨i, hiSource⟩

theorem SharedSubtype.cons_pullback_form
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial : Ty}
    {T : String} {c : Nat}
    {υs oldFields targetFields : List Ty}
    (hD : D.WellFormed) (hw : initial.WellFormed D Δ)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hbase : SharedSubtype D Δ Γ initial (.cons T c υs oldFields))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields))
    (hwsF : source.WellFormed D Δ) (hinh : NoEmptyView D Δ Γ source) :
    ∃ τs initialFields,
      ConstructorRefines D initial (.cons T c τs initialFields) ∧
      (∀ ηs, ResStable D Γ (.cons T c τs initialFields) (.cons T c τs ηs) →
        ResStable D Γ initial (.cons T c τs ηs)) ∧
      SharedSubtype D Δ Γ (.cons T c τs initialFields) (.cons T c υs oldFields) ∧
      SharedSubtype D Δ Γ source (.cons T c τs initialFields) := by
  have hcl : initial.Closed := Ty.WellFormed.closed _ hw
  rcases hbase.cons_source_head hmut hshared with
    ⟨U, as, ts, rfl⟩ | ⟨U, n, ts, vs, rfl⟩ | ⟨α, p, current, β, f, he⟩ | ⟨U, ts, V, rfl⟩
  · obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
    obtain ⟨rfl, Td, hd, hone, rfl, hex, _, _⟩ := hbase.folded_cons_components hD hw
    exact ⟨_, _, ConstructorRefines.fold hd (by omega) hex, fun _ h => .of_fold_cons hd h,
      hbase.exposed_fields hD hw hd, hold.select_constructor hD hd hex hw hnew hwsF hinh⟩
  · obtain ⟨rfl, rfl, _, _⟩ := hbase.cons_components hD hw
    exact ⟨_, _, .refl D _, fun _ h => h, hbase, hold⟩
  · exact (hreserved α p current β f he).elim
  · obtain ⟨rfl, hcargs, hsingle, hfields⟩ := hbase.variants_cons_components hD hw
    obtain ⟨-, ⟨Td, hd, -, hlenV, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw.toL
    cases hσ : Variants.lookup V c with
    | none =>
        refine (hinh U ts V (fun k => ?_) hold).elim
        by_cases hk : k = c
        · subst k
          exact hσ
        · exact hsingle k hk
    | some σs =>
        have hfs := hfields σs hσ
        exact ⟨ts, σs, ConstructorRefines.variants_refl hσ, fun _ h => .of_variants_cons hσ h,
          .cons rfl rfl hcargs.length_eq
            (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj))
            hfs.length_eq (fun i hi => hfs.get hi (by simpa only [hfs.length_eq] using hi)),
          SubtypeM.trans hold (.variantsCons rfl rfl hd hlenV.symm rfl (fun _ _ => .refl) hσ
            hsingle rfl (fun _ _ => .refl))⟩

private theorem SharedSubtype.adt_pullback_form
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial : Ty}
    {T : String} {T_d : TypeDecl} {c : Nat} {βs : List (Option Lifetime)}
    {υs targetFields : List Ty}
    (hD : D.WellFormed) (hw : initial.WellFormed D Δ)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length) (hex : T_d.ctorExists c = [])
    (hbase : SharedSubtype D Δ Γ initial (.adt T (βs.map LftVar.ofOpt) υs))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields))
    (hwsF : source.WellFormed D Δ) (hinh : NoEmptyView D Δ Γ source) :
    ∃ τs initialFields,
      ConstructorRefines D initial (.cons T c τs initialFields) ∧
      (∀ ηs, ResStable D Γ (.cons T c τs initialFields) (.cons T c τs ηs) →
        ResStable D Γ initial (.cons T c τs ηs)) ∧
      SharedSubtype D Δ Γ (.cons T c τs initialFields)
        (.cons T c υs (T_d.fieldTypes c βs υs)) ∧
      SharedSubtype D Δ Γ source (.cons T c τs initialFields) := by
  have hh := LLBCA.sharedAdtHead_back hbase rfl
  have hcl : initial.Closed := Ty.WellFormed.closed _ hw
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.toShape
      simp only [Ty.shape, Shape.adt.injEq] at he
      cases he.1
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
      exact ⟨_, _, ConstructorRefines.fold hT hc hex, fun _ h => .of_fold_cons hT h,
        hbase.unfold_constructor_of_subtype hD hT hc hex hw,
        hold.select_constructor hD hT hex hw hnew hwsF hinh⟩
  | cons U n ts vs =>
      have he := hbase.toShape
      simp only [Ty.shape, Shape.adt.injEq] at he
      cases he.1
      have hws := hwsF
      cases hold.common_source_cons_index hnew hD hws.toV hinh
      exact ⟨_, _, .refl D _, fun _ h => h, hbase.constructor_target hD hT hex hw, hold⟩
  | variants U ts V =>
      have he := hbase.toShape
      simp only [Ty.shape, Shape.adt.injEq] at he
      cases he.1
      obtain ⟨σs, hσ, hsel⟩ := hold.select_constructor_variants hD hT hw hnew hwsF hinh
      have hcv : SharedSubtype D Δ Γ (.cons T c ts σs) (.variants T ts V) :=
        SubtypeM.cons_to_variants_lookup hw hσ
      exact ⟨ts, σs, ConstructorRefines.variants_refl hσ, fun _ h => .of_variants_cons hσ h,
        SharedSubtype.constructor_target (SubtypeM.trans hcv hbase) hD hT hex (hcv.wf_bwd hD hw),
        hsel⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | fnPtr => cases hh

/-- `SharedSubtype.adt_pullback_form` for a base that is a set of variants, refined to the
    view of one of its present constructors. -/
private theorem SharedSubtype.variants_pullback_form
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial : Ty}
    {T : String} {c : Nat} {V : List (Option (List Ty))}
    {υs σs targetFields : List Ty}
    (hD : D.WellFormed) (hw : initial.WellFormed D Δ)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hσ : Variants.lookup V c = some σs)
    (hbase : SharedSubtype D Δ Γ initial (.variants T υs V))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields))
    (hwsF : source.WellFormed D Δ) (hinh : NoEmptyView D Δ Γ source) :
    ∃ τs initialFields,
      ConstructorRefines D initial (.cons T c τs initialFields) ∧
      (∀ ηs, ResStable D Γ (.cons T c τs initialFields) (.cons T c τs ηs) →
        ResStable D Γ initial (.cons T c τs ηs)) ∧
      SharedSubtype D Δ Γ (.cons T c τs initialFields) (.cons T c υs σs) ∧
      SharedSubtype D Δ Γ source (.cons T c τs initialFields) := by
  have hh := LLBCA.sharedAdtHead_back hbase rfl
  have hcl : initial.Closed := Ty.WellFormed.closed _ hw
  have hbw := hbase.wf_fwd hD hw
  obtain ⟨-, ⟨T_d, hT, -, hlenV, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hbw.toL
  have hc : c < T_d.constructors.length := hlenV ▸ Variants.lt_length_of_lookup hσ
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.toShape
      simp only [Ty.shape, Shape.adt.injEq] at he
      cases he.1
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
      have hex := SharedSubtype.adt_variants_exists hbase hD hT hc hw
      obtain ⟨hbelow, -, -⟩ := SharedSubtype.constructor_common_refinement_of_subtype (.refl)
        (Γ := Γ) (c := c) hD hT hc hex hw
      have hcons := SubtypeM.trans hbelow hbase
      exact ⟨_, _, ConstructorRefines.fold hT hc hex, fun _ h => .of_fold_cons hT h,
        SharedSubtype.cons_variants_select hcons hD (hbelow.wf_bwd hD hw) hσ,
        hold.select_constructor hD hT hex hw hnew hwsF hinh⟩
  | cons U n ts vs =>
      have he := hbase.toShape
      simp only [Ty.shape, Shape.adt.injEq] at he
      cases he.1
      cases hold.common_source_cons_index hnew hD hwsF.toV hinh
      exact ⟨_, _, .refl D _, fun _ h => h, hbase.cons_variants_select hD hw hσ, hold⟩
  | variants U ts W =>
      have he := hbase.toShape
      simp only [Ty.shape, Shape.adt.injEq] at he
      cases he.1
      obtain ⟨ws, hws, hsel⟩ := hold.select_constructor_variants hD hT hw hnew hwsF hinh
      have hcv : SharedSubtype D Δ Γ (.cons T c ts ws) (.variants T ts W) :=
        SubtypeM.cons_to_variants_lookup hw hws
      exact ⟨ts, ws, ConstructorRefines.variants_refl hws, fun _ h => .of_variants_cons hws h,
        SharedSubtype.cons_variants_select (SubtypeM.trans hcv hbase) hD (hcv.wf_bwd hD hw) hσ,
        hsel⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | fnPtr => cases hh

theorem SharedSubtype.box_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (h : SharedSubtype D Δ Γ source (.box target)) :
    ∃ inner, source = .box inner ∧ SharedSubtype D Δ Γ inner target := by
  obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 0 none [target] rfl
  cases source with
  | symbolic | ifThenElse => simp [accessFields] at ha
  | box v =>
      simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨v, rfl, hs.get (i := 0) (by simp) (by simp)⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | adt | cons | variants | bot | fnPtr =>
      simp [accessFields] at ha

theorem SharedSubtype.mutBorrow_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise target : Ty} {β : Lifetime}
    (hdβ : ¬ LftDead Γ (some β))
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreservedLoan : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (hreservedBorrow : ∀ α p β f, source ≠ .resBorrow α p β f)
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some (.free β)) promise target)) :
    ∃ α : Lifetime, ∃ p inner, source = .mutBorrow (some (.free α)) p inner ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ promise p ∧
      SharedSubtype D Δ Γ inner target := by
  classical
  obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 2 (some β) [target]
    (by simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdβ])
  cases source with
  | symbolic | ifThenElse => simp [accessFields] at ha
  | mutBorrow α p inner =>
      by_cases hd : LftDead Γ (LftVar.toFree? α)
      · simp only [accessFields, ↓reduceIte, if_pos hd, reduceCtorEq] at ha
      · simp only [accessFields, ↓reduceIte, if_neg hd, Option.some.injEq,
          Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩
        have hc := h.mutBorrow_promise hdβ
        rcases α with _ | ⟨a⟩ | b
        · exact (hd (.emptyDead rfl)).elim
        · exact ⟨a, p, inner, rfl, hge, hc, hs.get (i := 0) (by simp) (by simp)⟩
        · exact (hd (.emptyDead rfl)).elim
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreservedLoan α p current β f rfl).elim
  | resBorrow α p β f => exact (hreservedBorrow α p β f rfl).elim
  | lit | var | tuple | box | shrBorrow | adt | cons | variants | bot | fnPtr =>
      simp [accessFields] at ha

theorem SharedSubtype.shrBorrow_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty} {β : Lifetime}
    (hdβ : ¬ LftDead Γ (some β))
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some (.free β)) target)) :
    ∃ α : Lifetime, ∃ inner, source = .shrBorrow (some (.free α)) inner ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ inner target := by
  classical
  obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 3 (some β) [target]
    (by simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdβ])
  cases source with
  | symbolic | ifThenElse => simp [accessFields] at ha
  | shrBorrow α inner =>
      by_cases hd : LftDead Γ (LftVar.toFree? α)
      · simp only [accessFields, ↓reduceIte, if_pos hd, reduceCtorEq] at ha
      · simp only [accessFields, ↓reduceIte, if_neg hd, Option.some.injEq,
          Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩
        rcases α with _ | ⟨a⟩ | b
        · exact (hd (.emptyDead rfl)).elim
        · exact ⟨a, inner, rfl, hge, hs.get (i := 0) (by simp) (by simp)⟩
        · exact (hd (.emptyDead rfl)).elim
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | box | mutBorrow | resBorrow | adt | cons | variants | bot | fnPtr =>
      simp [accessFields] at ha

theorem SharedSubtype.tuple_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Ty} {types : List Ty}
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (h : SharedSubtype D Δ Γ source (.tuple types)) :
    ∃ fields, source = .tuple fields ∧ ∃ hlen : fields.length = types.length,
      ∀ i (hi : i < fields.length), SharedSubtype D Δ Γ fields[i] types[i] := by
  obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 1 none types rfl
  cases source with
  | symbolic | ifThenElse => simp [accessFields] at ha
  | tuple vs =>
      simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨vs, rfl, hs.length_eq,
        fun i hi => hs.get hi (by simpa only [hs.length_eq] using hi)⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | box | mutBorrow | shrBorrow | resBorrow | adt | cons | variants | bot | fnPtr =>
      simp [accessFields] at ha

@[simp] private theorem map_toFree?_map_ofOpt (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map LftVar.toFree? = αs := by
  simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id']

private theorem values_closed_mem :
    ∀ {τs : List Ty}, Tys.ClosedIn [] τs → ∀ τ ∈ τs, τ.Closed
  | [], _, _, hτ => by simp at hτ
  | σ :: σs, h, τ, hτ => by
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact h.1
      · exact values_closed_mem h.2 τ hτ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Pull constructor-only information into a second, already narrower view,
    retaining its own arguments. The common source rules out incompatible
    constructor choices. The refinement `base → target` changes the reservation view of a
    reserved borrow only under a dead reservation (`hres`), and so does the result: the
    reservation view of a live reserved borrow is not accessible, so `hco` says nothing about
    the source below it (where an empty set of variants is allowed), and no `ζ` would exist
    in general for a change there. -/
theorem SharedSubtype.constructor_pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial base target : Ty}
    (hD : D.WellFormed)
    (hw : initial.WellFormed D Δ) (hicl : initial.Closed) (hli : initial.ValidLifetimes Γ)
    (hlb : base.ValidLifetimes Γ) (hbc : base.Closed)
    (hbase : SharedSubtype D Δ Γ initial base) (hctor : ConstructorRefines D base target)
    (hres : ResStable D Γ base target)
    (hold : SharedSubtype D Δ Γ source initial) (hnew : SharedSubtype D Δ Γ source target)
    (hwsF : source.WellFormed D Δ) (hco : AccessCoherent D Δ Γ source) :
    ∃ ζ, ConstructorRefines D initial ζ ∧ ResStable D Γ initial ζ ∧
      SharedSubtype D Δ Γ source ζ ∧ SharedSubtype D Δ Γ ζ target := by
  classical
  by_cases hready : SharedSubtype D Δ Γ initial target
  · exact ⟨initial, .refl D initial, .refl D Γ initial, hold, hready⟩
  have hchanged : target ≠ base := by
    intro he
    subst target
    exact hready hbase
  have hhead := hbase.constructor_head hli hicl hlb hbc (hctor.head_of_ne hchanged)
  have hws : source.WellFormedL D Δ := (hold.wellFormedL_iff hD).mpr hw.toL
  have hwb : base.WellFormedV D Δ := (hbase.wf_fwd hD hw).toV
  have hlt := (hctor.initial_supportRec hD hwb).1 Γ hlb
  have hwt : target.WellFormedL D Δ := (hnew.wellFormedL_iff hD).mp hws
  have hwbF : base.WellFormed D Δ := hbase.wf_fwd hD hw
  have hwtF : target.WellFormed D Δ := hnew.wf_fwd hD hwsF
  have hscl : source.Closed := (hold.closed_iff hD).mpr hicl
  have hslc : source.LCv [] := hscl.toLCv
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hhead.elim
      | none =>
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
          have hfw := (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
          obtain ⟨s, hpath, hs, rebuild⟩ := hold.resLoan_future_lens hD hwsF hw hli
          have hcoS : AccessCoherent D Δ Γ s := hco.mono (hpath.toShared hwsF)
          have hwS := hpath.wellFormed hwsF
          have hsize := hpath.size_le
          have lift {ν : Ty} (hc : ConstructorRefines D f ν) (hr : ResStable D Γ f ν)
              (hv : SharedSubtype D Δ Γ s ν) :
              ConstructorRefines D (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none f)
                (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν) ∧
              ResStable D Γ (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none f)
                (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν) ∧
              SharedSubtype D Δ Γ source
                (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν) ∧
              (Ty.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν).WellFormed D Δ := by
            have hcf := hc.resLoan_future (α := (a₀ >>= fun x => pure (LftVar.free x))) (p := p)
              (c := c)
            exact ⟨hcf, by simpa only [ResStable] using hr,
              rebuild ν (hc.sharedSubtypeRec hD hfw) hv, hcf.wellFormed hD hw⟩
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 | h_11 =>
              have hb := (InitialLoanPath.resLoan (β := none) rfl (.emptyDead rfl) (.refl rfl)).project_observation
                hw hbase hlb hbc trivial
              have hn := hwhole.project_loan_pathRec hD hwbF hlb hpath hwsF (SubtypeM.trans hs hb) hnew
              obtain ⟨ν, hc, hr, hv, ht⟩ :=
                constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole
                    hres hs hn hwS hcoS
              obtain ⟨hcf, hrf, hv', hw'⟩ := lift hc hr hv
              exact ⟨_, hcf, hrf, hv', SubtypeM.trans
                ((InitialLoanPath.resLoan (β := none) rfl (.emptyDead rfl) (.refl rfl)).toShared hw') ht⟩
          case h_4 =>
              have hb := SubtypeM.trans hbase (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl)
                  (.refl))
              have hn := SubtypeM.trans hnew (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) (.refl
                  ))
              simp only [ResStable] at hres
              obtain ⟨ν, hc, hr, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2
                  hbc.2 hb hctor hres hold hn hwsF hco
              exact ⟨ν, hc, hr, hv, .sharedMutLoanRightOld rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ
                  none))⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := SubtypeM.trans hbase (.sharedShrLoanLeftOld rfl rfl rfl (.refl))
              have hn := SubtypeM.trans hnew (.sharedShrLoanLeftOld rfl rfl rfl (.refl))
              simp only [ResStable] at hres
              obtain ⟨ν, hc, hr, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2
                  hbc.2 hb hctor hres hold hn hwsF hco
              exact ⟨ν, hc, hr, hv, .shrLoanRightOld rfl rfl ht.of_empty_alpha⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hn := SubtypeM.trans hnew
                ((InitialLoanPath.resLoan (α := o₀) (β := none) rfl (.emptyDead rfl) (.refl rfl)).toShared
                  hwtF)
              cases o₀ with
              | none =>
                  have hb := SubtypeM.trans hbase
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl (.emptyDead rfl)
                      (.refl rfl)).toShared hwbF)
                  simp only [ResStable] at hres
                  obtain ⟨ν, hc, hr, hv, ht⟩ :=
                    constructor_pullback hD hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor
                        hres hold hn hwsF hco
                  have hh := Ty.WellFormed.resLoan_iff.mp hwtF
                  exact ⟨ν, hc, hr, hv, SubtypeM.trans
                    (.sharedMutLoanRightOld rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
                    (.resLoanDeadRight rfl rfl (by decide) (.emptyDead rfl) hh.1 (hh.1.symm.trans hh.2.1))⟩
              | some observer =>
                  rcases hbase.resLoan_initial_cases (β := none) hw (Ty.WellFormed.resLoan_iff.mp hwbF).2.2.1
                    (LftValidV_free.mp hlb.unfoldStep.1) hD with
                    ⟨hd, hα, hp, hcurrent, hb⟩ | ⟨hd, hb⟩
                  · have hn' := hctor.project_loan_pathRec hD
                      (Ty.WellFormed.resLoan_iff.mp hwbF).2.2.2.2.1 hlb.unfoldStep.2.2.2.2
                      hpath hwsF (SubtypeM.trans hs hb) hn
                    simp only [ResStable] at hres
                    obtain ⟨ν, hc, hr, hv, ht⟩ :=
                      constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2
                        hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hres hs hn' hwS hcoS
                    obtain ⟨hcf, hrf, hv', hw'⟩ := lift hc hr hv
                    exact ⟨_, hcf, hrf, hv', .sharedResLoan rfl (β := none) (β' := none) rfl rfl hα
                        (.refl) hp hcurrent.of_empty_alpha ht⟩
                  · have hn' := hwhole.project_loan_pathRec hD hwbF hlb
                      hpath hwsF (SubtypeM.trans hs hb) hnew
                    obtain ⟨ν, hc, hr, hv, ht⟩ :=
                      constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb
                        hwhole hres hs hn' hwS hcoS
                    obtain ⟨hcf, hrf, hv', hw'⟩ := lift hc hr hv
                    exact ⟨_, hcf, hrf, hv', SubtypeM.trans
                      ((InitialLoanPath.resLoan (β := none) rfl (.emptyDead rfl) (.refl rfl)).toShared hw') ht⟩
          case h_10 =>
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
              subst ho
              obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := hbase.resLoan_resBorrow_future (β := none) hD hw hicl.toLCv
                (LftValidV_free.mp hlb.unfoldStep.2.1)
              have hn := hwhole.project_loan_pathRec hD hwbF hlb hpath hwsF (SubtypeM.trans hs hb) hnew
              obtain ⟨ν, hc, hr, hv, ht⟩ :=
                constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole
                    hres hs hn hwS hcoS
              obtain ⟨hcf, hrf, hv', hw'⟩ := lift hc hr hv
              exact ⟨_, hcf, hrf, hv', SubtypeM.trans
                ((InitialLoanPath.resLoan (β := none) rfl (.emptyDead rfl) (.refl rfl)).toShared hw') ht⟩
          case h_12 => exact (hchanged hctor).elim
    · cases β with
      | none => exact hhead.elim
      | some β =>
          obtain ⟨β, rfl⟩ := LftVar.free_of_LC_nil hicl.2.2.1
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
          have hpw := (Ty.WellFormed.resBorrow_iff.mp hw).2.1
          obtain ⟨s, hsource, hs, rebuild⟩ := hold.resBorrow_initial_projectionRec hD hwsF hslc (LftValidV_free.mp hli.unfoldStep.2.1)
          have hwS := Ty.borrowCurrent_wellFormed hwsF hsource
          have hvalidS : (Ty.mutBorrow (some β) f p).ValidLifetimes Γ :=
            BC.Ty.ValidLifetimes.ofUnfoldStep
              ⟨hli.unfoldStep.2.1, hli.unfoldStep.2.2.2, hli.unfoldStep.2.2.1⟩
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_3 | h_6 | h_7 | h_8 | h_11 =>
              have he := hbase.toShape
              simp only [Ty.shape, reduceCtorEq] at he
          case h_2 =>
              obtain ⟨rfl, rfl, hctor⟩ := hctor
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
              subst ho
              obtain ⟨hα, hβ, hf, hb⟩ := hbase.resBorrow_view (β := some _) (LftValidV_free.mp hlb.unfoldStep.1)
              obtain ⟨s', he, hn⟩ := hnew.borrowCurrent (LftValidV_free.mp hlt.unfoldStep.1)
              have heq : s = s' := Option.some.inj (hsource.symm.trans he)
              subst s'
              have hcoS : AccessCoherent D Δ Γ s := hco.resBorrow_current hα hvalidS rebuild
              simp only [ResStable] at hres
              obtain ⟨ν, hc, hr, hv, ht⟩ :=
                constructor_pullback hD hpw hicl.2.1 hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2
                    hbc.2.2 hb hctor hres hs hn hwS hcoS
              exact ⟨_, hc.resBorrow_current, .resBorrow_dead hα hr, rebuild ν hv,
                SubtypeM.trans (.resBorrowActivate rfl rfl (by decide) hα)
                  (.mutBorrow rfl rfl hβ hf
                      ht.of_empty_alpha)⟩
          case h_4 =>
              have hb := SubtypeM.trans hbase (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl)
                  (.refl))
              have hn := SubtypeM.trans hnew (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) (.refl
                  ))
              simp only [ResStable] at hres
              obtain ⟨ν, hc, hr, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2
                  hbc.2 hb hctor hres hold hn hwsF hco
              exact ⟨ν, hc, hr, hv, .sharedMutLoanRightOld rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ
                  none))⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := SubtypeM.trans hbase (.sharedShrLoanLeftOld rfl rfl rfl (.refl))
              have hn := SubtypeM.trans hnew (.sharedShrLoanLeftOld rfl rfl rfl (.refl))
              simp only [ResStable] at hres
              obtain ⟨ν, hc, hr, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2
                  hbc.2 hb hctor hres hold hn hwsF hco
              exact ⟨ν, hc, hr, hv, .shrLoanRightOld rfl rfl ht.of_empty_alpha⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              cases o₀ with
              | some observer =>
                  obtain ⟨a, p', c', b, f', hp, hrest⟩ :=
                    hbase.resLoan_initial_projection hD (LftValidV_free.mp hlb.unfoldStep.1)
                  cases hp with
                  | refl he => cases he
                  | mutLoan he | shrLoan he | resLoan he => cases he
              | none =>
                  have hb := SubtypeM.trans hbase
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl (.emptyDead rfl)
                      (.refl rfl)).toShared hwbF)
                  have hn := SubtypeM.trans hnew
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl (.emptyDead rfl)
                      (.refl rfl)).toShared hwtF)
                  simp only [ResStable] at hres
                  obtain ⟨ν, hc, hr, hv, ht⟩ :=
                    constructor_pullback hD hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor
                        hres hold hn hwsF hco
                  have hh := Ty.WellFormed.resLoan_iff.mp hwtF
                  exact ⟨ν, hc, hr, hv, SubtypeM.trans
                    (.sharedMutLoanRightOld rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
                    (.resLoanDeadRight rfl rfl (by decide) (.emptyDead rfl) hh.1 (hh.1.symm.trans hh.2.1))⟩
          case h_10 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
              subst ho
              obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              simp only [ResStable, LftVar.toFree?_monadLift] at hres
              obtain ⟨hα, hβ, hf, hb⟩ := hbase.resBorrow_components (β := some _) (LftValidV_free.mp hlb.unfoldStep.2.1)
              obtain ⟨s', he, hn, rebuild'⟩ := hnew.resBorrow_initial_projectionRec hD hwsF hslc (LftValidV_free.mp hlt.unfoldStep.2.1)
              have heq : s = s' := Option.some.inj (hsource.symm.trans he)
              subst s'
              /- The reservation view changes (`hchanged`), so `hres` makes the base's reservation
                 lifetime `r₀`, hence the initial's `a₀ ≤ r₀`, dead: the reservation view of
                 `initial` is accessible and `hco` covers the source's current `s`. -/
              have hdead : LftDead Γ a₀ := by
                rcases hres.1 with hd | heq
                · exact hd.leDead hα
                · subst heq
                  exact (hchanged rfl).elim
              have hcoS : AccessCoherent D Δ Γ s := hco.resBorrow_current hdead hvalidS rebuild
              obtain ⟨ν, hc, hr, hv, ht⟩ :=
                constructor_pullback hD hpw hicl.2.1 hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2.1
                  hbc.2.1 hb hctor hres.2 hs hn hwS hcoS
              exact ⟨_, hc.resBorrow_current, .resBorrow_dead hdead hr, rebuild ν hv,
                .resBorrow rfl rfl hα hβ ht.of_empty_alpha hf⟩
          case h_12 => exact (hchanged hctor).elim
  by_cases hmutI : ∃ α v, initial = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hhead.elim
    | none =>
        have hwi := (Ty.WellFormed.mutLoan_iff.mp hw).1
        have hb := SubtypeM.trans
          (SubtypeM.sharedMutLoanRightOld (α := none) rfl rfl rfl .refl) hbase
        have hs := SubtypeM.trans hold
          (SubtypeM.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) .refl)
        obtain ⟨ζ, hc, hr, hs, ht⟩ :=
          constructor_pullback hD hwi hicl.2 hli.unfoldStep.2 hlb hbc hb hctor hres hs hnew hwsF
            hco
        have hc' : ConstructorRefines D (.mutLoan none inner) (.mutLoan none ζ) := by
          rw [ConstructorRefines]
          exact hc
        have hr' : ResStable D Γ (.mutLoan none inner) (.mutLoan none ζ) := by
          simpa only [ResStable] using hr
        exact ⟨_, hc', hr',
          .sharedMutLoanRightOld (α := none) rfl rfl rfl (hs.mono (Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) ht⟩
  by_cases hshrI : ∃ α v, initial = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrI
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
    have hwi := (Ty.WellFormed.shrLoan_iff.mp hw).1
    have hb := SubtypeM.trans
      (SubtypeM.shrLoanRightOld rfl rfl (.refl)) hbase
    have hs := SubtypeM.trans hold
      (SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
    obtain ⟨ζ, hc, hr, hs, ht⟩ :=
      constructor_pullback hD hwi hicl.2 hli.unfoldStep.2 hlb hbc hb hctor hres hs hnew hwsF hco
    have hc' : ConstructorRefines D (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) inner)
        (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) ζ) := by
      rw [ConstructorRefines]
      exact ⟨rfl, hc⟩
    have hr' : ResStable D Γ (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) inner)
        (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) ζ) := by
      simpa only [ResStable] using hr
    exact ⟨_, hc', hr', .shrLoanRightOld rfl rfl hs.of_empty_alpha, .sharedShrLoanLeftOld rfl rfl
        rfl ht⟩
  by_cases hmutS : ∃ α v, source = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutS
    have hwI := (Ty.WellFormed.mutLoan_iff.mp hwsF).1
    have hd := hold.constructor_mutLoan_dead rfl hli hicl hhead
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hscl.1
    rw [LftVar.toFree?_monadLift] at hd
    have hs := SubtypeM.trans
      (SubtypeM.sharedMutLoanRightOld rfl rfl rfl (.refl)) hold
    have ht := SubtypeM.trans
      (SubtypeM.sharedMutLoanRightOld rfl rfl rfl (.refl)) hnew
    obtain ⟨ζ, hc, hr, hs, ht⟩ :=
      constructor_pullback hD hw hicl hli hlb hbc hbase hctor hres hs ht hwI (hco.mono
          (.mutLoanDeadLeftOld rfl rfl (by decide) hd .refl))
    exact ⟨ζ, hc, hr, .mutLoanDeadLeftOld rfl rfl (by decide) hd hs, ht⟩
  by_cases hshrS : ∃ α v, source = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrS
    have hwI := (Ty.WellFormed.shrLoan_iff.mp hwsF).1
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hscl.1
    have hs := SubtypeM.trans
      (SubtypeM.shrLoanRightOld rfl rfl (.refl)) hold
    have ht := SubtypeM.trans
      (SubtypeM.shrLoanRightOld rfl rfl (.refl)) hnew
    obtain ⟨ζ, hc, hr, hs, ht⟩ :=
      constructor_pullback hD hw hicl hli hlb hbc hbase hctor hres hs ht hwI (hco.mono
          (.sharedShrLoanLeftOld rfl rfl rfl .refl))
    exact ⟨ζ, hc, hr, .sharedShrLoanLeftOld rfl rfl rfl hs, ht⟩
  have hmi : ∀ α v, initial ≠ .mutLoan α v := fun α v he => hmutI ⟨α, v, he⟩
  have hsi : ∀ α v, initial ≠ .shrLoan α v := fun α v he => hshrI ⟨α, v, he⟩
  have hri : ∀ α p current β f, initial ≠ .resLoan α p current β f :=
    fun α p current β f he => hreserved (.inl ⟨α, p, current, β, f, he⟩)
  have hrbi : ∀ α p β f, initial ≠ .resBorrow α p β f :=
    fun α p β f he => hreserved (.inr ⟨α, p, β, f, he⟩)
  unfold ConstructorRefines at hctor
  split at hctor
  case h_1 =>
      rename_i oldChild newChild
      obtain ⟨i, rfl, hbi⟩ := hbase.box_source hmi hsi hri
      obtain ⟨s, heS, hsnorm, hsi⟩ := hold.box_source_view hwsF
      obtain ⟨s', heT, _, hst⟩ := hnew.box_source_view hwsF
      cases Ty.box.inj (heS.symm.trans heT)
      obtain ⟨ζ, hc, hr, hs, ht⟩ :=
        constructor_pullback (source := s) (initial := i) (base := oldChild) (target := newChild)
          hD (Ty.WellFormed.box_iff.mp hw) hicl
          hli.unfoldStep hlb.unfoldStep hbc hbi hctor (by simpa only [ResStable] using hres)
          hsi hst
          (Ty.WellFormed.box_iff.mp (hsnorm.wf_fwd hD hwsF)) (AccessCoherent.box (hco.mono hsnorm))
      have hc' : ConstructorRefines D (.box i) (.box ζ) := by
        rw [ConstructorRefines]
        exact hc
      have hr' : ResStable D Γ (.box i) (.box ζ) := by
        simpa only [ResStable] using hr
      exact ⟨_, hc', hr', SubtypeM.trans hsnorm (.box rfl rfl hs), .box rfl rfl ht⟩
  case h_2 =>
      obtain ⟨rfl, rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, p, i, rfl, hgeI, hpI, hbi⟩ :=
        hbase.mutBorrow_source (LftValid.not_dead (BC.LftValid_some.mpr ((LftValidV_free.mp hlb.unfoldStep.1)))) hmi hsi hri hrbi
      obtain ⟨b, q, s, heS, hsnorm, hgeS, hpS, hsi⟩ := hold.mutBorrow_source_view hwsF (LftValidV_free.mp hli.unfoldStep.1)
      obtain ⟨b', q', s', heT, _, hgeT, hpT, hst⟩ := hnew.mutBorrow_source_view hwsF (LftValidV_free.mp hlt.unfoldStep.1)
      obtain ⟨heβ, rfl, rfl⟩ := Ty.mutBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      simp only [ResStable] at hres
      obtain ⟨ζ, hc, hr, hs, ht⟩ :=
        constructor_pullback hD (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hicl.2.2
          hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hres hsi hst
          (Ty.WellFormed.mutBorrow_iff.mp (hsnorm.wf_fwd hD hwsF)).2.2.1
          (AccessCoherent.mutBorrow_target (hco.mono hsnorm) hgeT hpT hlt)
      have hc' : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      have hr' : ResStable D Γ (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
        simpa only [ResStable] using hr
      exact ⟨_, hc', hr', SubtypeM.trans hsnorm
          (.mutBorrow rfl rfl hgeS hpS
              hs.of_empty_alpha),
        .mutBorrow rfl rfl hgeI hpI ht.of_empty_alpha⟩
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, i, rfl, hgeI, hbi⟩ :=
        hbase.shrBorrow_source (LftValid.not_dead (BC.LftValid_some.mpr ((LftValidV_free.mp hlb.unfoldStep.1)))) hmi hsi hri
      obtain ⟨b, s, heS, hsnorm, hgeS, hsi⟩ := hold.shrBorrow_source_view hwsF (LftValidV_free.mp hli.unfoldStep.1)
      obtain ⟨b', s', heT, _, hgeT, hst⟩ := hnew.shrBorrow_source_view hwsF (LftValidV_free.mp hlt.unfoldStep.1)
      obtain ⟨heβ, rfl⟩ := Ty.shrBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      simp only [ResStable] at hres
      obtain ⟨ζ, hc, hr, hs, ht⟩ :=
        constructor_pullback hD (Ty.WellFormed.shrBorrow_iff.mp hw).1 hicl.2
          hli.unfoldStep.2 hlb.unfoldStep.2 hbc.2 hbi hctor hres hsi hst
          (Ty.WellFormed.shrBorrow_iff.mp (hsnorm.wf_fwd hD hwsF)).1
          (AccessCoherent.shrBorrow_target (hco.mono hsnorm) hgeT hlt)
      have hc' : ConstructorRefines D (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, hc⟩
      have hr' : ResStable D Γ (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        simpa only [ResStable] using hr
      exact ⟨_, hc', hr', SubtypeM.trans hsnorm (.shrBorrow rfl rfl hgeS hs),
        .shrBorrow rfl rfl hgeI ht⟩
  case h_4 =>
      have hb := SubtypeM.trans hbase
        (SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) (.refl))
      have ht := SubtypeM.trans hnew
        (SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) (.refl))
      simp only [ResStable] at hres
      obtain ⟨ζ, hc, hr, hs, ht⟩ :=
        constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hres hold ht hwsF hco
      exact ⟨ζ, hc, hr, hs, .sharedMutLoanRightOld rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      have hb := SubtypeM.trans hbase
        (SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
      have ht := SubtypeM.trans hnew
        (SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
      simp only [ResStable] at hres
      obtain ⟨ζ, hc, hr, hs, ht⟩ :=
        constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hres hold ht hwsF hco
      exact ⟨ζ, hc, hr, hs, .shrLoanRightOld rfl rfl ht.of_empty_alpha⟩
  case h_6 =>
      obtain ⟨hlenBT, hcf⟩ := hctor
      rename_i baseFields targetFields
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi hri
      obtain ⟨sourceFields, heS, hsnorm, hsi⟩ := hold.tuple_source_view hwsF
      obtain ⟨sourceFields', heT, _, hst⟩ := hnew.tuple_source_view hwsF
      cases Ty.tuple.inj (heS.symm.trans heT)
      have hlenSI := hsi.length_eq
      have hlenST := hst.length_eq
      simp only [ResStable] at hres
      have hresult (i : Fin targetFields.length) :
          ∃ ζ, ConstructorRefines D initialFields[i.val] ζ ∧
            ResStable D Γ initialFields[i.val] ζ ∧
            SharedSubtype D Δ Γ sourceFields[i.val] ζ ∧
            SharedSubtype D Δ Γ ζ targetFields[i.val] := by
        have hiNew := i.isLt
        have hiInitial : i.val < initialFields.length := by omega
        have hiBase : i.val < baseFields.length := by omega
        have hiSource : i.val < sourceFields.length := by omega
        exact constructor_pullback hD
          ((Ty.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
          (values_closed_mem hicl _ (List.getElem_mem hiInitial))
          (Tys.ValidLifetimes.getElem hli.unfoldStep i.val hiInitial)
          (Tys.ValidLifetimes.getElem hlb.unfoldStep i.val hiBase)
          (Tys.LC_iff.mp hbc _ (List.getElem_mem hiBase))
          (hbi i.val hiInitial) (hcf i.val hiNew hiBase) (hres i.val hiNew hiBase)
          (hsi.get hiSource hiInitial) (hst.get hiSource hiNew)
          (Ty.WellFormed.tuple_iff.mp (hsnorm.wf_fwd hD hwsF) _ (List.getElem_mem hiSource))
          (AccessCoherent.tuple_field_target hiSource hlenST (hco.mono hsnorm)
            (fun j hj => hst.get hj (by omega)) hlt.unfoldStep)
      choose values hcr hrs hs ht using hresult
      let newFields := List.ofFn values
      have hlenNew : newFields.length = targetFields.length := by simp [newFields]
      have hc : ConstructorRefines D (.tuple initialFields) (.tuple newFields) := by
        rw [ConstructorRefines]
        refine ⟨by omega, ?_⟩
        intro i hi hi'
        have hiNew : i < targetFields.length := by omega
        simpa only [newFields, List.getElem_ofFn] using hcr ⟨i, hiNew⟩
      have hr : ResStable D Γ (.tuple initialFields) (.tuple newFields) := by
        simp only [ResStable]
        intro i hi hi'
        have hiNew : i < targetFields.length := by omega
        simpa only [newFields, List.getElem_ofFn] using hrs ⟨i, hiNew⟩
      refine ⟨_, hc, hr, SubtypeM.trans hsnorm (.tuple rfl rfl (by omega) ?_),
        .tuple rfl rfl hlenNew ?_⟩
      · intro i hi
        have hiNew : i < targetFields.length := by omega
        simpa only [newFields, List.getElem_ofFn] using hs ⟨i, hiNew⟩
      · intro i hi
        have hiNew : i < targetFields.length := by omega
        simpa only [newFields, List.getElem_ofFn] using ht ⟨i, hiNew⟩
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlenBT, hcf⟩ := hctor
      rename_i baseFields U n υs targetFields
      simp only [ResStable] at hres
      obtain ⟨τs, initialFields, hform, hfold, hbase', hold'⟩ :=
        hbase.cons_pullback_form hD hw hmi hsi hri hold hnew hwsF hco.noEmptyView
      have hw' := hform.wellFormed hD hw
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
      have hli' := (hform.initial_supportRec hD hw.toV).1 Γ hli
      obtain ⟨hT, hc, hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb
      obtain ⟨ηs, hc, hr, hs, ht⟩ :=
        hold'.lift_cons_pullback hD hwsF hnew hlenτ hheader hco hlt.unfoldStep (by
          intro i hiInitial hiNew field hs ht hwfield hcofield
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback hD
            ((Ty.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (values_closed_mem hicl'.2 _ (List.getElem_mem hiInitial))
            (Tys.ValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (Tys.ValidLifetimes.getElem hlb.unfoldStep i hiBase)
            (Tys.LC_iff.mp hbc.2 _ (List.getElem_mem hiBase))
            (hbi i hiInitial) (hcf i hiNew hiBase) (hres i hiNew hiBase) hs ht hwfield hcofield)
      exact ⟨_, hform.trans hc, hfold ηs hr, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hex, hlenBT, hcf⟩ := hctor
      rename_i βs U n υs targetFields
      obtain ⟨βs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hbc.1
      simp only [map_toFree?_map_ofOpt] at hlenBT hcf
      simp only [ResStable, map_toFree?_map_ofOpt] at hres
      have hres := hres T_d hT
      obtain ⟨τs, initialFields, hform, hfold, hbase', hold'⟩ :=
        hbase.adt_pullback_form hD hw hmi hsi hri hT hc hex hold hnew hwsF hco.noEmptyView
      have hw' := hform.wellFormed hD hw
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
      have hli' := (hform.initial_supportRec hD hw.toV).1 Γ hli
      have hlb' := ((ConstructorRefines.fold hT hc hex).initial_supportRec hD hwb).1 Γ hlb
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb'
      obtain ⟨ηs, hc, hr, hs, ht⟩ :=
        hold'.lift_cons_pullback hD hwsF hnew hlenτ hheader hco hlt.unfoldStep (by
          intro i hiInitial hiNew field hs ht hwfield hcofield
          have hiBase : i < (T_d.fieldTypes n βs υs).length := by omega
          exact constructor_pullback hD
            ((Ty.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (values_closed_mem hicl'.2 _ (List.getElem_mem hiInitial))
            (Tys.ValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (Tys.ValidLifetimes.getElem hlb'.unfoldStep i hiBase)
            (TypeDecl.fieldTypes_closed_of_wellFormedV hD hT hwb i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) (hres i hiNew hiBase) hs ht hwfield hcofield)
      exact ⟨_, hform.trans hc, hfold ηs hr, hs, ht⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      cases o₀ with
      | some observer =>
          obtain ⟨a, p, c, b, f, hp, hrest⟩ :=
            hbase.resLoan_initial_projection hD (LftValidV_free.mp hlb.unfoldStep.1)
          cases hp with
          | refl he => exact (hri a p c b f he.symm).elim
          | mutLoan he => exact (hmi _ _ he).elim
          | shrLoan he => exact (hsi _ _ he).elim
          | resLoan he => exact (hri _ _ _ _ _ he).elim
      | none =>
          have hb := SubtypeM.trans hbase
            ((InitialLoanPath.resLoan (α := none) (β := none) rfl (.emptyDead rfl)
              (.refl rfl)).toShared hwbF)
          have hn := SubtypeM.trans hnew
            ((InitialLoanPath.resLoan (α := none) (β := none) rfl (.emptyDead rfl)
              (.refl rfl)).toShared hwtF)
          simp only [ResStable] at hres
          obtain ⟨ν, hc, hr, hv, ht⟩ :=
            constructor_pullback hD hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hres
                hold hn hwsF hco
          have hh := Ty.WellFormed.resLoan_iff.mp hwtF
          exact ⟨ν, hc, hr, hv, SubtypeM.trans
            (.sharedMutLoanRightOld rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight rfl rfl (by decide) (.emptyDead rfl) hh.1 (hh.1.symm.trans hh.2.1))⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
      subst ho
      obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      obtain ⟨a, p, i, rfl, hβ, hf, hb⟩ :=
        hbase.resBorrow_nonloan_source (LftValidV_free.mp hlb.unfoldStep.2.1) hmi hsi hri hrbi
      have hold' : BC.SharedSubtype _ _ _ _ _ := SubtypeM.trans hold (.resBorrowRight (α :=
          none) (β := some a) rfl rfl)
      obtain ⟨s, he, hs, rebuild⟩ := hold'.resBorrow_initial_projectionRec hD hwsF hslc (LftValidV_free.mp hli.unfoldStep.1)
      have hwS := Ty.borrowCurrent_wellFormed hwsF he
      obtain ⟨s', he', hn, rebuild'⟩ := hnew.resBorrow_initial_projectionRec hD hwsF hslc (LftValidV_free.mp hlt.unfoldStep.2.1)
      have heq : s = s' := Option.some.inj (he.symm.trans he')
      subst s'
      have hcoS : AccessCoherent D Δ Γ s :=
        hco.resBorrow_current (α := none) (.emptyDead rfl) hli rebuild
      simp only [ResStable] at hres
      obtain ⟨ν, hc, hr, hv, ht⟩ := constructor_pullback hD
        (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hicl.2.2 hli.unfoldStep.2.2 hlb.unfoldStep.2.2.1
        hbc.2.1 hb hctor hres.2 hs hn hwS hcoS
      have hcf : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ν) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      have hrf : ResStable D Γ (.mutBorrow (some a) p i) (.mutBorrow (some a) p ν) := by
        simpa only [ResStable] using hr
      refine ⟨_, hcf, hrf, SubtypeM.trans (rebuild ν hv)
          (.resBorrowActivate (α := none) (β := some a) rfl rfl (by decide) (.emptyDead rfl)), ?_⟩
      apply SubtypeM.trans (.mutBorrow rfl rfl hβ hf ht.of_empty_alpha)
      exact SubtypeM.trans (.resBorrowRight rfl rfl)
        (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl))
  case h_11 =>
      obtain ⟨rfl, rfl, σs, hσ, hlenBT, hcf⟩ := hctor
      rename_i V U n υs targetFields
      simp only [ResStable] at hres
      have hres := hres σs hσ
      obtain ⟨τs, initialFields, hform, hfold, hbase', hold'⟩ :=
        hbase.variants_pullback_form hD hw hmi hsi hri hσ hold hnew hwsF hco.noEmptyView
      have hw' := hform.wellFormed hD hw
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
      have hli' := (hform.initial_supportRec hD hw.toV).1 Γ hli
      have hmem := Variants.lookup_mem hσ
      have hlb' : (Ty.cons U n υs σs).ValidLifetimes Γ :=
        Ty.ValidLifetimes_cons.mpr ((Ty.ValidLifetimes_variants.mp hlb) σs hmem)
      have hbcV := hbc
      simp only [Ty.Closed, Ty.ClosedIn, Variants.LC_iff] at hbcV
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb'
      obtain ⟨ηs, hc, hr, hs, ht⟩ :=
        hold'.lift_cons_pullback hD hwsF hnew hlenτ hheader hco hlt.unfoldStep (by
          intro i hiInitial hiNew field hs ht hwfield hcofield
          have hiBase : i < σs.length := by omega
          exact constructor_pullback hD
            ((Ty.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (values_closed_mem hicl'.2 _ (List.getElem_mem hiInitial))
            (Tys.ValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (Tys.ValidLifetimes.getElem hlb'.unfoldStep i hiBase)
            (hbcV.2 σs hmem _ (List.getElem_mem hiBase))
            (hbi i hiInitial) (hcf i hiNew hiBase) (hres i hiNew hiBase) hs ht hwfield hcofield)
      exact ⟨_, hform.trans hc, hfold ηs hr, hs, ht⟩
  case h_12 =>
      cases hctor
      exact (hready hbase).elim
termination_by (sizeOf target, sizeOf initial + sizeOf source)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    first
    | apply Prod.Lex.left
      first
      | omega
      | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
        omega
    | apply Prod.Lex.right
      omega

/-- A type reachable from a function-pointer type by shared subtyping has no
    constructor-sensitive observation head. -/
theorem Ty.FnReachable.not_constructorHead :
    ∀ {τ : Ty}, τ.FnReachable → ¬ τ.ConstructorHead
  | .mutLoan none τ, hr, hh => Ty.FnReachable.not_constructorHead (τ := τ) hr hh
  | .shrLoan _ τ, hr, hh => Ty.FnReachable.not_constructorHead (τ := τ) hr hh
  | .resLoan _ _ _ none τ, hr, hh => Ty.FnReachable.not_constructorHead (τ := τ) hr hh
  | .mutLoan (some _) _, _, hh => by
      simp [Ty.ConstructorHead, Ty.ObservationHead] at hh
  | .resLoan _ _ _ (some _) _, _, hh => by
      simp [Ty.ConstructorHead, Ty.ObservationHead] at hh
  | .fnPtr _ _ _ _, _, hh => by
      simp [Ty.ConstructorHead, Ty.ObservationHead] at hh
  | .bot _, _, hh => by
      simp [Ty.ConstructorHead, Ty.ObservationHead] at hh
  | .lit _, hr, _ | .symbolic _ _, hr, _ | .var _, hr, _ | .box _, hr, _ | .tuple _, hr, _
  | .mutBorrow _ _ _, hr, _ | .shrBorrow _ _, hr, _ | .resBorrow _ _ _ _, hr, _
  | .adt _ _ _, hr, _ | .cons _ _ _ _, hr, _ | .ifThenElse _ _ _, hr, _ => by
      simp [Ty.FnReachable] at hr

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- A physical conditional has no constructor-sensitive shared view with valid
    lifetimes: its views are conditional types, bottoms, ended borrows, and loan
    or reserved wrappers around such views. -/
theorem SharedSubtypeVT.conditional_not_constructorHead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {s b child pin other}, v = .ifThenElse s b child pin other →
      τ.ValidLifetimes Γ → ¬ τ.ConstructorHead := by
  induction h with
  | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
      intro s b child pin other he hl hh
      subst ht
      simp only [BC.Ty.ConstructorHead, BC.Ty.ObservationHead] at hh
  | bot ht =>
      intro s b child pin other he hl hh
      subst ht
      simp only [BC.Ty.ConstructorHead, BC.Ty.ObservationHead] at hh
  | mutBorrowDeadRight ht hd =>
      intro s b child pin other he hl hh
      subst ht
      exact ConstructorHead_not_dead_mutBorrow hd hl hh
  | shrBorrowDeadRight ht hd =>
      intro s b child pin other he hl hh
      subst ht
      exact ConstructorHead_not_dead_shrBorrow hd hl hh
  | @mutLoanRight _ _ _ α _ ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases α with
      | none => exact ih he hl.unfoldStep.2 hh
      | some α => simp [BC.Ty.ConstructorHead, BC.Ty.ObservationHead] at hh
  | shrLoanRight ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      exact ih he hl.unfoldStep.2 hh
  | @resLoanDeadRight _ _ _ _ _ _ α β ht hd hpc hcf hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases β with
      | none => exact ih he (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh
      | some β => simp [BC.Ty.ConstructorHead, BC.Ty.ObservationHead] at hh
  | @resBorrowRight _ _ _ _ _ α β ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases β with
      | none => simp [BC.Ty.ConstructorHead, BC.Ty.ObservationHead] at hh
      | some β =>
          exact ih he (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩)
            (by simp [BC.Ty.ConstructorHead, BC.Ty.ObservationHead])
  | lit hv | var hv | mutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv | folded hv
  | deadMutBorrow hv | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv
  | cyclicResBorrow hv | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv
  | cyclicResLoan hv | activatedResLoan hv | activatedResLoanSkip hv | box hv | tuple hv
  | botBot hv | botEnter hv | shrLoanLeft hv | adt hv | cons hv | symbolicElim hv
  | deadMutBorrowEnter hv | deadShrBorrowEnter hv
  | symbolicSubtype hv | fnPtr hv | variants hv | consVariants hv | variantsAdt hv
  | variantsCons hv =>
      intro s b child pin other he
      rw [hv] at he
      cases he


theorem SharedSubtypeVT.constructor_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} {τ : BC.Ty}
    (hw : v.WellFormed D Δ Γ Α allow)
    (hvl : v.AllValidLifetimes Γ) (htl : τ.ValidLifetimes Γ) (htlc : τ.Closed)
    (hh : τ.ConstructorHead)
    (hchild : ∀ e child, v.preparationChild ≠ some (e, child))
    (hcyclic : ∀ vis ℓ A α future suffix, v ≠ .cyclicMutLoan vis ℓ A α future suffix)
    (hactivatedLoan : ∀ α p c β f child, v ≠ .activatedResLoan α p c β f child)
    (hactivatedBorrow : ∀ α p β f child, v ≠ .activatedResBorrow α p β f child)
    (hconditional : ¬ ∃ s b child other₀ other, v = .ifThenElse s b child other₀ other)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    match τ with
    | .box _ => ∃ child, v = .box child
    | .tuple _ => ∃ fields, v = .tuple fields
    | .mutBorrow (some _) _ _ =>
        (∃ ℓ α₀ α promise₀ promise child, v = .mutBorrow ℓ α₀ α promise₀ promise child) ∨
        (∃ ℓ A α promise₀ promise current₀ current child,
          v = .cyclicMutBorrow ℓ A α promise₀ promise current₀ current child) ∨
        (∃ ℓ A β₀ β future₀ future promise suffix,
          v = .cyclicResBorrow ℓ A β₀ β future₀ future promise suffix) ∨
        (∃ ℓ α₀ β_c promise₀ promise current child,
          v = .pinnedMutBorrow ℓ α₀ β_c promise₀ promise current child)
    | .shrBorrow (some _) _ =>
        ∃ ℓ α₀ initial α current, v = .shrBorrow ℓ α₀ initial α current
    | .cons T c _ _ => (∃ cons αs τs fields ηs ζ φ, v = .adt T c cons αs τs fields ηs ζ φ) ∨
        ∃ τs fields V, v = .variants T c τs fields V
    | _ => True := by
  cases h with
  | lit hv ht | symbolicElim hv ht | symbolicSubtype hv ht
  | ifThenElseTrue hv ht | ifThenElseFalse hv ht => cases ht; trivial
  | fnPtr hv ht => cases ht; trivial
  | var hv ht hx | adt hv ht hd hα hlenτ hc hi hf hlen hs
  | fakeMutLoan hv ht hle hs | shrLoan hv ht hs | botBot hv ht hc
  | bot ht hc | mutLoanRight ht hs | shrLoanRight ht hs | variants hv ht | consVariants hv ht
  | variantsAdt hv ht =>
      cases ht
      trivial
  | tuple hv ht hlen hs => cases ht; exact ⟨_, hv⟩
  | box hv ht hs => cases ht; exact ⟨_, hv⟩
  | cons hv ht hlenτ hc hlen hs => cases ht; exact .inl ⟨_, _, _, _, _, _, _, hv⟩
  | variantsCons hv ht hlenτ hc hlen hs => cases ht; exact .inr ⟨_, _, _, hv⟩
  | mutBorrow hv ht hge hc hs =>
      cases ht
      rename_i ℓ α₀ α β promise₀ promise promise' target child
      cases β with
      | none => trivial
      | some β => exact .inl ⟨ℓ, α₀, α, promise₀, promise, child, hv⟩
  | cyclicMutBorrow hv ht hge hc hs =>
      cases ht
      rename_i ℓ A α β promise₀ promise current₀ current promise' target child
      cases β with
      | none => trivial
      | some β =>
          exact .inr (.inl ⟨ℓ, A, α, promise₀, promise, current₀, current, child, hv⟩)
  | cyclicResBorrow hv ht hge hm hc hs =>
      cases ht
      rename_i future₀ future future' promise current' view suffix ℓ A β₀ β β'
      cases β' with
      | none => trivial
      | some β' => exact .inr (.inr (.inl ⟨ℓ, A, β₀, β, future₀, future, promise, suffix, hv⟩))
  | pinnedMutBorrow hv ht hge hc hs =>
      cases ht
      rename_i ℓ α₀ β_c β promise₀ promise current promise' target child
      cases β with
      | none => trivial
      | some β => exact .inr (.inr (.inr ⟨ℓ, α₀, β_c, promise₀, promise, current, child, hv⟩))
  | folded hv hne hs =>
      cases τ with
      | box | tuple | mutBorrow | shrBorrow =>
          subst hv
          obtain ⟨αs₀, τs₀, rfl⟩ := hw.pinnedHeader_adt
          exact absurd hs.toShape (by simp [BC.Ty.shape])
      | cons =>
          subst hv
          exact (hw.foldedHidden.not_cons hne hs).elim
      | lit | var | mutLoan | shrLoan | resLoan | resBorrow | adt | bot | fnPtr | symbolic
      | ifThenElse | variants => trivial
  | resLoan hv ha hb hp hc hm hs =>
      subst v
      have hd := hs.constructor_resLoan_dead rfl htl htlc hh
      rw [BC.LftVar.toFree?_monadLift] at hd
      exact ((BC.LftDead.leDead hd hb).not_live hvl.2.2.1).elim
  | resBorrow hv ha hb hm hc hs =>
      subst v
      cases τ with
      | symbolic | ifThenElse => trivial
      | variants => trivial
      | box | tuple | cons =>
          have hd := hs.constructor_resBorrow_dead htl htlc trivial
          rw [BC.LftVar.toFree?_monadLift] at hd
          exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | mutBorrow α p c =>
          cases α with
          | none => trivial
          | some =>
              have hd := hs.constructor_resBorrow_dead htl htlc trivial
              rw [BC.LftVar.toFree?_monadLift] at hd
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | shrBorrow α c =>
          cases α with
          | none => trivial
          | some =>
              have hd := hs.constructor_resBorrow_dead htl htlc trivial
              rw [BC.LftVar.toFree?_monadLift] at hd
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | lit | var | mutLoan | shrLoan | resLoan | resBorrow | adt | bot | fnPtr => trivial
  | cyclicResLoan hv hb hm hs =>
      subst v
      have hd := hs.constructor_mutLoan_dead rfl htl htlc hh
      rw [BC.LftVar.toFree?_monadLift] at hd
      exact ((BC.LftDead.leDead hd hb).not_live hvl.1).elim
  | activatedResLoan hv ht hd hp hc hs | activatedResLoanSkip hv hs =>
      exact (hactivatedLoan _ _ _ _ _ _ hv).elim
  | activatedResBorrow hv ht hs | activatedResBorrowSkip hv hs =>
      exact (hactivatedBorrow _ _ _ _ _ hv).elim
  | resLoanDeadRight ht hd hp hc hs | resBorrowRight ht hs =>
      cases ht
      trivial
  | mutBorrowDeadRight ht hd hc =>
      cases ht
      exact (ConstructorHead_not_dead_mutBorrow hd htl hh).elim
  | shrBorrowDeadRight ht hd hc =>
      cases ht
      exact (ConstructorHead_not_dead_shrBorrow hd htl hh).elim
  | shrBorrow hv ht hge hs =>
      cases ht
      rename_i ℓ α₀ initial α β current target
      cases β with
      | none => trivial
      | some β => exact ⟨ℓ, α₀, initial, α, current, hv⟩
  | deadMutBorrow hv ht hge hc hs =>
      subst v
      cases ht
      rename_i α β promise₀ promise current₀ current promise' target cached
      cases β with
      | none => trivial
      | some β =>
          have hd : BC.LftDead Γ α := by
            cases cached with
            | none => exact hw.2.1
            | some _ => exact hw.2.1
          exact (BC.LftValid.not_dead (BC.LftValid_some.mpr ((BC.LftValidV_free.mp htl.unfoldStep.1)))
            (BC.LftDead.leDead hd hge)).elim
  | deadShrBorrow hv ht hge hs =>
      subst v
      cases ht
      rename_i α β initial target child cached
      cases β with
      | none => trivial
      | some β =>
          have hd : BC.LftDead Γ α := by
            cases cached with
            | none => exact hw.1
            | some _ => exact hw.1
          exact (BC.LftValid.not_dead (BC.LftValid_some.mpr ((BC.LftValidV_free.mp htl.unfoldStep.1)))
            (BC.LftDead.leDead hd hge)).elim
  | virtualMutLoanSkip hv hs | deadMutBorrowEnter hv hs | deadShrBorrowEnter hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs =>
      exact (hchild _ _ (by rw [hv]; rfl)).elim
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
      subst v
      have hd := hs.constructor_mutLoan_dead rfl htl htlc hh
      rw [BC.LftVar.toFree?_monadLift] at hd
      exact (not_dead_of_live_le hvl.1 hle hd).elim
  | cyclicMutLoan hv hm hs => exact (hcyclic _ _ _ _ _ _ hv).elim

theorem SharedSubtypeVT.box_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ (.box v) (.box τ)) :
    SharedSubtypeVT D Δ Γ v τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | box hv ht hs => cases hv; cases ht; exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | pinnedMutBorrow | folded
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | botBot | botEnter
  | adt | cons | variants | consVariants | variantsAdt | variantsCons
  | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr
  | deadMutBorrowEnter | deadShrBorrowEnter | shrBorrowDeadRight | mutBorrowDeadRight =>
      simp_all only [reduceCtorEq]

theorem SharedSubtypeVT.mutBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {α : Option Lifetime} {promise₀ promise p τ : BC.Ty} {child : Value}
    (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ (.mutBorrow ℓ α₀ α promise₀ promise child)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ BC.SharedSubtype D Δ.toBC Γ p promise₀ ∧
      SharedSubtypeVT D Δ Γ child τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | mutBorrowDeadRight ht hd hc =>
      injection ht with hβ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ
      exact (hd.not_live hl).elim
  | mutBorrow hv ht hge hc hs =>
      cases hv
      injection ht with hβ hp hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hp hτ
      exact ⟨hge, hc, hs⟩
  | lit | var | tuple | cyclicMutBorrow | deadMutBorrow | pinnedMutBorrow | folded
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr
  | deadMutBorrowEnter | deadShrBorrowEnter | shrBorrowDeadRight
  | variants | consVariants | variantsAdt | variantsCons =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.pmb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime} {β_c : Option Lifetime}
    {promise₀ promise current p τ : BC.Ty} {child : Value}
    (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ (.pinnedMutBorrow ℓ α₀ β_c promise₀ promise current child)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ BC.SharedSubtype D Δ.toBC Γ p promise₀ ∧
      SharedSubtypeVT D Δ Γ child τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | mutBorrowDeadRight ht hd hc =>
      injection ht with hβ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ
      exact (hd.not_live hl).elim
  | pinnedMutBorrow hv ht hge hc hs =>
      cases hv
      injection ht with hβ hp hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hp hτ
      exact ⟨hge, hc, hs⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | folded
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | variants | consVariants | variantsAdt | variantsCons
  | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr
  | deadMutBorrowEnter | deadShrBorrowEnter | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.cmb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {β : Lifetime}
    {α : Option Lifetime} {promise₀ promise current₀ current p τ : BC.Ty} {child : Value}
    (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutBorrow ℓ Α_c α promise₀ promise current₀ current child)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ α (some β) ∧ BC.SharedSubtype D Δ.toBC Γ p promise₀ ∧
      BC.SharedSubtype D Δ.toBC Γ current₀ τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | mutBorrowDeadRight ht hd hc =>
      injection ht with hβ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ
      exact (hd.not_live hl).elim
  | cyclicMutBorrow hv ht hge hc hs =>
      cases hv
      injection ht with hβ hp hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hp hτ
      exact ⟨hge, hc, hs⟩
  | lit | var | tuple | mutBorrow | deadMutBorrow | pinnedMutBorrow | folded
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | variants | consVariants | variantsAdt | variantsCons
  | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr
  | deadMutBorrowEnter | deadShrBorrowEnter | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]


private theorem SharedSubtypeVT.crb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {β₀ β : Lifetime}
    {α : Option Lifetime} {future₀ future promise p τ : BC.Ty} {suffix : List BC.Ty}
    {Α : BC.LftSet} {allow : Bool}
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ α future₀ future promise suffix).WellFormed D Δ Γ Α allow)
    (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ α future₀ future promise suffix)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some β₀) (some β) ∧ BC.SharedSubtype D Δ.toBC Γ p future₀ ∧
      BC.SharedSubtype D Δ.toBC Γ promise τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | mutBorrowDeadRight ht hd hc =>
      injection ht with hβ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ
      exact (hd.not_live hl).elim
  | cyclicResBorrow hv ht hge hm hc hs =>
      cases hv
      injection ht with hβ hp hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hp hτ
      exact ⟨hge, hc, BC.SubtypeM.trans
        ((hw.2.2.2.2.1.mem_subtype hm).toSharedRec) hs⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | pinnedMutBorrow | folded
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | variants | consVariants | variantsAdt | variantsCons
  | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr
  | deadMutBorrowEnter | deadShrBorrowEnter | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]

theorem SharedSubtypeVT.shrBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {α : Option Lifetime} {initial current τ : BC.Ty}
    (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ initial α current) (.shrBorrow (some β) τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ BC.SharedSubtype D Δ.toBC Γ initial τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | shrBorrowDeadRight ht hd hc =>
      injection ht with hβ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ
      exact (hd.not_live hl).elim
  | shrBorrow hv ht hge hs =>
      cases hv
      injection ht with hβ hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hτ
      exact ⟨hge, hs⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | pinnedMutBorrow | folded
  | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | variants | consVariants | variantsAdt | variantsCons
  | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr
  | deadMutBorrowEnter | deadShrBorrowEnter | mutBorrowDeadRight =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.lift_cons_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {c : Nat} {cons : Bool} {αv : Option AdtHeader}
    {τv τs υs initialFields targetFields : List BC.Ty} {values : List Value}
    (hold : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ)
      (.cons T c τs initialFields))
    (hnew : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ)
      (.cons T c υs targetFields))
    (hh : (Value.adt T c cons αv τv values ηs ζ φ).FoldedHidden D)
    (hlenτ : τs.length = υs.length)
    (hheader : ∀ j (hj : j < τs.length), BC.Compat D τs[j] υs[j])
    (hfields : ∀ i (hi : i < values.length) (hiI : i < initialFields.length)
      (hiNew : i < targetFields.length),
      ∃ ξ, BC.ConstructorRefines D initialFields[i] ξ ∧ BC.ResStable D Γ initialFields[i] ξ ∧
        SharedSubtypeVT D Δ Γ values[i] ξ ∧ BC.SharedSubtype D Δ.toBC Γ ξ targetFields[i]) :
    ∃ ξs, BC.ConstructorRefines D (.cons T c τs initialFields) (.cons T c τs ξs) ∧
      BC.ResStable D Γ (.cons T c τs initialFields) (.cons T c τs ξs) ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ) (.cons T c τs ξs) ∧
      BC.SharedSubtype D Δ.toBC Γ (.cons T c τs ξs) (.cons T c υs targetFields) := by
  obtain ⟨rfl, rfl, hlenArgs, hc, hlenI, hsI⟩ := hold.cons_fields hh
  obtain ⟨-, -, hlenArgs', hc', hlenNew, hsNew⟩ := hnew.cons_fields hh
  have hresult (i : Fin values.length) :
      ∃ ξ, BC.ConstructorRefines D initialFields[i.val] ξ ∧
        BC.ResStable D Γ initialFields[i.val] ξ ∧
        SharedSubtypeVT D Δ Γ values[i.val] ξ ∧
        BC.SharedSubtype D Δ.toBC Γ ξ targetFields[i.val] :=
    hfields i.val i.isLt (by omega) (by omega)
  choose types hctor hstable hsource htarget using hresult
  let newFields := List.ofFn types
  have hlen : values.length = newFields.length := by simp [newFields]
  have hcr : BC.ConstructorRefines D (.cons T c τs initialFields)
      (.cons T c τs newFields) := by
    rw [BC.ConstructorRefines]
    refine ⟨rfl, rfl, rfl, hlenI.symm.trans hlen, ?_⟩
    intro i hi hi'
    have hiValue : i < values.length := by omega
    simpa only [newFields, List.getElem_ofFn] using hctor ⟨i, hiValue⟩
  have hrs : BC.ResStable D Γ (.cons T c τs initialFields) (.cons T c τs newFields) := by
    simp only [BC.ResStable]
    intro i hi hi'
    have hiValue : i < values.length := by omega
    simpa only [newFields, List.getElem_ofFn] using hstable ⟨i, hiValue⟩
  refine ⟨_, hcr, hrs, .cons rfl rfl hlenArgs hc hlen ?_,
    .cons rfl rfl hlenτ hheader (hlen.symm.trans hlenNew) ?_⟩
  · intro i hi
    simpa only [newFields, List.getElem_ofFn] using hsource ⟨i, hi⟩
  · intro i hi
    have hiValue : i < values.length := by omega
    simpa only [newFields, List.getElem_ofFn] using htarget ⟨i, hiValue⟩

/-- An ADT value viewed at a set of variants: its constructor is present in the set, and its
    fields are viewed at the variant's fields (SharedSubtype-Cons-Variants). -/
private theorem SharedSubtypeVT.adt_variants_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {c : Nat} {cons : Bool}
    {αv : Option AdtHeader} {τv ts : List BC.Ty} {values : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {V : List (Option (List BC.Ty))}
    (h : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ) (.variants U ts V))
    (hD : D.WellFormed) (hfh : (Value.adt T c cons αv τv values ηs ζ φ).FoldedHidden D)
    (hθw : ∀ αs θ₀, αv = some (αs, θ₀) → θ₀.WellFormed D Δ.toBC) :
    U = T ∧ ηs = [] ∧ ζ = none ∧ ∃ μs, BC.Variants.lookup V c = some μs ∧
      ∃ hlenτ : τv.length = ts.length, (∀ j (hj : j < τv.length), BC.Compat D τv[j] ts[j]) ∧
      ∃ hlen : values.length = μs.length,
        ∀ k (hk : k < values.length), SharedSubtypeVT D Δ Γ values[k] μs[k] := by
  cases h with
  | consVariants hv ht hd hlenτ hh hlenV hμ hlen hs =>
      cases hv
      cases ht
      exact ⟨rfl, rfl, rfl, _, hμ, hlenτ, hh, hlen, hs⟩
  | folded hv hne hθ =>
      cases hv
      obtain ⟨hζη, hdecl, hhdr⟩ := hfh
      obtain ⟨T_d, hT, hn, hex⟩ := hdecl (hne.elim id hζη)
      obtain ⟨αs₀, τs₀, rfl⟩ := hhdr _ _ rfl
      exact (hex (BC.SharedSubtype.adt_variants_exists hθ hD hT hn (hθw _ _ rfl))).elim
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowRight =>
      simp_all only [reduceCtorEq]
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | cons | variants | variantsAdt | variantsCons
  | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | fnPtr | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight
  | mutBorrowDeadRight => simp_all only [reduceCtorEq]

/-- A value with a constructor view (an ADT value or a set of variants) has the shared views
    of an ADT value with the same fields, read at the same paths. -/
private theorem SharedSubtypeVT.adt_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {Ω : Env} {pre : Path} {v : Value} {T : String} {n : Nat}
    (hD : D.WellFormed) (hr : EnvRead Ω pre v) (hvw : v.WellFormed D Δ Γ Α allow)
    (hsrc : (∃ cons αs τs vs ηs ζ φ, v = .adt T n cons αs τs vs ηs ζ φ) ∨
      ∃ τs vs V, v = .variants T n τs vs V) :
    ∃ cons αv τv values ηs ζ φ,
      (Value.adt T n cons αv τv values ηs ζ φ).FoldedHidden D ∧
      (∀ αs θ₀, αv = some (αs, θ₀) → θ₀.WellFormed D Δ.toBC) ∧
      (∀ ξ, SharedSubtypeVT D Δ Γ v ξ →
        SharedSubtypeVT D Δ Γ (.adt T n cons αv τv values ηs ζ φ) ξ) ∧
      (∀ ξ, SharedSubtypeVT D Δ Γ (.adt T n cons αv τv values ηs ζ φ) ξ →
        SharedSubtypeVT D Δ Γ v ξ) ∧
      ∀ i (hi : i < values.length),
        EnvRead Ω ⟨pre.pos, pre.projs ++ [PathElem.field i]⟩ values[i] := by
  rcases hsrc with ⟨cons, αv, τv, values, ηs, ζ, φ, rfl⟩ | ⟨τv, values, V, rfl⟩
  · refine ⟨cons, αv, τv, values, ηs, ζ, φ, hvw.foldedHidden, fun αs θ₀ he => ?_,
      fun _ h => h, fun _ h => h, fun i hi =>
        hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))⟩
    obtain ⟨T_d, -, -, hα, -⟩ := hvw
    exact (hα αs θ₀ he).2.2.1
  · have hvF : (Value.variants T n τv values V).toBC.WellFormed D Δ.toBC :=
      (hvw.weak hD).toBCWF
    have hvcl : (Value.variants T n τv values V).toBC.Closed := (hvw.weak hD).toBC_closed
    have hci : BC.SharedSubtype D Δ.toBC Γ
        (Value.adt T n true none τv values [] none false).toBC
        (Value.variants T n τv values V).toBC := by
      obtain ⟨-, ⟨T_d, hT, hn, hbcV, -⟩, -⟩ := hvw
      simp only [Value.toBC]
      exact BC.SubtypeM.cons_to_variants_set hbcV hT hn
    have hcw := hci.wf_bwd hD hvF
    have hccl := (hci.closed_iff hD).mpr hvcl
    have hshape : (Value.adt T n true none τv values [] none false).toBC.shape =
        (Value.variants T n τv values V).toBC.shape := hci.toShape
    refine ⟨true, none, τv, values, [], none, false, trivial, ?_, ?_, ?_, ?_⟩
    · intro αs θ₀ he
      cases he
    · intro ξ h
      exact h.variants_to_adt rfl fun σ hc =>
        CompatType.of_toBC_shape hD hshape hvF.toL hvcl hcw.toL hccl hc
    · intro ξ h
      exact h.adt_to_variants rfl fun σ hc =>
        CompatType.of_toBC_shape hD hshape.symm hcw.toL hccl hvF.toL hvcl hc
    · intro i hi
      exact hr.append (Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))

private theorem SharedSubtypeVT.adt_pullback_form
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αv : Option AdtHeader} {βs : List (Option Lifetime)}
    {τv υs : List BC.Ty}
    {values : List Value} {initial : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ₀ Ω) (hΓ : Env.hctx Γ₀ Ω = Γ)
    (hindex : ∀ {n ts fs}, SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ)
      (.cons T n ts fs) → n = c)
    (hfh : (Value.adt T c cons αv τv values ηs ζ φ).FoldedHidden D)
    (hθw : ∀ αs θ₀, αv = some (αs, θ₀) → θ₀.WellFormed D Δ.toBC)
    (hw : initial.WellFormed D Δ.toBC) (hicl : initial.Closed)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length) (hex : T_d.ctorExists c = [])
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial (.adt T (βs.map BC.LftVar.ofOpt) υs))
    (hold : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ) initial)
    (hnew : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ)
      (.cons T c υs targetFields)) :
    ∃ τs initialFields,
      BC.ConstructorRefines D initial (.cons T c τs initialFields) ∧
      (∀ ξs, BC.ResStable D Γ (.cons T c τs initialFields) (.cons T c τs ξs) →
        BC.ResStable D Γ initial (.cons T c τs ξs)) ∧
      BC.SharedSubtype D Δ.toBC Γ (.cons T c τs initialFields)
        (.cons T c υs (T_d.fieldTypes c βs υs)) ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ)
        (.cons T c τs initialFields) := by
  subst hΓ
  have hh := sharedAdtHead_back hbase rfl
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.toShape
      simp only [BC.Ty.shape, BC.Shape.adt.injEq] at he
      cases he.1
      obtain ⟨as, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hicl.1
      exact ⟨_, _, BC.ConstructorRefines.fold hT hc hex, fun _ h => .of_fold_cons hT h,
        hbase.unfold_constructor_of_subtype hwf.declsWf hT hc hex hw,
        hold.adt_constructor hT (hnew.cons_fields hfh).1 hfh⟩
  | cons U n ts vs =>
      have he := hbase.toShape
      simp only [BC.Ty.shape, BC.Shape.adt.injEq] at he
      cases he.1
      cases hindex hold
      exact ⟨_, _, .refl D _, fun _ h => h, hbase.constructor_target hwf.declsWf hT hex hw, hold⟩
  | variants U ts V =>
      have he := hbase.toShape
      simp only [BC.Ty.shape, BC.Shape.adt.injEq] at he
      cases he.1
      obtain ⟨-, rfl, rfl, μs, hμ, hlenτ, hh, hlen, hs⟩ :=
        hold.adt_variants_fields hwf.declsWf hfh hθw
      have hcv : BC.SharedSubtype D Δ.toBC (Env.hctx Γ₀ Ω) (.cons T c ts μs) (.variants T ts V) :=
        BC.SubtypeM.cons_to_variants_lookup hw hμ
      exact ⟨ts, μs, BC.ConstructorRefines.variants_refl hμ, fun _ h => .of_variants_cons hμ h,
        BC.SharedSubtype.constructor_target (BC.SubtypeM.trans hcv hbase) hwf.declsWf hT hex
          (hcv.wf_bwd hwf.declsWf hw),
        .cons rfl rfl hlenτ hh hlen hs⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | fnPtr => cases hh

/-- `SharedSubtypeVT.adt_pullback_form` for a base that is a set of variants, refined to the
    view of one of its present constructors. -/
private theorem SharedSubtypeVT.variants_pullback_form
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {c : Nat} {cons : Bool}
    {αv : Option AdtHeader} {V : List (Option (List BC.Ty))}
    {τv υs σs : List BC.Ty}
    {values : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {initial : BC.Ty}
    (hD : D.WellFormed)
    (hindex : ∀ {n ts fs}, SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ)
      (.cons T n ts fs) → n = c)
    (hfh : (Value.adt T c cons αv τv values ηs ζ φ).FoldedHidden D)
    (hθw : ∀ αs θ₀, αv = some (αs, θ₀) → θ₀.WellFormed D Δ.toBC)
    (hw : initial.WellFormed D Δ.toBC) (hicl : initial.Closed)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hσ : BC.Variants.lookup V c = some σs)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial (.variants T υs V))
    (hold : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ) initial)
    (hnew : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ)
      (.cons T c υs targetFields)) :
    ∃ τs initialFields,
      BC.ConstructorRefines D initial (.cons T c τs initialFields) ∧
      (∀ ξs, BC.ResStable D Γ (.cons T c τs initialFields) (.cons T c τs ξs) →
        BC.ResStable D Γ initial (.cons T c τs ξs)) ∧
      BC.SharedSubtype D Δ.toBC Γ (.cons T c τs initialFields) (.cons T c υs σs) ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values ηs ζ φ)
        (.cons T c τs initialFields) := by
  have hh := sharedAdtHead_back hbase rfl
  have hbw := hbase.wf_fwd hD hw
  obtain ⟨-, ⟨T_d, hT, -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hbw.toL
  have hc : c < T_d.constructors.length := hlenV ▸ BC.Variants.lt_length_of_lookup hσ
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.toShape
      simp only [BC.Ty.shape, BC.Shape.adt.injEq] at he
      cases he.1
      obtain ⟨as, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hicl.1
      have hex := BC.SharedSubtype.adt_variants_exists hbase hD hT hc hw
      obtain ⟨hbelow, -, -⟩ := BC.SharedSubtype.constructor_common_refinement_of_subtype (.refl)
        (Γ := Γ) (c := c) hD hT hc hex hw
      exact ⟨_, _, BC.ConstructorRefines.fold hT hc hex, fun _ h => .of_fold_cons hT h,
        BC.SharedSubtype.cons_variants_select (BC.SubtypeM.trans hbelow hbase) hD
          (hbelow.wf_bwd hD hw) hσ,
        hold.adt_constructor hT (hnew.cons_fields hfh).1 hfh⟩
  | cons U n ts vs =>
      have he := hbase.toShape
      simp only [BC.Ty.shape, BC.Shape.adt.injEq] at he
      cases he.1
      cases hindex hold
      exact ⟨_, _, .refl D _, fun _ h => h, hbase.cons_variants_select hD hw hσ, hold⟩
  | variants U ts W =>
      have he := hbase.toShape
      simp only [BC.Ty.shape, BC.Shape.adt.injEq] at he
      cases he.1
      obtain ⟨-, rfl, rfl, μs, hμ, hlenτ, hhd, hlen, hs⟩ := hold.adt_variants_fields hD hfh hθw
      have hcv : BC.SharedSubtype D Δ.toBC Γ (.cons T c ts μs) (.variants T ts W) :=
        BC.SubtypeM.cons_to_variants_lookup hw hμ
      exact ⟨ts, μs, BC.ConstructorRefines.variants_refl hμ, fun _ h => .of_variants_cons hμ h,
        BC.SharedSubtype.cons_variants_select (BC.SubtypeM.trans hcv hbase) hD
          (hcv.wf_bwd hD hw) hσ,
        .cons rfl rfl hlenτ hhd hlen hs⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | fnPtr => cases hh

/-- Access coherence of a shared view, in `Γ = Env.hctx Γ₀ Ω`, of a value of an environment well
    formed and live in `Γ₀` (`Env.WellFormedAndLive.accessCoherent_hctx`, whose hypothesis on the
    hidden lifetimes is not needed to move the well-formedness to `Env.hctx Γ₀ Ω`). -/
private theorem Env.WellFormedAndLive.accessCoherent_cp
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ₀ Ω) (hΓ : Env.hctx Γ₀ Ω = Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Ty}
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ Γ v source) :
    BC.AccessCoherent D Δ.toBC Γ source := by
  subst hΓ
  have hext : (Env.hctx Γ₀ Ω).extend Ω.hidden [] = Env.hctx Γ₀ Ω :=
    BC.LftCtx.extend_nil_of_live fun x hx => (Env.hctx_live_mem_iff Γ₀ Ω x).mpr (.inr hx)
  have hwfH : Env.WellFormedAndLive D Δ (Env.hctx Γ₀ Ω) Ω := by
    refine { toWellFormed := hwf.toWellFormed.congr_hctx (Env.hctx_idem Γ₀ Ω).symm
               (TyVarCtx.WellFormed.hctx_of hwf.declsWf hwf.tyVarsWf),
             allLive := fun p hp => ?_ }
    have hl := hwf.allLive p hp
    rw [Value.AllValidLifetimes.hctx_iff, ← Value.AllValidLifetimes.hctx_iff] at hl
    rw [Value.AllValidLifetimes.hctx_iff, hext]
    exact hl
  intro σ P Pi leaf hl hview ha hleaf
  exact hwfH.accessCoherent_of_valid_le
    (by rw [Env.hctx_idem]; exact BC.Ctx.Le.refl _) (fun h => hwf.allLive_read_hctx h)
    hacyc hr hs hl hview ha hleaf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Supported constructor information pulls back into the actual intermediate
    initial, including retained and transparent runtime values. As for
    `BC.SharedSubtype.constructor_pullback`, the refinement changes no live reservation view
    (`hres`), and neither does the result. -/
theorem SharedSubtypeVT.constructor_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {pre : Path}
    {v : Value} {initial base target : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ₀ Ω) (hΓ : Env.hctx Γ₀ Ω = Γ)
    (hacyc : Ω.BorrowDepAcyclic) (hr : EnvRead Ω pre v)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.ValidLifetimes Γ)
    (hlb : base.ValidLifetimes Γ) (hbc : base.Closed)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.ConstructorRefines D base target) (hres : BC.ResStable D Γ base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.ConstructorRefines D initial ζ ∧ BC.ResStable D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target := by
  classical
  by_cases hconditional : ∃ s b child other₀ other, v = .ifThenElse s b child other₀ other
  · obtain ⟨s, b, child, pin, other, rfl⟩ := hconditional
    by_cases hready : BC.SharedSubtype D Δ.toBC Γ initial target
    · exact ⟨initial, .refl D initial, .refl D Γ initial, hold, hready⟩
    have hD := hwf.declsWf
    have hchanged : target ≠ base := by
      intro he
      subst target
      exact hready hbase
    have hheadB := hctor.head_of_ne hchanged
    have hvw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
    simp only [hΓ] at hvw
    have hwbF : base.WellFormed D Δ.toBC := hbase.wf_fwd hD (hold.wellFormedWF hD hvw)
    have hlt := (hctor.initial_supportRec hD hwbF.toV).1 Γ hlb
    have hheadT :=
      (hctor.sharedSubtypeRec hD hwbF).constructor_head hlt (hnew.closed hD hvw) hlb hbc hheadB
    exact (hnew.conditional_not_constructorHead rfl hlt hheadT).elim
  by_cases hready : BC.SharedSubtype D Δ.toBC Γ initial target
  · exact ⟨initial, .refl D initial, .refl D Γ initial, hold, hready⟩
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
  simp only [hΓ] at hvw
  have hwF : initial.WellFormed D Δ.toBC := hold.wellFormedWF hD hvw
  have hwtF : target.WellFormed D Δ.toBC := hnew.wellFormedWF hD hvw
  have hvl := hwf.allLive_read_hctx hr
  simp only [hΓ] at hvl
  have hicl : initial.Closed :=
    ((hold.toSharedCore hD hvw).closed_iff hD).mp (hvw.weak hD).sharedCore_closed
  have hchanged : target ≠ base := by
    intro he
    subst target
    exact hready hbase
  have hheadB := hctor.head_of_ne hchanged
  have hheadI := hbase.constructor_head hli hicl hlb hbc hheadB
  have hwbF : base.WellFormed D Δ.toBC := hbase.wf_fwd hD hwF
  have hlt := (hctor.initial_supportRec hD hwbF.toV).1 Γ hlb
  have hheadT :=
    (hctor.sharedSubtypeRec hD hwbF).constructor_head hlt hwtF.closed hlb hbc hheadB
  by_cases hmutI : ∃ α inner, initial = .mutLoan α inner
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hheadI.elim
    | none =>
        have hwi := (BC.Ty.WellFormedV.mutLoan_iff.mp hw).1
        have hb := BC.SubtypeM.trans
          (BC.SubtypeM.sharedMutLoanRightOld (α := none) rfl rfl rfl .refl) hbase
        have hs := SharedSubtypeVT.trans hD hvw hold
          (BC.SubtypeM.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) .refl)
        obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
          constructor_pullback hwf hΓ hacyc hr hwi hli.unfoldStep.2 hlb hbc hb hctor hres hs hnew
        have hc' : BC.ConstructorRefines D (.mutLoan none inner) (.mutLoan none ζ) := by
          rw [BC.ConstructorRefines]
          exact hc
        have hrs' : BC.ResStable D Γ (.mutLoan none inner) (.mutLoan none ζ) := by
          simpa only [BC.ResStable] using hrs
        exact ⟨_, hc', hrs', .mutLoanRight (α := none) rfl (hs.mono (BC.Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) ht⟩
  by_cases hshrI : ∃ α inner, initial = .shrLoan α inner
  · obtain ⟨α, inner, rfl⟩ := hshrI
    obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hicl.1
    have hwi := (BC.Ty.WellFormedV.shrLoan_iff.mp hw).1
    have hb := BC.SubtypeM.trans
      (BC.SubtypeM.shrLoanRightOld rfl rfl (.refl)) hbase
    have hs := SharedSubtypeVT.trans hD hvw hold
      (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
    obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
      constructor_pullback hwf hΓ hacyc hr hwi hli.unfoldStep.2 hlb hbc hb hctor hres hs hnew
    have hc' : BC.ConstructorRefines D (.shrLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) inner)
        (.shrLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) ζ) := by
      rw [BC.ConstructorRefines]
      exact ⟨rfl, hc⟩
    have hrs' : BC.ResStable D Γ (.shrLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) inner)
        (.shrLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) ζ) := by
      simpa only [BC.ResStable] using hrs
    exact ⟨_, hc', hrs', .shrLoanRight rfl hs, .sharedShrLoanLeftOld rfl rfl rfl ht⟩
  by_cases hactiveL : ∃ α p c β f child, v = .activatedResLoan α p c β f child
  · obtain ⟨α, p, c, β, f, child, rfl⟩ := hactiveL
    have hs := hold.activatedResLoan_constructor hli hheadI hwF
    have ht := hnew.activatedResLoan_constructor hlt hheadT (hnew.wellFormedWF hD hvw)
    obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
      constructor_pullback hwf hΓ hacyc (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        hw hli hlb hbc hbase hctor hres hs ht
    exact ⟨ζ, hc, hrs, .activatedResLoanSkip rfl hs, ht⟩
  by_cases hactiveB : ∃ α p β f child, v = .activatedResBorrow α p β f child
  · obtain ⟨α, p, β, f, child, rfl⟩ := hactiveB
    have hs := hold.activatedResBorrow_constructor hli hheadI hwF
    have ht := hnew.activatedResBorrow_constructor hlt hheadT (hnew.wellFormedWF hD hvw)
    obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
      constructor_pullback hwf hΓ hacyc (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        hw hli hlb hbc hbase hctor hres hs ht
    exact ⟨ζ, hc, hrs, .activatedResBorrowSkip rfl hs, ht⟩
  by_cases hchild : ∃ e child, v.preparationChild = some (e, child)
  · obtain ⟨e, child, hdesc⟩ := hchild
    have hs := hold.constructor_child hdesc hvw hvl hli hicl hheadI
    have ht := hnew.constructor_child hdesc hvw hvl hlt hwtF.closed hheadT
    have hsize := Value.preparationChild_size hdesc
    obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
      constructor_pullback hwf hΓ hacyc (hr.append (Value.preparationChild_read hdesc))
        hw hli hlb hbc hbase hctor hres hs ht
    exact ⟨ζ, hc, hrs, hs.preparation_parent hdesc, ht⟩
  by_cases hcyclic : ∃ vis ℓ A α future suffix, v = .cyclicMutLoan vis ℓ A α future suffix
  · obtain ⟨vis, ℓ, A, α, future, suffix, rfl⟩ := hcyclic
    have hs := hold.cml_constructor_base rfl hvw hD hli hheadI
    have ht := hnew.cml_constructor_base rfl hvw hD hlt hheadT
    obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
      BC.SharedSubtype.constructor_pullback hD hwF hicl hli hlb hbc hbase hctor hres hs ht
        (by have hww := hvw.weak hD; simp only [Value.WeakWellFormed] at hww; exact hww.1)
        (hwf.accessCoherent_cp hΓ hacyc hr (.cyclicMutLoan (β := none) rfl List.mem_cons_self
          (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) .refl)))
    exact ⟨ζ, hc, hrs, .cyclicMutLoan (β := none) rfl (List.mem_cons_self)
      (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) hs), ht⟩
  by_cases hreservedBase : ∃ σ, v.reservedViewBase = some σ
  · obtain ⟨σ, he⟩ := hreservedBase
    have hs := hold.reserved_constructor_base he hvw hD hli hheadI
    have ht := hnew.reserved_constructor_base he hvw hD hlt hheadT
    obtain ⟨ζ, hc, hrs, hζ, ht⟩ :=
      BC.SharedSubtype.constructor_pullback hD hwF hicl hli hlb hbc hbase hctor hres hs ht
          ((SharedSubtypeVT.reservedViewBase he hvw).wellFormedWF hD hvw)
          (hwf.accessCoherent_cp hΓ hacyc hr (SharedSubtypeVT.reservedViewBase he hvw))
    exact ⟨ζ, hc, hrs, SharedSubtypeVT.trans hD hvw (.reservedViewBase he hvw) hζ, ht⟩
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hheadI.elim
      | none =>
          cases α with
          | none =>
              have hh := BC.Ty.WellFormedV.resLoan_iff.mp hw
              have hhF := BC.Ty.WellFormed.resLoan_iff.mp hwF
              have hforward : BC.SharedSubtype D Δ.toBC Γ f (.resLoan none p c none f) :=
                BC.SubtypeM.trans (.sharedMutLoanRightOld (α := none) rfl rfl rfl .refl)
                  (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) (.emptyDead rfl) hh.1
                    (hh.1.symm.trans hh.2.1))
              have hback := (BC.InitialLoanPath.resLoan (Γ := Γ) (α := none) (β := none) rfl (.emptyDead rfl)
                (.refl rfl)).toShared hwF
              have hs := SharedSubtypeVT.trans hD hvw hold hback
              obtain ⟨ζ, hc, hrs, hv, ht⟩ := constructor_pullback hwf hΓ hacyc hr hh.2.2.2.2.1
                  hli.unfoldStep.2.2.2.2
                hlb hbc (BC.SubtypeM.trans hforward hbase) hctor hres hs hnew
              have hζ := hc.sharedSubtypeRec (Γ := Γ) hD hhF.2.2.2.2.1
              have hcomp := hζ.toCompatRec hD (hv.wellFormed hD hvw)
              have hcf := (hh.1.symm.trans hh.2.1).trans hcomp.symm
              exact ⟨_, hc.resLoan_future, by simpa only [BC.ResStable] using hrs,
                .resLoanDeadRight (α := none) (β := none) rfl (.emptyDead rfl) hh.1 hcf
                  (.mutLoanRight (α := none) rfl (hv.mono (BC.Ctx.Le.kill_self Γ none))),
                BC.SubtypeM.trans (.sharedResLoanActivate rfl (α := none) (β := none) rfl rfl (.emptyDead rfl) hh.1
                    hcf)
                  (.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) ht)⟩
          | some observer =>
              obtain ⟨observer, rfl⟩ := BC.LftVar.free_of_LC_nil hw.1.1
              cases hold with
              | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
              | ifThenElseFalse he ht => cases ht
              | resLoan he hge hle hc hi hm hs =>
                  subst v
                  rcases hs.resLoan_initial_cases (observer := observer)
                    (hs.wf_bwd hD hwF)
                    (BC.Ty.WellFormed.resLoan_iff.mp hwF).2.2.1
                    (BC.LftValidV_free.mp hli.unfoldStep.1) hD with
                    ⟨hd, hrest⟩ | ⟨hd, hrest⟩
                  · exact ((hd.leDead hle).not_live hvl.2.2.1).elim
                  · exact ((hd.leDead hle).not_live hvl.2.2.1).elim
              | mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
                  subst v
                  obtain ⟨a, p', c', b, f', hp, hrest⟩ :=
                    hs.resLoan_initial_projection hD (BC.LftValidV_free.mp hli.unfoldStep.1)
                  cases hp with
                  | refl he => cases he
                  | mutLoan he hd hp =>
                      injection he with h₁ h₂
                      rw [BC.LftVar.monadLift_inj] at h₁
                      subst h₁
                      exact ((hd.leDead hle).not_live hvl.1).elim
                  | shrLoan he | resLoan he => cases he
              | resBorrow he ha hb hm hf hs =>
                  subst v
                  exact (hreservedBase ⟨_, rfl⟩).elim
              | cyclicMutLoan he hm hs =>
                  subst v
                  exact (hcyclic ⟨_, _, _, _, _, _, rfl⟩).elim
              | activatedResLoan he ht hd hc hs hi | activatedResLoanSkip he hi =>
                  subst v
                  exact (hactiveL ⟨_, _, _, _, _, _, rfl⟩).elim
              | activatedResBorrowSkip he hi =>
                  subst v
                  exact (hactiveB ⟨_, _, _, _, _, rfl⟩).elim
              | virtualMutLoanSkip he hi | deadMutBorrowEnter he hi | deadShrBorrowEnter he hi
              | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
                  subst v
                  exact (hchild ⟨_, _, rfl⟩).elim
              | resLoanDeadRight ht hd hc hf hi =>
                  injection ht with h₁
                  rw [BC.LftVar.some_free_eq_monadLift] at h₁
                  subst h₁
                  exact (hd.not_live (BC.LftValidV_free.mp hli.unfoldStep.1)).elim
              | lit he ht => cases ht
              | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | pinnedMutBorrow he ht
              | deadMutBorrow he ht
              | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
              | cyclicResBorrow he ht | activatedResBorrow he ht | box he ht | tuple he ht
              | botBot he ht | adt he ht | cons he ht | variants he ht | consVariants he ht
              | variantsAdt he ht | variantsCons he ht => cases ht
              | fnPtr he ht => cases ht
              | folded he hne hs =>
                  subst v
                  obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
                  obtain ⟨αs₀, τs₀, rfl⟩ := hwv.pinnedHeader_adt
                  obtain ⟨a, p', c', b, f', hp, hrest⟩ :=
                    hs.resLoan_initial_projection hD (BC.LftValidV_free.mp hli.unfoldStep.1)
                  cases hp with
                  | refl he => cases he
                  | mutLoan he | shrLoan he | resLoan he => cases he
              | resBorrowRight ht | bot ht | mutLoanRight ht | shrLoanRight ht
              | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht
    · cases β with
      | none => exact hheadI.elim
      | some β =>
          obtain ⟨β, rfl⟩ := BC.LftVar.free_of_LC_nil hw.1.2.2.1
          obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hicl.1
          have hαSize : 0 < sizeOf (BC.LftVar.ofOpt a₀) := by
            cases a₀ with
            | none => simp [BC.LftVar.ofOpt]
            | some a => simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec]; omega
          have hmutable : SharedSubtypeVT D Δ Γ v (.mutBorrow (some β) f p) := by
            cases hold with
            | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
            | ifThenElseFalse he ht => cases ht
            | resBorrowRight ht hi =>
                injection ht with h₁ h₂ h₃ h₄
                rw [BC.LftVar.some_free_eq_monadLift] at h₃
                subst h₂ h₃ h₄
                exact hi
            | resBorrow he ha hb hm hf hs =>
                subst v
                exact (hreservedBase ⟨_, rfl⟩).elim
            | cyclicMutLoan he hm hs =>
                subst v
                exact (hcyclic ⟨_, _, _, _, _, _, rfl⟩).elim
            | activatedResLoanSkip he hi =>
                subst v
                exact (hactiveL ⟨_, _, _, _, _, _, rfl⟩).elim
            | activatedResBorrow he ht hi | activatedResBorrowSkip he hi =>
                subst v
                exact (hactiveB ⟨_, _, _, _, _, rfl⟩).elim
            | virtualMutLoanSkip he hi | deadMutBorrowEnter he hi | deadShrBorrowEnter he hi
            | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
                subst v
                exact (hchild ⟨_, _, rfl⟩).elim
            | mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
                subst v
                exact (((hs.mutLoan_to_resBorrow_dead (BC.LftValidV_free.mp hli.unfoldStep.2.1)).leDead hle).not_live hvl.1).elim
            | resLoan he hge hle hc hi hm hs =>
                subst v
                exact (((hs.resLoan_to_resBorrow_dead (BC.LftValidV_free.mp hli.unfoldStep.2.1)).leDead hle).not_live hvl.2.2.1).elim
            | lit he ht => cases ht
            | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | pinnedMutBorrow he ht
            | deadMutBorrow he ht
            | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
            | cyclicResBorrow he ht | activatedResLoan he ht | box he ht | tuple he ht
            | botBot he ht | adt he ht | cons he ht | variants he ht | consVariants he ht
              | variantsAdt he ht | variantsCons he ht => cases ht
            | fnPtr he ht => cases ht
            | folded he hne hs =>
                subst v
                obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
                obtain ⟨αs₀, τs₀, rfl⟩ := hwv.pinnedHeader_adt
                exact absurd hs.toShape (by simp [BC.Ty.shape])
            | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht
            | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht
          have hproxy : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some β) f p)
              (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) p (some β) f) := by
            exact BC.SubtypeM.trans (.resBorrowRight (α := none) (β := some β) rfl rfl)
              (.resBorrow (α := none) (α' := a₀) (β := some β) (β' := some β) rfl rfl
                (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl))
          have hproxyF : (BC.Ty.mutBorrow (some β) f p).WellFormed D Δ.toBC := by
            obtain ⟨hpf, hp, hf, -, hβ⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwF
            exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hf, hp, hβ⟩
          have hproxyW : (BC.Ty.mutBorrow (some β) f p).WellFormedV D Δ.toBC := hproxyF.toV
          obtain ⟨ν, hc, -, hv, ht⟩ := constructor_pullback hwf hΓ hacyc hr hproxyW
            (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hli.unfoldStep.2.1, hli.unfoldStep.2.2.2,
                hli.unfoldStep.2.2.1⟩) hlb hbc (BC.SubtypeM.trans hproxy hbase) hctor hres hmutable
                hnew
          have hold' := BC.SubtypeM.trans (hc.sharedSubtypeRec hD hproxyF) hproxy
          obtain ⟨ζ, hζ, hrs, hs, ht⟩ :=
            BC.SharedSubtype.constructor_pullback hD hwF hicl hli hlb hbc hbase hctor hres hold' ht
              (hv.wellFormedWF hD hvw) (hwf.accessCoherent_cp hΓ hacyc hr hv)
          exact ⟨ζ, hζ, hrs, SharedSubtypeVT.trans hD hvw hv hs, ht⟩
  have hmi : ∀ α v, initial ≠ .mutLoan α v := fun α v he => hmutI ⟨α, v, he⟩
  have hsi : ∀ α v, initial ≠ .shrLoan α v := fun α v he => hshrI ⟨α, v, he⟩
  have hri : ∀ α p current β f, initial ≠ .resLoan α p current β f :=
    fun α p current β f he => hreserved (.inl ⟨α, p, current, β, f, he⟩)
  have hrbi : ∀ α p β f, initial ≠ .resBorrow α p β f :=
    fun α p β f he => hreserved (.inr ⟨α, p, β, f, he⟩)
  have hnc : ∀ e child, v.preparationChild ≠ some (e, child) :=
    fun e child he => hchild ⟨e, child, he⟩
  have hncy : ∀ vis ℓ A α future suffix, v ≠ .cyclicMutLoan vis ℓ A α future suffix :=
    fun vis ℓ A α future suffix he => hcyclic ⟨vis, ℓ, A, α, future, suffix, he⟩
  have hna : ∀ α p c β f child, v ≠ .activatedResLoan α p c β f child :=
    fun α p c β f child he => hactiveL ⟨α, p, c, β, f, child, he⟩
  have hnb : ∀ α p β f child, v ≠ .activatedResBorrow α p β f child :=
    fun α p β f child he => hactiveB ⟨α, p, β, f, child, he⟩
  unfold BC.ConstructorRefines at hctor
  split at hctor
  case h_1 =>
      rename_i oldChild newChild
      obtain ⟨i, rfl, hbi⟩ := hbase.box_source hmi hsi hri
      obtain ⟨child, rfl⟩ := hold.constructor_source hvw hvl hli hicl hheadI hnc hncy hna hnb hconditional
      obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
        constructor_pullback (initial := i) (base := oldChild) (target := newChild)
          hwf hΓ hacyc (hr.append (Read.derefBox rfl rfl (.base rfl rfl)))
          (BC.Ty.WellFormedV.box_iff.mp hw) hli.unfoldStep hlb.unfoldStep hbc hbi hctor
          (by simpa only [BC.ResStable] using hres) hold.box_components hnew.box_components
      have hc' : BC.ConstructorRefines D (.box i) (.box ζ) := by
        rw [BC.ConstructorRefines]
        exact hc
      have hrs' : BC.ResStable D Γ (.box i) (.box ζ) := by
        simpa only [BC.ResStable] using hrs
      exact ⟨_, hc', hrs', .box rfl rfl hs, .box rfl rfl ht⟩
  case h_2 =>
      obtain ⟨rfl, rfl, hctor⟩ := hctor
      simp only [BC.ResStable] at hres
      obtain ⟨o, ho⟩ := BC.LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, p, i, rfl, hgeI, hpI, hbi⟩ :=
        hbase.mutBorrow_source (BC.LftValid.not_dead (BC.LftValid_some.mpr ((BC.LftValidV_free.mp hlb.unfoldStep.1)))) hmi hsi hri hrbi
      rcases hold.constructor_source hvw hvl hli hicl hheadI hnc hncy hna hnb hconditional with
        ⟨ℓ, α₀, α, promise₀, promise, child, rfl⟩ |
        ⟨ℓ, A, α, promise₀, promise, current₀, current, child, rfl⟩ |
        ⟨ℓ, A, β₀, β, future₀, future, promise, suffix, rfl⟩ |
        ⟨ℓ, α₀, β_c, promise₀, promise, current, child, rfl⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.mutBorrow_components (BC.LftValidV_free.mp hli.unfoldStep.1)
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.mutBorrow_components (BC.LftValidV_free.mp hlb.unfoldStep.1)
        obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
          constructor_pullback hwf hΓ hacyc (hr.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
            (BC.Ty.WellFormed.mutBorrow_iff.mp hwF).2.2.1.toV
            hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hres hsI hsT
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        have hrs' : BC.ResStable D Γ (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          simpa only [BC.ResStable] using hrs
        exact ⟨_, hc', hrs', .mutBorrow rfl rfl hgeS hpS hs,
          .mutBorrow rfl rfl hgeI hpI
              ht.of_empty_alpha⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.cmb_components (BC.LftValidV_free.mp hli.unfoldStep.1)
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.cmb_components (BC.LftValidV_free.mp hlb.unfoldStep.1)
        obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
          BC.SharedSubtype.constructor_pullback hD
            (BC.Ty.WellFormed.mutBorrow_iff.mp hwF).2.2.1 hicl.2.2
            hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hres hsI hsT
            (by
              have hww := hvw.weak hD
              simp only [Value.WeakWellFormed] at hww
              exact hww.2.2.2.2.2.2.2.2)
            (BC.AccessCoherent.mutBorrow_target
              (hwf.accessCoherent_cp hΓ hacyc hr (.cyclicMutBorrow rfl rfl .refl .refl .refl))
              hgeS hpS hli)
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        have hrs' : BC.ResStable D Γ (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          simpa only [BC.ResStable] using hrs
        exact ⟨_, hc', hrs', .cyclicMutBorrow rfl rfl hgeS hpS hs,
          .mutBorrow rfl rfl hgeI hpI
              ht.of_empty_alpha⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.crb_components hvw (BC.LftValidV_free.mp hli.unfoldStep.1)
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.crb_components hvw (BC.LftValidV_free.mp hlb.unfoldStep.1)
        obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
          BC.SharedSubtype.constructor_pullback hD
            (BC.Ty.WellFormed.mutBorrow_iff.mp hwF).2.2.1 hicl.2.2
            hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hres hsI hsT
            (by
              have hww := hvw.weak hD
              simp only [Value.WeakWellFormed] at hww
              exact hww.2.2.2.2.1)
            (BC.AccessCoherent.mutBorrow_target
              (hwf.accessCoherent_cp hΓ hacyc hr
                (.cyclicResBorrow rfl rfl .refl List.mem_cons_self .refl .refl))
              hgeS hpS hli)
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        have hrs' : BC.ResStable D Γ (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          simpa only [BC.ResStable] using hrs
        exact ⟨_, hc', hrs', .cyclicResBorrow rfl rfl hgeS (List.mem_cons_self) hpS hs,
          .mutBorrow rfl rfl hgeI hpI
              ht.of_empty_alpha⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.pmb_components (BC.LftValidV_free.mp hli.unfoldStep.1)
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.pmb_components (BC.LftValidV_free.mp hlb.unfoldStep.1)
        obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
          constructor_pullback hwf hΓ hacyc
            (hr.append (Read.pinnedMutBorrow rfl rfl (.base rfl rfl)))
            (BC.Ty.WellFormed.mutBorrow_iff.mp hwF).2.2.1.toV
            hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hres hsI hsT
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        have hrs' : BC.ResStable D Γ (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          simpa only [BC.ResStable] using hrs
        exact ⟨_, hc', hrs', .pinnedMutBorrow rfl rfl hgeS hpS hs,
          .mutBorrow rfl rfl hgeI hpI
              ht.of_empty_alpha⟩
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := BC.LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, i, rfl, hgeI, hbi⟩ :=
        hbase.shrBorrow_source (BC.LftValid.not_dead (BC.LftValid_some.mpr ((BC.LftValidV_free.mp hlb.unfoldStep.1)))) hmi hsi hri
      obtain ⟨ℓ, α₀, stored, α, current, rfl⟩ :=
        hold.constructor_source hvw hvl hli hicl hheadI hnc hncy hna hnb hconditional
      obtain ⟨hgeS, hsI⟩ := hold.shrBorrow_components (BC.LftValidV_free.mp hli.unfoldStep.1)
      obtain ⟨hgeT, hsT⟩ := hnew.shrBorrow_components (BC.LftValidV_free.mp hlb.unfoldStep.1)
      simp only [BC.ResStable] at hres
      obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
        BC.SharedSubtype.constructor_pullback hD
          (BC.Ty.WellFormed.shrBorrow_iff.mp hwF).1 hicl.2 hli.unfoldStep.2 hlb.unfoldStep.2 hbc.2
          hbi hctor hres hsI hsT
          (by
            have hww := hvw.weak hD
            simp only [Value.WeakWellFormed] at hww
            exact hww.2.1)
          (BC.AccessCoherent.shrBorrow_target
            (hwf.accessCoherent_cp hΓ hacyc hr (.shrBorrow rfl rfl .refl .refl)) hgeS hli)
      have hc' : BC.ConstructorRefines D (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        rw [BC.ConstructorRefines]
        exact ⟨rfl, hc⟩
      have hrs' : BC.ResStable D Γ (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        simpa only [BC.ResStable] using hrs
      exact ⟨_, hc', hrs', .shrBorrow rfl rfl hgeS hs, .shrBorrow rfl rfl hgeI ht⟩
  case h_4 =>
      have hb := BC.SubtypeM.trans hbase
        (BC.SubtypeM.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) .refl)
      have ht := SharedSubtypeVT.trans hD hvw hnew
        (BC.SubtypeM.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl) .refl)
      simp only [BC.ResStable] at hres
      obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
        constructor_pullback hwf hΓ hacyc hr hw hli hlb.unfoldStep.2 hbc.2 hb hctor hres hold ht
      exact ⟨ζ, hc, hrs, hs,
        .sharedMutLoanRightOld (α := none) rfl rfl rfl (ht.mono (BC.Ctx.Le.kill_self Γ none))⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨b₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
      have hb := BC.SubtypeM.trans hbase
        (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
      have ht := SharedSubtypeVT.trans hD hvw hnew
        (BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl (.refl))
      simp only [BC.ResStable] at hres
      obtain ⟨ζ, hc, hrs, hs, ht⟩ :=
        constructor_pullback hwf hΓ hacyc hr hw hli hlb.unfoldStep.2 hbc.2 hb hctor hres hold ht
      exact ⟨ζ, hc, hrs, hs, .shrLoanRightOld rfl rfl ht.of_empty_alpha⟩
  case h_6 =>
      obtain ⟨hlenBT, hcf⟩ := hctor
      rename_i baseFields targetFields
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi hri
      obtain ⟨values, rfl⟩ := hold.constructor_source hvw hvl hli hicl hheadI hnc hncy hna hnb hconditional
      obtain ⟨hlenVI, hsI⟩ := hold.tuple_fields
      obtain ⟨hlenVT, hsT⟩ := hnew.tuple_fields
      simp only [BC.ResStable] at hres
      have hresult (i : Fin values.length) :
          ∃ ζ, BC.ConstructorRefines D initialFields[i.val] ζ ∧
            BC.ResStable D Γ initialFields[i.val] ζ ∧
            SharedSubtypeVT D Δ Γ values[i.val] ζ ∧
            BC.SharedSubtype D Δ.toBC Γ ζ targetFields[i.val] := by
        have hiInitial : i.val < initialFields.length := by omega
        have hiBase : i.val < baseFields.length := by omega
        have hiNew : i.val < targetFields.length := by omega
        exact constructor_pullback hwf hΓ hacyc
          (hr.append (Read.fieldTuple rfl (List.getElem?_eq_getElem i.isLt) rfl (.base rfl rfl)))
          ((BC.Ty.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
          (BC.Tys.ValidLifetimes.getElem hli.unfoldStep i.val hiInitial)
          (BC.Tys.ValidLifetimes.getElem hlb.unfoldStep i.val hiBase)
          (BC.Tys.LC_iff.mp hbc _ (List.getElem_mem hiBase))
          (hbi i.val hiInitial) (hcf i.val hiNew hiBase) (hres i.val hiNew hiBase)
          (hsI i.val i.isLt) (hsT i.val i.isLt)
      choose types hcr hrs hs ht using hresult
      let newFields := List.ofFn types
      have hlen : values.length = newFields.length := by simp [newFields]
      have hc : BC.ConstructorRefines D (.tuple initialFields) (.tuple newFields) := by
        rw [BC.ConstructorRefines]
        refine ⟨by omega, ?_⟩
        intro i hi hi'
        have hiValue : i < values.length := by omega
        simpa only [newFields, List.getElem_ofFn] using hcr ⟨i, hiValue⟩
      have hrt : BC.ResStable D Γ (.tuple initialFields) (.tuple newFields) := by
        simp only [BC.ResStable]
        intro i hi hi'
        have hiValue : i < values.length := by omega
        simpa only [newFields, List.getElem_ofFn] using hrs ⟨i, hiValue⟩
      refine ⟨_, hc, hrt, .tuple rfl rfl hlen ?_, .tuple rfl rfl (by omega) ?_⟩
      · intro i hi
        simpa only [newFields, List.getElem_ofFn] using hs ⟨i, hi⟩
      · intro i hi
        have hiValue : i < values.length := by omega
        simpa only [newFields, List.getElem_ofFn] using ht ⟨i, hiValue⟩
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlenBT, hcf⟩ := hctor
      rename_i baseFields U n υs targetFields
      simp only [BC.ResStable] at hres
      obtain ⟨τs, initialFields, hform, hfold, hbase', hnorm⟩ :=
        hbase.cons_pullback_form hD hwF hmi hsi hri (BC.SubtypeM.refl) hbase hwF
          (BC.AccessCoherent.noEmptyView (hwf.accessCoherent_cp hΓ hacyc hr hold))
      obtain ⟨cons, αv, τv, values, ηs, ζ, φ, hfh, hθw, fwd, back, hread⟩ :=
        SharedSubtypeVT.adt_view hD hr hvw
          (hnew.constructor_source hvw hvl hlt hwtF.closed hheadT hnc hncy hna hnb hconditional)
      have hold' := fwd _ (SharedSubtypeVT.trans hD hvw hold hnorm)
      have hnew' := fwd _ hnew
      have hw' := hform.wellFormed hD hwF
      have hli' := (hform.initial_supportRec hD hw).1 Γ hli
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hwF).closed_iff hD).mpr hicl
      obtain ⟨hT, hc, hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb
      obtain ⟨-, -, hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields hfh
      obtain ⟨-, -, hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew'.cons_fields hfh
      obtain ⟨ξs, hc, hrs, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew' hfh hlenτ hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback hwf hΓ hacyc (hread i hiValue)
            ((BC.Ty.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial)).toV
            (BC.Tys.ValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (BC.Tys.ValidLifetimes.getElem hlb.unfoldStep i hiBase)
            (BC.Tys.LC_iff.mp hbc.2 _ (List.getElem_mem hiBase))
            (hbi i hiInitial) (hcf i hiNew hiBase) (hres i hiNew hiBase) (hsI i hiValue)
            (hsT i hiValue))
      exact ⟨_, hform.trans hc, hfold ξs hrs, back _ hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hex, hlenBT, hcf⟩ := hctor
      rename_i βs U n υs targetFields
      obtain ⟨βs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hbc.1
      simp only [BC.map_toFree?_map_ofOpt] at hlenBT hcf
      simp only [BC.ResStable, BC.map_toFree?_map_ofOpt] at hres
      have hres := hres T_d hT
      obtain ⟨cons, αv, τv, values, ηs, ζ, φ, hfh, hθw, fwd, back, hread⟩ :=
        SharedSubtypeVT.adt_view hD hr hvw
          (hnew.constructor_source hvw hvl hlt hwtF.closed hheadT hnc hncy hna hnb hconditional)
      have hnew' := fwd _ hnew
      obtain ⟨τs, initialFields, hform, hfold, hbase', hold'⟩ :=
        (fwd _ hold).adt_pullback_form hwf hΓ
          (fun h => SharedSubtypeVT.cons_index_eq hwf hacyc hr (hΓ ▸ back _ h) (hΓ ▸ hnew)) hfh hθw hwF hicl hmi
          hsi hri hT hc hex hbase hnew'
      have hw' := hform.wellFormed hD hwF
      have hli' := (hform.initial_supportRec hD hw).1 Γ hli
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hwF).closed_iff hD).mpr hicl
      have hlb' := ((BC.ConstructorRefines.fold hT hc hex).initial_supportRec hD hwbF.toV).1 Γ hlb
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb'
      obtain ⟨-, -, hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields hfh
      obtain ⟨-, -, hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew'.cons_fields hfh
      obtain ⟨ξs, hc, hrs, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew' hfh hlenτ hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < (T_d.fieldTypes n βs υs).length := by omega
          exact constructor_pullback hwf hΓ hacyc (hread i hiValue)
            ((BC.Ty.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial)).toV
            (BC.Tys.ValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (BC.Tys.ValidLifetimes.getElem hlb'.unfoldStep i hiBase)
            (BC.TypeDecl.fieldTypes_closed_of_wellFormedV hD hT hwbF.toV i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) (hres i hiNew hiBase) (hsI i hiValue)
            (hsT i hiValue))
      exact ⟨_, hform.trans hc, hfold ξs hrs, back _ hs, ht⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      obtain ⟨o₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
      cases o₀ with
      | some observer =>
          obtain ⟨a, p, c, b, f, hp, hrest⟩ :=
            hbase.resLoan_initial_projection hD (BC.LftValidV_free.mp hlb.unfoldStep.1)
          cases hp with
          | refl he => exact (hri a p c b f he.symm).elim
          | mutLoan he => exact (hmi _ _ he).elim
          | shrLoan he => exact (hsi _ _ he).elim
          | resLoan he => exact (hri _ _ _ _ _ he).elim
      | none =>
          have hb := BC.SubtypeM.trans hbase
            ((BC.InitialLoanPath.resLoan (α := none) (β := none) rfl (.emptyDead rfl)
              (.refl rfl)).toShared (hbase.wf_fwd hD hwF))
          have hback :=
            (BC.InitialLoanPath.resLoan (Γ := Γ) (α := none) (β := none) rfl (.emptyDead rfl)
              (.refl rfl)).toShared hwtF
          have hn := SharedSubtypeVT.trans hD hvw hnew hback
          simp only [BC.ResStable] at hres
          obtain ⟨ν, hc, hrs, hv, ht⟩ :=
            constructor_pullback hwf hΓ hacyc hr hw hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor
                hres hold hn
          have hh := BC.Ty.WellFormed.resLoan_iff.mp hwtF
          exact ⟨ν, hc, hrs, hv, BC.SubtypeM.trans
            (.sharedMutLoanRightOld (α := none) rfl rfl rfl (ht.mono (BC.Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) (.emptyDead rfl) hh.1
              (hh.1.symm.trans hh.2.1))⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      simp only [BC.ResStable] at hres
      rename_i old α pnew β fnew
      obtain ⟨r₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
      have hαSize : 0 < sizeOf (BC.LftVar.ofOpt r₀) := by
        cases r₀ with
        | none => simp [BC.LftVar.ofOpt]
        | some a => simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec]; omega
      obtain ⟨β', hβ'⟩ := BC.LftVar.free_of_LC_nil hbc.2.2.1
      subst hβ'
      obtain ⟨a, p, i, rfl, hβ, hf, hb⟩ :=
        hbase.resBorrow_nonloan_source (BC.LftValidV_free.mp hlb.unfoldStep.2.1) hmi hsi hri hrbi
      have hn : SharedSubtypeVT D Δ Γ v (.mutBorrow (some (.free β')) fnew pnew) :=
        SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hvw hvl hold hli hlt hnew
      have hb' : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some a) p i)
          (.mutBorrow (some (.free β')) fnew old) :=
        .mutBorrow rfl rfl hβ hf hb.of_empty_alpha
      have hc' : BC.ConstructorRefines D (.mutBorrow (some (.free β')) fnew old)
          (.mutBorrow (some (.free β')) fnew pnew) := by
        rw [BC.ConstructorRefines]
        exact ⟨rfl, rfl, hctor⟩
      have hr' : BC.ResStable D Γ (.mutBorrow (some (.free β')) fnew old)
          (.mutBorrow (some (.free β')) fnew pnew) := by
        simpa only [BC.ResStable] using hres.2
      have hfinal : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some (.free β')) fnew pnew)
          (.resBorrow (r₀ >>= fun x => pure (BC.LftVar.free x)) pnew (some (.free β')) fnew) := by
        exact BC.SubtypeM.trans (.resBorrowRight (α := none) (β := some β') rfl rfl)
          (.resBorrow (α := none) (α' := r₀) (β := some β') (β' := some β') rfl rfl
            (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl))
      obtain ⟨ν, hc, hrs, hv, ht⟩ := constructor_pullback
        (base := .mutBorrow (some (.free β')) fnew old)
        (target := .mutBorrow (some (.free β')) fnew pnew)
        hwf hΓ hacyc hr hw hli
        (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hlb.unfoldStep.2.1, hlb.unfoldStep.2.2.2,
            hlb.unfoldStep.2.2.1⟩) ⟨hbc.2.2.1, hbc.2.2.2, hbc.2.1⟩ hb' hc' hr' hold hn
      exact ⟨ν, hc, hrs, hv, BC.SubtypeM.trans ht hfinal⟩
  case h_11 =>
      obtain ⟨rfl, rfl, σs, hσ, hlenBT, hcf⟩ := hctor
      rename_i V U n υs targetFields
      obtain ⟨cons, αv, τv, values, ηs, ζ, φ, hfh, hθw, fwd, back, hread⟩ :=
        SharedSubtypeVT.adt_view hD hr hvw
          (hnew.constructor_source hvw hvl hlt hwtF.closed hheadT hnc hncy hna hnb hconditional)
      have hnew' := fwd _ hnew
      simp only [BC.ResStable] at hres
      have hres := hres σs hσ
      obtain ⟨τs, initialFields, hform, hfold, hbase', hold'⟩ :=
        (fwd _ hold).variants_pullback_form hD
          (fun h => SharedSubtypeVT.cons_index_eq hwf hacyc hr (hΓ ▸ back _ h) (hΓ ▸ hnew)) hfh hθw hwF hicl
          hmi hsi hri hσ hbase hnew'
      have hw' := hform.wellFormed hD hwF
      have hli' := (hform.initial_supportRec hD hw).1 Γ hli
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hwF).closed_iff hD).mpr hicl
      have hmem := BC.Variants.lookup_mem hσ
      have hlb' : (BC.Ty.cons U n υs σs).ValidLifetimes Γ :=
        BC.Ty.ValidLifetimes_cons.mpr ((BC.Ty.ValidLifetimes_variants.mp hlb) σs hmem)
      have hbcV := hbc
      simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Variants.LC_iff] at hbcV
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb'
      obtain ⟨-, -, hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields hfh
      obtain ⟨-, -, hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew'.cons_fields hfh
      obtain ⟨ξs, hc, hrs, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew' hfh hlenτ hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < σs.length := by omega
          exact constructor_pullback hwf hΓ hacyc (hread i hiValue)
            ((BC.Ty.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial)).toV
            (BC.Tys.ValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (BC.Tys.ValidLifetimes.getElem hlb'.unfoldStep i hiBase)
            (hbcV.2 σs hmem _ (List.getElem_mem hiBase))
            (hbi i hiInitial) (hcf i hiNew hiBase) (hres i hiNew hiBase) (hsI i hiValue)
            (hsT i hiValue))
      exact ⟨_, hform.trans hc, hfold ξs hrs, back _ hs, ht⟩
  case h_12 =>
      cases hctor
      exact (hready hbase).elim
termination_by (sizeOf target, sizeOf initial + sizeOf v)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    first
    | apply Prod.Lex.left
      first
      | omega
      | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiNew)
        omega
    | apply Prod.Lex.right
      omega

end BorrowCheck.LLBCA

end
