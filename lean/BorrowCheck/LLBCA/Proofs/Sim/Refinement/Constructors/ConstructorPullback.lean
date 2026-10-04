module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SharedConstructorAgreement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialProjectionStable
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialBorrowObservation

@[expose] public section

namespace BorrowCheck.BC

theorem SharedSubtype.exposed_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs υs fields : List Value}
    (h : SharedSubtype D Δ Γ (.adt T αs τs) (.cons T c υs fields))
    (hD : D.WellFormed) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hT : D.HasTypeDecl T T_d) :
    SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c υs fields) := by
  obtain ⟨_, Td, hd, _, rfl, hargs, hfields⟩ := h.folded_cons_components hD hw
  cases hd.unique hT
  exact .cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfields.length_eq
    (fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi))

private theorem SharedSubtype.common_cons_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {c : Nat}
    {τs υs initialFields targetFields : List Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hold : SharedSubtype D Δ Γ source (.cons T c τs initialFields))
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields)) :
    ∃ sourceFields : List Value,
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
  obtain ⟨fs, hs, hs', hrebuild⟩ := SharedSubtype.cons_source_fields hD hw hold hnew
  refine ⟨fs, ⟨hs.length_eq, fun i hi => hs.get hi (by simpa only [hs.length_eq] using hi)⟩,
    ⟨hs'.length_eq, fun i hi => hs'.get hi (by simpa only [hs'.length_eq] using hi)⟩, ?_⟩
  intro newFields hlen hfields
  exact hrebuild newFields (SharedSubtype.list_of_get hlen hfields)

private theorem SharedSubtype.lift_cons_pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {c : Nat}
    {τs υs initialFields targetFields : List Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hold : SharedSubtype D Δ Γ source (.cons T c τs initialFields))
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields))
    (hlenτ : τs.length = υs.length)
    (hheader : ∀ j (hj : j < τs.length), Compat D τs[j] υs[j])
    (hfields : ∀ i (hi : i < initialFields.length) (hi' : i < targetFields.length)
      (field : Value), SharedSubtype D Δ Γ field initialFields[i] →
      SharedSubtype D Δ Γ field targetFields[i] →
      ∃ ζ, ConstructorRefines D initialFields[i] ζ ∧
        SharedSubtype D Δ Γ field ζ ∧ SharedSubtype D Δ Γ ζ targetFields[i]) :
    ∃ ζ, ConstructorRefines D (.cons T c τs initialFields) ζ ∧
      SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ (.cons T c υs targetFields) := by
  obtain ⟨sourceFields, ⟨hlen₀, hs₀⟩, ⟨hlen₁, hs₁⟩, hrebuild⟩ :=
    hold.common_cons_fields hD hw hnew
  have hresult (i : Fin sourceFields.length) :
      ∃ ζ, ConstructorRefines D initialFields[i.val] ζ ∧
        SharedSubtype D Δ Γ sourceFields[i.val] ζ ∧
        SharedSubtype D Δ Γ ζ targetFields[i.val] :=
    hfields i.val (by omega) (by omega) sourceFields[i.val] (hs₀ i.val i.isLt) (hs₁ i.val i.isLt)
  choose values hctor hsource htarget using hresult
  let newFields := List.ofFn values
  have hlenNew : sourceFields.length = newFields.length := by simp [newFields]
  have hcr : ConstructorRefines D (.cons T c τs initialFields)
      (.cons T c τs newFields) := by
    rw [ConstructorRefines]
    refine ⟨rfl, rfl, rfl, hlen₀.symm.trans hlenNew, ?_⟩
    intro i hi hi'
    have hiSource : i < sourceFields.length := by omega
    simpa only [newFields, List.getElem_ofFn] using hctor ⟨i, hiSource⟩
  refine ⟨_, hcr, hrebuild newFields hlenNew ?_, ?_⟩
  · intro i hi
    simpa only [newFields, List.getElem_ofFn] using hsource ⟨i, hi⟩
  · refine .cons rfl rfl hlenτ hheader (hlenNew.symm.trans hlen₁) ?_
    intro i hi
    have hiSource : i < sourceFields.length := by omega
    simpa only [newFields, List.getElem_ofFn] using htarget ⟨i, hiSource⟩

private theorem SharedSubtype.cons_pullback_form
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial : Value}
    {T : String} {c : Nat}
    {υs oldFields targetFields : List Value}
    (hD : D.WellFormed) (hw : initial.WellFormed D Δ)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hbase : SharedSubtype D Δ Γ initial (.cons T c υs oldFields))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields)) :
    ∃ τs initialFields,
      ConstructorRefines D initial (.cons T c τs initialFields) ∧
      SharedSubtype D Δ Γ (.cons T c τs initialFields) (.cons T c υs oldFields) ∧
      SharedSubtype D Δ Γ source (.cons T c τs initialFields) := by
  rcases hbase.cons_source_head hmut hshared with
    ⟨U, as, ts, rfl⟩ | ⟨U, n, ts, vs, rfl⟩ | ⟨α, p, current, β, f, he⟩
  · obtain ⟨rfl, Td, hd, hone, rfl, _, _⟩ := hbase.folded_cons_components hD hw
    exact ⟨_, _, ConstructorRefines.fold hd (by omega),
      hbase.exposed_fields hD hw hd, hold.select_constructor hD hd hw hnew⟩
  · obtain ⟨rfl, rfl, _, _⟩ := hbase.cons_components hD hw
    exact ⟨_, _, .refl D _, hbase, hold⟩
  · exact (hreserved α p current β f he).elim

private theorem SharedSubtype.adt_pullback_form
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial : Value}
    {T : String} {T_d : TypeDecl} {c : Nat} {βs : List (Option Lifetime)}
    {υs targetFields : List Value}
    (hD : D.WellFormed) (hw : initial.WellFormed D Δ)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hbase : SharedSubtype D Δ Γ initial (.adt T βs υs))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields)) :
    ∃ τs initialFields,
      ConstructorRefines D initial (.cons T c τs initialFields) ∧
      SharedSubtype D Δ Γ (.cons T c τs initialFields)
        (.cons T c υs (T_d.fieldTypes c βs υs)) ∧
      SharedSubtype D Δ Γ source (.cons T c τs initialFields) := by
  have hh := LLBCA.sharedAdtHead_back hbase rfl
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.toShape
      simp only [Value.shape, Shape.adt.injEq] at he
      cases he.1
      exact ⟨_, _, ConstructorRefines.fold hT hc,
        hbase.unfold_constructor_of_subtype hD hT hc hw,
        hold.select_constructor hD hT hw hnew⟩
  | cons U n ts vs =>
      have he := hbase.toShape
      simp only [Value.shape, Shape.adt.injEq] at he
      cases he.1
      have hws := (hold.wellFormed_iff hD).mpr hw
      cases hold.common_source_cons_index hnew hD hws
      exact ⟨_, _, .refl D _, hbase.constructor_target hD hT hw, hold⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot => cases hh

theorem SharedSubtype.box_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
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
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | adt | cons | bot =>
      simp [accessFields] at ha

theorem SharedSubtype.mutBorrow_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise target : Value} {β : Lifetime}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : LftLive Γ β)
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreservedLoan : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (hreservedBorrow : ∀ α p β f, source ≠ .resBorrow α p β f)
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise target)) :
    ∃ α p inner, source = .mutBorrow (some α) p inner ∧
      LftGe Γ (some α) (some β) ∧ Compat D p promise ∧ SharedSubtype D Δ Γ inner target := by
  classical
  have hdβ : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl
  obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 2 (some β) [target]
    (by simp only [accessFields, ↓reduceIte, if_neg hdβ])
  cases source with
  | symbolic | ifThenElse => simp [accessFields] at ha
  | mutBorrow α p inner =>
      by_cases hd : LftDead Γ α
      · simp only [accessFields, ↓reduceIte, if_pos hd, reduceCtorEq] at ha
      · simp only [accessFields, ↓reduceIte, if_neg hd, Option.some.injEq,
          Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩
        have hw' := (h.wellFormed_iff hD).mp hw
        have hshape := h.toShape
        simp only [Value.shape, Shape.mutBorrow.injEq] at hshape
        have hc := Compat.ofShape (Value.WellFormed.mutBorrow_iff.mp hw).2.1
          (Value.WellFormed.mutBorrow_iff.mp hw').2.1 hshape.1
        cases α with
        | none => exact (hd .empty).elim
        | some α => exact ⟨α, p, inner, rfl, hge, hc,
            hs.get (i := 0) (by simp) (by simp)⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreservedLoan α p current β f rfl).elim
  | resBorrow α p β f => exact (hreservedBorrow α p β f rfl).elim
  | lit | var | tuple | box | shrBorrow | adt | cons | bot =>
      simp [accessFields] at ha

theorem SharedSubtype.shrBorrow_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {β : Lifetime}
    (hl : LftLive Γ β)
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some β) target)) :
    ∃ α inner, source = .shrBorrow (some α) inner ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ inner target := by
  classical
  have hdβ : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl
  obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 3 (some β) [target]
    (by simp only [accessFields, ↓reduceIte, if_neg hdβ])
  cases source with
  | symbolic | ifThenElse => simp [accessFields] at ha
  | shrBorrow α inner =>
      by_cases hd : LftDead Γ α
      · simp only [accessFields, ↓reduceIte, if_pos hd, reduceCtorEq] at ha
      · simp only [accessFields, ↓reduceIte, if_neg hd, Option.some.injEq,
          Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩
        cases α with
        | none => exact (hd .empty).elim
        | some α => exact ⟨α, inner, rfl, hge, hs.get (i := 0) (by simp) (by simp)⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | box | mutBorrow | resBorrow | adt | cons | bot =>
      simp [accessFields] at ha

theorem SharedSubtype.tuple_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value} {types : List Value}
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
  | lit | var | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot =>
      simp [accessFields] at ha

/-- Pull constructor-only information into a second, already narrower view,
    retaining its own arguments. The common source rules out incompatible
    constructor choices. -/
theorem SharedSubtype.constructor_pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial base target : Value}
    (hD : D.WellFormed)
    (hw : initial.WellFormed D Δ) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ)
    (hbase : SharedSubtype D Δ Γ initial base) (hctor : ConstructorRefines D base target)
    (hold : SharedSubtype D Δ Γ source initial) (hnew : SharedSubtype D Δ Γ source target) :
    ∃ ζ, ConstructorRefines D initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ target := by
  classical
  by_cases hready : SharedSubtype D Δ Γ initial target
  · exact ⟨initial, .refl D initial, hold, hready⟩
  have hchanged : target ≠ base := by
    intro he
    subst target
    exact hready hbase
  have hhead := hbase.constructor_head hli hlb (hctor.head_of_ne hchanged)
  have hws := (hold.wellFormed_iff hD).mpr hw
  have hwb := (hbase.wellFormed_iff hD).mp hw
  have hlt := (hctor.initial_support hD hwb).1 Γ hlb
  have hwt := (hnew.wellFormed_iff hD).mp hws
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hhead.elim
      | none =>
          have hfw := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2
          obtain ⟨s, hpath, hs, rebuild⟩ := hold.resLoan_future_lens hD hws hw hli
          have hsize := hpath.size_le
          have lift {ν : Value} (hc : ConstructorRefines D f ν) (hv : SharedSubtype D Δ Γ s ν) :
              ConstructorRefines D (.resLoan α p c none f) (.resLoan α p c none ν) ∧
              SharedSubtype D Δ Γ source (.resLoan α p c none ν) ∧
              (Value.resLoan α p c none ν).WellFormed D Δ := by
            have hcf := hc.resLoan_future (α := α) (p := p) (c := c)
            exact ⟨hcf, rebuild ν (hc.sharedSubtype hD hfw) hv,
              ((hcf.sharedSubtype (Γ := Γ) hD hw).wellFormed_iff hD).mpr hw⟩
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
              have hb := (InitialLoanPath.resLoan rfl .empty (.refl rfl)).project_observation
                hw hbase hlb trivial
              have hn := hwhole.project_loan_path hD hwb hlb hpath hws (.transRule hs hb) hnew
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hfw hli.2.2.2.2 hlb hb hwhole hs hn
              obtain ⟨hcf, hv', hw'⟩ := lift hc hv
              exact ⟨_, hcf, hv', .transRule
                ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hw') ht⟩
          case h_4 =>
              have hb := SharedSubtype.transRule hbase (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              have hn := SharedSubtype.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hli hlb.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              have hb := SharedSubtype.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))
              have hn := SharedSubtype.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hli hlb.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .shrLoanRight rfl rfl ht⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              have hn := SharedSubtype.transRule hnew
                ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwt)
              cases observer with
              | none =>
                  have hb := SharedSubtype.transRule hbase
                    ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwb)
                  obtain ⟨ν, hc, hv, ht⟩ :=
                    constructor_pullback hD hw hli hlb.2.2.2.2 hb hctor hold hn
                  have hh := Value.WellFormed.resLoan_iff.mp hwt
                  exact ⟨ν, hc, hv, .transRule
                    (.mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
                    (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
              | some observer =>
                  rcases hbase.resLoan_initial_cases hw hlb.1 with
                    ⟨hd, hα, hp, hcurrent, hb⟩ | ⟨hd, hb⟩
                  · have hn' := hctor.project_loan_path hD
                      (Value.WellFormed.resLoan_iff.mp hwb).2.2.2.2 hlb.2.2.2.2
                      hpath hws (.transRule hs hb) hn
                    obtain ⟨ν, hc, hv, ht⟩ :=
                      constructor_pullback hD hfw hli.2.2.2.2 hlb.2.2.2.2 hb hctor hs hn'
                    obtain ⟨hcf, hv', hw'⟩ := lift hc hv
                    exact ⟨_, hcf, hv', .resLoan rfl rfl hα (.refl rfl) hp hcurrent ht⟩
                  · have hn' := hwhole.project_loan_path hD hwb hlb
                      hpath hws (.transRule hs hb) hnew
                    obtain ⟨ν, hc, hv, ht⟩ :=
                      constructor_pullback hD hfw hli.2.2.2.2 hlb hb hwhole hs hn'
                    obtain ⟨hcf, hv', hw'⟩ := lift hc hv
                    exact ⟨_, hcf, hv', .transRule
                      ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hw') ht⟩
          case h_10 =>
              have hb := hbase.resLoan_resBorrow_future hw hlb.2.1
              have hn := hwhole.project_loan_path hD hwb hlb hpath hws (.transRule hs hb) hnew
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hfw hli.2.2.2.2 hlb hb hwhole hs hn
              obtain ⟨hcf, hv', hw'⟩ := lift hc hv
              exact ⟨_, hcf, hv', .transRule
                ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hw') ht⟩
          case h_11 => exact (hchanged hctor).elim
    · cases β with
      | none => exact hhead.elim
      | some β =>
          have hpw := (Value.WellFormed.resBorrow_iff.mp hw).2.1
          obtain ⟨s, hsource, hs, rebuild⟩ := hold.resBorrow_initial_projection hws hli.2.1
          have hsw := (hs.wellFormed_iff hD).mpr hpw
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_3 | h_6 | h_7 | h_8 =>
              have he := hbase.toShape
              simp only [Value.shape, reduceCtorEq] at he
          case h_2 =>
              obtain ⟨rfl, rfl, hctor⟩ := hctor
              obtain ⟨hα, hβ, hf, hb⟩ := hbase.resBorrow_view hlb.1
              obtain ⟨s', he, hn⟩ := hnew.borrowCurrent hlt.1
              have heq : s = s' := Option.some.inj (hsource.symm.trans he)
              subst s'
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hpw hli.2.2.1 hlb.2.2 hb hctor hs hn
              exact ⟨_, hc.resBorrow_current, rebuild ν hv,
                .transRule (.resBorrowActivate rfl rfl hα) (.mutBorrow rfl rfl hβ hf ht)⟩
          case h_4 =>
              have hb := SharedSubtype.transRule hbase (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              have hn := SharedSubtype.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hli hlb.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              have hb := SharedSubtype.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))
              have hn := SharedSubtype.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hli hlb.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .shrLoanRight rfl rfl ht⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              cases observer with
              | some observer =>
                  obtain ⟨a, p', c', b, f', hp, hrest⟩ := hbase.resLoan_initial_projection hlb.1
                  cases hp with
                  | refl he => cases he
                  | mutLoan he | shrLoan he | resLoan he => cases he
              | none =>
                  have hb := SharedSubtype.transRule hbase
                    ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwb)
                  have hn := SharedSubtype.transRule hnew
                    ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwt)
                  obtain ⟨ν, hc, hv, ht⟩ :=
                    constructor_pullback hD hw hli hlb.2.2.2.2 hb hctor hold hn
                  have hh := Value.WellFormed.resLoan_iff.mp hwt
                  exact ⟨ν, hc, hv, .transRule
                    (.mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
                    (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
          case h_10 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              obtain ⟨hα, hβ, hf, hb⟩ := hbase.resBorrow_components hlb.2.1
              obtain ⟨s', he, hn, rebuild'⟩ := hnew.resBorrow_initial_projection hws hlt.2.1
              have heq : s = s' := Option.some.inj (hsource.symm.trans he)
              subst s'
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hpw hli.2.2.1 hlb.2.2.1 hb hctor hs hn
              exact ⟨_, hc.resBorrow_current, rebuild ν hv, .resBorrow rfl rfl hα hβ ht hf⟩
          case h_11 => exact (hchanged hctor).elim
  by_cases hmutI : ∃ α v, initial = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hhead.elim
    | none =>
        have hwi := Value.WellFormed.mutLoan_iff.mp hw
        have hb := SharedSubtype.trans hD hwi
          (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hbase
        have hs := SharedSubtype.trans hD hws hold
          (SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback hD hwi hli.2 hlb hb hctor hs hnew
        have hc' : ConstructorRefines D (.mutLoan none inner) (.mutLoan none ζ) := by
          rw [ConstructorRefines]
          exact hc
        exact ⟨_, hc', .mutLoanRight rfl rfl (hs.mono (Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeft rfl rfl (.empty) ht⟩
  by_cases hshrI : ∃ α v, initial = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrI
    have hwi := Value.WellFormed.shrLoan_iff.mp hw
    have hb := SharedSubtype.trans hD hwi
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hbase
    have hs := SharedSubtype.trans hD hws hold
      (SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hwi hli.2 hlb hb hctor hs hnew
    have hc' : ConstructorRefines D (.shrLoan α inner) (.shrLoan α ζ) := by
      rw [ConstructorRefines]
      exact ⟨rfl, hc⟩
    exact ⟨_, hc', .shrLoanRight rfl rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hmutS : ∃ α v, source = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutS
    have hd := hold.constructor_mutLoan_dead rfl hli hhead
    have hwi := Value.WellFormed.mutLoan_iff.mp hws
    have hs := SharedSubtype.trans hD hwi
      (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hold
    have ht := SharedSubtype.trans hD hwi
      (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hw hli hlb hbase hctor hs ht
    exact ⟨ζ, hc, .mutLoanDeadLeft rfl rfl hd hs, ht⟩
  by_cases hshrS : ∃ α v, source = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrS
    have hwi := Value.WellFormed.shrLoan_iff.mp hws
    have hs := SharedSubtype.trans hD hwi
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hold
    have ht := SharedSubtype.trans hD hwi
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hw hli hlb hbase hctor hs ht
    exact ⟨ζ, hc, .shrLoanLeft rfl rfl hs, ht⟩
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
      obtain ⟨s, heS, hsnorm, hsi⟩ := hold.box_source_view hws
      obtain ⟨s', heT, _, hst⟩ := hnew.box_source_view hws
      cases Value.box.inj (heS.symm.trans heT)
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback (source := s) (initial := i) (base := oldChild) (target := newChild)
          hD (Value.WellFormed.box_iff.mp hw)
          hli hlb hbi hctor hsi hst
      have hc' : ConstructorRefines D (.box i) (.box ζ) := by
        rw [ConstructorRefines]
        exact hc
      exact ⟨_, hc', .transRule hsnorm (.box rfl rfl hs), .box rfl rfl ht⟩
  case h_2 =>
      obtain ⟨rfl, rfl, hctor⟩ := hctor
      obtain ⟨a, p, i, rfl, hgeI, hpI, hbi⟩ := hbase.mutBorrow_source hD hw hlb.1 hmi hsi hri hrbi
      obtain ⟨b, q, s, heS, hsnorm, hgeS, hpS, hsi⟩ := hold.mutBorrow_source_view hD hws hli.1
      obtain ⟨b', q', s', heT, _, hgeT, hpT, hst⟩ := hnew.mutBorrow_source_view hD hws hlt.1
      obtain ⟨heβ, rfl, rfl⟩ := Value.mutBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD (Value.WellFormed.mutBorrow_iff.mp hw).2.2
          hli.2.2 hlb.2.2 hbi hctor hsi hst
      have hc' : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      exact ⟨_, hc', .transRule hsnorm (.mutBorrow rfl rfl hgeS hpS hs),
        .mutBorrow rfl rfl hgeI hpI ht⟩
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨a, i, rfl, hgeI, hbi⟩ := hbase.shrBorrow_source hlb.1 hmi hsi hri
      obtain ⟨b, s, heS, hsnorm, hgeS, hsi⟩ := hold.shrBorrow_source_view hws hli.1
      obtain ⟨b', s', heT, _, hgeT, hst⟩ := hnew.shrBorrow_source_view hws hlt.1
      obtain ⟨heβ, rfl⟩ := Value.shrBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD (Value.WellFormed.shrBorrow_iff.mp hw)
          hli.2 hlb.2 hbi hctor hsi hst
      have hc' : ConstructorRefines D (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, hc⟩
      exact ⟨_, hc', .transRule hsnorm (.shrBorrow rfl rfl hgeS hs),
        .shrBorrow rfl rfl hgeI ht⟩
  case h_4 =>
      have hb := SharedSubtype.trans hD hw hbase
        (SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      have ht := SharedSubtype.trans hD hws hnew
        (SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hw hli hlb.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      have hb := SharedSubtype.trans hD hw hbase
        (SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      have ht := SharedSubtype.trans hD hws hnew
        (SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hw hli hlb.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .shrLoanRight rfl rfl ht⟩
  case h_6 =>
      obtain ⟨hlenBT, hcf⟩ := hctor
      rename_i baseFields targetFields
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi hri
      obtain ⟨sourceFields, heS, hsnorm, hsi⟩ := hold.tuple_source_view hws
      obtain ⟨sourceFields', heT, _, hst⟩ := hnew.tuple_source_view hws
      cases Value.tuple.inj (heS.symm.trans heT)
      have hlenSI := hsi.length_eq
      have hlenST := hst.length_eq
      have hresult (i : Fin targetFields.length) :
          ∃ ζ, ConstructorRefines D initialFields[i.val] ζ ∧
            SharedSubtype D Δ Γ sourceFields[i.val] ζ ∧
            SharedSubtype D Δ Γ ζ targetFields[i.val] := by
        have hiNew := i.isLt
        have hiInitial : i.val < initialFields.length := by omega
        have hiBase : i.val < baseFields.length := by omega
        have hiSource : i.val < sourceFields.length := by omega
        exact constructor_pullback hD
          ((Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
          (Values.AllValidLifetimes.getElem hli i.val hiInitial)
          (Values.AllValidLifetimes.getElem hlb i.val hiBase)
          (hbi i.val hiInitial) (hcf i.val hiNew hiBase)
          (hsi.get hiSource hiInitial) (hst.get hiSource hiNew)
      choose values hcr hs ht using hresult
      let newFields := List.ofFn values
      have hlenNew : newFields.length = targetFields.length := by simp [newFields]
      have hc : ConstructorRefines D (.tuple initialFields) (.tuple newFields) := by
        rw [ConstructorRefines]
        refine ⟨by omega, ?_⟩
        intro i hi hi'
        have hiNew : i < targetFields.length := by omega
        simpa only [newFields, List.getElem_ofFn] using hcr ⟨i, hiNew⟩
      refine ⟨_, hc, .transRule hsnorm (.tuple rfl rfl (by omega) ?_),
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
      obtain ⟨τs, initialFields, hform, hbase', hold'⟩ :=
        hbase.cons_pullback_form hD hw hmi hsi hri hold hnew
      have hw' := ((hform.sharedSubtype (Γ := Γ) hD hw).wellFormed_iff hD).mpr hw
      have hli' := (hform.initial_support hD hw).1 Γ hli
      obtain ⟨hT, hc, hlenτ, hheader, hlenIB, hbi⟩ := hbase'.structural_components hD hw' hlb
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hD hws hnew hlenτ hheader (by
          intro i hiInitial hiNew field hs ht
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback hD
            ((Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli' i hiInitial)
            (Values.AllValidLifetimes.getElem hlb i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) hs ht)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlenBT, hcf⟩ := hctor
      rename_i βs U n υs targetFields
      obtain ⟨τs, initialFields, hform, hbase', hold'⟩ :=
        hbase.adt_pullback_form hD hw hmi hsi hri hT hc hold hnew
      have hw' := ((hform.sharedSubtype (Γ := Γ) hD hw).wellFormed_iff hD).mpr hw
      have hli' := (hform.initial_support hD hw).1 Γ hli
      have hlb' := ((ConstructorRefines.fold hT hc).initial_support hD hwb).1 Γ hlb
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ := hbase'.structural_components hD hw' hlb'
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hD hws hnew hlenτ hheader (by
          intro i hiInitial hiNew field hs ht
          have hiBase : i < (T_d.fieldTypes n βs υs).length := by omega
          exact constructor_pullback hD
            ((Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli' i hiInitial)
            (Values.AllValidLifetimes.getElem hlb' i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) hs ht)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      cases observer with
      | some observer =>
          obtain ⟨a, p, c, b, f, hp, hrest⟩ := hbase.resLoan_initial_projection hlb.1
          cases hp with
          | refl he => exact (hri a p c b f he.symm).elim
          | mutLoan he => exact (hmi _ _ he).elim
          | shrLoan he => exact (hsi _ _ he).elim
          | resLoan he => exact (hri _ _ _ _ _ he).elim
      | none =>
          have hb := SharedSubtype.transRule hbase
            ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwb)
          have hn := SharedSubtype.transRule hnew
            ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwt)
          obtain ⟨ν, hc, hv, ht⟩ :=
            constructor_pullback hD hw hli hlb.2.2.2.2 hb hctor hold hn
          have hh := Value.WellFormed.resLoan_iff.mp hwt
          exact ⟨ν, hc, hv, .transRule
            (.mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      obtain ⟨a, p, i, rfl, hβ, hf, hb⟩ :=
        hbase.resBorrow_nonloan_source hlb.2.1 hmi hsi hri hrbi
      have hold' := SharedSubtype.transRule hold (.resBorrowDeadRight rfl rfl .empty)
      obtain ⟨s, he, hs, rebuild⟩ := hold'.resBorrow_initial_projection hws hli.1
      obtain ⟨s', he', hn, rebuild'⟩ := hnew.resBorrow_initial_projection hws hlt.2.1
      have heq : s = s' := Option.some.inj (he.symm.trans he')
      subst s'
      obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD
        (Value.WellFormed.mutBorrow_iff.mp hw).2.2 hli.2.2 hlb.2.2.1 hb hctor hs hn
      have hcf : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ν) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      refine ⟨_, hcf, .transRule (rebuild ν hv) (.resBorrowActivate rfl rfl .empty), ?_⟩
      apply SharedSubtype.transRule (.mutBorrow rfl rfl hβ hf ht)
      exact .transRule (.resBorrowDeadRight rfl rfl .empty)
        (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
  case h_11 =>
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

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

private theorem SharedSubtypeVT.constructor_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} {τ : BC.Value}
    (hw : v.WellFormed D Δ Γ S Α allow)
    (hvl : v.AllValidLifetimes Γ) (htl : τ.AllValidLifetimes Γ) (hh : τ.ConstructorHead)
    (hchild : ∀ e child, v.preparationChild ≠ some (e, child))
    (hcyclic : ∀ vis ℓ α future suffix, v ≠ .cyclicMutLoan vis ℓ α future suffix)
    (hactivatedLoan : ∀ α p c β f child, v ≠ .activatedResLoan α p c β f child)
    (hactivatedBorrow : ∀ α p β f child, v ≠ .activatedResBorrow α p β f child)
    (hconditional : ¬ ∃ s b child other, v = .ifThenElse s b child other)
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    match τ with
    | .box _ => ∃ child, v = .box child
    | .tuple _ => ∃ fields, v = .tuple fields
    | .mutBorrow (some _) _ _ =>
        (∃ ℓ α₀ α promise child, v = .mutBorrow ℓ α₀ α promise child) ∨
        (∃ ℓ α promise current child, v = .cyclicMutBorrow ℓ α promise current child) ∨
        (∃ ℓ β₀ β future promise suffix, v = .cyclicResBorrow ℓ β₀ β future promise suffix)
    | .shrBorrow (some _) _ =>
        ∃ ℓ P α₀ initial α current, v = .shrBorrow ℓ P α₀ initial α current
    | .cons T c _ _ => ∃ cons αs τs fields, v = .adt T c cons αs τs fields
    | _ => True := by
  cases h with
  | ifThenElseElim hv hi ho | ifThenElseKnownElim hv hg hi =>
      exact (hconditional ⟨_, _, _, _, hv⟩).elim
  | ifThenElseKnownIntroTrue ht hg hi hc hwt | ifThenElseKnownIntroFalse ht hg hi hc hwt =>
      cases ht
      trivial
  | lit hv ht | symbolicElim hv ht | symbolicSubtype hv ht
  | ifThenElseTrue hv ht | ifThenElseFalse hv ht => cases ht; trivial
  | var hv ht hx | adt hv ht hd hα hlenτ hc hi hf hlen hs
  | fakeMutLoan hv ht hle hs | shrLoan hv ht hs | botBot hv ht hc
  | bot ht hc | mutLoanRight ht hs | shrLoanRight ht hs =>
      cases ht
      trivial
  | tuple hv ht hlen hs => cases ht; exact ⟨_, hv⟩
  | box hv ht hs => cases ht; exact ⟨_, hv⟩
  | cons hv ht hlenτ hc hlen hs => cases ht; exact ⟨_, _, _, _, hv⟩
  | mutBorrow hv ht hge hc hs =>
      cases ht
      rename_i ℓ α₀ α β promise promise' target child
      cases β with
      | none => trivial
      | some β => exact .inl ⟨ℓ, α₀, α, promise, child, hv⟩
  | cyclicMutBorrow hv ht hge hc hs hwt =>
      cases ht
      rename_i ℓ α β promise current promise' target child
      cases β with
      | none => trivial
      | some β => exact .inr (.inl ⟨ℓ, α, promise, current, child, hv⟩)
  | cyclicResBorrow hv ht hge hm hc hs hwt =>
      cases ht
      rename_i future future' promise current' view suffix ℓ β₀ β β'
      cases β' with
      | none => trivial
      | some β' => exact .inr (.inr ⟨ℓ, β₀, β, future, promise, suffix, hv⟩)
  | resLoan hv ha hb hp hc hm hs hwt =>
      subst v
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
      have hd := hs.constructor_resLoan_dead rfl (S.allValidLifetimes_resolve htl) (hh.resolve S τ)
      exact ((BC.LftDead.leDead hd hb).not_live hvl.2.2.1).elim
  | resBorrow hv ha hb hm hc hs hwt =>
      subst v
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
      cases τ with
      | symbolic | ifThenElse => trivial
      | box | tuple | cons =>
          have hd := hs.constructor_resBorrow_dead (S.allValidLifetimes_resolve htl)
            (by simp only [SymbolFacts.resolve, BC.Value.ObservationHead])
          exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | mutBorrow α p c =>
          cases α with
          | none => trivial
          | some =>
              have hd := hs.constructor_resBorrow_dead (S.allValidLifetimes_resolve htl)
                (by simp only [SymbolFacts.resolve, BC.Value.ObservationHead])
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | shrBorrow α c =>
          cases α with
          | none => trivial
          | some =>
              have hd := hs.constructor_resBorrow_dead (S.allValidLifetimes_resolve htl)
                (by simp only [SymbolFacts.resolve, BC.Value.ObservationHead])
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | lit | var | mutLoan | shrLoan | resLoan | resBorrow | adt | bot => trivial
  | cyclicResLoan hv hb hm hs hwt =>
      subst v
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
      have hd := hs.constructor_mutLoan_dead rfl (S.allValidLifetimes_resolve htl) (hh.resolve S τ)
      exact ((BC.LftDead.leDead hd hb).not_live hvl.1).elim
  | activatedResLoan hv ht hd hp hc hs | activatedResLoanSkip hv hs =>
      exact (hactivatedLoan _ _ _ _ _ _ hv).elim
  | activatedResBorrow hv ht hs | activatedResBorrowSkip hv hs =>
      exact (hactivatedBorrow _ _ _ _ _ hv).elim
  | resLoanDeadRight ht hd hp hc hs | resBorrowDeadRight ht hs =>
      cases ht
      trivial
  | shrBorrow hv ht hge hs hwt =>
      cases ht
      rename_i ℓ P α₀ initial α β current target
      cases β with
      | none => trivial
      | some β => exact ⟨ℓ, P, α₀, initial, α, current, hv⟩
  | deadMutBorrow hv ht hge hc hs hwt =>
      subst v
      cases ht
      rename_i α β promise promise' current target child
      cases β with
      | none => trivial
      | some β =>
          have hd : BC.LftDead Γ α := by
            cases child with
            | none => exact hw.2.1
            | some child => exact hw.2.1
          exact ((BC.LftDead.leDead hd hge).not_live htl.1).elim
  | deadShrBorrow hv ht hge hs hwt =>
      subst v
      cases ht
      rename_i α β initial target child
      cases β with
      | none => trivial
      | some β =>
          have hd : BC.LftDead Γ α := by
            cases child with
            | none => exact hw.1
            | some child => exact hw.1
          exact ((BC.LftDead.leDead hd hge).not_live htl.1).elim
  | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs =>
      exact (hchild _ _ (by rw [hv]; rfl)).elim
  | mutLoan hv hle hm hs hwt | virtualMutLoan hv hle hm hs hwt =>
      subst v
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
      exact (UsableSharedLifetime.not_dead ⟨_, hvl.1, hle⟩
        (hs.constructor_mutLoan_dead rfl (S.allValidLifetimes_resolve htl) (hh.resolve S τ))).elim
  | cyclicMutLoan hv hm hs hwt => exact (hcyclic _ _ _ _ _ hv).elim
  | mutBorrowDeadRight ht hd hc =>
      cases ht
      rename_i α promise current
      cases α with
      | none => trivial
      | some α => exact (hd.not_live htl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      cases ht
      rename_i α current
      cases α with
      | none => trivial
      | some α => exact (hd.not_live htl.1).elim

private theorem SharedSubtypeVT.box_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ S (.box v) (.box τ)) :
    SharedSubtypeVT D Δ Γ S v τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse =>
      simp_all only [reduceCtorEq]
  | box hv ht hs => cases hv; cases ht; exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
  | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowDeadRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.mutBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {α : Option Lifetime} {promise p τ : BC.Value} {child : Value}
    (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ S (.mutBorrow ℓ α₀ α promise child) (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ BC.Compat D promise p ∧ SharedSubtypeVT D Δ Γ S child τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse =>
      simp_all only [reduceCtorEq]
  | mutBorrow hv ht hge hc hs => cases hv; cases ht; exact ⟨hge, hc, hs⟩
  | mutBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | lit | var | tuple | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
  | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | shrBorrowDeadRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowDeadRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.cmb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {β : Lifetime}
    {α : Option Lifetime} {promise current p τ : BC.Value} {child : Value}
    (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ S (.cyclicMutBorrow ℓ α promise current child) (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ α (some β) ∧ BC.Compat D promise p ∧
      ResolvedSharedSubtype D Δ.toBC Γ S current τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse =>
      simp_all only [reduceCtorEq]
  | cyclicMutBorrow hv ht hge hc hs hwt => cases hv; cases ht; exact ⟨hge, hc, hs⟩
  | mutBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | lit | var | tuple | mutBorrow | deadMutBorrow | deadMutBorrowSkip
  | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | shrBorrowDeadRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowDeadRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.crb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {β₀ β : Lifetime}
    {α : Option Lifetime} {future promise p τ : BC.Value} {suffix : List BC.Value}
    {Α : BC.LftSet} {allow : Bool}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ β₀ α future promise suffix).WellFormed D Δ Γ S Α allow)
    (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ S (.cyclicResBorrow ℓ β₀ α future promise suffix)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some β₀) (some β) ∧ BC.Compat D future p ∧
      ResolvedSharedSubtype D Δ.toBC Γ S promise τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse =>
      simp_all only [reduceCtorEq]
  | cyclicResBorrow hv ht hge hm hc hs hwt =>
      cases hv; cases ht
      exact ⟨hge, hc, .transRule (ResolvedSharedSubtype.of_sharedSubtype hD S
        ((hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.1) hw.2.2.2.2.1) hs⟩
  | mutBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
  | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight | shrBorrowDeadRight
  | resBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowDeadRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight =>
      simp_all only [reduceCtorEq]

theorem SharedSubtypeVT.shrBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {P : Projs} {α : Option Lifetime} {initial current τ : BC.Value}
    (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ S (.shrBorrow ℓ P α₀ initial α current) (.shrBorrow (some β) τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ ResolvedSharedSubtype D Δ.toBC Γ S initial τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse =>
      simp_all only [reduceCtorEq]
  | shrBorrow hv ht hge hs hwt => cases hv; cases ht; exact ⟨hge, hs⟩
  | shrBorrowDeadRight ht hd hc => cases ht; exact (hd.not_live hl).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
  | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowDeadRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.lift_cons_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {c : Nat} {cons : Bool} {αv : Option (List (Option Lifetime))}
    {τv τs υs initialFields targetFields : List BC.Value} {values : List Value}
    (hold : SharedSubtypeVT D Δ Γ S (.adt T c cons αv τv values)
      (.cons T c τs initialFields))
    (hnew : SharedSubtypeVT D Δ Γ S (.adt T c cons αv τv values)
      (.cons T c υs targetFields))
    (hlenτ : τs.length = υs.length)
    (hheader : ∀ j (hj : j < τs.length), BC.Compat D τs[j] υs[j])
    (hfields : ∀ i (hi : i < values.length) (hiI : i < initialFields.length)
      (hiNew : i < targetFields.length),
      ∃ ζ, BC.ConstructorRefines D initialFields[i] ζ ∧
        SharedSubtypeVT D Δ Γ S values[i] ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ targetFields[i]) :
    ∃ ζ, BC.ConstructorRefines D (.cons T c τs initialFields) ζ ∧
      SharedSubtypeVT D Δ Γ S (.adt T c cons αv τv values) ζ ∧
      BC.SharedSubtype D Δ.toBC Γ ζ (.cons T c υs targetFields) := by
  obtain ⟨hlenArgs, hc, hlenI, hsI⟩ := hold.cons_fields
  obtain ⟨hlenArgs', hc', hlenNew, hsNew⟩ := hnew.cons_fields
  have hresult (i : Fin values.length) :
      ∃ ζ, BC.ConstructorRefines D initialFields[i.val] ζ ∧
        SharedSubtypeVT D Δ Γ S values[i.val] ζ ∧
        BC.SharedSubtype D Δ.toBC Γ ζ targetFields[i.val] :=
    hfields i.val i.isLt (by omega) (by omega)
  choose types hctor hsource htarget using hresult
  let newFields := List.ofFn types
  have hlen : values.length = newFields.length := by simp [newFields]
  have hcr : BC.ConstructorRefines D (.cons T c τs initialFields)
      (.cons T c τs newFields) := by
    rw [BC.ConstructorRefines]
    refine ⟨rfl, rfl, rfl, hlenI.symm.trans hlen, ?_⟩
    intro i hi hi'
    have hiValue : i < values.length := by omega
    simpa only [newFields, List.getElem_ofFn] using hctor ⟨i, hiValue⟩
  refine ⟨_, hcr, .cons rfl rfl hlenArgs hc hlen ?_,
    .cons rfl rfl hlenτ hheader (hlen.symm.trans hlenNew) ?_⟩
  · intro i hi
    simpa only [newFields, List.getElem_ofFn] using hsource ⟨i, hi⟩
  · intro i hi
    have hiValue : i < values.length := by omega
    simpa only [newFields, List.getElem_ofFn] using htarget ⟨i, hiValue⟩

private theorem SharedSubtypeVT.adt_pullback_form
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αv : Option (List (Option Lifetime))} {βs : List (Option Lifetime)}
    {τv υs targetFields : List BC.Value}
    {values : List Value} {initial : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω)
    (hr : EnvRead Ω pre (.adt T c cons αv τv values))
    (hw : initial.WellFormed D Δ.toBC)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial (.adt T βs υs))
    (hold : SharedSubtypeVT D Δ Γ S (.adt T c cons αv τv values) initial)
    (hnew : SharedSubtypeVT D Δ Γ S (.adt T c cons αv τv values)
      (.cons T c υs targetFields)) :
    ∃ τs initialFields,
      BC.ConstructorRefines D initial (.cons T c τs initialFields) ∧
      BC.SharedSubtype D Δ.toBC Γ (.cons T c τs initialFields)
        (.cons T c υs (T_d.fieldTypes c βs υs)) ∧
      SharedSubtypeVT D Δ Γ S (.adt T c cons αv τv values)
        (.cons T c τs initialFields) := by
  have hh := sharedAdtHead_back hbase rfl
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.toShape
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at he
      cases he.1
      exact ⟨_, _, BC.ConstructorRefines.fold hT hc,
        hbase.unfold_constructor_of_subtype hwf.declsWf hT hc hw, hold.adt_constructor hT⟩
  | cons U n ts vs =>
      have he := hbase.toShape
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at he
      cases he.1
      cases hold.cons_index_eq hwf hr hnew
      exact ⟨_, _, .refl D _, hbase.constructor_target hwf.declsWf hT hw, hold⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot => cases hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Supported constructor information pulls back into the actual intermediate
    initial, including retained and transparent runtime values. -/
theorem SharedSubtypeVT.constructor_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path}
    {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω) (hr : EnvRead Ω pre v)
    (hw : initial.WellFormed D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.ConstructorRefines D base target)
    (hold : SharedSubtypeVT D Δ Γ S v initial) (hnew : SharedSubtypeVT D Δ Γ S v target) :
    ∃ ζ, BC.ConstructorRefines D initial ζ ∧ SharedSubtypeVT D Δ Γ S v ζ ∧
      BC.SharedSubtype D Δ.toBC Γ ζ target := by
  classical
  by_cases hconditional : ∃ s b child other, v = .ifThenElse s b child other
  · /- Missing: simultaneous constructor refinement of the actual child and
    stored alternative through a retained conditional initial. ConstructorRefines
    fixes conditional initials by equality, while SharedSubtypeVT can eliminate
    the runtime conditional. Reading its actual child does not refine the stored
    alternative or supply SharedSubtype from the unchanged initial to target. -/
    sorry
  by_cases hready : BC.SharedSubtype D Δ.toBC Γ initial target
  · exact ⟨initial, .refl D initial, hold, hready⟩
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  have hchanged : target ≠ base := by
    intro he
    subst target
    exact hready hbase
  have hheadB := hctor.head_of_ne hchanged
  have hheadI := hbase.constructor_head hli hlb hheadB
  have hwb := (hbase.wellFormed_iff hD).mp hw
  have hlt := (hctor.initial_support hD hwb).1 Γ hlb
  have hheadT :=
    (hctor.sharedSubtype hD hwb).constructor_head hlt hlb hheadB
  by_cases hmutI : ∃ α inner, initial = .mutLoan α inner
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hheadI.elim
    | none =>
        have hwi := BC.Value.WellFormed.mutLoan_iff.mp hw
        have hb := BC.SharedSubtype.trans hD hwi
          (BC.SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hbase
        have hs := SharedSubtypeVT.trans hD hvw hold
          (BC.SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback hwf hr hwi hli.2 hlb hb hctor hs hnew
        have hc' : BC.ConstructorRefines D (.mutLoan none inner) (.mutLoan none ζ) := by
          rw [BC.ConstructorRefines]
          exact hc
        exact ⟨_, hc', .mutLoanRight rfl (hs.mono (BC.Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeft rfl rfl (.empty) ht⟩
  by_cases hshrI : ∃ α inner, initial = .shrLoan α inner
  · obtain ⟨α, inner, rfl⟩ := hshrI
    have hwi := BC.Value.WellFormed.shrLoan_iff.mp hw
    have hb := BC.SharedSubtype.trans hD hwi
      (BC.SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hbase
    have hs := SharedSubtypeVT.trans hD hvw hold
      (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf hr hwi hli.2 hlb hb hctor hs hnew
    have hc' : BC.ConstructorRefines D (.shrLoan α inner) (.shrLoan α ζ) := by
      rw [BC.ConstructorRefines]
      exact ⟨rfl, hc⟩
    exact ⟨_, hc', .shrLoanRight rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hactiveL : ∃ α p c β f child, v = .activatedResLoan α p c β f child
  · obtain ⟨α, p, c, β, f, child, rfl⟩ := hactiveL
    have hs := hold.activatedResLoan_constructor hli hheadI hw
    have ht := hnew.activatedResLoan_constructor hlt hheadT (hnew.wellFormed hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        hw hli hlb hbase hctor hs ht
    exact ⟨ζ, hc, .activatedResLoanSkip rfl hs, ht⟩
  by_cases hactiveB : ∃ α p β f child, v = .activatedResBorrow α p β f child
  · obtain ⟨α, p, β, f, child, rfl⟩ := hactiveB
    have hs := hold.activatedResBorrow_constructor hli hheadI hw
    have ht := hnew.activatedResBorrow_constructor hlt hheadT (hnew.wellFormed hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        hw hli hlb hbase hctor hs ht
    exact ⟨ζ, hc, .activatedResBorrowSkip rfl hs, ht⟩
  by_cases hchild : ∃ e child, v.preparationChild = some (e, child)
  · obtain ⟨e, child, hdesc⟩ := hchild
    have hs := hold.constructor_child hdesc hvw hvl hli hheadI
    have ht := hnew.constructor_child hdesc hvw hvl hlt hheadT
    have hsize := Value.preparationChild_size hdesc
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (Value.preparationChild_read hdesc))
        hw hli hlb hbase hctor hs ht
    exact ⟨ζ, hc, hs.preparation_parent hdesc, ht⟩
  by_cases hcyclic : ∃ vis ℓ α future suffix, v = .cyclicMutLoan vis ℓ α future suffix
  · obtain ⟨vis, ℓ, α, future, suffix, rfl⟩ := hcyclic
    have hs := hold.cml_constructor_base rfl hvw hD hli hheadI
    have ht := hnew.cml_constructor_base rfl hvw hD hlt hheadT
    /- S-MIGRATION HOLE (H-CP): the VT leaf now records only resolved bounds
       (`ResolvedSharedSubtype … S`) for both the old initial and the new target, while
       `BC.SharedSubtype.constructor_pullback` and this theorem's third conclusion are
       raw. The raw pullback is not derivable from resolved bounds (resolution may
       select a known `ifThenElse` branch). Closing needs a resolved-form pullback and
       a resolved restatement of this auxiliary's third conclusion. -/
    sorry
  by_cases hreservedBase : ∃ σ, v.reservedViewBase = some σ
  · obtain ⟨σ, he⟩ := hreservedBase
    have hs := hold.reserved_constructor_base he hvw hD hli hheadI
    have ht := hnew.reserved_constructor_base he hvw hD hlt hheadT
    /- S-MIGRATION HOLE (H-CP): the VT leaf now records only resolved bounds
       (`ResolvedSharedSubtype … S`) for both the old initial and the new target, while
       `BC.SharedSubtype.constructor_pullback` and this theorem's third conclusion are
       raw. The raw pullback is not derivable from resolved bounds (resolution may
       select a known `ifThenElse` branch). Closing needs a resolved-form pullback and
       a resolved restatement of this auxiliary's third conclusion. -/
    sorry
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hheadI.elim
      | none =>
          cases α with
          | none =>
              have hh := BC.Value.WellFormed.resLoan_iff.mp hw
              have hforward : BC.SharedSubtype D Δ.toBC Γ f (.resLoan none p c none f) :=
                .transRule (.mutLoanRight rfl rfl (.refl rfl))
                  (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
              have hback := (BC.InitialLoanPath.resLoan (Γ := Γ) rfl .empty (.refl rfl)).toShared hw
              have hs := SharedSubtypeVT.trans hD hvw hold hback
              obtain ⟨ζ, hc, hv, ht⟩ := constructor_pullback hwf hr hh.2.2.2.2 hli.2.2.2.2
                hlb (.transRule hforward hbase) hctor hs hnew
              have hζ := hc.sharedSubtype (Γ := Γ) hD hh.2.2.2.2
              have hcomp := hζ.toCompat hD (hv.wellFormed hD hvw)
              have hcf := (hh.1.symm.trans hh.2.1).trans hcomp.symm
              exact ⟨_, hc.resLoan_future,
                .resLoanDeadRight rfl .empty hh.1 hcf
                  (.mutLoanRight rfl (hv.mono (BC.Ctx.Le.kill_self Γ none))),
                .transRule (.resLoanActivate rfl rfl .empty hh.1 hcf)
                  (.mutLoanDeadLeft rfl rfl .empty ht)⟩
          | some observer =>
              cases hold with
              | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
              | ifThenElseFalse he ht => cases ht
              | ifThenElseElim he hi ho | ifThenElseKnownElim he hg hi =>
                  exact (hconditional ⟨_, _, _, _, he⟩).elim
              | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
              | resLoan he hge hle hc hi hm hs hwt =>
                  subst v
                  have hwR := S.wellFormed_resolve hD hw
                  have hliR := S.allValidLifetimes_resolve hli
                  simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs hwR hliR
                  have hws := (hs.wellFormed_iff hD).mpr hwR
                  rcases hs.resLoan_initial_cases hws hliR.1 with
                    ⟨hd, hrest⟩ | ⟨hd, hrest⟩
                  · exact ((hd.leDead hle).not_live hvl.2.2.1).elim
                  · exact ((hd.leDead hle).not_live hvl.2.2.1).elim
              | mutLoan he hle hm hs hwt | virtualMutLoan he hle hm hs hwt
              | cyclicResLoan he hle hm hs hwt =>
                  subst v
                  have hliR := S.allValidLifetimes_resolve hli
                  simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs hliR
                  obtain ⟨a, p', c', b, f', hp, hrest⟩ := hs.resLoan_initial_projection hliR.1
                  cases hp with
                  | refl he => cases he
                  | mutLoan he hd hp =>
                      cases he
                      exact ((hd.leDead hle).not_live hvl.1).elim
                  | shrLoan he | resLoan he => cases he
              | resBorrow he ha hb hm hf hs hwt =>
                  subst v
                  exact (hreservedBase ⟨_, rfl⟩).elim
              | cyclicMutLoan he hm hs hwt =>
                  subst v
                  exact (hcyclic ⟨_, _, _, _, _, rfl⟩).elim
              | activatedResLoan he ht hd hc hs hwt hi | activatedResLoanSkip he hi =>
                  subst v
                  exact (hactiveL ⟨_, _, _, _, _, _, rfl⟩).elim
              | activatedResBorrowSkip he hi =>
                  subst v
                  exact (hactiveB ⟨_, _, _, _, _, rfl⟩).elim
              | deadMutBorrowSkip he hi | deadShrBorrowSkip he hi | virtualMutLoanSkip he hi
              | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
                  subst v
                  exact (hchild ⟨_, _, rfl⟩).elim
              | resLoanDeadRight ht hd hc hf hi =>
                  cases ht
                  exact (hd.not_live hli.1).elim
              | lit he ht => cases ht
              | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
              | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
              | cyclicResBorrow he ht | activatedResBorrow he ht | box he ht | tuple he ht
              | botBot he ht | adt he ht | cons he ht => cases ht
              | resBorrowDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht
              | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht
    · cases β with
      | none => exact hheadI.elim
      | some β =>
          have hαSize : 0 < sizeOf α := by
            cases α with
            | none => simp
            | some α => simp only [Option.some.sizeOf_spec]; omega
          have hmutable : SharedSubtypeVT D Δ Γ S v (.mutBorrow (some β) f p) := by
            cases hold with
            | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
            | ifThenElseFalse he ht => cases ht
            | ifThenElseElim he hi ho | ifThenElseKnownElim he hg hi =>
                exact (hconditional ⟨_, _, _, _, he⟩).elim
            | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
            | resBorrowDeadRight ht hi => cases ht; exact hi
            | resBorrow he ha hb hm hf hs hwt =>
                subst v
                exact (hreservedBase ⟨_, rfl⟩).elim
            | cyclicMutLoan he hm hs hwt =>
                subst v
                exact (hcyclic ⟨_, _, _, _, _, rfl⟩).elim
            | activatedResLoanSkip he hi =>
                subst v
                exact (hactiveL ⟨_, _, _, _, _, _, rfl⟩).elim
            | activatedResBorrow he ht hi | activatedResBorrowSkip he hi =>
                subst v
                exact (hactiveB ⟨_, _, _, _, _, rfl⟩).elim
            | deadMutBorrowSkip he hi | deadShrBorrowSkip he hi | virtualMutLoanSkip he hi
            | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
                subst v
                exact (hchild ⟨_, _, rfl⟩).elim
            | mutLoan he hle hm hs hwt | virtualMutLoan he hle hm hs hwt
            | cyclicResLoan he hle hm hs hwt =>
                subst v
                simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
                exact (((hs.mutLoan_to_resBorrow_dead hli.2.1).leDead hle).not_live hvl.1).elim
            | resLoan he hge hle hc hi hm hs hwt =>
                subst v
                simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
                exact (((hs.resLoan_to_resBorrow_dead hli.2.1).leDead hle).not_live hvl.2.2.1).elim
            | lit he ht => cases ht
            | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
            | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
            | cyclicResBorrow he ht | activatedResLoan he ht | box he ht | tuple he ht
            | botBot he ht | adt he ht | cons he ht => cases ht
            | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht
            | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht
          have hproxy : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some β) f p) (.resBorrow α p (some β) f) :=
            .transRule (.resBorrowDeadRight rfl rfl .empty)
              (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
          have hproxyW := hmutable.wellFormed hD hvw
          obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hwf hr hproxyW
            ⟨hli.2.1, hli.2.2.2, hli.2.2.1⟩ hlb (.transRule hproxy hbase) hctor hmutable hnew
          have hold' := BC.SharedSubtype.transRule (hc.sharedSubtype hD hproxyW) hproxy
          obtain ⟨ζ, hζ, hs, ht⟩ :=
            BC.SharedSubtype.constructor_pullback hD hw hli hlb hbase hctor hold' ht
          exact ⟨ζ, hζ, SharedSubtypeVT.trans hD hvw hv hs, ht⟩
  have hmi : ∀ α v, initial ≠ .mutLoan α v := fun α v he => hmutI ⟨α, v, he⟩
  have hsi : ∀ α v, initial ≠ .shrLoan α v := fun α v he => hshrI ⟨α, v, he⟩
  have hri : ∀ α p current β f, initial ≠ .resLoan α p current β f :=
    fun α p current β f he => hreserved (.inl ⟨α, p, current, β, f, he⟩)
  have hrbi : ∀ α p β f, initial ≠ .resBorrow α p β f :=
    fun α p β f he => hreserved (.inr ⟨α, p, β, f, he⟩)
  have hnc : ∀ e child, v.preparationChild ≠ some (e, child) :=
    fun e child he => hchild ⟨e, child, he⟩
  have hncy : ∀ vis ℓ α future suffix, v ≠ .cyclicMutLoan vis ℓ α future suffix :=
    fun vis ℓ α future suffix he => hcyclic ⟨vis, ℓ, α, future, suffix, he⟩
  have hna : ∀ α p c β f child, v ≠ .activatedResLoan α p c β f child :=
    fun α p c β f child he => hactiveL ⟨α, p, c, β, f, child, he⟩
  have hnb : ∀ α p β f child, v ≠ .activatedResBorrow α p β f child :=
    fun α p β f child he => hactiveB ⟨α, p, β, f, child, he⟩
  unfold BC.ConstructorRefines at hctor
  split at hctor
  case h_1 =>
      rename_i oldChild newChild
      obtain ⟨i, rfl, hbi⟩ := hbase.box_source hmi hsi hri
      obtain ⟨child, rfl⟩ := hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback (initial := i) (base := oldChild) (target := newChild)
          hwf (hr.append (Read.derefBox rfl rfl (.base rfl rfl)))
          (BC.Value.WellFormed.box_iff.mp hw) hli hlb hbi hctor
          hold.box_components hnew.box_components
      have hc' : BC.ConstructorRefines D (.box i) (.box ζ) := by
        rw [BC.ConstructorRefines]
        exact hc
      exact ⟨_, hc', .box rfl rfl hs, .box rfl rfl ht⟩
  case h_2 =>
      obtain ⟨rfl, rfl, hctor⟩ := hctor
      obtain ⟨a, p, i, rfl, hgeI, hpI, hbi⟩ := hbase.mutBorrow_source hD hw hlb.1 hmi hsi hri hrbi
      rcases hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional with
        ⟨ℓ, α₀, α, promise, child, rfl⟩ | ⟨ℓ, α, promise, current, child, rfl⟩ |
        ⟨ℓ, β₀, β, future, promise, suffix, rfl⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.mutBorrow_components hli.1
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.mutBorrow_components hlt.1
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback hwf (hr.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
            (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2
            hli.2.2 hlb.2.2 hbi hctor hsI hsT
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        exact ⟨_, hc', .mutBorrow rfl rfl hgeS hpS hs, .mutBorrow rfl rfl hgeI hpI ht⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.cmb_components hli.1
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.cmb_components hlt.1
        /- S-MIGRATION HOLE (H-CP): the VT leaf now records only resolved bounds
           (`ResolvedSharedSubtype … S`) for both the old initial and the new target, while
           `BC.SharedSubtype.constructor_pullback` and this theorem's third conclusion are
           raw. The raw pullback is not derivable from resolved bounds (resolution may
           select a known `ifThenElse` branch). Closing needs a resolved-form pullback and
           a resolved restatement of this auxiliary's third conclusion. -/
        sorry
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.crb_components hD hvw hli.1
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.crb_components hD hvw hlt.1
        /- S-MIGRATION HOLE (H-CP): the VT leaf now records only resolved bounds
           (`ResolvedSharedSubtype … S`) for both the old initial and the new target, while
           `BC.SharedSubtype.constructor_pullback` and this theorem's third conclusion are
           raw. The raw pullback is not derivable from resolved bounds (resolution may
           select a known `ifThenElse` branch). Closing needs a resolved-form pullback and
           a resolved restatement of this auxiliary's third conclusion. -/
        sorry
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨a, i, rfl, hgeI, hbi⟩ := hbase.shrBorrow_source hlb.1 hmi hsi hri
      obtain ⟨ℓ, P, α₀, stored, α, current, rfl⟩ :=
        hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional
      obtain ⟨hgeS, hsI⟩ := hold.shrBorrow_components hli.1
      obtain ⟨hgeT, hsT⟩ := hnew.shrBorrow_components hlt.1
      /- S-MIGRATION HOLE (H-CP): the VT leaf now records only resolved bounds
         (`ResolvedSharedSubtype … S`) for both the old initial and the new target, while
         `BC.SharedSubtype.constructor_pullback` and this theorem's third conclusion are
         raw. The raw pullback is not derivable from resolved bounds (resolution may
         select a known `ifThenElse` branch). Closing needs a resolved-form pullback and
         a resolved restatement of this auxiliary's third conclusion. -/
      sorry
  case h_4 =>
      have hb := BC.SharedSubtype.trans hD hw hbase
        (BC.SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      have ht := SharedSubtypeVT.trans hD hvw hnew
        (BC.SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hwf hr hw hli hlb.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .mutLoanRight rfl rfl (ht.mono (BC.Ctx.Le.kill_self Γ none))⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      have hb := BC.SharedSubtype.trans hD hw hbase
        (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      have ht := SharedSubtypeVT.trans hD hvw hnew
        (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hwf hr hw hli hlb.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .shrLoanRight rfl rfl ht⟩
  case h_6 =>
      obtain ⟨hlenBT, hcf⟩ := hctor
      rename_i baseFields targetFields
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi hri
      obtain ⟨values, rfl⟩ := hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional
      obtain ⟨hlenVI, hsI⟩ := hold.tuple_fields
      obtain ⟨hlenVT, hsT⟩ := hnew.tuple_fields
      have hresult (i : Fin values.length) :
          ∃ ζ, BC.ConstructorRefines D initialFields[i.val] ζ ∧
            SharedSubtypeVT D Δ Γ S values[i.val] ζ ∧
            BC.SharedSubtype D Δ.toBC Γ ζ targetFields[i.val] := by
        have hiInitial : i.val < initialFields.length := by omega
        have hiBase : i.val < baseFields.length := by omega
        have hiNew : i.val < targetFields.length := by omega
        exact constructor_pullback hwf
          (hr.append (Read.fieldTuple rfl (List.getElem?_eq_getElem i.isLt) rfl (.base rfl rfl)))
          ((BC.Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
          (BC.Values.AllValidLifetimes.getElem hli i.val hiInitial)
          (BC.Values.AllValidLifetimes.getElem hlb i.val hiBase)
          (hbi i.val hiInitial) (hcf i.val hiNew hiBase) (hsI i.val i.isLt) (hsT i.val i.isLt)
      choose types hcr hs ht using hresult
      let newFields := List.ofFn types
      have hlen : values.length = newFields.length := by simp [newFields]
      have hc : BC.ConstructorRefines D (.tuple initialFields) (.tuple newFields) := by
        rw [BC.ConstructorRefines]
        refine ⟨by omega, ?_⟩
        intro i hi hi'
        have hiValue : i < values.length := by omega
        simpa only [newFields, List.getElem_ofFn] using hcr ⟨i, hiValue⟩
      refine ⟨_, hc, .tuple rfl rfl hlen ?_, .tuple rfl rfl (by omega) ?_⟩
      · intro i hi
        simpa only [newFields, List.getElem_ofFn] using hs ⟨i, hi⟩
      · intro i hi
        have hiValue : i < values.length := by omega
        simpa only [newFields, List.getElem_ofFn] using ht ⟨i, hiValue⟩
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlenBT, hcf⟩ := hctor
      rename_i baseFields U n υs targetFields
      obtain ⟨τs, initialFields, hform, hbase', hnorm⟩ :=
        hbase.cons_pullback_form hD hw hmi hsi hri (BC.SharedSubtype.refl rfl) hbase
      obtain ⟨cons, αv, τv, values, rfl⟩ :=
        hnew.constructor_source hvw hvl hlt hheadT hnc hncy hna hnb hconditional
      have hold' := SharedSubtypeVT.trans hD hvw hold hnorm
      have hw' := ((hform.sharedSubtype (Γ := Γ) hD hw).wellFormed_iff hD).mpr hw
      have hli' := (hform.initial_support hD hw).1 Γ hli
      obtain ⟨hT, hc, hlenτ, hheader, hlenIB, hbi⟩ := hbase'.structural_components hD hw' hlb
      obtain ⟨hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields
      obtain ⟨hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew.cons_fields
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew hlenτ hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback hwf
            (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)))
            ((BC.Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (BC.Values.AllValidLifetimes.getElem hli' i hiInitial)
            (BC.Values.AllValidLifetimes.getElem hlb i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) (hsI i hiValue) (hsT i hiValue))
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlenBT, hcf⟩ := hctor
      rename_i βs U n υs targetFields
      obtain ⟨cons, αv, τv, values, rfl⟩ :=
        hnew.constructor_source hvw hvl hlt hheadT hnc hncy hna hnb hconditional
      obtain ⟨τs, initialFields, hform, hbase', hold'⟩ :=
        hold.adt_pullback_form hwf hr hw hmi hsi hri hT hc hbase hnew
      have hw' := ((hform.sharedSubtype (Γ := Γ) hD hw).wellFormed_iff hD).mpr hw
      have hli' := (hform.initial_support hD hw).1 Γ hli
      have hlb' := ((BC.ConstructorRefines.fold hT hc).initial_support hD hwb).1 Γ hlb
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ := hbase'.structural_components hD hw' hlb'
      obtain ⟨hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields
      obtain ⟨hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew.cons_fields
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew hlenτ hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < (T_d.fieldTypes n βs υs).length := by omega
          exact constructor_pullback hwf
            (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)))
            ((BC.Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (BC.Values.AllValidLifetimes.getElem hli' i hiInitial)
            (BC.Values.AllValidLifetimes.getElem hlb' i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) (hsI i hiValue) (hsT i hiValue))
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      cases observer with
      | some observer =>
          obtain ⟨a, p, c, b, f, hp, hrest⟩ := hbase.resLoan_initial_projection hlb.1
          cases hp with
          | refl he => exact (hri a p c b f he.symm).elim
          | mutLoan he => exact (hmi _ _ he).elim
          | shrLoan he => exact (hsi _ _ he).elim
          | resLoan he => exact (hri _ _ _ _ _ he).elim
      | none =>
          have hb := BC.SharedSubtype.transRule hbase
            ((BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwb)
          have htw := hnew.wellFormed hD hvw
          have hback := (BC.InitialLoanPath.resLoan (Γ := Γ) rfl .empty (.refl rfl)).toShared htw
          have hn := SharedSubtypeVT.trans hD hvw hnew hback
          obtain ⟨ν, hc, hv, ht⟩ :=
            constructor_pullback hwf hr hw hli hlb.2.2.2.2 hb hctor hold hn
          have hh := BC.Value.WellFormed.resLoan_iff.mp htw
          exact ⟨ν, hc, hv, .transRule
            (.mutLoanRight rfl rfl (ht.mono (BC.Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old α pnew β fnew
      have hαSize : 0 < sizeOf α := by
        cases α with
        | none => simp
        | some α => simp only [Option.some.sizeOf_spec]; omega
      obtain ⟨a, p, i, rfl, hβ, hf, hb⟩ :=
        hbase.resBorrow_nonloan_source hlb.2.1 hmi hsi hri hrbi
      have hn := SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hvw hvl hold hli hlt hnew
      have hb' : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some a) p i)
          (.mutBorrow (some β) fnew old) :=
        .mutBorrow rfl rfl hβ hf hb
      have hc' : BC.ConstructorRefines D (.mutBorrow (some β) fnew old)
          (.mutBorrow (some β) fnew pnew) := by
        rw [BC.ConstructorRefines]
        exact ⟨rfl, rfl, hctor⟩
      obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback
        (base := .mutBorrow (some β) fnew old) (target := .mutBorrow (some β) fnew pnew)
        hwf hr hw hli
        ⟨hlb.2.1, hlb.2.2.2, hlb.2.2.1⟩ hb' hc' hold hn
      refine ⟨ν, hc, hv, .transRule ht ?_⟩
      exact .transRule (.resBorrowDeadRight rfl rfl .empty)
        (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
  case h_11 =>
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
