module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SharedConstructorAgreement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialProjectionStable
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialBorrowObservation
public import BorrowCheck.BC.Proofs.HR.WellFormedV

@[expose] public section

namespace BorrowCheck.BC

theorem SharedSubtype.exposed_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option LftVar)} {τs υs fields : List Value}
    (h : SharedSubtype D Δ Γ (.adt T αs τs) (.cons T c υs fields))
    (hD : D.WellFormed) (hw : (Value.adt T αs τs).WellFormedL D Δ)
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
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ)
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
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ)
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

theorem SharedSubtype.cons_pullback_form
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial : Value}
    {T : String} {c : Nat}
    {υs oldFields targetFields : List Value}
    (hD : D.WellFormed) (hw : initial.WellFormedL D Δ)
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
    {T : String} {T_d : TypeDecl} {c : Nat} {βs : List (Option LftVar)}
    {υs targetFields : List Value}
    (hD : D.WellFormed) (hw : initial.WellFormedL D Δ)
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
      have hws := (hold.wellFormedL_iff hD).mpr hw
      cases hold.common_source_cons_index hnew hD hws
      exact ⟨_, _, .refl D _, hbase.constructor_target hD hT hw, hold⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | fnPtr => cases hh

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
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr =>
      simp [accessFields] at ha

theorem SharedSubtype.mutBorrow_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise target : Value} {β : LftVar}
    (hdβ : ¬ LftDead Γ (some β))
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreservedLoan : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (hreservedBorrow : ∀ α p β f, source ≠ .resBorrow α p β f)
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise target)) :
    ∃ α : LftVar, ∃ p inner, source = .mutBorrow (some α) p inner ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ promise p ∧
      SharedSubtype D Δ Γ inner target := by
  classical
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
        have hc := h.mutBorrow_promise hdβ
        cases α with
        | none => exact (hd .empty).elim
        | some α => exact ⟨α, p, inner, rfl, hge, hc,
            hs.get (i := 0) (by simp) (by simp)⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreservedLoan α p current β f rfl).elim
  | resBorrow α p β f => exact (hreservedBorrow α p β f rfl).elim
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr =>
      simp [accessFields] at ha

theorem SharedSubtype.shrBorrow_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {β : LftVar}
    (hdβ : ¬ LftDead Γ (some β))
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some β) target)) :
    ∃ α : LftVar, ∃ inner, source = .shrBorrow (some α) inner ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ inner target := by
  classical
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
  | lit | var | tuple | box | mutBorrow | resBorrow | adt | cons | bot | fnPtr =>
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
  | lit | var | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr =>
      simp [accessFields] at ha

set_option maxRecDepth 4096 in
/-- Pull constructor-only information into a second, already narrower view,
    retaining its own arguments. The common source rules out incompatible
    constructor choices. -/
theorem SharedSubtype.constructor_pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial base target : Value}
    (hD : D.WellFormed)
    (hw : initial.WellFormedV D Δ) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.LCv [])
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
  have hws : source.WellFormedL D Δ := (hold.wellFormedL_iff hD).mpr hw.toL
  have hwb : base.WellFormedV D Δ := ⟨hbc, (hbase.wellFormedL_iff hD).mp hw.toL⟩
  have hlt := (hctor.initial_supportRec hD hwb.toL).1 Γ hlb
  have hwt : target.WellFormedL D Δ := (hnew.wellFormedL_iff hD).mp hws
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hhead.elim
      | none =>
          have hfw := (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.2.1
          obtain ⟨s, hpath, hs, rebuild⟩ := hold.resLoan_future_lensRec hD hws hw hli
          have hsize := hpath.size_le
          have lift {ν : Value} (hc : ConstructorRefines D f ν) (hv : SharedSubtype D Δ Γ s ν) :
              ConstructorRefines D (.resLoan α p c none f) (.resLoan α p c none ν) ∧
              SharedSubtype D Δ Γ source (.resLoan α p c none ν) ∧
              (Value.resLoan α p c none ν).WellFormedL D Δ := by
            have hcf := hc.resLoan_future (α := α) (p := p) (c := c)
            exact ⟨hcf, rebuild ν (hc.sharedSubtypeRec hD hfw.2) hv,
              ((hcf.sharedSubtypeRec (Γ := Γ) hD hw.toL).wellFormedL_iff hD).mpr
                hw.toL⟩
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
            -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
          case h_4 =>
            -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
          case h_5 =>
            -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              have hn := SharedSubtype.transRule hnew
                ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toSharedRec hwt)
              cases observer with
              | none =>
                -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
                sorry
              | some observer =>
                -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
                sorry
          case h_10 =>
            -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
          case h_11 => exact (hchanged hctor).elim
    · cases β with
      | none => exact hhead.elim
      | some β =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  by_cases hmutI : ∃ α v, initial = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hhead.elim
    | none =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
  by_cases hshrI : ∃ α v, initial = .shrLoan α v
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  by_cases hmutS : ∃ α v, source = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutS
    have hd := hold.constructor_mutLoan_dead rfl hli hhead
    have hs := SharedSubtype.transRule
      (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hold
    have ht := SharedSubtype.transRule
      (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .mutLoanDeadLeft rfl rfl hd hs, ht⟩
  by_cases hshrS : ∃ α v, source = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrS
    have hs := SharedSubtype.transRule
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hold
    have ht := SharedSubtype.transRule
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hw hli hlb hbc hbase hctor hs ht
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
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_2 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_3 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_4 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_5 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_6 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_7 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_8 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      cases observer with
      | some observer =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case h_10 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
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

/-- A type reachable from a function-pointer type by shared subtyping has no
    constructor-sensitive observation head. -/
theorem Value.FnReachable.not_constructorHead :
    ∀ {τ : Value}, τ.FnReachable → ¬ τ.ConstructorHead
  | .mutLoan none τ, hr, hh => Value.FnReachable.not_constructorHead (τ := τ) hr hh
  | .shrLoan _ τ, hr, hh => Value.FnReachable.not_constructorHead (τ := τ) hr hh
  | .resLoan _ _ _ none τ, hr, hh => Value.FnReachable.not_constructorHead (τ := τ) hr hh
  | .mutLoan (some _) _, _, hh => by
      simp [Value.ConstructorHead, Value.ObservationHead] at hh
  | .resLoan _ _ _ (some _) _, _, hh => by
      simp [Value.ConstructorHead, Value.ObservationHead] at hh
  | .fnPtr _ _ _ _, _, hh => by
      simp [Value.ConstructorHead, Value.ObservationHead] at hh
  | .bot _, _, hh => by
      simp [Value.ConstructorHead, Value.ObservationHead] at hh
  | .lit _, hr, _ | .symbolic _ _, hr, _ | .var _, hr, _ | .box _, hr, _ | .tuple _, hr, _
  | .mutBorrow _ _ _, hr, _ | .shrBorrow _ _, hr, _ | .resBorrow _ _ _ _, hr, _
  | .adt _ _ _, hr, _ | .cons _ _ _ _, hr, _ | .ifThenElse _ _ _, hr, _ => by
      simp [Value.FnReachable] at hr

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- A physical conditional has no constructor-sensitive shared view with valid
    lifetimes: its views are conditional types, bottoms, ended borrows, and loan
    or reserved wrappers around such views. -/
theorem SharedSubtypeVT.conditional_not_constructorHead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {s b child pin other}, v = .ifThenElse s b child pin other →
      τ.AllValidLifetimes Γ → ¬ τ.ConstructorHead := by
  induction h with
  | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
      intro s b child pin other he hl hh
      subst ht
      simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | bot ht =>
      intro s b child pin other he hl hh
      subst ht
      simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | @mutLoanRight _ _ _ α _ ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases α with
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | some α => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | shrLoanRight ht hi ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | @resLoanDeadRight _ _ _ _ _ _ α β ht hd hpc hcf hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases β with
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | some β => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | @resBorrowRight _ _ _ _ _ α β ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases β with
      | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | some β =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | lit hv | var hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv
  | cyclicResBorrow hv | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv
  | cyclicResLoan hv | activatedResLoan hv | activatedResLoanSkip hv | box hv | tuple hv
  | botBot hv | botEnter hv | shrLoanLeft hv | adt hv | cons hv | symbolicElim hv
  | symbolicSubtype hv | fnPtr hv =>
      intro s b child pin other he
      rw [hv] at he
      cases he


theorem SharedSubtypeVT.constructor_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} {τ : BC.Value}
    (hw : v.WellFormed D Δ Γ Α allow)
    (hvl : v.AllValidLifetimes Γ) (htl : τ.AllValidLifetimes Γ) (hh : τ.ConstructorHead)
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
          v = .cyclicResBorrow ℓ A β₀ β future₀ future promise suffix)
    | .shrBorrow (some _) _ =>
        ∃ ℓ α₀ initial α current, v = .shrBorrow ℓ α₀ initial α current
    | .cons T c _ _ => ∃ cons αs τs fields, v = .adt T c cons αs τs fields
    | _ => True := by
  cases h with
  | lit hv ht | symbolicElim hv ht | symbolicSubtype hv ht
  | ifThenElseTrue hv ht | ifThenElseFalse hv ht => cases ht; trivial
  | fnPtr hv ht => cases ht; trivial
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
      | some β' => exact .inr (.inr ⟨ℓ, A, β₀, β, future₀, future, promise, suffix, hv⟩)
  | resLoan hv ha hb hp hc hm hs =>
      subst v
      have hd := hs.constructor_resLoan_dead rfl htl hh
      exact ((BC.LftDead.leDead hd hb).not_live hvl.2.2.1).elim
  | resBorrow hv ha hb hm hc hs =>
      subst v
      cases τ with
      | symbolic | ifThenElse => trivial
      | box | tuple | cons =>
          have hd := hs.constructor_resBorrow_dead htl trivial
          exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | mutBorrow α p c =>
          cases α with
          | none => trivial
          | some =>
              have hd := hs.constructor_resBorrow_dead htl trivial
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | shrBorrow α c =>
          cases α with
          | none => trivial
          | some =>
              have hd := hs.constructor_resBorrow_dead htl trivial
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | lit | var | mutLoan | shrLoan | resLoan | resBorrow | adt | bot | fnPtr => trivial
  | cyclicResLoan hv hb hm hs =>
      subst v
      have hd := hs.constructor_mutLoan_dead rfl htl hh
      exact ((BC.LftDead.leDead hd hb).not_live hvl.1).elim
  | activatedResLoan hv ht hd hp hc hs | activatedResLoanSkip hv hs =>
      exact (hactivatedLoan _ _ _ _ _ _ hv).elim
  | activatedResBorrow hv ht hs | activatedResBorrowSkip hv hs =>
      exact (hactivatedBorrow _ _ _ _ _ hv).elim
  | resLoanDeadRight ht hd hp hc hs | resBorrowRight ht hs =>
      cases ht
      trivial
  | shrBorrow hv ht hge hs =>
      cases ht
      rename_i ℓ α₀ initial α β current target
      cases β with
      | none => trivial
      | some β => exact ⟨ℓ, α₀, initial, α, current, hv⟩
  | deadMutBorrow hv ht hge hc hs =>
      subst v
      cases ht
      rename_i α β promise₀ promise current₀ current promise' target
      cases β with
      | none => trivial
      | some β =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | deadShrBorrow hv ht hge hs =>
      subst v
      cases ht
      rename_i α β initial target child
      cases β with
      | none => trivial
      | some β =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs =>
      exact (hchild _ _ (by rw [hv]; rfl)).elim
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
      subst v
      exact (not_dead_of_live_le hvl.1 hle
        (hs.constructor_mutLoan_dead rfl htl hh)).elim
  | cyclicMutLoan hv hm hs => exact (hcyclic _ _ _ _ _ _ hv).elim

theorem SharedSubtypeVT.box_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.box v) (.box τ)) :
    SharedSubtypeVT D Δ Γ v τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | box hv ht hs => cases hv; cases ht; exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr =>
      simp_all only [reduceCtorEq]

theorem SharedSubtypeVT.mutBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {α : Option Lifetime} {promise₀ promise p τ : BC.Value} {child : Value}
    (h : SharedSubtypeVT D Δ Γ (.mutBorrow ℓ α₀ α promise₀ promise child)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ BC.SharedSubtype D Δ.toBC Γ p promise₀ ∧
      SharedSubtypeVT D Δ Γ child τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | mutBorrow hv ht hge hc hs => cases hv; cases ht; exact ⟨hge, hc, hs⟩
  | lit | var | tuple | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.cmb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {β : Lifetime}
    {α : Option Lifetime} {promise₀ promise current₀ current p τ : BC.Value} {child : Value}
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutBorrow ℓ Α_c α promise₀ promise current₀ current child)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ α (some β) ∧ BC.SharedSubtype D Δ.toBC Γ p promise₀ ∧
      BC.SharedSubtype D Δ.toBC Γ current₀ τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | cyclicMutBorrow hv ht hge hc hs => cases hv; cases ht; exact ⟨hge, hc, hs⟩
  | lit | var | tuple | mutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr =>
      simp_all only [reduceCtorEq]


private theorem SharedSubtypeVT.crb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {β₀ β : Lifetime}
    {α : Option Lifetime} {future₀ future promise p τ : BC.Value} {suffix : List BC.Value}
    {Α : BC.LftSet} {allow : Bool}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ α future₀ future promise suffix).WellFormed D Δ Γ Α allow)
    (h : SharedSubtypeVT D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ α future₀ future promise suffix)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some β₀) (some β) ∧ BC.SharedSubtype D Δ.toBC Γ p future₀ ∧
      BC.SharedSubtype D Δ.toBC Γ promise τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | cyclicResBorrow hv ht hge hm hc hs =>
      cases hv; cases ht
      exact ⟨hge, hc, .transRule
        ((hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.1.toL) hs⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr =>
      simp_all only [reduceCtorEq]

theorem SharedSubtypeVT.shrBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {α : Option Lifetime} {initial current τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ initial α current) (.shrBorrow (some β) τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ BC.SharedSubtype D Δ.toBC Γ initial τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | shrBorrow hv ht hge hs => cases hv; cases ht; exact ⟨hge, hs⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.lift_cons_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {c : Nat} {cons : Bool} {αv : Option (List (Option Lifetime))}
    {τv τs υs initialFields targetFields : List BC.Value} {values : List Value}
    (hold : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values)
      (.cons T c τs initialFields))
    (hnew : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values)
      (.cons T c υs targetFields))
    (hlenτ : τs.length = υs.length)
    (hheader : ∀ j (hj : j < τs.length), BC.Compat D τs[j] υs[j])
    (hfields : ∀ i (hi : i < values.length) (hiI : i < initialFields.length)
      (hiNew : i < targetFields.length),
      ∃ ζ, BC.ConstructorRefines D initialFields[i] ζ ∧
        SharedSubtypeVT D Δ Γ values[i] ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ targetFields[i]) :
    ∃ ζ, BC.ConstructorRefines D (.cons T c τs initialFields) ζ ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values) ζ ∧
      BC.SharedSubtype D Δ.toBC Γ ζ (.cons T c υs targetFields) := by
  obtain ⟨hlenArgs, hc, hlenI, hsI⟩ := hold.cons_fields
  obtain ⟨hlenArgs', hc', hlenNew, hsNew⟩ := hnew.cons_fields
  have hresult (i : Fin values.length) :
      ∃ ζ, BC.ConstructorRefines D initialFields[i.val] ζ ∧
        SharedSubtypeVT D Δ Γ values[i.val] ζ ∧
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
    {αv : Option (List (Option Lifetime))} {βs : List (Option BC.LftVar)}
    {τv υs targetFields : List BC.Value}
    {values : List Value} {initial : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hr : EnvRead Ω pre (.adt T c cons αv τv values))
    (hw : initial.WellFormedL D Δ.toBC)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial (.adt T βs υs))
    (hold : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values) initial)
    (hnew : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values)
      (.cons T c υs targetFields)) :
    ∃ τs initialFields,
      BC.ConstructorRefines D initial (.cons T c τs initialFields) ∧
      BC.SharedSubtype D Δ.toBC Γ (.cons T c τs initialFields)
        (.cons T c υs (T_d.fieldTypes c βs υs)) ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values)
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
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | fnPtr => cases hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Supported constructor information pulls back into the actual intermediate
    initial, including retained and transparent runtime values. -/
theorem SharedSubtypeVT.constructor_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path}
    {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω pre v)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.LCv [])
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.ConstructorRefines D base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.ConstructorRefines D initial ζ ∧ SharedSubtypeVT D Δ Γ v ζ ∧
      BC.SharedSubtype D Δ.toBC Γ ζ target := by
  classical
  by_cases hconditional : ∃ s b child other₀ other, v = .ifThenElse s b child other₀ other
  · obtain ⟨s, b, child, pin, other, rfl⟩ := hconditional
    by_cases hready : BC.SharedSubtype D Δ.toBC Γ initial target
    · exact ⟨initial, .refl D initial, hold, hready⟩
    have hD := hwf.declsWf
    have hchanged : target ≠ base := by
      intro he
      subst target
      exact hready hbase
    have hheadB := hctor.head_of_ne hchanged
    have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hbase.wellFormedL_iff hD).mp hw.toL⟩
    have hlt := (hctor.initial_supportRec hD hwb.2).1 Γ hlb
    have hheadT :=
      (hctor.sharedSubtypeRec hD hwb.2).constructor_head hlt hlb hheadB
    exact (hnew.conditional_not_constructorHead rfl hlt hheadT).elim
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
  have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hbase.wellFormedL_iff hD).mp hw.toL⟩
  have hlt := (hctor.initial_supportRec hD hwb.2).1 Γ hlb
  have hheadT :=
    (hctor.sharedSubtypeRec hD hwb.2).constructor_head hlt hlb hheadB
  by_cases hmutI : ∃ α inner, initial = .mutLoan α inner
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hheadI.elim
    | none =>
      -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
  by_cases hshrI : ∃ α inner, initial = .shrLoan α inner
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  by_cases hactiveL : ∃ α p c β f child, v = .activatedResLoan α p c β f child
  · obtain ⟨α, p, c, β, f, child, rfl⟩ := hactiveL
    have hs := hold.activatedResLoan_constructor hli hheadI hw.toL
    have ht := hnew.activatedResLoan_constructor hlt hheadT (hnew.wellFormed hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .activatedResLoanSkip rfl hs, ht⟩
  by_cases hactiveB : ∃ α p β f child, v = .activatedResBorrow α p β f child
  · obtain ⟨α, p, β, f, child, rfl⟩ := hactiveB
    have hs := hold.activatedResBorrow_constructor hli hheadI hw.toL
    have ht := hnew.activatedResBorrow_constructor hlt hheadT (hnew.wellFormed hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .activatedResBorrowSkip rfl hs, ht⟩
  by_cases hchild : ∃ e child, v.preparationChild = some (e, child)
  · obtain ⟨e, child, hdesc⟩ := hchild
    have hs := hold.constructor_child hdesc hvw hvl hli hheadI
    have ht := hnew.constructor_child hdesc hvw hvl hlt hheadT
    have hsize := Value.preparationChild_size hdesc
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (Value.preparationChild_read hdesc))
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, hs.preparation_parent hdesc, ht⟩
  by_cases hcyclic : ∃ vis ℓ A α future suffix, v = .cyclicMutLoan vis ℓ A α future suffix
  · obtain ⟨vis, ℓ, A, α, future, suffix, rfl⟩ := hcyclic
    have hs := hold.cml_constructor_base rfl hvw hD hli hheadI
    have ht := hnew.cml_constructor_base rfl hvw hD hlt hheadT
    obtain ⟨ζ, hc, hs, ht⟩ :=
      BC.SharedSubtype.constructor_pullback hD hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .cyclicMutLoan (β := none) rfl (List.mem_cons_self)
      (.mutLoanDeadLeft rfl rfl (.empty) hs), ht⟩
  by_cases hreservedBase : ∃ σ, v.reservedViewBase = some σ
  · obtain ⟨σ, he⟩ := hreservedBase
    have hs := hold.reserved_constructor_base he hvw hD hli hheadI
    have ht := hnew.reserved_constructor_base he hvw hD hlt hheadT
    obtain ⟨ζ, hc, hζ, ht⟩ :=
      BC.SharedSubtype.constructor_pullback hD hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, SharedSubtypeVT.trans hD hvw (.reservedViewBase he) hζ, ht⟩
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hheadI.elim
      | none =>
          cases α with
          | none =>
            -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
          | some observer =>
            -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
            sorry
    · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
      sorry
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
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_2 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_3 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_4 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_5 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_6 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_7 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_8 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      cases observer with
      | some observer =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case h_10 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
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
