module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SharedConstructorAgreement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialProjectionStable
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialBorrowObservation
public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore

@[expose] public section

namespace BorrowCheck.BC

theorem SharedSubtype.exposed_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs υs fields : List Value}
    (h : SharedSubtype D Δ Γ (.adt T (αs.map LftVar.ofOpt) τs) (.cons T c υs fields))
    (hD : D.WellFormed) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hcl : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed)
    (hT : D.HasTypeDecl T T_d) :
    SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c υs fields) := by
  obtain ⟨_, Td, hd, _, rfl, hargs, hfields⟩ := h.folded_cons_components hD hw hcl
  cases hd.unique hT
  exact .cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfields.length_eq
    (fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi))

private theorem SharedSubtype.common_cons_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {c : Nat}
    {τs υs initialFields targetFields : List Value}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ) (hcl : source.Closed)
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
  obtain ⟨fs, hs, hs', hrebuild⟩ := SharedSubtype.cons_source_fields hD hw hcl hold hnew
  refine ⟨fs, ⟨hs.length_eq, fun i hi => hs.get hi (by simpa only [hs.length_eq] using hi)⟩,
    ⟨hs'.length_eq, fun i hi => hs'.get hi (by simpa only [hs'.length_eq] using hi)⟩, ?_⟩
  intro newFields hlen hfields
  exact hrebuild newFields (SharedSubtype.list_of_get hlen hfields)

private theorem SharedSubtype.lift_cons_pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {c : Nat}
    {τs υs initialFields targetFields : List Value}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ) (hcl : source.Closed)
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
    hold.common_cons_fields hD hw hcl hnew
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
    (hD : D.WellFormed) (hw : initial.WellFormedL D Δ) (hcl : initial.Closed)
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
  · obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
    obtain ⟨rfl, Td, hd, hone, rfl, _, _⟩ := hbase.folded_cons_components hD hw hcl
    exact ⟨_, _, ConstructorRefines.fold hd (by omega),
      hbase.exposed_fields hD hw hcl hd, hold.select_constructor hD hd hw hcl hnew⟩
  · obtain ⟨rfl, rfl, _, _⟩ := hbase.cons_components hD hw hcl
    exact ⟨_, _, .refl D _, hbase, hold⟩
  · exact (hreserved α p current β f he).elim

private theorem SharedSubtype.adt_pullback_form
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial : Value}
    {T : String} {T_d : TypeDecl} {c : Nat} {βs : List (Option Lifetime)}
    {υs targetFields : List Value}
    (hD : D.WellFormed) (hw : initial.WellFormedL D Δ) (hcl : initial.Closed)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hbase : SharedSubtype D Δ Γ initial (.adt T (βs.map LftVar.ofOpt) υs))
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
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
      exact ⟨_, _, ConstructorRefines.fold hT hc,
        hbase.unfold_constructor_of_subtype hD hT hc hw hcl,
        hold.select_constructor hD hT hw hcl hnew⟩
  | cons U n ts vs =>
      have he := hbase.toShape
      simp only [Value.shape, Shape.adt.injEq] at he
      cases he.1
      have hws := (hold.wellFormedL_iff hD).mpr hw
      cases hold.common_source_cons_index hnew hD hws
      exact ⟨_, _, .refl D _, hbase.constructor_target hD hT hw hcl, hold⟩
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
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise target : Value} {β : Lifetime}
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
        · exact (hd .empty).elim
        · exact ⟨a, p, inner, rfl, hge, hc, hs.get (i := 0) (by simp) (by simp)⟩
        · exact (hd .empty).elim
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreservedLoan α p current β f rfl).elim
  | resBorrow α p β f => exact (hreservedBorrow α p β f rfl).elim
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr =>
      simp [accessFields] at ha

theorem SharedSubtype.shrBorrow_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {β : Lifetime}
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
        · exact (hd .empty).elim
        · exact ⟨a, inner, rfl, hge, hs.get (i := 0) (by simp) (by simp)⟩
        · exact (hd .empty).elim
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

@[simp] private theorem map_toFree?_map_ofOpt (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map LftVar.toFree? = αs := by
  simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id']

private theorem values_closed_mem :
    ∀ {τs : List Value}, Values.ClosedIn [] τs → ∀ τ ∈ τs, τ.Closed
  | [], _, _, hτ => by simp at hτ
  | σ :: σs, h, τ, hτ => by
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact h.1
      · exact values_closed_mem h.2 τ hτ

set_option maxRecDepth 4096 in
/-- Pull constructor-only information into a second, already narrower view,
    retaining its own arguments. The common source rules out incompatible
    constructor choices. -/
theorem SharedSubtype.constructor_pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial base target : Value}
    (hD : D.WellFormed)
    (hw : initial.WellFormedV D Δ) (hicl : initial.Closed) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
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
  have hlt := (hctor.initial_supportRec hD hwb).1 Γ hlb
  have hwt : target.WellFormedL D Δ := (hnew.wellFormedL_iff hD).mp hws
  have hscl : source.Closed := (hold.closed_iff hD).mpr hicl
  have hwsV : source.WellFormedV D Δ := ⟨hscl, hws⟩
  have hslc : source.LCv [] := hscl.toLCv
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hhead.elim
      | none =>
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
          have hfw := (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.2.1
          obtain ⟨s, hpath, hs, rebuild⟩ := hold.resLoan_future_lensRec hD hws hw hli
          have hsize := hpath.size_le
          have lift {ν : Value} (hc : ConstructorRefines D f ν) (hv : SharedSubtype D Δ Γ s ν) :
              ConstructorRefines D (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none f)
                (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν) ∧
              SharedSubtype D Δ Γ source
                (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν) ∧
              (Value.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν).WellFormedL D Δ := by
            have hcf := hc.resLoan_future (α := (a₀ >>= fun x => pure (LftVar.free x))) (p := p)
              (c := c)
            exact ⟨hcf, rebuild ν (hc.sharedSubtypeRec hD hfw) hv,
              ((hcf.sharedSubtypeRec (Γ := Γ) hD hw).wellFormedL_iff hD
                (((hcf.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hw.closed)).mpr
                hw.toL⟩
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
              have hb := (InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).project_observationRec
                hw.toL hbase hlb trivial
              have hn := hwhole.project_loan_pathRec hD hwb hlb hpath hwsV (.transRule hs hb) hnew
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole hs hn
              obtain ⟨hcf, hv', hw'⟩ := lift hc hv
              exact ⟨_, hcf, hv', .transRule
                ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toSharedRec hw') ht⟩
          case h_4 =>
              have hb := SharedSubtype.transRule hbase (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              have hn := SharedSubtype.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := SharedSubtype.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))
              have hn := SharedSubtype.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .shrLoanRight rfl rfl ht⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hn := SharedSubtype.transRule hnew
                ((InitialLoanPath.resLoan (α := o₀) (β := none) rfl .empty (.refl rfl)).toSharedRec
                  hwt)
              cases o₀ with
              | none =>
                  have hb := SharedSubtype.transRule hbase
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
                      (.refl rfl)).toSharedRec hwb.toL)
                  obtain ⟨ν, hc, hv, ht⟩ :=
                    constructor_pullback hD hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn
                  have hh := Value.WellFormedL.resLoan_iff.mp hwt
                  exact ⟨ν, hc, hv, .transRule
                    (.mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
                    (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
              | some observer =>
                  rcases hbase.resLoan_initial_casesRec (β := none) hw.2 (LftLiveOptV_free.mp hlb.unfoldStep.1) with
                    ⟨hd, hα, hp, hcurrent, hb⟩ | ⟨hd, hb⟩
                  · have hn' := hctor.project_loan_pathRec hD
                      (Value.WellFormedV.resLoan_iff.mp hwb).2.2.2.2.1 hlb.unfoldStep.2.2.2.2
                      hpath hwsV (.transRule hs hb) hn
                    obtain ⟨ν, hc, hv, ht⟩ :=
                      constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor
                        hs hn'
                    obtain ⟨hcf, hv', hw'⟩ := lift hc hv
                    exact ⟨_, hcf, hv', .resLoan (β := none) (β' := none) rfl rfl hα (.refl rfl) hp hcurrent ht⟩
                  · have hn' := hwhole.project_loan_pathRec hD hwb hlb
                      hpath hwsV (.transRule hs hb) hnew
                    obtain ⟨ν, hc, hv, ht⟩ :=
                      constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole hs hn'
                    obtain ⟨hcf, hv', hw'⟩ := lift hc hv
                    exact ⟨_, hcf, hv', .transRule
                      ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toSharedRec hw') ht⟩
          case h_10 =>
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
              subst ho
              obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := hbase.resLoan_resBorrow_future (β := none) hw.2 hw.1.toLCv
                (LftLiveOptV_free.mp hlb.unfoldStep.2.1)
              have hn := hwhole.project_loan_pathRec hD hwb hlb hpath hwsV (.transRule hs hb) hnew
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole hs hn
              obtain ⟨hcf, hv', hw'⟩ := lift hc hv
              exact ⟨_, hcf, hv', .transRule
                ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toSharedRec hw') ht⟩
          case h_11 => exact (hchanged hctor).elim
    · cases β with
      | none => exact hhead.elim
      | some β =>
          obtain ⟨β, rfl⟩ := LftVar.free_of_LC_nil hw.1.2.2.1
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
          have hpw := (Value.WellFormedV.resBorrow_iff.mp hw).2.1
          obtain ⟨s, hsource, hs, rebuild⟩ := hold.resBorrow_initial_projectionRec hws hslc (LftLiveOptV_free.mp hli.unfoldStep.2.1)
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_3 | h_6 | h_7 | h_8 =>
              have he := hbase.toShape
              simp only [Value.shape, reduceCtorEq] at he
          case h_2 =>
              obtain ⟨rfl, rfl, hctor⟩ := hctor
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
              subst ho
              obtain ⟨hα, hβ, hf, hb⟩ := hbase.resBorrow_view (β := some _) (LftLiveOptV_free.mp hlb.unfoldStep.1)
              obtain ⟨s', he, hn⟩ := hnew.borrowCurrent (LftLiveOptV_free.mp hlt.unfoldStep.1)
              have heq : s = s' := Option.some.inj (hsource.symm.trans he)
              subst s'
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hpw hicl.2.1 hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2 hbc.2.2 hb hctor hs hn
              exact ⟨_, hc.resBorrow_current, rebuild ν hv,
                .transRule (.resBorrowActivate rfl rfl hα) (.mutBorrow rfl rfl hβ hf ht)⟩
          case h_4 =>
              have hb := SharedSubtype.transRule hbase (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              have hn := SharedSubtype.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := SharedSubtype.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))
              have hn := SharedSubtype.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .shrLoanRight rfl rfl ht⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              cases o₀ with
              | some observer =>
                  obtain ⟨a, p', c', b, f', hp, hrest⟩ :=
                    hbase.resLoan_initial_projection (LftLiveOptV_free.mp hlb.unfoldStep.1)
                  cases hp with
                  | refl he => cases he
                  | mutLoan he | shrLoan he | resLoan he => cases he
              | none =>
                  have hb := SharedSubtype.transRule hbase
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
                      (.refl rfl)).toSharedRec hwb.toL)
                  have hn := SharedSubtype.transRule hnew
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
                      (.refl rfl)).toSharedRec hwt)
                  obtain ⟨ν, hc, hv, ht⟩ :=
                    constructor_pullback hD hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn
                  have hh := Value.WellFormedL.resLoan_iff.mp hwt
                  exact ⟨ν, hc, hv, .transRule
                    (.mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
                    (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
          case h_10 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
              subst ho
              obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              obtain ⟨hα, hβ, hf, hb⟩ := hbase.resBorrow_components (β := some _) (LftLiveOptV_free.mp hlb.unfoldStep.2.1)
              obtain ⟨s', he, hn, rebuild'⟩ := hnew.resBorrow_initial_projectionRec hws hslc (LftLiveOptV_free.mp hlt.unfoldStep.2.1)
              have heq : s = s' := Option.some.inj (hsource.symm.trans he)
              subst s'
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hpw hicl.2.1 hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2.1 hbc.2.1 hb hctor hs hn
              exact ⟨_, hc.resBorrow_current, rebuild ν hv, .resBorrow rfl rfl hα hβ ht hf⟩
          case h_11 => exact (hchanged hctor).elim
  by_cases hmutI : ∃ α v, initial = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hhead.elim
    | none =>
        have hwi := (Value.WellFormedV.mutLoan_iff.mp hw).1
        have hb := SharedSubtype.transRule
          (SharedSubtype.mutLoanRight (α := none) rfl rfl (.refl rfl)) hbase
        have hs := SharedSubtype.transRule hold
          (SharedSubtype.mutLoanDeadLeft (α := none) rfl rfl (.empty) (.refl rfl))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback hD hwi hicl.2 hli.unfoldStep.2 hlb hbc hb hctor hs hnew
        have hc' : ConstructorRefines D (.mutLoan none inner) (.mutLoan none ζ) := by
          rw [ConstructorRefines]
          exact hc
        exact ⟨_, hc', .mutLoanRight (α := none) rfl rfl (hs.mono (Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeft (α := none) rfl rfl (.empty) ht⟩
  by_cases hshrI : ∃ α v, initial = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrI
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
    have hwi := (Value.WellFormedV.shrLoan_iff.mp hw).1
    have hb := SharedSubtype.transRule
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hbase
    have hs := SharedSubtype.transRule hold
      (SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hwi hicl.2 hli.unfoldStep.2 hlb hbc hb hctor hs hnew
    have hc' : ConstructorRefines D (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) inner)
        (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) ζ) := by
      rw [ConstructorRefines]
      exact ⟨rfl, hc⟩
    exact ⟨_, hc', .shrLoanRight rfl rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hmutS : ∃ α v, source = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutS
    have hd := hold.constructor_mutLoan_dead rfl hli hhead
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hscl.1
    rw [LftVar.toFree?_monadLift] at hd
    have hs := SharedSubtype.transRule
      (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hold
    have ht := SharedSubtype.transRule
      (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hw hicl hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .mutLoanDeadLeft rfl rfl hd hs, ht⟩
  by_cases hshrS : ∃ α v, source = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrS
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hscl.1
    have hs := SharedSubtype.transRule
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hold
    have ht := SharedSubtype.transRule
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hw hicl hli hlb hbc hbase hctor hs ht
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
      obtain ⟨s, heS, hsnorm, hsi⟩ := hold.box_source_viewRec hws hslc
      obtain ⟨s', heT, _, hst⟩ := hnew.box_source_viewRec hws hslc
      cases Value.box.inj (heS.symm.trans heT)
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback (source := s) (initial := i) (base := oldChild) (target := newChild)
          hD (Value.WellFormedV.box_iff.mp hw) hicl
          hli.unfoldStep hlb.unfoldStep hbc hbi hctor hsi hst
      have hc' : ConstructorRefines D (.box i) (.box ζ) := by
        rw [ConstructorRefines]
        exact hc
      exact ⟨_, hc', .transRule hsnorm (.box rfl rfl hs), .box rfl rfl ht⟩
  case h_2 =>
      obtain ⟨rfl, rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, p, i, rfl, hgeI, hpI, hbi⟩ :=
        hbase.mutBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hmi hsi hri hrbi
      obtain ⟨b, q, s, heS, hsnorm, hgeS, hpS, hsi⟩ := hold.mutBorrow_source_viewRec hws hslc (LftLiveOptV_free.mp hli.unfoldStep.1)
      obtain ⟨b', q', s', heT, _, hgeT, hpT, hst⟩ := hnew.mutBorrow_source_viewRec hws hslc (LftLiveOptV_free.mp hlt.unfoldStep.1)
      obtain ⟨heβ, rfl, rfl⟩ := Value.mutBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD (Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1 hicl.2.2
          hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hsi hst
      have hc' : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      exact ⟨_, hc', .transRule hsnorm (.mutBorrow rfl rfl hgeS hpS hs),
        .mutBorrow rfl rfl hgeI hpI ht⟩
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, i, rfl, hgeI, hbi⟩ :=
        hbase.shrBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hmi hsi hri
      obtain ⟨b, s, heS, hsnorm, hgeS, hsi⟩ := hold.shrBorrow_source_viewRec hws hslc (LftLiveOptV_free.mp hli.unfoldStep.1)
      obtain ⟨b', s', heT, _, hgeT, hst⟩ := hnew.shrBorrow_source_viewRec hws hslc (LftLiveOptV_free.mp hlt.unfoldStep.1)
      obtain ⟨heβ, rfl⟩ := Value.shrBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD (Value.WellFormedV.shrBorrow_iff.mp hw).1 hicl.2
          hli.unfoldStep.2 hlb.unfoldStep.2 hbc.2 hbi hctor hsi hst
      have hc' : ConstructorRefines D (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, hc⟩
      exact ⟨_, hc', .transRule hsnorm (.shrBorrow rfl rfl hgeS hs),
        .shrBorrow rfl rfl hgeI ht⟩
  case h_4 =>
      have hb := SharedSubtype.transRule hbase
        (SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      have ht := SharedSubtype.transRule hnew
        (SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      have hb := SharedSubtype.transRule hbase
        (SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      have ht := SharedSubtype.transRule hnew
        (SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .shrLoanRight rfl rfl ht⟩
  case h_6 =>
      obtain ⟨hlenBT, hcf⟩ := hctor
      rename_i baseFields targetFields
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi hri
      obtain ⟨sourceFields, heS, hsnorm, hsi⟩ := hold.tuple_source_viewRec hws hslc
      obtain ⟨sourceFields', heT, _, hst⟩ := hnew.tuple_source_viewRec hws hslc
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
          ((Value.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
          (values_closed_mem hicl _ (List.getElem_mem hiInitial))
          (Values.AllValidLifetimes.getElem hli.unfoldStep i.val hiInitial)
          (Values.AllValidLifetimes.getElem hlb.unfoldStep i.val hiBase)
          (Values.LC_iff.mp hbc _ (List.getElem_mem hiBase))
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
        hbase.cons_pullback_form hD hw.toL hicl hmi hsi hri hold hnew
      have hw' := hform.wellFormedV hD hw
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
      have hli' := (hform.initial_supportRec hD hw).1 Γ hli
      obtain ⟨hT, hc, hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw'.toL hicl' hlb
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hD hws hscl hnew hlenτ hheader (by
          intro i hiInitial hiNew field hs ht
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback hD
            ((Value.WellFormedV.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (values_closed_mem hicl'.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (Values.AllValidLifetimes.getElem hlb.unfoldStep i hiBase)
            (Values.LC_iff.mp hbc.2 _ (List.getElem_mem hiBase))
            (hbi i hiInitial) (hcf i hiNew hiBase) hs ht)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlenBT, hcf⟩ := hctor
      rename_i βs U n υs targetFields
      obtain ⟨βs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hbc.1
      simp only [map_toFree?_map_ofOpt] at hlenBT hcf
      obtain ⟨τs, initialFields, hform, hbase', hold'⟩ :=
        hbase.adt_pullback_form hD hw.toL hicl hmi hsi hri hT hc hold hnew
      have hw' := hform.wellFormedV hD hw
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
      have hli' := (hform.initial_supportRec hD hw).1 Γ hli
      have hlb' := ((ConstructorRefines.fold hT hc).initial_supportRec hD hwb).1 Γ hlb
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw'.toL hicl' hlb'
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hD hws hscl hnew hlenτ hheader (by
          intro i hiInitial hiNew field hs ht
          have hiBase : i < (T_d.fieldTypes n βs υs).length := by omega
          exact constructor_pullback hD
            ((Value.WellFormedV.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (values_closed_mem hicl'.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (Values.AllValidLifetimes.getElem hlb'.unfoldStep i hiBase)
            (TypeDecl.fieldTypes_closed_of_wellFormedV hD hT hwb i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) hs ht)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      cases o₀ with
      | some observer =>
          obtain ⟨a, p, c, b, f, hp, hrest⟩ :=
            hbase.resLoan_initial_projection (LftLiveOptV_free.mp hlb.unfoldStep.1)
          cases hp with
          | refl he => exact (hri a p c b f he.symm).elim
          | mutLoan he => exact (hmi _ _ he).elim
          | shrLoan he => exact (hsi _ _ he).elim
          | resLoan he => exact (hri _ _ _ _ _ he).elim
      | none =>
          have hb := SharedSubtype.transRule hbase
            ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
              (.refl rfl)).toSharedRec hwb.toL)
          have hn := SharedSubtype.transRule hnew
            ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
              (.refl rfl)).toSharedRec hwt)
          obtain ⟨ν, hc, hv, ht⟩ :=
            constructor_pullback hD hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn
          have hh := Value.WellFormedL.resLoan_iff.mp hwt
          exact ⟨ν, hc, hv, .transRule
            (.mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
      subst ho
      obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      obtain ⟨a, p, i, rfl, hβ, hf, hb⟩ :=
        hbase.resBorrow_nonloan_source (LftLiveOptV_free.mp hlb.unfoldStep.2.1) hmi hsi hri hrbi
      have hold' := SharedSubtype.transRule hold (.resBorrowRight (α := none) (β := some a) rfl rfl)
      obtain ⟨s, he, hs, rebuild⟩ := hold'.resBorrow_initial_projectionRec hws hslc (LftLiveOptV_free.mp hli.unfoldStep.1)
      obtain ⟨s', he', hn, rebuild'⟩ := hnew.resBorrow_initial_projectionRec hws hslc (LftLiveOptV_free.mp hlt.unfoldStep.2.1)
      have heq : s = s' := Option.some.inj (he.symm.trans he')
      subst s'
      obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD
        (Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1 hicl.2.2 hli.unfoldStep.2.2 hlb.unfoldStep.2.2.1 hbc.2.1 hb hctor hs hn
      have hcf : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ν) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      refine ⟨_, hcf, .transRule (rebuild ν hv) (.resBorrowActivate (α := none) (β := some a) rfl rfl .empty), ?_⟩
      apply SharedSubtype.transRule (.mutBorrow rfl rfl hβ hf ht)
      exact .transRule (.resBorrowRight rfl rfl)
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

private theorem SharedSubtype.common_cons_fieldsM
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity} {source : Value}
    {T : String} {c : Nat}
    {τs υs initialFields targetFields : List Value}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ.toBC) (hcl : source.Closed)
    (hold : LLBCA.SharedSubtypeMixed D Δ Γ G ε source (.cons T c τs initialFields))
    (hnew : LLBCA.SharedSubtypeMixed D Δ Γ G ε source (.cons T c υs targetFields))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ sourceFields : List Value,
      (∃ hlen : sourceFields.length = initialFields.length,
        ∀ i (hi : i < sourceFields.length),
          LLBCA.SharedSubtypeMixed D Δ Γ G ε sourceFields[i] initialFields[i]) ∧
      (∃ hlen : sourceFields.length = targetFields.length,
        ∀ i (hi : i < sourceFields.length),
          LLBCA.SharedSubtypeMixed D Δ Γ G ε sourceFields[i] targetFields[i]) ∧
      (∀ newFields (hlen : sourceFields.length = newFields.length),
        (∀ i (hi : i < sourceFields.length),
          LLBCA.SharedSubtypeMixed D Δ Γ G ε sourceFields[i] newFields[i]) →
        LLBCA.SharedSubtypeMixed D Δ Γ G ε source (.cons T c τs newFields)) := by
  obtain ⟨fs, hs, hs', hrebuild⟩ := hold.cons_source_fields (hεp := hεp) hD hw hcl hnew
  refine ⟨fs, ⟨hs.length_eq, fun i hi => hs.get hi (by simpa only [hs.length_eq] using hi)⟩,
    ⟨hs'.length_eq, fun i hi => hs'.get hi (by simpa only [hs'.length_eq] using hi)⟩, ?_⟩
  intro newFields hlen hfields
  refine hrebuild newFields ?_
  clear hrebuild hs hs'
  induction fs generalizing newFields with
  | nil => cases newFields with
    | nil => exact .nil
    | cons => simp at hlen
  | cons x xs ih =>
      cases newFields with
      | nil => simp at hlen
      | cons y ys =>
          refine .cons (hfields 0 (by simp)) (ih ys (by simpa using hlen) ?_)
          intro i hi
          exact hfields (i + 1) (by simp; omega)

private theorem SharedSubtype.lift_cons_pullbackM
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {source : Value}
    {T : String} {c : Nat}
    {τs υs initialFields targetFields : List Value}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ.toBC) (hcl : source.Closed)
    (hold : LLBCA.SharedSubtypeMixed D Δ Γ G ε source (.cons T c τs initialFields))
    (hnew : LLBCA.SharedSubtypeMixed D Δ Γ G ε source (.cons T c υs targetFields))
    (hlenτ : τs.length = υs.length)
    (hheader : ∀ j (hj : j < τs.length), Compat D τs[j] υs[j])
    (hfields : ∀ i (hi : i < initialFields.length) (hi' : i < targetFields.length)
      (field : Value), LLBCA.SharedSubtypeMixed D Δ Γ G ε field initialFields[i] →
      LLBCA.SharedSubtypeMixed D Δ Γ G ε field targetFields[i] →
      ∃ ζ, ConstructorRefines D initialFields[i] ζ ∧
        LLBCA.SharedSubtypeMixed D Δ Γ G ε field ζ ∧
        LLBCA.SharedSubtypeMixed D Δ Γ Gb εb ζ targetFields[i])
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ ζ, ConstructorRefines D (.cons T c τs initialFields) ζ ∧
      LLBCA.SharedSubtypeMixed D Δ Γ G ε source ζ ∧
      LLBCA.SharedSubtypeMixed D Δ Γ Gb εb ζ (.cons T c υs targetFields) := by
  obtain ⟨sourceFields, ⟨hlen₀, hs₀⟩, ⟨hlen₁, hs₁⟩, hrebuild⟩ :=
    SharedSubtype.common_cons_fieldsM (hεp := by assumption) hD hw hcl hold hnew
  have hresult (i : Fin sourceFields.length) :
      ∃ ζ, ConstructorRefines D initialFields[i.val] ζ ∧
        LLBCA.SharedSubtypeMixed D Δ Γ G ε sourceFields[i.val] ζ ∧
        LLBCA.SharedSubtypeMixed D Δ Γ Gb εb ζ targetFields[i.val] :=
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

private theorem SharedSubtype.cons_pullback_formM
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity}
    {source initial : Value} {T : String} {c : Nat}
    {υs oldFields targetFields : List Value}
    (hD : D.WellFormed) (hw : initial.WellFormedL D Δ.toBC) (hcl : initial.Closed)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hbase : LLBCA.SharedSubtypeMixed D Δ Γ Gb εb initial (.cons T c υs oldFields))
    (hold : LLBCA.SharedSubtypeMixed D Δ Γ G ε source initial)
    (hnew : LLBCA.SharedSubtypeMixed D Δ Γ G ε source (.cons T c υs targetFields))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h)
    (hεbp : ∀ Γ_b, εb ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ τs initialFields,
      ConstructorRefines D initial (.cons T c τs initialFields) ∧
      LLBCA.SharedSubtypeMixed D Δ Γ Gb εb (.cons T c τs initialFields) (.cons T c υs oldFields) ∧
      LLBCA.SharedSubtypeMixed D Δ Γ G ε source (.cons T c τs initialFields) := by
  rcases hbase.pkill.toKill.cons_source_head hmut hshared with
    ⟨U, as, ts, rfl⟩ | ⟨U, n, ts, vs, rfl⟩ | ⟨α, p, current, β, f, he⟩
  · obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
    obtain ⟨rfl, Td, hd, hone, rfl, _, _⟩ := hbase.folded_cons_components (hεp := by assumption) hD hw hcl
    exact ⟨_, _, ConstructorRefines.fold hd (by omega),
      hbase.exposed_fields (hεp := by assumption) hD hw hcl hd, hold.select_constructor (hεp := by assumption) hD hd hw hcl hnew⟩
  · obtain ⟨rfl, rfl, _, _⟩ := hbase.cons_components (hεp := by assumption) hD hw hcl
    exact ⟨_, _, .refl D _, hbase, hold⟩
  · exact (hreserved α p current β f he).elim

private theorem SharedSubtype.adt_pullback_formM
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity}
    {source initial : Value}
    {T : String} {T_d : TypeDecl} {c : Nat} {βs : List (Option Lifetime)}
    {υs targetFields : List Value}
    (hD : D.WellFormed) (hw : initial.WellFormedL D Δ.toBC) (hcl : initial.Closed)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hbase : LLBCA.SharedSubtypeMixed D Δ Γ Gb εb initial (.adt T (βs.map LftVar.ofOpt) υs))
    (hold : LLBCA.SharedSubtypeMixed D Δ Γ G ε source initial)
    (hnew : LLBCA.SharedSubtypeMixed D Δ Γ G ε source (.cons T c υs targetFields))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h)
    (hεbp : ∀ Γ_b, εb ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ τs initialFields,
      ConstructorRefines D initial (.cons T c τs initialFields) ∧
      LLBCA.SharedSubtypeMixed D Δ Γ Gb εb (.cons T c τs initialFields)
        (.cons T c υs (T_d.fieldTypes c βs υs)) ∧
      LLBCA.SharedSubtypeMixed D Δ Γ G ε source (.cons T c τs initialFields) := by
  have hh := LLBCA.sharedAdtHead_backM hbase rfl
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.pkill.toShape
      simp only [Value.shape, Shape.adt.injEq] at he
      cases he.1
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
      exact ⟨_, _, ConstructorRefines.fold hT hc,
        hbase.unfold_constructor_of_subtype (hεp := by assumption) hD hT hc hw hcl,
        hold.select_constructor (hεp := by assumption) hD hT hw hcl hnew⟩
  | cons U n ts vs =>
      have he := hbase.pkill.toShape
      simp only [Value.shape, Shape.adt.injEq] at he
      cases he.1
      have hscl := (hold.pkill.closed_iff hD).mpr hcl
      have hws := (hold.pkill.wellFormedL_iff hD hscl).mpr hw
      cases hold.pkill.common_source_cons_index hnew.pkill hD hws hscl
      exact ⟨_, _, .refl D _, hbase.constructor_target (hεp := by assumption) hD hT hw hcl, hold⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | fnPtr => cases hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- `SharedSubtype.constructor_pullback` with mixed comparisons: the two views of the common
    source are `⊢_G ≤ˢ` comparisons, the base comparison and the pulled-back bound are
    `⊢_Gb ≤ˢ` comparisons. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.constructor_pullback_pol
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime}
    {ε εb : LLBCA.Polarity}
    {source initial base target : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G)
    (hw : initial.WellFormedV D Δ.toBC) (hicl : initial.Closed)
    (hli : initial.AllValidLifetimes Γ.toLftCtx)
    (hlb : base.AllValidLifetimes Γ.toLftCtx) (hbc : base.Closed)
    (hbase : LLBCA.SharedSubtypeMixed D Δ Γ Gb εb initial base) (hctor : ConstructorRefines D base target)
    (hold : LLBCA.SharedSubtypeMixed D Δ Γ G ε source initial)
    (hnew : LLBCA.SharedSubtypeMixed D Δ Γ G ε source target)
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b) (hεbp : ∀ Γ_b, εb ≠ .pos Γ_b)
    (hgrow : ∀ {x y : Value}, LLBCA.SharedSubtypeMixed D Δ Γ Gb εb x y →
      LLBCA.SharedSubtypeMixed D Δ Γ G ε x y) :
    ∃ ζ, ConstructorRefines D initial ζ ∧ LLBCA.SharedSubtypeMixed D Δ Γ G ε source ζ ∧
      LLBCA.SharedSubtypeMixed D Δ Γ Gb εb ζ target := by
  classical
  by_cases hready : LLBCA.SharedSubtypeMixed D Δ Γ Gb εb initial target
  · exact ⟨initial, .refl D initial, hold, hready⟩
  have hchanged : target ≠ base := by
    intro he
    subst target
    exact hready hbase
  have hhead := hbase.pkill.constructor_head hli hlb (hctor.head_of_ne hchanged)
  have hscl : source.Closed := (hold.pkill.closed_iff hD).mpr hicl
  have hws : source.WellFormedL D Δ.toBC := (hold.pkill.wellFormedL_iff hD hscl).mpr hw.toL
  have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hbase.pkill.wellFormedL_iff hD hicl).mp hw.toL⟩
  have hlt := (hctor.initial_supportRec hD hwb).1 Γ.toLftCtx hlb
  have hwt : target.WellFormedL D Δ.toBC := (hnew.pkill.wellFormedL_iff hD hscl).mp hws
  have hwsV : source.WellFormedV D Δ.toBC := ⟨hscl, hws⟩
  have hslc : source.LCv [] := hscl.toLCv
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hhead.elim
      | none =>
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
          have hfw := (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.2.1
          obtain ⟨s, hpath, hs, rebuild⟩ := hold.resLoan_future_lensRec hD hws hw hli (by assumption) (fun h => h.pkill)
          have hsize := hpath.size_le
          have lift {ν : Value} (hc : ConstructorRefines D f ν) (hv : LLBCA.SharedSubtypeMixed D Δ Γ G ε s ν) :
              ConstructorRefines D (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none f)
                (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν) ∧
              LLBCA.SharedSubtypeMixed D Δ Γ G ε source
                (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν) ∧
              (Value.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν).WellFormedL D Δ.toBC := by
            have hcf := hc.resLoan_future (α := (a₀ >>= fun x => pure (LftVar.free x))) (p := p)
              (c := c)
            exact ⟨hcf, rebuild ν (LLBCA.SharedSubtypeMixed.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _) (hc.sharedSubtypeRec hD hfw)) hv,
              ((hcf.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hw).wellFormedL_iff hD
                (((hcf.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hw).closed_iff hD).mpr hw.closed)).mpr
                hw.toL⟩
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
              have hb := (InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).project_observationM
                hw.toL hbase hlb trivial
              have hn := hwhole.project_loan_pathM (hεp := by assumption) hD hwb hlb hpath hwsV (.transRule hs (hgrow hb)) hnew
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole hs hn
              obtain ⟨hcf, hv', hw'⟩ := lift hc hv
              exact ⟨_, hcf, hv', .transRule
                (.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _) ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toSharedRec hw')) ht⟩
          case h_4 =>
              have hb := LLBCA.SharedSubtypeMixed.transRule hbase (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              have hn := LLBCA.SharedSubtypeMixed.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .mutLoanRight rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht)⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := LLBCA.SharedSubtypeMixed.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))
              have hn := LLBCA.SharedSubtypeMixed.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .shrLoanRight rfl rfl ht⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hn := LLBCA.SharedSubtypeMixed.transRule hnew (LLBCA.SharedSubtypeMixed.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _)
                ((InitialLoanPath.resLoan (α := o₀) (β := none) rfl .empty (.refl rfl)).toSharedRec
                  hwt))
              cases o₀ with
              | none =>
                  have hb := LLBCA.SharedSubtypeMixed.transRule hbase
                    (.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _) ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
                      (.refl rfl)).toSharedRec hwb.toL))
                  obtain ⟨ν, hc, hv, ht⟩ :=
                    constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn
                  have hh := Value.WellFormedL.resLoan_iff.mp hwt
                  exact ⟨ν, hc, hv, .transRule
                    (.mutLoanRight rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht))
                    (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
              | some observer =>
                  rcases hbase.resLoan_initial_casesRecPol (hεp := by assumption) (β := none) hw.2 (LftLiveOptV_free.mp hlb.unfoldStep.1) with
                    ⟨hd, hα, hp, hcurrent, hb⟩ | ⟨hd, hb⟩
                  · have hn' := hctor.project_loan_pathM (hεp := by assumption) hD
                      (Value.WellFormedV.resLoan_iff.mp hwb).2.2.2.2.1 hlb.unfoldStep.2.2.2.2
                      hpath hwsV (.transRule hs (hgrow hb)) hn
                    obtain ⟨ν, hc, hv, ht⟩ :=
                      constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor
                        hs hn'
                    obtain ⟨hcf, hv', hw'⟩ := lift hc hv
                    exact ⟨_, hcf, hv', .resLoan (β := none) (β' := none) rfl rfl hα (.refl rfl) hp hcurrent ht⟩
                  · have hn' := hwhole.project_loan_pathM (hεp := by assumption) hD hwb hlb
                      hpath hwsV (.transRule hs (hgrow hb)) hnew
                    obtain ⟨ν, hc, hv, ht⟩ :=
                      constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole hs hn'
                    obtain ⟨hcf, hv', hw'⟩ := lift hc hv
                    exact ⟨_, hcf, hv', .transRule
                      (.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _) ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toSharedRec hw')) ht⟩
          case h_10 =>
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
              subst ho
              obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := hbase.resLoan_resBorrow_future (β := none) hw.2 hw.1.toLCv
                (LftLiveOptV_free.mp hlb.unfoldStep.2.1)
              have hn := hwhole.project_loan_pathM (hεp := by assumption) hD hwb hlb hpath hwsV (.transRule hs (hgrow hb)) hnew
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole hs hn
              obtain ⟨hcf, hv', hw'⟩ := lift hc hv
              exact ⟨_, hcf, hv', .transRule
                (.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _) ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toSharedRec hw')) ht⟩
          case h_11 => exact (hchanged hctor).elim
    · cases β with
      | none => exact hhead.elim
      | some β =>
          obtain ⟨β, rfl⟩ := LftVar.free_of_LC_nil hw.1.2.2.1
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
          have hpw := (Value.WellFormedV.resBorrow_iff.mp hw).2.1
          obtain ⟨s, hsource, hs, rebuild⟩ := hold.resBorrow_initial_projectionRec hws hslc (LftLiveOptV_free.mp hli.unfoldStep.2.1)
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_3 | h_6 | h_7 | h_8 =>
              have he := hbase.pkill.toShape
              simp only [Value.shape, reduceCtorEq] at he
          case h_2 =>
              obtain ⟨rfl, rfl, hctor⟩ := hctor
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
              subst ho
              obtain ⟨hα, hβ, hf, hb⟩ := hbase.resBorrow_view (β := some _) (LftLiveOptV_free.mp hlb.unfoldStep.1)
              obtain ⟨s', he, hn⟩ := hnew.borrowCurrent (LftLiveOptV_free.mp hlt.unfoldStep.1)
              have heq : s = s' := Option.some.inj (hsource.symm.trans he)
              subst s'
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hpw hicl.2.1 hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2 hbc.2.2 hb hctor hs hn
              exact ⟨_, hc.resBorrow_current, rebuild ν hv,
                .transRule (.resBorrowActivate rfl rfl hα) (.mutBorrow rfl rfl hβ hf ht)⟩
          case h_4 =>
              have hb := LLBCA.SharedSubtypeMixed.transRule hbase (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              have hn := LLBCA.SharedSubtypeMixed.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .mutLoanRight rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht)⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := LLBCA.SharedSubtypeMixed.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))
              have hn := LLBCA.SharedSubtypeMixed.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn
              exact ⟨ν, hc, hv, .shrLoanRight rfl rfl ht⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              cases o₀ with
              | some observer =>
                  obtain ⟨a, p', c', b, f', hp, hrest⟩ :=
                    hbase.resLoan_initial_projectionPol (LftLiveOptV_free.mp hlb.unfoldStep.1)
                  cases hp with
                  | refl he => cases he
                  | mutLoan he | shrLoan he | resLoan he => cases he
              | none =>
                  have hb := LLBCA.SharedSubtypeMixed.transRule hbase
                    (.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _) ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
                      (.refl rfl)).toSharedRec hwb.toL))
                  have hn := LLBCA.SharedSubtypeMixed.transRule hnew (LLBCA.SharedSubtypeMixed.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _)
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
                      (.refl rfl)).toSharedRec hwt))
                  obtain ⟨ν, hc, hv, ht⟩ :=
                    constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn
                  have hh := Value.WellFormedL.resLoan_iff.mp hwt
                  exact ⟨ν, hc, hv, .transRule
                    (.mutLoanRight rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht))
                    (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
          case h_10 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
              subst ho
              obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              obtain ⟨hα, hβ, hf, hb⟩ := hbase.resBorrow_components (β := some _) (LftLiveOptV_free.mp hlb.unfoldStep.2.1)
              obtain ⟨s', he, hn, rebuild'⟩ := hnew.resBorrow_initial_projectionRec hws hslc (LftLiveOptV_free.mp hlt.unfoldStep.2.1)
              have heq : s = s' := Option.some.inj (hsource.symm.trans he)
              subst s'
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hpw hicl.2.1 hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2.1 hbc.2.1 hb hctor hs hn
              exact ⟨_, hc.resBorrow_current, rebuild ν hv, .resBorrow rfl rfl hα hβ ht hf⟩
          case h_11 => exact (hchanged hctor).elim
  by_cases hmutI : ∃ α v, initial = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hhead.elim
    | none =>
        have hwi := (Value.WellFormedV.mutLoan_iff.mp hw).1
        have hb := LLBCA.SharedSubtypeMixed.transRule
          (LLBCA.SharedSubtypeMixed.mutLoanRight (α := none) rfl rfl (.refl rfl)) hbase
        have hs := LLBCA.SharedSubtypeMixed.transRule hold
          (LLBCA.SharedSubtypeMixed.mutLoanDeadLeft (α := none) rfl rfl (.empty) (.refl rfl))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hwi hicl.2 hli.unfoldStep.2 hlb hbc hb hctor hs hnew
        have hc' : ConstructorRefines D (.mutLoan none inner) (.mutLoan none ζ) := by
          rw [ConstructorRefines]
          exact hc
        exact ⟨_, hc', .mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs),
          .mutLoanDeadLeft (α := none) rfl rfl (.empty) ht⟩
  by_cases hshrI : ∃ α v, initial = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrI
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
    have hwi := (Value.WellFormedV.shrLoan_iff.mp hw).1
    have hb := LLBCA.SharedSubtypeMixed.transRule
      (LLBCA.SharedSubtypeMixed.shrLoanRight rfl rfl (.refl rfl)) hbase
    have hs := LLBCA.SharedSubtypeMixed.transRule hold
      (LLBCA.SharedSubtypeMixed.shrLoanLeft rfl rfl (.refl rfl))
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hwi hicl.2 hli.unfoldStep.2 hlb hbc hb hctor hs hnew
    have hc' : ConstructorRefines D (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) inner)
        (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) ζ) := by
      rw [ConstructorRefines]
      exact ⟨rfl, hc⟩
    exact ⟨_, hc', .shrLoanRight rfl rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hmutS : ∃ α v, source = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutS
    have hd := hold.pkill.constructor_mutLoan_dead rfl hli hhead
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hscl.1
    rw [LftVar.toFree?_monadLift] at hd
    have hs := LLBCA.SharedSubtypeMixed.transRule
      (LLBCA.SharedSubtypeMixed.mutLoanRight rfl rfl (.refl rfl)) hold
    have ht := LLBCA.SharedSubtypeMixed.transRule
      (LLBCA.SharedSubtypeMixed.mutLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .mutLoanDeadLeft rfl rfl hd hs, ht⟩
  by_cases hshrS : ∃ α v, source = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrS
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hscl.1
    have hs := LLBCA.SharedSubtypeMixed.transRule
      (LLBCA.SharedSubtypeMixed.shrLoanRight rfl rfl (.refl rfl)) hold
    have ht := LLBCA.SharedSubtypeMixed.transRule
      (LLBCA.SharedSubtypeMixed.shrLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb hbc hbase hctor hs ht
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
      obtain ⟨s, heS, hsnorm, hsi⟩ := hold.box_source_viewRec (hεp := by assumption) hws hslc
      obtain ⟨s', heT, _, hst⟩ := hnew.box_source_viewRec (hεp := by assumption) hws hslc
      cases Value.box.inj (heS.symm.trans heT)
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) (source := s) (initial := i) (base := oldChild) (target := newChild)
          hD hG (Value.WellFormedV.box_iff.mp hw) hicl
          hli.unfoldStep hlb.unfoldStep hbc hbi hctor hsi hst
      have hc' : ConstructorRefines D (.box i) (.box ζ) := by
        rw [ConstructorRefines]
        exact hc
      exact ⟨_, hc', .transRule hsnorm (.box rfl rfl hs), .box rfl rfl ht⟩
  case h_2 =>
      obtain ⟨rfl, rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, p, i, rfl, hgeI, hpI, hbi⟩ :=
        hbase.mutBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hmi hsi hri hrbi
      obtain ⟨b, q, s, heS, hsnorm, hgeS, hpS, hsi⟩ := hold.mutBorrow_source_viewRec (hεp := by assumption) hws hslc (LftLiveOptV_free.mp hli.unfoldStep.1)
      obtain ⟨b', q', s', heT, _, hgeT, hpT, hst⟩ := hnew.mutBorrow_source_viewRec (hεp := by assumption) hws hslc (LftLiveOptV_free.mp hlt.unfoldStep.1)
      obtain ⟨heβ, rfl, rfl⟩ := Value.mutBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG (Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1 hicl.2.2
          hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hsi hst
      have hc' : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      exact ⟨_, hc', .transRule hsnorm (.mutBorrow rfl rfl hgeS hpS hs),
        .mutBorrow rfl rfl hgeI hpI ht⟩
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, i, rfl, hgeI, hbi⟩ :=
        hbase.shrBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hmi hsi hri
      obtain ⟨b, s, heS, hsnorm, hgeS, hsi⟩ := hold.shrBorrow_source_viewRec (hεp := by assumption) hws hslc (LftLiveOptV_free.mp hli.unfoldStep.1)
      obtain ⟨b', s', heT, _, hgeT, hst⟩ := hnew.shrBorrow_source_viewRec (hεp := by assumption) hws hslc (LftLiveOptV_free.mp hlt.unfoldStep.1)
      obtain ⟨heβ, rfl⟩ := Value.shrBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG (Value.WellFormedV.shrBorrow_iff.mp hw).1 hicl.2
          hli.unfoldStep.2 hlb.unfoldStep.2 hbc.2 hbi hctor hsi hst
      have hc' : ConstructorRefines D (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, hc⟩
      exact ⟨_, hc', .transRule hsnorm (.shrBorrow rfl rfl hgeS hs),
        .shrBorrow rfl rfl hgeI ht⟩
  case h_4 =>
      have hb := LLBCA.SharedSubtypeMixed.transRule hbase
        (LLBCA.SharedSubtypeMixed.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      have ht := LLBCA.SharedSubtypeMixed.transRule hnew
        (LLBCA.SharedSubtypeMixed.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .mutLoanRight rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht)⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      have hb := LLBCA.SharedSubtypeMixed.transRule hbase
        (LLBCA.SharedSubtypeMixed.shrLoanLeft rfl rfl (.refl rfl))
      have ht := LLBCA.SharedSubtypeMixed.transRule hnew
        (LLBCA.SharedSubtypeMixed.shrLoanLeft rfl rfl (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .shrLoanRight rfl rfl ht⟩
  case h_6 =>
      obtain ⟨hlenBT, hcf⟩ := hctor
      rename_i baseFields targetFields
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi hri
      obtain ⟨sourceFields, heS, hsnorm, hsi⟩ := hold.tuple_source_viewRec (hεp := by assumption) hws hslc
      obtain ⟨sourceFields', heT, _, hst⟩ := hnew.tuple_source_viewRec (hεp := by assumption) hws hslc
      cases Value.tuple.inj (heS.symm.trans heT)
      have hlenSI := hsi.length_eq
      have hlenST := hst.length_eq
      have hresult (i : Fin targetFields.length) :
          ∃ ζ, ConstructorRefines D initialFields[i.val] ζ ∧
            LLBCA.SharedSubtypeMixed D Δ Γ G ε sourceFields[i.val] ζ ∧
            LLBCA.SharedSubtypeMixed D Δ Γ Gb εb ζ targetFields[i.val] := by
        have hiNew := i.isLt
        have hiInitial : i.val < initialFields.length := by omega
        have hiBase : i.val < baseFields.length := by omega
        have hiSource : i.val < sourceFields.length := by omega
        exact constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG
          ((Value.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
          (values_closed_mem hicl _ (List.getElem_mem hiInitial))
          (Values.AllValidLifetimes.getElem hli.unfoldStep i.val hiInitial)
          (Values.AllValidLifetimes.getElem hlb.unfoldStep i.val hiBase)
          (Values.LC_iff.mp hbc _ (List.getElem_mem hiBase))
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
        SharedSubtype.cons_pullback_formM (hεp := by assumption) (hεbp := by assumption) hD hw.toL hicl hmi hsi hri hbase hold hnew
      have hw' := hform.wellFormedV hD hw
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hw).closed_iff hD).mpr hicl
      have hli' := (hform.initial_supportRec hD hw).1 Γ.toLftCtx hli
      obtain ⟨hT, hc, hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec (hεp := by assumption) hD hw'.toL hicl' hlb
      obtain ⟨ζ, hc, hs, ht⟩ :=
        SharedSubtype.lift_cons_pullbackM (hεp := by assumption) hD hws hscl hold' hnew hlenτ hheader (by
          intro i hiInitial hiNew field hs ht
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG
            ((Value.WellFormedV.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (values_closed_mem hicl'.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (Values.AllValidLifetimes.getElem hlb.unfoldStep i hiBase)
            (Values.LC_iff.mp hbc.2 _ (List.getElem_mem hiBase))
            (hbi i hiInitial) (hcf i hiNew hiBase) hs ht)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlenBT, hcf⟩ := hctor
      rename_i βs U n υs targetFields
      obtain ⟨βs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hbc.1
      simp only [map_toFree?_map_ofOpt] at hlenBT hcf
      obtain ⟨τs, initialFields, hform, hbase', hold'⟩ :=
        SharedSubtype.adt_pullback_formM (hεp := by assumption) (hεbp := by assumption) hD hw.toL hicl hmi hsi hri hT hc hbase hold hnew
      have hw' := hform.wellFormedV hD hw
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hw).closed_iff hD).mpr hicl
      have hli' := (hform.initial_supportRec hD hw).1 Γ.toLftCtx hli
      have hlb' := ((ConstructorRefines.fold hT hc).initial_supportRec hD hwb).1 Γ.toLftCtx hlb
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec (hεp := by assumption) hD hw'.toL hicl' hlb'
      obtain ⟨ζ, hc, hs, ht⟩ :=
        SharedSubtype.lift_cons_pullbackM (hεp := by assumption) hD hws hscl hold' hnew hlenτ hheader (by
          intro i hiInitial hiNew field hs ht
          have hiBase : i < (T_d.fieldTypes n βs υs).length := by omega
          exact constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG
            ((Value.WellFormedV.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (values_closed_mem hicl'.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (Values.AllValidLifetimes.getElem hlb'.unfoldStep i hiBase)
            (TypeDecl.fieldTypes_closed_of_wellFormedV hD hT hwb i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) hs ht)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      cases o₀ with
      | some observer =>
          obtain ⟨a, p, c, b, f, hp, hrest⟩ :=
            hbase.resLoan_initial_projectionPol (LftLiveOptV_free.mp hlb.unfoldStep.1)
          cases hp with
          | refl he => exact (hri a p c b f he.symm).elim
          | mutLoan he => exact (hmi _ _ he).elim
          | shrLoan he => exact (hsi _ _ he).elim
          | resLoan he => exact (hri _ _ _ _ _ he).elim
      | none =>
          have hb := LLBCA.SharedSubtypeMixed.transRule hbase
            (.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _) ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
              (.refl rfl)).toSharedRec hwb.toL))
          have hn := LLBCA.SharedSubtypeMixed.transRule hnew (LLBCA.SharedSubtypeMixed.of_bc_le_pol (by assumption) (hK := Ctx.Le.refl _)
            ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
              (.refl rfl)).toSharedRec hwt))
          obtain ⟨ν, hc, hv, ht⟩ :=
            constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn
          have hh := Value.WellFormedL.resLoan_iff.mp hwt
          exact ⟨ν, hc, hv, .transRule
            (.mutLoanRight rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
      subst ho
      obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      obtain ⟨a, p, i, rfl, hβ, hf, hb⟩ :=
        hbase.resBorrow_nonloan_source (LftLiveOptV_free.mp hlb.unfoldStep.2.1) hmi hsi hri hrbi
      have hold' := LLBCA.SharedSubtypeMixed.transRule hold (.resBorrowRight (α := none) (β := some a) rfl rfl)
      obtain ⟨s, he, hs, rebuild⟩ := hold'.resBorrow_initial_projectionRec hws hslc (LftLiveOptV_free.mp hli.unfoldStep.1)
      obtain ⟨s', he', hn, rebuild'⟩ := hnew.resBorrow_initial_projectionRec hws hslc (LftLiveOptV_free.mp hlt.unfoldStep.2.1)
      have heq : s = s' := Option.some.inj (he.symm.trans he')
      subst s'
      obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback_pol (hεp := by assumption) (hεbp := by assumption) (hgrow := hgrow) hD hG
        (Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1 hicl.2.2 hli.unfoldStep.2.2 hlb.unfoldStep.2.2.1 hbc.2.1 hb hctor hs hn
      have hcf : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ν) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      refine ⟨_, hcf, .transRule (rebuild ν hv) (.resBorrowActivate (α := none) (β := some a) rfl rfl .empty), ?_⟩
      apply LLBCA.SharedSubtypeMixed.transRule (.mutBorrow rfl rfl hβ hf ht)
      exact .transRule (.resBorrowRight rfl rfl)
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

/-- `SharedSubtypeMixed.constructor_pullback_pol` at `∘`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.constructor_pullback_mixed
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime}
    {source initial base target : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G)
    (hw : initial.WellFormedV D Δ.toBC) (hicl : initial.Closed)
    (hli : initial.AllValidLifetimes Γ.toLftCtx)
    (hlb : base.AllValidLifetimes Γ.toLftCtx) (hbc : base.Closed)
    (hbase : LLBCA.SharedSubtypeMixed D Δ Γ Gb .circ initial base)
    (hctor : ConstructorRefines D base target)
    (hold : LLBCA.SharedSubtypeMixed D Δ Γ G .circ source initial)
    (hnew : LLBCA.SharedSubtypeMixed D Δ Γ G .circ source target) :
    ∃ ζ, ConstructorRefines D initial ζ ∧ LLBCA.SharedSubtypeMixed D Δ Γ G .circ source ζ ∧
      LLBCA.SharedSubtypeMixed D Δ Γ Gb .circ ζ target :=
  LLBCA.SharedSubtypeMixed.constructor_pullback_pol hD hG hw hicl hli hlb hbc hbase hctor hold hnew
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun h => h.mono (Ctx.Le.refl _) (Ctx.Le.killSet_subset _ hG))

/-- `⊢_∅ ≤ˢ` is BC's shared subtyping in the skeleton `Γ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.toBC_empty
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {τ τ' : Value}
    (h : LLBCA.SharedSubtypeMixed D Δ Γ ∅ .circ τ τ') : SharedSubtype D Δ.toBC Γ.toLftCtx τ τ' := by
  have he : Γ.toLftCtx.killSet ∅ = Γ.toLftCtx := by
    apply LftCtx.ext
    · simp [LftCtx.killSet]
    · simp [LftCtx.killSet]
    · simp [LftCtx.killSet]
  exact h.toBC_le (by rw [he]; exact Ctx.Le.refl _)

/-- `SharedSubtype.constructor_pullback` with a mixed source side: the two views of the common
    source are `⊢_G ≤ˢ` comparisons, the base comparison and the pulled-back bound stay BC's in
    the skeleton `Γ`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.constructor_pullback
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {source initial base target : Value}
    (hD : D.WellFormed)
    (hw : initial.WellFormedV D Δ.toBC) (hicl : initial.Closed)
    (hli : initial.AllValidLifetimes Γ.toLftCtx)
    (hlb : base.AllValidLifetimes Γ.toLftCtx) (hbc : base.Closed)
    (hbase : SharedSubtype D Δ.toBC Γ.toLftCtx initial base) (hctor : ConstructorRefines D base target)
    (hold : LLBCA.SharedSubtypeMixed D Δ Γ G .circ source initial)
    (hnew : LLBCA.SharedSubtypeMixed D Δ Γ G .circ source target) :
    ∃ ζ, ConstructorRefines D initial ζ ∧ LLBCA.SharedSubtypeMixed D Δ Γ G .circ source ζ ∧
      SharedSubtype D Δ.toBC Γ.toLftCtx ζ target := by
  obtain ⟨ζ, hc, hs, ht⟩ := LLBCA.SharedSubtypeMixed.constructor_pullback_mixed (Gb := ∅)
    hD (Finset.empty_subset G) hw hicl hli hlb hbc (.of_bc hbase) hctor hold hnew
  exact ⟨ζ, hc, hs, ht.toBC_empty⟩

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
theorem SharedSubtypeVTP.conditional_not_constructorHead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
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
      | none => exact ih he hl.unfoldStep.2 hh
      | some α => simp [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | shrLoanRight ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      exact ih he hl.unfoldStep.2 hh
  | @resLoanDeadRight _ _ _ _ _ _ α β ht hd hpc hcf hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases β with
      | none => exact ih he (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh
      | some β => simp [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | @resBorrowRight _ _ _ _ _ α β ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases β with
      | none => simp [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | some β =>
          exact ih he (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩)
            (by simp [BC.Value.ConstructorHead, BC.Value.ObservationHead])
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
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
      have hd := hs.pkill.constructor_resLoan_dead rfl htl hh
      rw [BC.LftVar.toFree?_monadLift] at hd
      exact ((BC.LftDead.leDead hd hb).not_live hvl.2.2.1).elim
  | resBorrow hv ha hb hm hc hs =>
      subst v
      cases τ with
      | symbolic | ifThenElse => trivial
      | box | tuple | cons =>
          have hd := hs.pkill.constructor_resBorrow_dead htl trivial
          rw [BC.LftVar.toFree?_monadLift] at hd
          exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | mutBorrow α p c =>
          cases α with
          | none => trivial
          | some =>
              have hd := hs.pkill.constructor_resBorrow_dead htl trivial
              rw [BC.LftVar.toFree?_monadLift] at hd
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | shrBorrow α c =>
          cases α with
          | none => trivial
          | some =>
              have hd := hs.pkill.constructor_resBorrow_dead htl trivial
              rw [BC.LftVar.toFree?_monadLift] at hd
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | lit | var | mutLoan | shrLoan | resLoan | resBorrow | adt | bot | fnPtr => trivial
  | cyclicResLoan hv hb hm hs =>
      subst v
      have hd := hs.pkill.constructor_mutLoan_dead rfl htl hh
      rw [BC.LftVar.toFree?_monadLift] at hd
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
          have hd : BC.LftDead Γ α := hw.2.1
          exact (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp htl.unfoldStep.1)
            (BC.LftDead.leDead hd hge)).elim
  | deadShrBorrow hv ht hge hs =>
      subst v
      cases ht
      rename_i α β initial target child
      cases β with
      | none => trivial
      | some β =>
          have hd : BC.LftDead Γ α := by
            exact hw.1
          exact (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp htl.unfoldStep.1)
            (BC.LftDead.leDead hd hge)).elim
  | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs =>
      exact (hchild _ _ (by rw [hv]; rfl)).elim
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
      subst v
      have hd := hs.pkill.constructor_mutLoan_dead rfl htl hh
      rw [BC.LftVar.toFree?_monadLift] at hd
      exact (not_dead_of_live_le hvl.1 hle hd).elim
  | cyclicMutLoan hv hm hs => exact (hcyclic _ _ _ _ _ _ hv).elim

theorem SharedSubtypeVT.box_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {α : Option Lifetime} {promise₀ promise p τ : BC.Value} {child : Value}
    (h : SharedSubtypeVT D Δ Γ (.mutBorrow ℓ α₀ α promise₀ promise child)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ SharedSubtypeGhost D Δ Γ p promise₀ ∧
      SharedSubtypeVT D Δ Γ child τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | mutBorrow hv ht hge hc hs =>
      cases hv
      injection ht with hβ hp hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hp hτ
      exact ⟨hge, hc, hs⟩
  | lit | var | tuple | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr =>
      simp_all only [reduceCtorEq]

theorem SharedSubtypeVT.cmb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {ℓ : LoanId} {β : Lifetime}
    {α : Option Lifetime} {promise₀ promise current₀ current p τ : BC.Value} {child : Value}
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutBorrow ℓ Α_c α promise₀ promise current₀ current child)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ α (some β) ∧ SharedSubtypeGhost D Δ Γ p promise₀ ∧
      SharedSubtypeCore D Δ Γ current₀ τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | cyclicMutBorrow hv ht hge hc hs =>
      cases hv
      injection ht with hβ hp hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hp hτ
      exact ⟨hge, hc, hs⟩
  | lit | var | tuple | mutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr =>
      simp_all only [reduceCtorEq]


private theorem SharedSubtypeVT.crb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {ℓ : LoanId} {β₀ β : Lifetime}
    {α : Option Lifetime} {future₀ future promise p τ : BC.Value} {suffix : List BC.Value}
    {Α : BC.LftSet} {allow : Bool}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ α future₀ future promise suffix).WellFormed D Δ Γ Α allow)
    (h : SharedSubtypeVT D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ α future₀ future promise suffix)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some β₀) (some β) ∧ SharedSubtypeGhostPol D Δ Γ (.pm Γ) p future₀ ∧
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) promise τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | cyclicResBorrow hv ht hge hm hc hs =>
      cases hv
      injection ht with hβ hp hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hp hτ
      exact ⟨hge, hc, .transRule
        ((hw.2.2.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.2.2.2.1.toL) hs⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr =>
      simp_all only [reduceCtorEq]

theorem SharedSubtypeVTP.shrBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {α : Option Lifetime} {initial current τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ (.shrBorrow ℓ α₀ initial α current) (.shrBorrow (some β) τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) initial τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | shrBorrow hv ht hge hs =>
      cases hv
      injection ht with hβ hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hτ
      exact ⟨hge, hs⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResBorrowSkip | resBorrowRight
  | resLoan | cyclicResLoan | activatedResLoan | activatedResLoanSkip | resLoanDeadRight | fnPtr =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.lift_cons_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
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
        SharedSubtypeVT D Δ Γ values[i] ζ ∧ SharedSubtypeMixed D Δ Γ Gb εb ζ targetFields[i]) :
    ∃ ζ, BC.ConstructorRefines D (.cons T c τs initialFields) ζ ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values) ζ ∧
      SharedSubtypeMixed D Δ Γ Gb εb ζ (.cons T c υs targetFields) := by
  obtain ⟨hlenArgs, hc, hlenI, hsI⟩ := hold.cons_fields
  obtain ⟨hlenArgs', hc', hlenNew, hsNew⟩ := hnew.cons_fields
  have hresult (i : Fin values.length) :
      ∃ ζ, BC.ConstructorRefines D initialFields[i.val] ζ ∧
        SharedSubtypeVT D Δ Γ values[i.val] ζ ∧
        SharedSubtypeMixed D Δ Γ Gb εb ζ targetFields[i.val] :=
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {pre : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αv : Option (List (Option Lifetime))} {βs : List (Option Lifetime)}
    {τv υs targetFields : List BC.Value}
    {values : List Value} {initial : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hr : EnvRead Ω pre (.adt T c cons αv τv values))
    (hw : initial.WellFormedL D Δ.toBC) (hicl : initial.Closed)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hbase : SharedSubtypeMixed D Δ Γ Gb εb initial (.adt T (βs.map BC.LftVar.ofOpt) υs))
    (hold : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values) initial)
    (hnew : SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values)
      (.cons T c υs targetFields))
    (hεbp : ∀ Γ_b, εb ≠ .pos Γ_b) :
    ∃ τs initialFields,
      BC.ConstructorRefines D initial (.cons T c τs initialFields) ∧
      SharedSubtypeMixed D Δ Γ Gb εb (.cons T c τs initialFields)
        (.cons T c υs (T_d.fieldTypes c βs υs)) ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αv τv values)
        (.cons T c τs initialFields) := by
  have hh := sharedAdtHead_backM hbase rfl
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.pkill.toShape
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at he
      cases he.1
      obtain ⟨as, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hicl.1
      exact ⟨_, _, BC.ConstructorRefines.fold hT hc,
        hbase.unfold_constructor_of_subtype (hεp := hεbp) hwf.declsWf hT hc hw hicl, hold.adt_constructor hT⟩
  | cons U n ts vs =>
      have he := hbase.pkill.toShape
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at he
      cases he.1
      cases hold.cons_index_eq hwf hr hnew
      exact ⟨_, _, .refl D _, hbase.constructor_target (hεp := hεbp) hwf.declsWf hT hw hicl, hold⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | fnPtr => cases hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Supported constructor information pulls back into the actual intermediate
    initial, including retained and transparent runtime values. The base comparison and the
    bound are `⊢_Gb ≤ˢ` comparisons for some `Gb ⊆ Γ.ghosts`, at a polarity `εb` whose
    comparisons are comparisons of views at `±Γ` (`hgrow`): BC's (`Gb = ∅`, `∘`) or the views'
    (`Gb = Γ.ghosts`, `±Γ`). The views of the value are pulled back at `±Γ` (RC-18, RC-18c). -/
theorem SharedSubtypeVT.constructor_pullback_mixed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {pre : Path}
    {Gb : Finset Lifetime} {εb : Polarity} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω pre v) (hG : Gb ⊆ Γ.ghosts)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : SharedSubtypeMixed D Δ Γ Gb εb initial base)
    (hctor : BC.ConstructorRefines D base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target)
    (hεbp : ∀ Γ_b, εb ≠ .pos Γ_b)
    (hgrow : ∀ {x y : BC.Value}, SharedSubtypeMixed D Δ Γ Gb εb x y →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) x y) :
    ∃ ζ, BC.ConstructorRefines D initial ζ ∧ SharedSubtypeVT D Δ Γ v ζ ∧
      SharedSubtypeMixed D Δ Γ Gb εb ζ target := by
  classical
  by_cases hconditional : ∃ s b child other₀ other, v = .ifThenElse s b child other₀ other
  · obtain ⟨s, b, child, pin, other, rfl⟩ := hconditional
    by_cases hready : SharedSubtypeMixed D Δ Γ Gb εb initial target
    · exact ⟨initial, .refl D initial, hold, hready⟩
    have hD := hwf.declsWf
    have hchanged : target ≠ base := by
      intro he
      subst target
      exact hready hbase
    have hheadB := hctor.head_of_ne hchanged
    have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hbase.pkill.wellFormedL_iff hD).mp hw.toL⟩
    have hlt := (hctor.initial_supportRec hD hwb).1 Γ hlb
    have hheadT :=
      (hctor.sharedSubtypeRec hD hwb).constructor_head hlt hlb hheadB
    exact (hnew.conditional_not_constructorHead rfl hlt hheadT).elim
  by_cases hready : SharedSubtypeMixed D Δ Γ Gb εb initial target
  · exact ⟨initial, .refl D initial, hold, hready⟩
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  have hicl : initial.Closed :=
    SharedSubtypeVTP.closed hD hvw hold
  have hchanged : target ≠ base := by
    intro he
    subst target
    exact hready hbase
  have hheadB := hctor.head_of_ne hchanged
  have hheadI := hbase.pkill.constructor_head hli hlb hheadB
  have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hbase.pkill.wellFormedL_iff hD).mp hw.toL⟩
  have hlt := (hctor.initial_supportRec hD hwb).1 Γ hlb
  have hheadT :=
    (hctor.sharedSubtypeRec hD hwb).constructor_head hlt hlb hheadB
  by_cases hmutI : ∃ α inner, initial = .mutLoan α inner
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hheadI.elim
    | none =>
        have hwi := (BC.Value.WellFormedV.mutLoan_iff.mp hw).1
        have hb := SharedSubtypeMixed.transRule
          (SharedSubtypeMixed.mutLoanRight (α := none) rfl rfl (.refl rfl)) hbase
        have hs := SharedSubtypeVTP.trans hD hvw hold
          (BC.SharedSubtype.mutLoanDeadLeft (α := none) rfl rfl (.empty) (.refl rfl))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf hr hG hwi hli.unfoldStep.2 hlb hbc hb hctor hs hnew
        have hc' : BC.ConstructorRefines D (.mutLoan none inner) (.mutLoan none ζ) := by
          rw [BC.ConstructorRefines]
          exact hc
        exact ⟨_, hc', .mutLoanRight (α := none) rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs),
          .mutLoanDeadLeft (α := none) rfl rfl (.empty) ht⟩
  by_cases hshrI : ∃ α inner, initial = .shrLoan α inner
  · obtain ⟨α, inner, rfl⟩ := hshrI
    obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hicl.1
    have hwi := (BC.Value.WellFormedV.shrLoan_iff.mp hw).1
    have hb := SharedSubtypeMixed.transRule
      (SharedSubtypeMixed.shrLoanRight rfl rfl (.refl rfl)) hbase
    have hs := SharedSubtypeVTP.trans hD hvw hold
      (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf hr hG hwi hli.unfoldStep.2 hlb hbc hb hctor hs hnew
    have hc' : BC.ConstructorRefines D (.shrLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) inner)
        (.shrLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) ζ) := by
      rw [BC.ConstructorRefines]
      exact ⟨rfl, hc⟩
    exact ⟨_, hc', .shrLoanRight rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hactiveL : ∃ α p c β f child, v = .activatedResLoan α p c β f child
  · obtain ⟨α, p, c, β, f, child, rfl⟩ := hactiveL
    have hs := hold.activatedResLoan_constructor hli hheadI hw.toL
    have ht := hnew.activatedResLoan_constructor hlt hheadT (hnew.wellFormed hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) hG
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .activatedResLoanSkip rfl hs, ht⟩
  by_cases hactiveB : ∃ α p β f child, v = .activatedResBorrow α p β f child
  · obtain ⟨α, p, β, f, child, rfl⟩ := hactiveB
    have hs := hold.activatedResBorrow_constructor hli hheadI hw.toL
    have ht := hnew.activatedResBorrow_constructor hlt hheadT (hnew.wellFormed hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hG
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .activatedResBorrowSkip rfl hs, ht⟩
  by_cases hchild : ∃ e child, v.preparationChild = some (e, child)
  · obtain ⟨e, child, hdesc⟩ := hchild
    have hs := hold.constructor_child hdesc hvw hvl hli hheadI
    have ht := hnew.constructor_child hdesc hvw hvl hlt hheadT
    have hsize := Value.preparationChild_size hdesc
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf (hr.append (Value.preparationChild_read hdesc)) hG
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, hs.preparation_parent hdesc, ht⟩
  by_cases hcyclic : ∃ vis ℓ A α future suffix, v = .cyclicMutLoan vis ℓ A α future suffix
  · obtain ⟨vis, ℓ, A, α, future, suffix, rfl⟩ := hcyclic
    have hs := hold.cml_constructor_base_pm rfl hvw hD hli hheadI rfl
    have ht := hnew.cml_constructor_base_pm rfl hvw hD hlt hheadT rfl
    obtain ⟨ζ, hc, hs, ht⟩ :=
      SharedSubtypeMixed.constructor_pullback_pol hD hG hw hicl hli hlb hbc hbase hctor hs ht
        (fun _ h => nomatch h) hεbp hgrow
    exact ⟨ζ, hc, .cyclicMutLoan (β := none) rfl (List.mem_cons_self)
      (.mutLoanDeadLeft rfl rfl (.empty) hs), ht⟩
  by_cases hreservedBase : ∃ σ, v.reservedViewBase = some σ
  · obtain ⟨σ, he⟩ := hreservedBase
    have hs := hold.reserved_constructor_base_pm he hvw hD hli hheadI rfl
    have ht := hnew.reserved_constructor_base_pm he hvw hD hlt hheadT rfl
    obtain ⟨ζ, hc, hζ, ht⟩ :=
      SharedSubtypeMixed.constructor_pullback_pol hD hG hw hicl hli hlb hbc hbase hctor hs ht
        (fun _ h => nomatch h) hεbp hgrow
    exact ⟨ζ, hc, SharedSubtypeVTP.transGhost hD hvw (.reservedViewBase he) hζ, ht⟩
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hheadI.elim
      | none =>
          cases α with
          | none =>
              have hh := BC.Value.WellFormedV.resLoan_iff.mp hw
              have hforward : BC.SharedSubtype D Δ.toBC Γ f (.resLoan none p c none f) :=
                .transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl))
                  (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
                    (hh.1.symm.trans hh.2.1))
              have hback := (BC.InitialLoanPath.resLoan (Γ := Γ) (α := none) (β := none) rfl .empty
                (.refl rfl)).toSharedRec hw.2
              have hs := SharedSubtypeVTP.trans hD hvw hold hback
              obtain ⟨ζ, hc, hv, ht⟩ := constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf hr hG hh.2.2.2.2.1 hli.unfoldStep.2.2.2.2
                hlb hbc (.transRule (.of_bc_le_pol hεbp hforward (BC.Ctx.Le.refl _)) hbase) hctor hs hnew
              have hζ := hc.sharedSubtypeRec (Γ := Γ) hD hh.2.2.2.2.1
              have hcomp := hζ.toCompatRec hD (hv.wellFormed hD hvw)
              have hcf := (hh.1.symm.trans hh.2.1).trans hcomp.symm
              exact ⟨_, hc.resLoan_future,
                .resLoanDeadRight (α := none) (β := none) rfl .empty hh.1 hcf
                  (.mutLoanRight (α := none) rfl (by rw [LLBCA.LftCtx.kill_none]; exact hv)),
                .transRule (.resLoanActivate (α := none) (β := none) rfl rfl .empty hh.1 hcf)
                  (.mutLoanDeadLeft (α := none) rfl rfl .empty ht)⟩
          | some observer =>
              obtain ⟨observer, rfl⟩ := BC.LftVar.free_of_LC_nil hw.1.1
              cases hold with
              | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
              | ifThenElseFalse he ht => cases ht
              | resLoan he hge hle hc hi hm hs =>
                  subst v
                  have hws := (hs.pkill.wellFormedL_iff hD ((hs.pkill.closed_iff hD).mpr hicl)).mpr hw.toL
                  rcases hs.pkill.resLoan_initial_casesRec (observer := observer) hws
                    (BC.LftLiveOptV_free.mp hli.unfoldStep.1) with
                    ⟨hd, hrest⟩ | ⟨hd, hrest⟩
                  · exact ((hd.leDead hle).not_live hvl.2.2.1).elim
                  · exact ((hd.leDead hle).not_live hvl.2.2.1).elim
              | mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
                  subst v
                  obtain ⟨a, p', c', b, f', hp, hrest⟩ :=
                    hs.pkill.resLoan_initial_projection (BC.LftLiveOptV_free.mp hli.unfoldStep.1)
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
              | virtualMutLoanSkip he hi
              | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
                  subst v
                  exact (hchild ⟨_, _, rfl⟩).elim
              | resLoanDeadRight ht hd hc hf hi =>
                  injection ht with h₁
                  rw [BC.LftVar.some_free_eq_monadLift] at h₁
                  subst h₁
                  exact (hd.not_live (BC.LftLiveOptV_free.mp hli.unfoldStep.1)).elim
              | lit he ht => cases ht
              | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
              | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
              | cyclicResBorrow he ht | activatedResBorrow he ht | box he ht | tuple he ht
              | botBot he ht | adt he ht | cons he ht => cases ht
              | fnPtr he ht => cases ht
              | resBorrowRight ht | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht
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
            | virtualMutLoanSkip he hi
            | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
                subst v
                exact (hchild ⟨_, _, rfl⟩).elim
            | mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
                subst v
                exact (((hs.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hli.unfoldStep.2.1)).leDead hle).not_live hvl.1).elim
            | resLoan he hge hle hc hi hm hs =>
                subst v
                exact (((hs.resLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hli.unfoldStep.2.1)).leDead hle).not_live hvl.2.2.1).elim
            | lit he ht => cases ht
            | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
            | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
            | cyclicResBorrow he ht | activatedResLoan he ht | box he ht | tuple he ht
            | botBot he ht | adt he ht | cons he ht => cases ht
            | fnPtr he ht => cases ht
            | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht
          have hproxy : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some β) f p)
              (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) p (some β) f) := by
            exact .transRule (.resBorrowRight (α := none) (β := some β) rfl rfl)
              (.resBorrow (α := none) (α' := a₀) (β := some β) (β' := some β) rfl rfl
                (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
          have hproxyW : (BC.Value.mutBorrow (some β) f p).WellFormedV D Δ.toBC :=
            ⟨⟨hw.1.2.2.1, hw.1.2.2.2, hw.1.2.1⟩, hmutable.wellFormed hD hvw⟩
          obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf hr hG hproxyW
            (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hli.unfoldStep.2.1, hli.unfoldStep.2.2.2, hli.unfoldStep.2.2.1⟩) hlb hbc (.transRule (.of_bc_le_pol hεbp hproxy (BC.Ctx.Le.refl _)) hbase) hctor hmutable hnew
          have hold' := BC.SharedSubtype.transRule (hc.sharedSubtypeRec hD hproxyW) hproxy
          obtain ⟨ζ, hζ, hs, ht⟩ :=
            SharedSubtypeMixed.constructor_pullback_pol hD hG hw hicl hli hlb hbc hbase hctor
              (.of_bc_pm hold') (hgrow ht) (fun _ h => nomatch h) hεbp hgrow
          exact ⟨ζ, hζ, SharedSubtypeVTP.transGhost hD hvw hv hs, ht⟩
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
      obtain ⟨child, rfl⟩ := hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) (initial := i) (base := oldChild) (target := newChild)
          hwf (hr.append (Read.derefBox rfl rfl (.base rfl rfl))) hG
          (BC.Value.WellFormedV.box_iff.mp hw) hli.unfoldStep hlb.unfoldStep hbc hbi hctor
          hold.box_components hnew.box_components
      have hc' : BC.ConstructorRefines D (.box i) (.box ζ) := by
        rw [BC.ConstructorRefines]
        exact hc
      exact ⟨_, hc', .box rfl rfl hs, .box rfl rfl ht⟩
  case h_2 =>
      obtain ⟨rfl, rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := BC.LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, p, i, rfl, hgeI, hpI, hbi⟩ :=
        hbase.mutBorrow_source (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hlb.unfoldStep.1)) hmi hsi hri hrbi
      rcases hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional with
        ⟨ℓ, α₀, α, promise₀, promise, child, rfl⟩ |
        ⟨ℓ, A, α, promise₀, promise, current₀, current, child, rfl⟩ |
        ⟨ℓ, A, β₀, β, future₀, future, promise, suffix, rfl⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.mutBorrow_components
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.mutBorrow_components
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf (hr.append (Read.derefMutBorrow rfl rfl (.base rfl rfl))) hG
            (BC.Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1
            hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hsI hsT
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        exact ⟨_, hc', .mutBorrow rfl rfl hgeS hpS hs, .mutBorrow rfl rfl hgeI hpI ht⟩
      · -- A cyclic borrow is dead, so none of its views has the live lifetime of the base.
        obtain ⟨hgeS, -, -⟩ := hold.cmb_components
        exact absurd ((hvw.2.1.leDead hgeS).leDead hgeI)
          (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hlb.unfoldStep.1))
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.crb_components hD hvw
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.crb_components hD hvw
        obtain ⟨ζ, hc, hs, ht⟩ :=
          SharedSubtypeMixed.constructor_pullback_pol hD hG
            (BC.Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1 hicl.2.2
            hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hsI hsT
            (fun _ h => nomatch h) hεbp hgrow
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        exact ⟨_, hc', .cyclicResBorrow rfl rfl hgeS (List.mem_cons_self) hpS hs,
          .mutBorrow rfl rfl hgeI hpI ht⟩
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := BC.LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, i, rfl, hgeI, hbi⟩ :=
        hbase.shrBorrow_source (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hlb.unfoldStep.1)) hmi hsi hri
      obtain ⟨ℓ, α₀, stored, α, current, rfl⟩ :=
        hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional
      obtain ⟨hgeS, hsI⟩ := hold.shrBorrow_components
      obtain ⟨hgeT, hsT⟩ := hnew.shrBorrow_components
      obtain ⟨ζ, hc, hs, ht⟩ :=
        SharedSubtypeMixed.constructor_pullback_pol hD hG
          (BC.Value.WellFormedV.shrBorrow_iff.mp hw).1 hicl.2 hli.unfoldStep.2 hlb.unfoldStep.2 hbc.2
          hbi hctor hsI hsT (fun _ h => nomatch h) hεbp hgrow
      have hc' : BC.ConstructorRefines D (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        rw [BC.ConstructorRefines]
        exact ⟨rfl, hc⟩
      exact ⟨_, hc', .shrBorrow rfl rfl hgeS hs, .shrBorrow rfl rfl hgeI ht⟩
  case h_4 =>
      have hb := SharedSubtypeMixed.transRule hbase
        (SharedSubtypeMixed.mutLoanDeadLeft (α := none) rfl rfl (.empty) (.refl rfl))
      have ht := SharedSubtypeVTP.trans hD hvw hnew
        (BC.SharedSubtype.mutLoanDeadLeft (α := none) rfl rfl (.empty) (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf hr hG hw hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht)⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨b₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
      have hb := SharedSubtypeMixed.transRule hbase
        (SharedSubtypeMixed.shrLoanLeft rfl rfl (.refl rfl))
      have ht := SharedSubtypeVTP.trans hD hvw hnew
        (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf hr hG hw hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht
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
            SharedSubtypeVT D Δ Γ values[i.val] ζ ∧
            SharedSubtypeMixed D Δ Γ Gb εb ζ targetFields[i.val] := by
        have hiInitial : i.val < initialFields.length := by omega
        have hiBase : i.val < baseFields.length := by omega
        have hiNew : i.val < targetFields.length := by omega
        exact constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf
          (hr.append (Read.fieldTuple rfl (List.getElem?_eq_getElem i.isLt) rfl (.base rfl rfl))) hG
          ((BC.Value.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
          (BC.Values.AllValidLifetimes.getElem hli.unfoldStep i.val hiInitial)
          (BC.Values.AllValidLifetimes.getElem hlb.unfoldStep i.val hiBase)
          (BC.Values.LC_iff.mp hbc _ (List.getElem_mem hiBase))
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
        BC.SharedSubtype.cons_pullback_formM (G := Γ.ghosts) (ε := .pm Γ) hD hw.toL hicl hmi hsi hri
          hbase (.refl rfl) (hgrow hbase) (hεbp := hεbp)
      obtain ⟨cons, αv, τv, values, rfl⟩ :=
        hnew.constructor_source hvw hvl hlt hheadT hnc hncy hna hnb hconditional
      have hold' := SharedSubtypeVTP.transGhost hD hvw hold hnorm
      have hw' := hform.wellFormedV hD hw
      have hli' := (hform.initial_supportRec hD hw).1 Γ hli
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
      obtain ⟨hT, hc, hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec (hεp := hεbp) hD hw'.toL hicl' hlb
      obtain ⟨hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields
      obtain ⟨hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew.cons_fields
      obtain ⟨ζ, hc, hs, ht⟩ :=
        SharedSubtypeVT.lift_cons_pullback hold' hnew hlenτ hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf
            (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))) hG
            ((BC.Value.WellFormedV.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (BC.Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (BC.Values.AllValidLifetimes.getElem hlb.unfoldStep i hiBase)
            (BC.Values.LC_iff.mp hbc.2 _ (List.getElem_mem hiBase))
            (hbi i hiInitial) (hcf i hiNew hiBase) (hsI i hiValue) (hsT i hiValue))
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlenBT, hcf⟩ := hctor
      rename_i βs U n υs targetFields
      obtain ⟨βs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hbc.1
      simp only [BC.map_toFree?_map_ofOpt] at hlenBT hcf
      obtain ⟨cons, αv, τv, values, rfl⟩ :=
        hnew.constructor_source hvw hvl hlt hheadT hnc hncy hna hnb hconditional
      obtain ⟨τs, initialFields, hform, hbase', hold'⟩ :=
        hold.adt_pullback_form hwf hr hw.toL hicl hmi hsi hri hT hc hbase hnew hεbp
      have hw' := hform.wellFormedV hD hw
      have hli' := (hform.initial_supportRec hD hw).1 Γ hli
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
      have hlb' := ((BC.ConstructorRefines.fold hT hc).initial_supportRec hD hwb).1 Γ hlb
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec (hεp := hεbp) hD hw'.toL hicl' hlb'
      obtain ⟨hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields
      obtain ⟨hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew.cons_fields
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew hlenτ hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < (T_d.fieldTypes n βs υs).length := by omega
          exact constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf
            (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))) hG
            ((BC.Value.WellFormedV.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (BC.Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (BC.Values.AllValidLifetimes.getElem hlb'.unfoldStep i hiBase)
            (BC.TypeDecl.fieldTypes_closed_of_wellFormedV hD hT hwb i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) (hsI i hiValue) (hsT i hiValue))
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      obtain ⟨o₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
      cases o₀ with
      | some observer =>
          obtain ⟨a, p, c, b, f, hp, hrest⟩ :=
            hbase.pkill.resLoan_initial_projection (BC.LftLiveOptV_free.mp hlb.unfoldStep.1)
          cases hp with
          | refl he => exact (hri a p c b f he.symm).elim
          | mutLoan he => exact (hmi _ _ he).elim
          | shrLoan he => exact (hsi _ _ he).elim
          | resLoan he => exact (hri _ _ _ _ _ he).elim
      | none =>
          have hb := SharedSubtypeMixed.transRule hbase
            (.of_bc_le_pol hεbp ((BC.InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
              (.refl rfl)).toSharedRec hwb.toL) (BC.Ctx.Le.refl _))
          have htw := hnew.wellFormed hD hvw
          have hback :=
            (BC.InitialLoanPath.resLoan (Γ := Γ) (α := none) (β := none) rfl .empty
              (.refl rfl)).toSharedRec htw
          have hn := SharedSubtypeVTP.trans hD hvw hnew hback
          obtain ⟨ν, hc, hv, ht⟩ :=
            constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow) hwf hr hG hw hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn
          have hh := BC.Value.WellFormedL.resLoan_iff.mp htw
          exact ⟨ν, hc, hv, .transRule
            (.mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old α pnew β fnew
      obtain ⟨r₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
      have hαSize : 0 < sizeOf (BC.LftVar.ofOpt r₀) := by
        cases r₀ with
        | none => simp [BC.LftVar.ofOpt]
        | some a => simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec]; omega
      obtain ⟨β', hβ'⟩ := BC.LftVar.free_of_LC_nil hbc.2.2.1
      subst hβ'
      obtain ⟨a, p, i, rfl, hβ, hf, hb⟩ :=
        hbase.resBorrow_nonloan_source (BC.LftLiveOptV_free.mp hlb.unfoldStep.2.1) hmi hsi hri hrbi
      have hn : SharedSubtypeVT D Δ Γ v (.mutBorrow (some (.free β')) fnew pnew) :=
        SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hvw hvl hold hli hlt hnew
      have hb' : SharedSubtypeMixed D Δ Γ Gb εb (.mutBorrow (some a) p i)
          (.mutBorrow (some (.free β')) fnew old) :=
        .mutBorrow rfl rfl hβ hf hb
      have hc' : BC.ConstructorRefines D (.mutBorrow (some (.free β')) fnew old)
          (.mutBorrow (some (.free β')) fnew pnew) := by
        rw [BC.ConstructorRefines]
        exact ⟨rfl, rfl, hctor⟩
      have hfinal : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some (.free β')) fnew pnew)
          (.resBorrow (r₀ >>= fun x => pure (BC.LftVar.free x)) pnew (some (.free β')) fnew) := by
        exact .transRule (.resBorrowRight (α := none) (β := some β') rfl rfl)
          (.resBorrow (α := none) (α' := r₀) (β := some β') (β' := some β') rfl rfl
            (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
      obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback_mixed (hεbp := hεbp) (hgrow := hgrow)
        (base := .mutBorrow (some (.free β')) fnew old)
        (target := .mutBorrow (some (.free β')) fnew pnew)
        hwf hr hG hw hli
        (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hlb.unfoldStep.2.1, hlb.unfoldStep.2.2.2, hlb.unfoldStep.2.2.1⟩) ⟨hbc.2.2.1, hbc.2.2.2, hbc.2.1⟩ hb' hc' hold hn
      exact ⟨ν, hc, hv, .transRule ht (.of_bc_le_pol hεbp hfinal (BC.Ctx.Le.refl _))⟩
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

/-- `SharedSubtypeVT.constructor_pullback_mixed` for a BC base comparison and bound. -/
theorem SharedSubtypeVT.constructor_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {pre : Path}
    {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω pre v)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.ConstructorRefines D base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.ConstructorRefines D initial ζ ∧ SharedSubtypeVT D Δ Γ v ζ ∧
      BC.SharedSubtype D Δ.toBC Γ ζ target := by
  obtain ⟨ζ, hc, hv, ht⟩ := constructor_pullback_mixed (Gb := ∅) hwf hr (Finset.empty_subset _)
    hw hli hlb hbc (.of_bc hbase) hctor hold hnew (fun _ h => nomatch h)
    (fun h => .of_bc_pm h.toBC_empty)
  exact ⟨ζ, hc, hv, ht.toBC_empty⟩

end BorrowCheck.LLBCA

end
