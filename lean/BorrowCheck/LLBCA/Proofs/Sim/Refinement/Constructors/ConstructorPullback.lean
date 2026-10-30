module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedStructInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SharedConstructorAgreement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialProjectionStable
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.InitialBorrowObservation
public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSpineInversion

@[expose] public section

namespace BorrowCheck.BC

theorem SharedSubtype.exposed_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs υs fields : List Value}
    (h : SharedSubtype D Δ Γ (.adt T (αs.map LftVar.ofOpt) τs) (.cons T c υs fields))
    (hD : D.WellFormed) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hT : D.HasTypeDecl T T_d) :
    SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs []))
      (.cons T c υs fields) := by
  obtain ⟨_, Td, hd, _, rfl, -, hargs, hfields⟩ := h.folded_cons_components hD hw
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
      SharedSubtype D Δ Γ field targetFields[i] → field.WellFormed D Δ →
      ∃ ζ, ConstructorRefines D initialFields[i] ζ ∧
        SharedSubtype D Δ Γ field ζ ∧ SharedSubtype D Δ Γ ζ targetFields[i]) :
    ∃ ζ, ConstructorRefines D (.cons T c τs initialFields) ζ ∧
      SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ (.cons T c υs targetFields) := by
  obtain ⟨sourceFields, ⟨hlen₀, hs₀⟩, ⟨hlen₁, hs₁⟩, hrebuild⟩ :=
    hold.common_cons_fields hD hw hnew
  have hwf := Value.WellFormed.cons_iff.mp
    ((hrebuild sourceFields rfl (fun _ _ => .refl rfl)).wf_fwd hD hw)
  have hresult (i : Fin sourceFields.length) :
      ∃ ζ, ConstructorRefines D initialFields[i.val] ζ ∧
        SharedSubtype D Δ Γ sourceFields[i.val] ζ ∧
        SharedSubtype D Δ Γ ζ targetFields[i.val] :=
    hfields i.val (by omega) (by omega) sourceFields[i.val] (hs₀ i.val i.isLt) (hs₁ i.val i.isLt)
      (hwf.2.2 _ (List.getElem_mem i.isLt))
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
    (hD : D.WellFormed) (hw : initial.WellFormed D Δ)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hbase : SharedSubtype D Δ Γ initial (.cons T c υs oldFields))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields))
    (hwsF : source.WellFormed D Δ) :
    ∃ τs initialFields,
      ConstructorRefines D initial (.cons T c τs initialFields) ∧
      SharedSubtype D Δ Γ (.cons T c τs initialFields) (.cons T c υs oldFields) ∧
      SharedSubtype D Δ Γ source (.cons T c τs initialFields) := by
  have hcl : initial.Closed := Value.WellFormed.closed _ hw
  rcases hbase.cons_source_head hmut hshared with
    ⟨U, as, ts, rfl⟩ | ⟨U, n, ts, vs, rfl⟩ | ⟨α, p, current, β, f, he⟩
  · obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
    obtain ⟨rfl, Td, hd, hone, rfl, _, _⟩ := hbase.folded_cons_components hD hw
    exact ⟨_, _, ConstructorRefines.fold hd (by omega),
      hbase.exposed_fields hD hw hd, hold.select_constructor hD hd hw hnew hwsF⟩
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
    (hex : T_d.ctorExists c = [])
    (hbase : SharedSubtype D Δ Γ initial (.adt T (βs.map LftVar.ofOpt) υs))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.cons T c υs targetFields))
    (hwsF : source.WellFormed D Δ) :
    ∃ τs initialFields,
      ConstructorRefines D initial (.cons T c τs initialFields) ∧
      SharedSubtype D Δ Γ (.cons T c τs initialFields)
        (.cons T c υs (T_d.fieldTypes c βs υs [])) ∧
      SharedSubtype D Δ Γ source (.cons T c τs initialFields) := by
  have hh := LLBCA.sharedAdtHead_back hbase rfl
  have hcl : initial.Closed := Value.WellFormed.closed _ hw
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.toShape
      simp only [Value.shape, Shape.adt.injEq] at he
      cases he.1
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hcl.1
      exact ⟨_, _, ConstructorRefines.fold hT hc,
        hbase.unfold_constructor_of_subtype hD hT hc hex hw,
        hold.select_constructor hD hT hw hnew hwsF⟩
  | cons U n ts vs =>
      have he := hbase.toShape
      simp only [Value.shape, Shape.adt.injEq] at he
      cases he.1
      have hws := hwsF
      cases hold.common_source_cons_index hnew hD hws.toV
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
    (hw : initial.WellFormed D Δ) (hicl : initial.Closed) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : SharedSubtype D Δ Γ initial base) (hctor : ConstructorRefines D base target)
    (hold : SharedSubtype D Δ Γ source initial) (hnew : SharedSubtype D Δ Γ source target)
    (hwsF : source.WellFormed D Δ) :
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
          have hfw := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
          obtain ⟨s, hpath, hs, rebuild⟩ := hold.resLoan_future_lens hD hwsF hw hli
          have hwS := hpath.wellFormed hwsF
          have hsize := hpath.size_le
          have lift {ν : Value} (hc : ConstructorRefines D f ν) (hv : SharedSubtype D Δ Γ s ν) :
              ConstructorRefines D (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none f)
                (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν) ∧
              SharedSubtype D Δ Γ source
                (.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν) ∧
              (Value.resLoan (a₀ >>= fun x => pure (LftVar.free x)) p c none ν).WellFormed D Δ := by
            have hcf := hc.resLoan_future (α := (a₀ >>= fun x => pure (LftVar.free x))) (p := p)
              (c := c)
            exact ⟨hcf, rebuild ν (hc.sharedSubtypeRec hD hfw) hv,
              hcf.wellFormed hD hw⟩
          have hwhole := hctor
          unfold ConstructorRefines at hctor
          split at hctor
          case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
              have hb := (InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).project_observation
                hw hbase hlb trivial
              have hn := hwhole.project_loan_pathRec hD hwbF hlb hpath hwsF (.transRule hs hb) hnew
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole hs hn hwS
              obtain ⟨hcf, hv', hw'⟩ := lift hc hv
              exact ⟨_, hcf, hv', .transRule
                ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toShared hw') ht⟩
          case h_4 =>
              have hb := SubtypeM.transRule hbase (.mutLoanDeadLeft rfl rfl (by decide) .empty
                  (.refl rfl))
              have hn := SubtypeM.transRule hnew (.mutLoanDeadLeft rfl rfl (by decide) .empty (.refl
                  rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn hwsF
              exact ⟨ν, hc, hv, .sharedMutLoanRight rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := SubtypeM.transRule hbase (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
              have hn := SubtypeM.transRule hnew (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn hwsF
              exact ⟨ν, hc, hv, .shrLoanRight rfl rfl ht.of_empty_alpha⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hn := SubtypeM.transRule hnew
                ((InitialLoanPath.resLoan (α := o₀) (β := none) rfl .empty (.refl rfl)).toShared
                  hwtF)
              cases o₀ with
              | none =>
                  have hb := SubtypeM.transRule hbase
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
                      (.refl rfl)).toShared hwbF)
                  obtain ⟨ν, hc, hv, ht⟩ :=
                    constructor_pullback hD hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn hwsF
                  have hh := Value.WellFormed.resLoan_iff.mp hwtF
                  exact ⟨ν, hc, hv, .transRule
                    (.sharedMutLoanRight rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
                    (.resLoanDeadRight rfl rfl (by decide) .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
              | some observer =>
                  rcases hbase.resLoan_initial_cases (β := none) hw (Value.WellFormed.resLoan_iff.mp hwbF).2.2.1
                    (LftLiveOptV_free.mp hlb.unfoldStep.1) hD with
                    ⟨hd, hα, hp, hcurrent, hb⟩ | ⟨hd, hb⟩
                  · have hn' := hctor.project_loan_pathRec hD
                      (Value.WellFormed.resLoan_iff.mp hwbF).2.2.2.2.1 hlb.unfoldStep.2.2.2.2
                      hpath hwsF (.transRule hs hb) hn
                    obtain ⟨ν, hc, hv, ht⟩ :=
                      constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor
                        hs hn' hwS
                    obtain ⟨hcf, hv', hw'⟩ := lift hc hv
                    exact ⟨_, hcf, hv', .sharedResLoan rfl (β := none) (β' := none) rfl rfl hα
                        (.refl rfl) hp hcurrent.of_empty_alpha ht⟩
                  · have hn' := hwhole.project_loan_pathRec hD hwbF hlb
                      hpath hwsF (.transRule hs hb) hnew
                    obtain ⟨ν, hc, hv, ht⟩ :=
                      constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole hs hn'
                        hwS
                    obtain ⟨hcf, hv', hw'⟩ := lift hc hv
                    exact ⟨_, hcf, hv', .transRule
                      ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toShared hw') ht⟩
          case h_10 =>
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
              subst ho
              obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := hbase.resLoan_resBorrow_future (β := none) hD hw hicl.toLCv
                (LftLiveOptV_free.mp hlb.unfoldStep.2.1)
              have hn := hwhole.project_loan_pathRec hD hwbF hlb hpath hwsF (.transRule hs hb) hnew
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hfw hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hb hwhole hs hn hwS
              obtain ⟨hcf, hv', hw'⟩ := lift hc hv
              exact ⟨_, hcf, hv', .transRule
                ((InitialLoanPath.resLoan (β := none) rfl .empty (.refl rfl)).toShared hw') ht⟩
          case h_11 => exact (hchanged hctor).elim
    · cases β with
      | none => exact hhead.elim
      | some β =>
          obtain ⟨β, rfl⟩ := LftVar.free_of_LC_nil hicl.2.2.1
          obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
          have hpw := (Value.WellFormed.resBorrow_iff.mp hw).2.1
          obtain ⟨s, hsource, hs, rebuild⟩ := hold.resBorrow_initial_projectionRec hD hwsF hslc (LftLiveOptV_free.mp hli.unfoldStep.2.1)
          have hwS := Value.borrowCurrent_wellFormed hwsF hsource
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
                constructor_pullback hD hpw hicl.2.1 hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2 hbc.2.2 hb hctor hs hn hwS
              exact ⟨_, hc.resBorrow_current, rebuild ν hv,
                .transRule (.resBorrowActivate rfl rfl (by decide) hα)
                  (.mutBorrow rfl rfl hβ hf
                      ht.of_empty_alpha)⟩
          case h_4 =>
              have hb := SubtypeM.transRule hbase (.mutLoanDeadLeft rfl rfl (by decide) .empty
                  (.refl rfl))
              have hn := SubtypeM.transRule hnew (.mutLoanDeadLeft rfl rfl (by decide) .empty (.refl
                  rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn hwsF
              exact ⟨ν, hc, hv, .sharedMutLoanRight rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
          case h_5 =>
              obtain ⟨rfl, hctor⟩ := hctor
              obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              have hb := SubtypeM.transRule hbase (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
              have hn := SubtypeM.transRule hnew (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
              obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold hn hwsF
              exact ⟨ν, hc, hv, .shrLoanRight rfl rfl ht.of_empty_alpha⟩
          case h_9 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              rename_i old observer promise current new
              obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              cases o₀ with
              | some observer =>
                  obtain ⟨a, p', c', b, f', hp, hrest⟩ :=
                    hbase.resLoan_initial_projection hD (LftLiveOptV_free.mp hlb.unfoldStep.1)
                  cases hp with
                  | refl he => cases he
                  | mutLoan he | shrLoan he | resLoan he => cases he
              | none =>
                  have hb := SubtypeM.transRule hbase
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
                      (.refl rfl)).toShared hwbF)
                  have hn := SubtypeM.transRule hnew
                    ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
                      (.refl rfl)).toShared hwtF)
                  obtain ⟨ν, hc, hv, ht⟩ :=
                    constructor_pullback hD hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn hwsF
                  have hh := Value.WellFormed.resLoan_iff.mp hwtF
                  exact ⟨ν, hc, hv, .transRule
                    (.sharedMutLoanRight rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
                    (.resLoanDeadRight rfl rfl (by decide) .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
          case h_10 =>
              obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
              obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
              subst ho
              obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
              obtain ⟨hα, hβ, hf, hb⟩ := hbase.resBorrow_components (β := some _) (LftLiveOptV_free.mp hlb.unfoldStep.2.1)
              obtain ⟨s', he, hn, rebuild'⟩ := hnew.resBorrow_initial_projectionRec hD hwsF hslc (LftLiveOptV_free.mp hlt.unfoldStep.2.1)
              have heq : s = s' := Option.some.inj (hsource.symm.trans he)
              subst s'
              obtain ⟨ν, hc, hv, ht⟩ :=
                constructor_pullback hD hpw hicl.2.1 hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2.1 hbc.2.1 hb hctor hs hn hwS
              exact ⟨_, hc.resBorrow_current, rebuild ν hv,
                .resBorrow rfl rfl hα hβ ht.of_empty_alpha hf⟩
          case h_11 => exact (hchanged hctor).elim
  by_cases hmutI : ∃ α v, initial = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hhead.elim
    | none =>
        have hwi := (Value.WellFormed.mutLoan_iff.mp hw).1
        have hb := SubtypeM.transRule
          (SubtypeM.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl)) hbase
        have hs := SubtypeM.transRule hold
          (SubtypeM.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback hD hwi hicl.2 hli.unfoldStep.2 hlb hbc hb hctor hs hnew hwsF
        have hc' : ConstructorRefines D (.mutLoan none inner) (.mutLoan none ζ) := by
          rw [ConstructorRefines]
          exact hc
        exact ⟨_, hc', .sharedMutLoanRight rfl (α := none) rfl rfl (hs.mono (Ctx.Le.kill_self Γ
            none)),
          .mutLoanDeadLeft (α := none) rfl rfl (by decide) (.empty) ht⟩
  by_cases hshrI : ∃ α v, initial = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrI
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
    have hwi := (Value.WellFormed.shrLoan_iff.mp hw).1
    have hb := SubtypeM.transRule
      (SubtypeM.shrLoanRight rfl rfl (.refl rfl)) hbase
    have hs := SubtypeM.transRule hold
      (SubtypeM.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hwi hicl.2 hli.unfoldStep.2 hlb hbc hb hctor hs hnew hwsF
    have hc' : ConstructorRefines D (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) inner)
        (.shrLoan (a₀ >>= fun x => pure (LftVar.free x)) ζ) := by
      rw [ConstructorRefines]
      exact ⟨rfl, hc⟩
    exact ⟨_, hc', .shrLoanRight rfl rfl hs.of_empty_alpha, .sharedShrLoanLeft rfl rfl rfl ht⟩
  by_cases hmutS : ∃ α v, source = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutS
    have hwI := (Value.WellFormed.mutLoan_iff.mp hwsF).1
    have hd := hold.constructor_mutLoan_dead rfl hli hhead
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hscl.1
    rw [LftVar.toFree?_monadLift] at hd
    have hs := SubtypeM.transRule
      (SubtypeM.sharedMutLoanRight rfl rfl rfl (.refl rfl)) hold
    have ht := SubtypeM.transRule
      (SubtypeM.sharedMutLoanRight rfl rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hw hicl hli hlb hbc hbase hctor hs ht hwI
    exact ⟨ζ, hc, .mutLoanDeadLeft rfl rfl (by decide) hd hs, ht⟩
  by_cases hshrS : ∃ α v, source = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrS
    have hwI := (Value.WellFormed.shrLoan_iff.mp hwsF).1
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hscl.1
    have hs := SubtypeM.transRule
      (SubtypeM.shrLoanRight rfl rfl (.refl rfl)) hold
    have ht := SubtypeM.transRule
      (SubtypeM.shrLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hw hicl hli hlb hbc hbase hctor hs ht hwI
    exact ⟨ζ, hc, .sharedShrLoanLeft rfl rfl rfl hs, ht⟩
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
      cases Value.box.inj (heS.symm.trans heT)
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback (source := s) (initial := i) (base := oldChild) (target := newChild)
          hD (Value.WellFormed.box_iff.mp hw) hicl
          hli.unfoldStep hlb.unfoldStep hbc hbi hctor hsi hst
          (Value.WellFormed.box_iff.mp (hsnorm.wf_fwd hD hwsF))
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
      obtain ⟨b, q, s, heS, hsnorm, hgeS, hpS, hsi⟩ := hold.mutBorrow_source_view hwsF (LftLiveOptV_free.mp hli.unfoldStep.1)
      obtain ⟨b', q', s', heT, _, hgeT, hpT, hst⟩ := hnew.mutBorrow_source_view hwsF (LftLiveOptV_free.mp hlt.unfoldStep.1)
      obtain ⟨heβ, rfl, rfl⟩ := Value.mutBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 hicl.2.2
          hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hsi hst
          (Value.WellFormed.mutBorrow_iff.mp (hsnorm.wf_fwd hD hwsF)).2.2.1
      have hc' : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      exact ⟨_, hc', .transRule hsnorm
          (.mutBorrow rfl rfl hgeS hpS
              hs.of_empty_alpha),
        .mutBorrow rfl rfl hgeI hpI ht.of_empty_alpha⟩
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, i, rfl, hgeI, hbi⟩ :=
        hbase.shrBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hmi hsi hri
      obtain ⟨b, s, heS, hsnorm, hgeS, hsi⟩ := hold.shrBorrow_source_view hwsF (LftLiveOptV_free.mp hli.unfoldStep.1)
      obtain ⟨b', s', heT, _, hgeT, hst⟩ := hnew.shrBorrow_source_view hwsF (LftLiveOptV_free.mp hlt.unfoldStep.1)
      obtain ⟨heβ, rfl⟩ := Value.shrBorrow.inj (heS.symm.trans heT)
      cases Option.some.inj heβ
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD (Value.WellFormed.shrBorrow_iff.mp hw).1 hicl.2
          hli.unfoldStep.2 hlb.unfoldStep.2 hbc.2 hbi hctor hsi hst
          (Value.WellFormed.shrBorrow_iff.mp (hsnorm.wf_fwd hD hwsF)).1
      have hc' : ConstructorRefines D (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, hc⟩
      exact ⟨_, hc', .transRule hsnorm (.shrBorrow rfl rfl hgeS hs),
        .shrBorrow rfl rfl hgeI ht⟩
  case h_4 =>
      have hb := SubtypeM.transRule hbase
        (SubtypeM.mutLoanDeadLeft rfl rfl (by decide) .empty (.refl rfl))
      have ht := SubtypeM.transRule hnew
        (SubtypeM.mutLoanDeadLeft rfl rfl (by decide) (.empty) (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht hwsF
      exact ⟨ζ, hc, hs, .sharedMutLoanRight rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨b₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      have hb := SubtypeM.transRule hbase
        (SubtypeM.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
      have ht := SubtypeM.transRule hnew
        (SubtypeM.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hw hicl hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht hwsF
      exact ⟨ζ, hc, hs, .shrLoanRight rfl rfl ht.of_empty_alpha⟩
  case h_6 =>
      obtain ⟨hlenBT, hcf⟩ := hctor
      rename_i baseFields targetFields
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi hri
      obtain ⟨sourceFields, heS, hsnorm, hsi⟩ := hold.tuple_source_view hwsF
      obtain ⟨sourceFields', heT, _, hst⟩ := hnew.tuple_source_view hwsF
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
          (values_closed_mem hicl _ (List.getElem_mem hiInitial))
          (Values.AllValidLifetimes.getElem hli.unfoldStep i.val hiInitial)
          (Values.AllValidLifetimes.getElem hlb.unfoldStep i.val hiBase)
          (Values.LC_iff.mp hbc _ (List.getElem_mem hiBase))
          (hbi i.val hiInitial) (hcf i.val hiNew hiBase)
          (hsi.get hiSource hiInitial) (hst.get hiSource hiNew)
          (Value.WellFormed.tuple_iff.mp (hsnorm.wf_fwd hD hwsF) _ (List.getElem_mem hiSource))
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
        hbase.cons_pullback_form hD hw hmi hsi hri hold hnew hwsF
      have hw' := hform.wellFormed hD hw
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
      have hli' := (hform.initial_supportRec hD hw.toV).1 Γ hli
      obtain ⟨hT, hc, hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hD hwsF hnew hlenτ hheader (by
          intro i hiInitial hiNew field hs ht hwfield
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback hD
            ((Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (values_closed_mem hicl'.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (Values.AllValidLifetimes.getElem hlb.unfoldStep i hiBase)
            (Values.LC_iff.mp hbc.2 _ (List.getElem_mem hiBase))
            (hbi i hiInitial) (hcf i hiNew hiBase) hs ht hwfield)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, γs, hlenBT, hcf⟩ := hctor
      rename_i βs U n υs targetFields
      obtain ⟨βs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hbc.1
      simp only [map_toFree?_map_ofOpt] at hlenBT hcf
      have hex : T_d.ctorExists n = [] :=
        SharedSubtype.select_constructor_exists_nil hT (.transRule hold hbase) hnew hwsF
      have hγ : T_d.fieldTypes n βs υs γs = T_d.fieldTypes n βs υs [] := by
        rw [TypeDecl.fieldTypes_of_ctorExists_nil hex, TypeDecl.fieldTypes_of_ctorExists_nil hex]
      have hlenBT' : (T_d.fieldTypes n βs υs []).length = targetFields.length := hγ ▸ hlenBT
      have hcf' : ∀ i (hi : i < targetFields.length)
          (hi' : i < (T_d.fieldTypes n βs υs []).length),
          ConstructorRefines D (T_d.fieldTypes n βs υs [])[i] targetFields[i] := by
        intro i hi hi'
        have hγi : i < (T_d.fieldTypes n βs υs γs).length := by rw [hγ]; exact hi'
        rw [← List.getElem_of_eq hγ hγi]
        exact hcf i hi hγi
      clear hlenBT hcf
      obtain ⟨τs, initialFields, hform, hbase', hold'⟩ :=
        hbase.adt_pullback_form hD hw hmi hsi hri hT hc hex hold hnew hwsF
      have hw' := hform.wellFormed hD hw
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
      have hli' := (hform.initial_supportRec hD hw.toV).1 Γ hli
      have hlb' := ((ConstructorRefines.fold (γs := []) hT hc).initial_supportRec hD hwb).1 Γ hlb
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb'
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hD hwsF hnew hlenτ hheader (by
          intro i hiInitial hiNew field hs ht hwfield
          have hiBase : i < (T_d.fieldTypes n βs υs []).length := by omega
          exact constructor_pullback hD
            ((Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (values_closed_mem hicl'.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (Values.AllValidLifetimes.getElem hlb'.unfoldStep i hiBase)
            (TypeDecl.fieldTypes_closed_of_wellFormedV hD hT hwb i hiBase)
            (hbi i hiInitial) (hcf' i hiNew hiBase) hs ht hwfield)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      obtain ⟨o₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      cases o₀ with
      | some observer =>
          obtain ⟨a, p, c, b, f, hp, hrest⟩ :=
            hbase.resLoan_initial_projection hD (LftLiveOptV_free.mp hlb.unfoldStep.1)
          cases hp with
          | refl he => exact (hri a p c b f he.symm).elim
          | mutLoan he => exact (hmi _ _ he).elim
          | shrLoan he => exact (hsi _ _ he).elim
          | resLoan he => exact (hri _ _ _ _ _ he).elim
      | none =>
          have hb := SubtypeM.transRule hbase
            ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
              (.refl rfl)).toShared hwbF)
          have hn := SubtypeM.transRule hnew
            ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
              (.refl rfl)).toShared hwtF)
          obtain ⟨ν, hc, hv, ht⟩ :=
            constructor_pullback hD hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn hwsF
          have hh := Value.WellFormed.resLoan_iff.mp hwtF
          exact ⟨ν, hc, hv, .transRule
            (.sharedMutLoanRight rfl rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight rfl rfl (by decide) .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := LftVar.free_of_LC_nil hbc.2.2.1
      subst ho
      obtain ⟨r₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
      obtain ⟨a, p, i, rfl, hβ, hf, hb⟩ :=
        hbase.resBorrow_nonloan_source (LftLiveOptV_free.mp hlb.unfoldStep.2.1) hmi hsi hri hrbi
      have hold' : BC.SharedSubtype _ _ _ _ _ := SubtypeM.transRule hold (.resBorrowRight (α :=
          none) (β := some a) rfl rfl)
      obtain ⟨s, he, hs, rebuild⟩ := hold'.resBorrow_initial_projectionRec hD hwsF hslc (LftLiveOptV_free.mp hli.unfoldStep.1)
      have hwS := Value.borrowCurrent_wellFormed hwsF he
      obtain ⟨s', he', hn, rebuild'⟩ := hnew.resBorrow_initial_projectionRec hD hwsF hslc (LftLiveOptV_free.mp hlt.unfoldStep.2.1)
      have heq : s = s' := Option.some.inj (he.symm.trans he')
      subst s'
      obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hD
        (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 hicl.2.2 hli.unfoldStep.2.2 hlb.unfoldStep.2.2.1 hbc.2.1 hb hctor hs hn hwS
      have hcf : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ν) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      refine ⟨_, hcf, .transRule (rebuild ν hv) (.resBorrowActivate (α := none) (β := some a) rfl
          rfl (by decide) .empty), ?_⟩
      apply SubtypeM.transRule (.mutBorrow rfl rfl hβ hf ht.of_empty_alpha)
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

end
