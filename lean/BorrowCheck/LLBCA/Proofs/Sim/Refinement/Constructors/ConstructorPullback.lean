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

namespace BorrowCheck.LLBCA

/-- A physical conditional has no constructor-sensitive shared view with valid
    lifetimes: its views are conditional types, bottoms, ended borrows, and loan
    or reserved wrappers around such views. -/
theorem SharedSubtypeVT.conditional_not_constructorHead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) :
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
  | @mutLoanRight _ _ _ _ α _ ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases α with
      | none => exact ih he hl.unfoldStep.2 hh
      | some α => simp [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | shrLoanRight ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      exact ih he hl.unfoldStep.2 hh
  | @resLoanDeadRight _ _ _ _ _ _ _ α β ht hd hpc hcf hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases β with
      | none => exact ih he (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh
      | some β => simp [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | @resBorrowRight _ _ _ _ _ _ α β ht hi ih =>
      intro s b child pin other he hl hh
      subst ht
      cases β with
      | none => simp [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | some β =>
          exact ih he (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩)
            (by simp [BC.Value.ConstructorHead, BC.Value.ObservationHead])
  | existsSubsume hρ hs hb ih =>
      intro s b child pin other he hl hh
      -- TODO(exadt-w3): SharedSubtype-Exists-Subsume: the intermediate type `τ₁`
      -- is only related to the constructor-sensitive target by extended subtyping, so the
      -- induction hypothesis (which needs `τ₁` to be a valid constructor-sensitive head)
      -- does not apply; needs "an extended subtype of a constructor-sensitive head in a
      -- live shared mode is one, or a dead loan" (as in `constructor_child`).
      sorry
  | lower hm' hle hs ih =>
      intro s b child pin other he hl hh
      exact ih he hl hh
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | mutLoanExists hv | virtualMutLoan hv | virtualMutLoanExists hv
  | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv
  | box hv | tuple hv
  | botBot hv | botEnter hv | shrLoanLeft hv | adt hv | adtView hv | cons hv | symbolicElim hv
  | symbolicSubtype hv | fnPtr hv | ghost hv =>
      intro s b child pin other he
      rw [hv] at he
      cases he

/-- A reserved borrow seen through extended subtyping in a live shared mode as an
    observation head with valid lifetimes has a dead first lifetime. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.constructor_resBorrow_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m) {α β : Option Lifetime} {p f σ : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resBorrow α p β f) σ)
    (hl : σ.AllValidLifetimes Γ) (hh : σ.ObservationHead) : BC.LftDead Γ α := by
  -- TODO(exadt-w3): extended counterpart of `BC.SharedSubtype.constructor_resBorrow_dead`:
  -- induction on extended subtyping; the only rule leaving a reserved borrow for an
  -- observation head is ExtSubtype-ReservedBorrow-Activate (dead first lifetime); the
  -- `-Exists` reserved-borrow rule keeps a reserved-borrow head.
  sorry

theorem SharedSubtypeVT.constructor_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {Α : BC.LftSet} {allow : Bool} {v : Value} {τ : BC.Value}
    (hm : ExtModeLive Γ m)
    (hw : v.WellFormed D Δ Γ Α allow)
    (hvl : v.AllValidLifetimes Γ) (htl : τ.AllValidLifetimes Γ) (hh : τ.ConstructorHead)
    (hchild : ∀ e child, v.preparationChild ≠ some (e, child))
    (hcyclic : ∀ vis ℓ A α future suffix, v ≠ .cyclicMutLoan vis ℓ A α future suffix)
    (hactivatedLoan : ∀ α p c β f child {ηr₁}, v ≠ .activatedResLoan α p c β f child ηr₁)
    (hactivatedBorrow : ∀ α p β f child, v ≠ .activatedResBorrow α p β f child)
    (hconditional : ¬ ∃ s b child other₀ other, v = .ifThenElse s b child other₀ other)
    (hghost : ∀ child ηs, v ≠ .ghost child ηs)
    (h : SharedSubtypeVT D Δ Γ m v τ) :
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
    | .cons T c _ _ => ∃ cons αs τs fields ηs, v = .adt T c cons αs τs fields ηs
    | _ => True := by
  induction h with
  | lit hv ht | symbolicElim hv ht | symbolicSubtype hv ht
  | ifThenElseTrue hv ht | ifThenElseFalse hv ht => cases ht; trivial
  | fnPtr hv ht => cases ht; trivial
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`. Needs the statement generalised to a view followed by a BC chain
         (modes decreasing outwards through the SharedSubtype-Lower nodes) and the head
         inversion of that chain at the heads of `τ`, with mode liveness (`ExtModeLive`: in a
         dead mode a view may drop a live mutable loan). -/
      sorry
  | var hv ht hx | adt hv ht hd hα hlenτ hc hi hη hf hlen hs
  | adtView hv ht hρ hd hα hlenτ hc hi hf hlen hs
  | fakeMutLoan hv ht hle hs | fakeMutLoanExists hv ht hρ hle hs | shrLoan hv ht hs
  | botBot hv ht hc
  | bot ht hc | mutLoanRight ht hs
  | shrLoanRight ht hs =>
      cases ht
      trivial
  | tuple hv ht hlen hs => cases ht; exact ⟨_, hv⟩
  | box hv ht hs => cases ht; exact ⟨_, hv⟩
  | cons hv ht hlenτ hc hlen hs => cases ht; exact ⟨_, _, _, _, _, hv⟩
  | mutBorrow hv ht hge hc hs ih =>
      clear ih
      cases ht
      rename_i ℓ α₀ α β promise₀ promise promise' target child
      cases β with
      | none => trivial
      | some β => exact .inl ⟨ℓ, α₀, α, promise₀, promise, child, hv⟩
  | mutBorrowExists hv ht hρ hgeγ hge hc hs hb ih =>
      clear ih
      cases ht
      rename_i ρ ℓ α₀ α γ β promise₀ promise promise'' child' promise' target child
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
  | cyclicMutBorrowExists hv ht hρ hge hc hs =>
      cases ht
      rename_i ρ ℓ A α β promise₀ promise current₀ current promise' target child
      cases β with
      | none => trivial
      | some β =>
          exact .inr (.inl ⟨ℓ, A, α, promise₀, promise, current₀, current, child, hv⟩)
  | cyclicResBorrow hv ht hge hmem hc hs =>
      cases ht
      rename_i future₀ future future' promise current' view suffix ℓ A β₀ β β'
      cases β' with
      | none => trivial
      | some β' => exact .inr (.inr ⟨ℓ, A, β₀, β, future₀, future, promise, suffix, hv⟩)
  | cyclicResBorrowExists hv ht hρ hge hmem hc hs =>
      cases ht
      rename_i ρ future₀ future future' promise current' view suffix ℓ A β₀ β β'
      cases β' with
      | none => trivial
      | some β' => exact .inr (.inr ⟨ℓ, A, β₀, β, future₀, future, promise, suffix, hv⟩)
  | resLoan hv ha hb hp hc hmem hs =>
      subst hv
      have hd := BC.ExtSubtype.constructor_resLoan_dead hm hs htl hh
      exact ((BC.LftDead.leDead hd hb).not_live hvl.2.2.1).elim
  | resLoanExists hv hρ _ ha hb hp hc hmem hs =>
      subst hv
      have hd := BC.ExtSubtype.constructor_resLoan_dead hm hs htl hh
      exact (hm.2 _ hρ (BC.LftDead.leDead hd hb)).elim
  | @resBorrow _ _ _ τ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv ha hb hmem hc hs =>
      subst hv
      cases τ with
      | symbolic | ifThenElse => trivial
      | box | tuple | cons =>
          have hd := BC.ExtSubtype.constructor_resBorrow_dead hm hs htl trivial
          exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | mutBorrow α p c =>
          cases α with
          | none => trivial
          | some =>
              have hd := BC.ExtSubtype.constructor_resBorrow_dead hm hs htl trivial
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | shrBorrow α c =>
          cases α with
          | none => trivial
          | some =>
              have hd := BC.ExtSubtype.constructor_resBorrow_dead hm hs htl trivial
              exact ((BC.LftDead.leDead hd ha).not_live hvl.1).elim
      | lit | var | mutLoan | shrLoan | resLoan | resBorrow | adt | bot | fnPtr => trivial
  | @resBorrowExists _ _ _ _ τ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hρ ha hb hmem hc hs =>
      subst hv
      cases τ with
      | symbolic | ifThenElse => trivial
      | box | tuple | cons =>
          have hd := BC.ExtSubtype.constructor_resBorrow_dead hm hs htl trivial
          exact (hm.2 _ hρ (BC.LftDead.leDead hd ha)).elim
      | mutBorrow α p c =>
          cases α with
          | none => trivial
          | some =>
              have hd := BC.ExtSubtype.constructor_resBorrow_dead hm hs htl trivial
              exact (hm.2 _ hρ (BC.LftDead.leDead hd ha)).elim
      | shrBorrow α c =>
          cases α with
          | none => trivial
          | some =>
              have hd := BC.ExtSubtype.constructor_resBorrow_dead hm hs htl trivial
              exact (hm.2 _ hρ (BC.LftDead.leDead hd ha)).elim
      | lit | var | mutLoan | shrLoan | resLoan | resBorrow | adt | bot | fnPtr => trivial
  | cyclicResLoan hv hb hmem hs =>
      subst hv
      have hd := BC.ExtSubtype.constructor_mutLoan_dead hm hs htl hh
      exact ((BC.LftDead.leDead hd hb).not_live hvl.1).elim
  | cyclicResLoanExists hv hρ hb hmem hs =>
      subst hv
      have hd := BC.ExtSubtype.constructor_mutLoan_dead hm hs htl hh
      exact (hm.2 _ hρ (BC.LftDead.leDead hd hb)).elim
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
      subst hv
      cases ht
      rename_i α β promise₀ promise current₀ current promise' target ηs
      cases β with
      | none => trivial
      | some β =>
          have hd : BC.LftDead _ α := hw.2.1
          exact (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp htl.unfoldStep.1)
            (BC.LftDead.leDead hd hge)).elim
  | deadMutBorrowExists hv ht hρ hge hc hs =>
      subst hv
      cases ht
      rename_i ρ α β promise₀ promise current₀ current promise' target ηs
      cases β with
      | none => trivial
      | some β =>
          have hd : BC.LftDead _ α := hw.2.1
          exact (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp htl.unfoldStep.1)
            (BC.LftDead.leDead hd hge)).elim
  | deadShrBorrow hv ht hge hs =>
      subst hv
      cases ht
      rename_i α β initial target child
      cases β with
      | none => trivial
      | some β =>
          have hd : BC.LftDead _ α := hw.2.1
          exact (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp htl.unfoldStep.1)
            (BC.LftDead.leDead hd hge)).elim
  | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs =>
      exact (hchild _ _ (by rw [hv]; rfl)).elim
  | mutLoan hv hle hmem hs | virtualMutLoan hv hle hmem hs =>
      subst hv
      have hd := BC.ExtSubtype.constructor_mutLoan_dead hm hs htl hh
      exact (not_dead_of_live_le hvl.1 hle hd).elim
  | mutLoanExists hv hρ hle hmem hs | virtualMutLoanExists hv hρ hle hmem hs =>
      subst hv
      have hd := BC.ExtSubtype.constructor_mutLoan_dead hm hs htl hh
      exact (hm.2 _ hρ (BC.LftDead.leDead hd hle)).elim
  | cyclicMutLoan hv hmem hs => exact (hcyclic _ _ _ _ _ _ hv).elim
  | ghost hv hs => exact (hghost _ _ hv).elim
  | @lower _ _ _ τ _ _ hρ hle _ ih =>
      have hmρ : ExtModeLive _ (.sharedExists _) :=
        ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hm.2 _ hρ (hd.leDead hle)⟩
      have H := ih hmρ hw hvl htl hh hchild hcyclic hactivatedLoan hactivatedBorrow hconditional
        hghost
      -- The conclusion mentions the derivation only through the `match`: reduce it on `τ`.
      cases τ with
      | mutBorrow α p c =>
          cases α with
          | none => trivial
          | some => exact H
      | shrBorrow α c =>
          cases α with
          | none => trivial
          | some => exact H
      | box | tuple | cons => exact H
      | lit | var | mutLoan | shrLoan | resBorrow | resLoan | adt | bot | fnPtr | symbolic
      | ifThenElse => trivial

theorem SharedSubtypeVT.box_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m (.box v) (.box τ)) :
    SharedSubtypeVT D Δ Γ m v τ := by
  generalize hv₀ : Value.box v = w at h
  generalize ht₀ : BC.Value.box τ = σ at h
  induction h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | box hv ht hs =>
      subst hv₀ ht₀
      cases hv
      cases ht
      exact hs
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a box type. Needs the statement generalised to a view
         followed by a BC chain (modes decreasing outwards through the SharedSubtype-Lower
         nodes) and the box head inversion of that chain (as
         `ExtSubtype.mutBorrow_target_chain`), with mode liveness (`ExtModeLive`). -/
      sorry
  | lit | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
  | deadMutBorrow | deadMutBorrowExists
  | shrBorrow | deadShrBorrow | mutLoan | mutLoanExists | virtualMutLoan | virtualMutLoanExists
  | cyclicMutLoan | fakeMutLoan | fakeMutLoanExists | virtualMutLoanSkip | fakeMutLoanSkip
  | shrLoan | botBot | botEnter
  | adt | adtView | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | resBorrowExists | cyclicResBorrow | cyclicResBorrowExists | activatedResBorrow
  | activatedResBorrowSkip | resBorrowRight
  | resLoan | resLoanExists | cyclicResLoan | cyclicResLoanExists | activatedResLoan
  | activatedResLoanSkip | resLoanDeadRight | fnPtr | ghost =>
      simp_all only [reduceCtorEq]
  | lower hρ hle _ ih => exact .lower hρ hle (ih hv₀ ht₀)

theorem SharedSubtypeVT.mutBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {ℓ : LoanId}
    {α₀ β : Lifetime}
    {α : Option Lifetime} {promise₀ promise p τ : BC.Value} {child : Value}
    (hm : m.IsShared)
    (h : SharedSubtypeVT D Δ Γ m (.mutBorrow ℓ α₀ α promise₀ promise child)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict p promise₀ ∧
      SharedSubtypeVT D Δ Γ .sharedStrict child τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | mutBorrow hv ht hge hc hs =>
      cases hv
      injection ht with hβ hp hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hp hτ
      rw [hm.strict_eq] at hc hs
      exact ⟨hge, hc, hs⟩
  | mutBorrowExists hv ht hρ hgeγ hge hc hs hb =>
      -- TODO(exadt-w3): SharedSubtype-MutableBorrow-Exists: the child is viewed in
      -- `cross(Γ, m, γ)` at an intermediate `τ''_c`, related to the target only by the
      -- extended step `&γ mut τ''_c ≤ &β mut τ'_c` in `m`; needs the inversion of that
      -- step (promise `τ'_p ≤ τ''_p ≤ τ_p_0`, child in `shared-strict`) and the
      -- composition of the child view with it.
      sorry
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a mutable or reserved borrow type. Needs the statement
         generalised to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the head inversion of that chain
         (`ExtSubtype.mutBorrow_target_chain`), with mode liveness (`ExtModeLive`); at a mutable
         borrow the content steps are in `cross(Γ, m, β^?)` (pre-existing open configuration
         `ρ ≤ γ`, `β ≤ γ`, `β ∦ ρ`). -/
      sorry
  | lit | var | tuple | cyclicMutBorrow | cyclicMutBorrowExists | deadMutBorrow
  | deadMutBorrowExists
  | shrBorrow | deadShrBorrow | mutLoan | mutLoanExists | virtualMutLoan | virtualMutLoanExists
  | cyclicMutLoan | fakeMutLoan | fakeMutLoanExists | virtualMutLoanSkip | fakeMutLoanSkip
  | shrLoan | box | botBot | botEnter
  | adt | adtView | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | resBorrowExists | cyclicResBorrow | cyclicResBorrowExists | activatedResBorrow
  | activatedResBorrowSkip | resBorrowRight
  | resLoan | resLoanExists | cyclicResLoan | cyclicResLoanExists | activatedResLoan
  | activatedResLoanSkip | resLoanDeadRight | fnPtr | ghost =>
      simp_all only [reduceCtorEq]
  | lower hρ hle hs =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: needs the lemma recursively for the inner view in `shared-exists(ρ)` (same value and type), which this `cases`-based inversion cannot do.
      sorry

private theorem SharedSubtypeVT.crb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {ℓ : LoanId}
    {β₀ β : Lifetime}
    {α : Option Lifetime} {future₀ future promise p τ : BC.Value} {suffix : List BC.Value}
    {Α : BC.LftSet} {allow : Bool} (hm : m.IsShared)
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ α future₀ future promise suffix).WellFormed D Δ Γ Α allow)
    (h : SharedSubtypeVT D Δ Γ m (.cyclicResBorrow ℓ Α_c β₀ α future₀ future promise suffix)
      (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some β₀) (some β) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict p future₀ ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict promise τ := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | cyclicResBorrow hv ht hge hmem hc hs =>
      cases hv
      injection ht with hβ hp hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hp hτ
      rw [hm.strict_eq] at hc hs
      exact ⟨hge, hc, BC.ExtSubtype.trans_ext
        (BC.ExtSubtype.shared_change_alpha BC.ExtSubtypeMode.isShared_sharedStrict
          (BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict
            (hw.2.2.2.2.1.mem_subtype hmem)) ∅) hs⟩
  | cyclicResBorrowExists hv ht hρ hge hmem hc hs =>
      -- TODO(exadt-w3): SharedSubtype-CyclicReservedBorrow-Exists: the stored view is
      -- related to the target only by the extended step
      -- `&β₀ mut (τ_f,0, τ_view) ≤ &β mut (τ'_f, τ'_c)` in `m`; needs its inversion
      -- (promise `τ'_f ≤ τ_f,0` and child `τ_view ≤ τ'_c` in `shared-strict`).
      sorry
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a mutable or reserved borrow type. Needs the statement
         generalised to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the head inversion of that chain
         (`ExtSubtype.mutBorrow_target_chain`), with mode liveness (`ExtModeLive`); at a mutable
         borrow the content steps are in `cross(Γ, m, β^?)` (pre-existing open configuration
         `ρ ≤ γ`, `β ≤ γ`, `β ∦ ρ`). -/
      sorry
  | lit | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
  | deadMutBorrow | deadMutBorrowExists
  | shrBorrow | deadShrBorrow | mutLoan | mutLoanExists | virtualMutLoan | virtualMutLoanExists
  | cyclicMutLoan | fakeMutLoan | fakeMutLoanExists | virtualMutLoanSkip | fakeMutLoanSkip
  | shrLoan | box | botBot | botEnter
  | adt | adtView | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | resBorrowExists | activatedResBorrow
  | activatedResBorrowSkip | resBorrowRight
  | resLoan | resLoanExists | cyclicResLoan | cyclicResLoanExists | activatedResLoan
  | activatedResLoanSkip | resLoanDeadRight | fnPtr | ghost =>
      simp_all only [reduceCtorEq]
  | lower hρ hle hs =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: needs the lemma recursively for the inner view in `shared-exists(ρ)` (same value and type), which this `cases`-based inversion cannot do.
      sorry

theorem SharedSubtypeVT.shrBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {ℓ : LoanId}
    {α₀ β : Lifetime}
    {α : Option Lifetime} {initial current τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m (.shrBorrow ℓ α₀ initial α current) (.shrBorrow (some β) τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow (some α₀) initial)
        (.shrBorrow (some β) τ) := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | shrBorrow hv ht hge hs =>
      cases hv
      injection ht with hβ hτ
      rw [BC.LftVar.some_free_eq_monadLift] at hβ
      subst hβ hτ
      exact ⟨hge, hs⟩
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a shared borrow type. Needs the statement generalised to a
         view followed by a BC chain (modes decreasing outwards through the SharedSubtype-Lower
         nodes) and the head inversion of that chain (`ExtSubtype.shrBorrow_target_chain`), with
         mode liveness (`ExtModeLive`). -/
      sorry
  | lit | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
  | deadMutBorrow | deadMutBorrowExists
  | deadShrBorrow | mutLoan | mutLoanExists | virtualMutLoan | virtualMutLoanExists
  | cyclicMutLoan | fakeMutLoan | fakeMutLoanExists | virtualMutLoanSkip | fakeMutLoanSkip
  | shrLoan | box | botBot | botEnter
  | adt | adtView | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | resBorrow | resBorrowExists | cyclicResBorrow | cyclicResBorrowExists | activatedResBorrow
  | activatedResBorrowSkip | resBorrowRight
  | resLoan | resLoanExists | cyclicResLoan | cyclicResLoanExists | activatedResLoan
  | activatedResLoanSkip | resLoanDeadRight | fnPtr | ghost =>
      simp_all only [reduceCtorEq]
  | lower hρ hle hs =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: needs the lemma recursively for the inner view in `shared-exists(ρ)` and lowering its extended step from `shared-exists(ρ)` to `shared-exists(ρ')`, which this `cases`-based inversion cannot do.
      sorry

/-- A mutable loan seen through extended subtyping in a live shared mode as a
    reserved loan with a live observer has a dead lifetime. -/
private theorem extSubtype_mutLoan_resLoan_dead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {α : Option Lifetime} {c p current future : BC.Value} {β : Option BC.LftVar}
    {observer : Lifetime} (hl : BC.LftLive Γ observer)
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan α c)
      (.resLoan (some (.free observer)) p current β future)) :
    BC.LftDead Γ α := by
  by_contra hd
  have hb := extAccessBlocked_transport hm true h (by
    simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
    exact fun hdead => (hd hdead).elim)
  exact hb.1.not_live hl

/-- A value that is not a transparent wrapper, a reserved-view base, a cyclic mutable loan or
    an activated loan or borrow is not seen in a live shared mode as a reserved loan with a
    live observer and an empty future lifetime. -/
private theorem SharedSubtypeVT.resLoan_observer_absurd
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {p c f : BC.Value} {observer : Lifetime}
    (hm : ExtModeLive Γ m) (hvl : v.AllValidLifetimes Γ) (hobs : BC.LftLive Γ observer)
    (hactiveL : ¬∃ α p c β f child ηs, v = Value.activatedResLoan α p c β f child ηs)
    (hactiveB : ¬∃ α p β f child, v = Value.activatedResBorrow α p β f child)
    (hghost : ¬∃ child ηs, v = Value.ghost child ηs)
    (hchild : ¬∃ e child, v.preparationChild = some (e, child))
    (hcyclic : ¬∃ vis ℓ A α future suffix, v = Value.cyclicMutLoan vis ℓ A α future suffix)
    (hreservedBase : ¬∃ σ, v.reservedViewBase = some σ)
    (hold : SharedSubtypeVT D Δ Γ m v (.resLoan (some (.free observer)) p c none f)) : False := by
  generalize ht₀ : BC.Value.resLoan (some (.free observer)) p c none f = τ at hold
  induction hold with
  | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
  | ifThenElseFalse he ht =>
      subst ht₀
      cases ht
  | resLoan he hge hle hc hi hmem hs =>
      -- TODO(exadt-w3): extended counterpart of `BC.SharedSubtype.resLoan_initial_cases`:
      -- a reserved loan seen in a live shared mode as a reserved loan with a
      -- live observer and an empty future lifetime has a dead future lifetime.
      sorry
  | resLoanExists he hρ _ hge hle hc hi hmem hs =>
      -- TODO(exadt-w3): as for SharedSubtype-ReservedLoan (extended
      -- `resLoan_initial_cases`), the future lifetime being bounded below by `ρ^?`.
      sorry
  | mutLoan he hle hmem hs | virtualMutLoan he hle hmem hs
  | cyclicResLoan he hle hmem hs =>
      subst he ht₀
      exact (((extSubtype_mutLoan_resLoan_dead hm hobs hs).leDead hle).not_live
        hvl.1).elim
  | mutLoanExists he hρ hle hmem hs | virtualMutLoanExists he hρ hle hmem hs
  | cyclicResLoanExists he hρ hle hmem hs =>
      subst he ht₀
      exact (hm.2 _ hρ ((extSubtype_mutLoan_resLoan_dead hm hobs hs).leDead hle)).elim
  | resBorrow he ha hb hmem hf hs | resBorrowExists he hρ ha hb hmem hf hs =>
      subst he
      exact (hreservedBase ⟨_, rfl⟩).elim
  | cyclicMutLoan he hmem hs =>
      subst he
      exact (hcyclic ⟨_, _, _, _, _, _, rfl⟩).elim
  | activatedResLoan he ht hd hc hs hi | activatedResLoanSkip he hi =>
      subst he
      exact (hactiveL ⟨_, _, _, _, _, _, _, rfl⟩).elim
  | activatedResBorrowSkip he hi =>
      subst he
      exact (hactiveB ⟨_, _, _, _, _, rfl⟩).elim
  | virtualMutLoanSkip he hi
  | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
      subst he
      exact (hchild ⟨_, _, rfl⟩).elim
  | ghost he hi =>
      subst he
      exact (hghost ⟨_, _, rfl⟩).elim
  | resLoanDeadRight ht hd hc hf hi =>
      subst ht₀
      injection ht with h₁
      rw [BC.LftVar.some_free_eq_monadLift] at h₁
      subst h₁
      exact (hd.not_live hobs).elim
  | lit he ht | var he ht | mutBorrow he ht | mutBorrowExists he ht | cyclicMutBorrow he ht
  | cyclicMutBorrowExists he ht | deadMutBorrow he ht | deadMutBorrowExists he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht
  | fakeMutLoanExists he ht | shrLoan he ht
  | cyclicResBorrow he ht | cyclicResBorrowExists he ht | activatedResBorrow he ht
  | box he ht | tuple he ht
  | botBot he ht | adt he ht | adtView he ht | cons he ht | fnPtr he ht =>
      subst ht₀
      cases ht
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a reserved loan type. Needs the statement generalised to a
         view followed by a BC chain (modes decreasing outwards through the SharedSubtype-Lower
         nodes) and the head inversion of that chain at a reserved loan (loans above it,
         ExtSubtype-ReservedLoan and the shared reserved-loan steps), with mode liveness
         (`ExtModeLive`). -/
      sorry
  | resBorrowRight ht | bot ht | mutLoanRight ht
  | shrLoanRight ht =>
      subst ht₀
      cases ht
  | lower hρ hle _ ih =>
      have hmρ : ExtModeLive _ (.sharedExists _) :=
        ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hm.2 _ hρ (hd.leDead hle)⟩
      exact ih hmρ hvl hobs hactiveL hactiveB hghost hchild hcyclic hreservedBase ht₀

/-- A value that is not a transparent wrapper, a reserved-view base, a cyclic mutable loan or
    an activated loan or borrow, seen in a live shared mode as a reserved borrow with a live
    future lifetime, is seen as the corresponding mutable borrow. -/
private theorem SharedSubtypeVT.resBorrow_target_mutable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {a : Option BC.LftVar} {p f : BC.Value} {β : Lifetime}
    (hm : ExtModeLive Γ m) (hvl : v.AllValidLifetimes Γ) (hβl : BC.LftLive Γ β)
    (hactiveL : ¬∃ α p c β f child ηs, v = Value.activatedResLoan α p c β f child ηs)
    (hactiveB : ¬∃ α p β f child, v = Value.activatedResBorrow α p β f child)
    (hghost : ¬∃ child ηs, v = Value.ghost child ηs)
    (hchild : ¬∃ e child, v.preparationChild = some (e, child))
    (hcyclic : ¬∃ vis ℓ A α future suffix, v = Value.cyclicMutLoan vis ℓ A α future suffix)
    (hreservedBase : ¬∃ σ, v.reservedViewBase = some σ)
    (hold : SharedSubtypeVT D Δ Γ m v (.resBorrow a p (some (.free β)) f)) :
    SharedSubtypeVT D Δ Γ m v (.mutBorrow (some (.free β)) f p) := by
  generalize ht₀ : BC.Value.resBorrow a p (some (.free β)) f = τ at hold
  induction hold with
  | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
  | ifThenElseFalse he ht =>
      subst ht₀
      cases ht
  | resBorrowRight ht hi =>
      subst ht₀
      injection ht with h₁ h₂ h₃ h₄
      rw [BC.LftVar.some_free_eq_monadLift] at h₃
      subst h₂ h₃ h₄
      exact hi
  | existsSubsume hρ hi hs₁ =>
      /- TODO(exadt-w3): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with
         `τ₁ ≤ &β^? res_borrow(…)` in `shared-exists(ρ)`; needs "an extended subtype of a
         reserved borrow in a live shared mode comes from a mutable-borrow view" to
         recover `v ⊑ &β mut (f | p)` (as for MutableLoan-Right-Exists). -/
      sorry
  | lower hρ hle _ ih =>
      have hmρ : ExtModeLive _ (.sharedExists _) :=
        ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hm.2 _ hρ (hd.leDead hle)⟩
      exact .lower hρ hle
        (ih hmρ hvl hβl hactiveL hactiveB hghost hchild hcyclic hreservedBase ht₀)
  | resBorrow he ha hb hmem hf hs | resBorrowExists he hρ ha hb hmem hf hs =>
      subst he
      exact (hreservedBase ⟨_, rfl⟩).elim
  | cyclicMutLoan he hmem hs =>
      subst he
      exact (hcyclic ⟨_, _, _, _, _, _, rfl⟩).elim
  | activatedResLoanSkip he hi =>
      subst he
      exact (hactiveL ⟨_, _, _, _, _, _, _, rfl⟩).elim
  | activatedResBorrow he ht hi | activatedResBorrowSkip he hi =>
      subst he
      exact (hactiveB ⟨_, _, _, _, _, rfl⟩).elim
  | virtualMutLoanSkip he hi
  | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
      subst he
      exact (hchild ⟨_, _, rfl⟩).elim
  | ghost he hi =>
      subst he
      exact (hghost ⟨_, _, rfl⟩).elim
  | mutLoan he hle hmem hs | virtualMutLoan he hle hmem hs
  | cyclicResLoan he hle hmem hs =>
      subst he ht₀
      exact (((extSubtype_mutLoan_resBorrow_dead hm hβl hs).leDead hle).not_live
        hvl.1).elim
  | mutLoanExists he hρ hle hmem hs | virtualMutLoanExists he hρ hle hmem hs
  | cyclicResLoanExists he hρ hle hmem hs =>
      subst he ht₀
      exact (hm.2 _ hρ ((extSubtype_mutLoan_resBorrow_dead hm hβl hs).leDead hle)).elim
  | resLoan he hge hle hc hi hmem hs =>
      subst he ht₀
      exact (((extSubtype_resLoan_resBorrow_dead hm hβl hs).leDead hle).not_live
        hvl.2.2.1).elim
  | resLoanExists he hρ _ hge hle hc hi hmem hs =>
      subst he ht₀
      exact (hm.2 _ hρ ((extSubtype_resLoan_resBorrow_dead hm hβl hs).leDead hle)).elim
  | lit he ht | var he ht | mutBorrow he ht | mutBorrowExists he ht | cyclicMutBorrow he ht
  | cyclicMutBorrowExists he ht | deadMutBorrow he ht | deadMutBorrowExists he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht
  | fakeMutLoanExists he ht | shrLoan he ht
  | cyclicResBorrow he ht | cyclicResBorrowExists he ht | activatedResLoan he ht
  | box he ht | tuple he ht
  | botBot he ht | adt he ht | adtView he ht | cons he ht | fnPtr he ht =>
      subst ht₀
      cases ht
  | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht =>
      subst ht₀
      cases ht

/-- Extended counterpart of `BC.SharedSubtype.constructor_pullback`: constructor
    information pulls back into an initial view of a common source in a live shared
    mode. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.constructor_pullback
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m) {source initial base target : BC.Value}
    (hD : D.WellFormed)
    (hw : initial.WellFormed D Δ) (hicl : initial.Closed) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : BC.SharedSubtype D Δ Γ initial base) (hctor : BC.ConstructorRefines D base target)
    (hold : BC.ExtSubtype D Δ (.ext Γ) ∅ m source initial)
    (hnew : BC.ExtSubtype D Δ (.ext Γ) ∅ m source target)
    (hwsF : source.WellFormed D Δ) :
    ∃ ζ, BC.ConstructorRefines D initial ζ ∧ BC.ExtSubtype D Δ (.ext Γ) ∅ m source ζ ∧
      BC.SharedSubtype D Δ Γ ζ target := by
  -- TODO(exadt-w3): the proof of `BC.SharedSubtype.constructor_pullback` for extended
  -- subtyping in a live shared mode: the same well-founded recursion, the `-Exists`
  -- loan/borrow rules being handled as their plain counterparts (their lifetime
  -- bounds by `ρ^?` are live by `hm`) and the `-View` ADT rules as the plain
  -- `Shared-Adt` unfolding (at the instantiation `existsArgs c ρ^?`).
  sorry

private theorem SharedSubtypeVT.lift_cons_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {T : String} {c : Nat} {cons : Bool} {αv : Option (List (Option Lifetime))}
    {τv τs υs initialFields targetFields : List BC.Value} {values : List Value}
    {ηs : List Lifetime}
    (hold : SharedSubtypeVT D Δ Γ m (.adt T c cons αv τv values ηs)
      (.cons T c τs initialFields))
    (hnew : SharedSubtypeVT D Δ Γ m (.adt T c cons αv τv values ηs)
      (.cons T c υs targetFields))
    (hlenτ : τs.length = υs.length)
    (hheader : ∀ j (hj : j < τs.length), BC.Compat D τs[j] υs[j])
    (hfields : ∀ i (hi : i < values.length) (hiI : i < initialFields.length)
      (hiNew : i < targetFields.length),
      ∃ ζ, BC.ConstructorRefines D initialFields[i] ζ ∧
        SharedSubtypeVT D Δ Γ m values[i] ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ targetFields[i]) :
    ∃ ζ, BC.ConstructorRefines D (.cons T c τs initialFields) ζ ∧
      SharedSubtypeVT D Δ Γ m (.adt T c cons αv τv values ηs) ζ ∧
      BC.SharedSubtype D Δ.toBC Γ ζ (.cons T c υs targetFields) := by
  obtain ⟨hlenArgs, hc, hlenI, hsI⟩ := hold.cons_fields
  obtain ⟨hlenArgs', hc', hlenNew, hsNew⟩ := hnew.cons_fields
  have hresult (i : Fin values.length) :
      ∃ ζ, BC.ConstructorRefines D initialFields[i.val] ζ ∧
        SharedSubtypeVT D Δ Γ m values[i.val] ζ ∧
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env} {pre : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αv : Option (List (Option Lifetime))} {βs : List (Option Lifetime)}
    {τv υs targetFields : List BC.Value}
    {values : List Value} {ηs : List Lifetime} {initial : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω pre (.adt T c cons αv τv values ηs))
    (hw : initial.WellFormed D Δ.toBC) (hicl : initial.Closed)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, initial ≠ .resLoan α p current β f)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial (.adt T (βs.map BC.LftVar.ofOpt) υs))
    (hold : SharedSubtypeVT D Δ Γ m (.adt T c cons αv τv values ηs) initial)
    (hnew : SharedSubtypeVT D Δ Γ m (.adt T c cons αv τv values ηs)
      (.cons T c υs targetFields)) :
    ∃ τs initialFields,
      BC.ConstructorRefines D initial (.cons T c τs initialFields) ∧
      BC.SharedSubtype D Δ.toBC Γ (.cons T c τs initialFields)
        (.cons T c υs (T_d.fieldTypes c βs υs [])) ∧
      SharedSubtypeVT D Δ Γ m (.adt T c cons αv τv values ηs)
        (.cons T c τs initialFields) := by
  have hh := sharedAdtHead_back hbase rfl
  cases initial with
  | symbolic | ifThenElse => cases hh
  | adt U as ts =>
      have he := hbase.toShape
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at he
      cases he.1
      obtain ⟨as, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hicl.1
      exact ⟨_, _, BC.ConstructorRefines.fold hT hc,
        hbase.unfold_constructor_of_subtype hwf.declsWf hT hc hex hw,
        hold.adt_constructor hT hex⟩
  | cons U n ts vs =>
      have he := hbase.toShape
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at he
      cases he.1
      cases hold.cons_index_eq hwf hr hm hm hnew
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env} {pre : Path}
    {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω pre v) (hm : ExtModeLive Γ m)
    (hprov : Value.ShcProv Γ Ω m v)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.ConstructorRefines D base target)
    (hold : SharedSubtypeVT D Δ Γ m v initial) (hnew : SharedSubtypeVT D Δ Γ m v target) :
    ∃ ζ, BC.ConstructorRefines D initial ζ ∧ SharedSubtypeVT D Δ Γ m v ζ ∧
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
    have hvw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
    have hwbF : base.WellFormed D Δ.toBC := hbase.wf_fwd hD (hold.wellFormedWF hD hvw)
    have hlt := (hctor.initial_supportRec hD hwbF.toV).1 Γ hlb
    have hheadT :=
      (hctor.sharedSubtypeRec hD hwbF).constructor_head hlt hlb hheadB
    exact (hnew.conditional_not_constructorHead rfl hlt hheadT).elim
  by_cases hready : BC.SharedSubtype D Δ.toBC Γ initial target
  · exact ⟨initial, .refl D initial, hold, hready⟩
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
  have hwF : initial.WellFormed D Δ.toBC := hold.wellFormedWF hD hvw
  have hwtF : target.WellFormed D Δ.toBC := hnew.wellFormedWF hD hvw
  have hvl := hwf.allLive_of_envRead hr
  have hicl : initial.Closed := hold.closed hD hvw
  have hchanged : target ≠ base := by
    intro he
    subst target
    exact hready hbase
  have hheadB := hctor.head_of_ne hchanged
  have hheadI := hbase.constructor_head hli hlb hheadB
  have hwbF : base.WellFormed D Δ.toBC := hbase.wf_fwd hD hwF
  have hlt := (hctor.initial_supportRec hD hwbF.toV).1 Γ hlb
  have hheadT :=
    (hctor.sharedSubtypeRec hD hwbF).constructor_head hlt hlb hheadB
  by_cases hmutI : ∃ α inner, initial = .mutLoan α inner
  · obtain ⟨α, inner, rfl⟩ := hmutI
    cases α with
    | some α => exact hheadI.elim
    | none =>
        have hwi := (BC.Value.WellFormedV.mutLoan_iff.mp hw).1
        have hb := BC.SubtypeM.transRule
          (BC.SubtypeM.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl)) hbase
        have hs := SharedSubtypeVT.trans hm.1 hD hvw
            hprov.satBelowMode
            hold
          (BC.SharedSubtype.toExt hm.1
            (BC.SubtypeM.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl)))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback hwf hr hm hprov hwi hli.unfoldStep.2 hlb hbc hb hctor hs hnew
        have hc' : BC.ConstructorRefines D (.mutLoan none inner) (.mutLoan none ζ) := by
          rw [BC.ConstructorRefines]
          exact hc
        exact ⟨_, hc', SharedSubtypeVT.trans hm.1 hD hvw
            hprov.satBelowMode hs
            (BC.SharedSubtype.toExt hm.1
              (BC.SubtypeM.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl))),
          .mutLoanDeadLeft (α := none) rfl rfl (by decide) (.empty) ht⟩
  by_cases hshrI : ∃ α inner, initial = .shrLoan α inner
  · obtain ⟨α, inner, rfl⟩ := hshrI
    obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hicl.1
    have hwi := (BC.Value.WellFormedV.shrLoan_iff.mp hw).1
    have hb := BC.SubtypeM.transRule
      (BC.SubtypeM.shrLoanRight rfl rfl (.refl rfl)) hbase
    have hs := SharedSubtypeVT.trans hm.1 hD hvw
        hprov.satBelowMode
        hold
      (BC.SharedSubtype.toExt hm.1 (BC.SubtypeM.sharedShrLoanLeft rfl rfl rfl (.refl rfl)))
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf hr hm hprov hwi hli.unfoldStep.2 hlb hbc hb hctor hs hnew
    have hc' : BC.ConstructorRefines D (.shrLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) inner)
        (.shrLoan (a₀ >>= fun x => pure (BC.LftVar.free x)) ζ) := by
      rw [BC.ConstructorRefines]
      exact ⟨rfl, hc⟩
    exact ⟨_, hc', .shrLoanRight rfl hs, .sharedShrLoanLeft rfl rfl rfl ht⟩
  by_cases hactiveL : ∃ α p c β f child ηs, v = .activatedResLoan α p c β f child ηs
  · obtain ⟨α, p, c, β, f, child, ηs, rfl⟩ := hactiveL
    have hs := hold.activatedResLoan_constructor hli hheadI hwF
    have ht := hnew.activatedResLoan_constructor hlt hheadT (hnew.wellFormedWF hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) hm
        (hprov.ofRead1 (.activatedResLoan rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv))
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .activatedResLoanSkip rfl hs, ht⟩
  by_cases hactiveB : ∃ α p β f child, v = .activatedResBorrow α p β f child
  · obtain ⟨α, p, β, f, child, rfl⟩ := hactiveB
    have hs := hold.activatedResBorrow_constructor hli hheadI hwF
    have ht := hnew.activatedResBorrow_constructor hlt hheadT (hnew.wellFormedWF hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hm
        (hprov.ofRead1 (.activatedResBorrow rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv))
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .activatedResBorrowSkip rfl hs, ht⟩
  by_cases hghost : ∃ child ηs, v = .ghost child ηs
  · obtain ⟨child, ηs, rfl⟩ := hghost
    have hs := hold.conditional_constructor_child (.inr ⟨_, rfl⟩) hli hheadI
    have ht := hnew.conditional_constructor_child (.inr ⟨_, rfl⟩) hlt hheadT
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (.ghost rfl rfl (.base rfl rfl))) hm
        (hprov.ofRead1 (.ghost rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv))
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, .ghost rfl hs, ht⟩
  by_cases hchild : ∃ e child, v.preparationChild = some (e, child)
  · obtain ⟨e, child, hdesc⟩ := hchild
    have hs := hold.constructor_child hm hdesc hvw hvl hli hheadI
    have ht := hnew.constructor_child hm hdesc hvw hvl hlt hheadT
    have hsize := Value.preparationChild_size hdesc
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (Value.preparationChild_read hdesc)) hm
        (hprov.ofRead1 (Value.preparationChild_read hdesc)
          (fun _ _ _ _ _ _ _ _ _ hv => by rw [hv] at hdesc; simp [Value.preparationChild] at hdesc)
          (fun _ _ _ _ _ _ _ _ _ hv => by rw [hv] at hdesc; simp [Value.preparationChild] at hdesc)
          (fun _ _ _ _ _ _ _ hv => by rw [hv] at hdesc; simp [Value.preparationChild] at hdesc)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by
            rw [hv] at hdesc; simp [Value.preparationChild] at hdesc))
        hw hli hlb hbc hbase hctor hs ht
    exact ⟨ζ, hc, hs.preparation_parent hdesc, ht⟩
  by_cases hcyclic : ∃ vis ℓ A α future suffix, v = .cyclicMutLoan vis ℓ A α future suffix
  · obtain ⟨vis, ℓ, A, α, future, suffix, rfl⟩ := hcyclic
    have hs := hold.cml_constructor_base hm rfl hvw hD hli hheadI
    have ht := hnew.cml_constructor_base hm rfl hvw hD hlt hheadT
    obtain ⟨ζ, hc, hs, ht⟩ :=
      BC.ExtSubtype.constructor_pullback hm hD hwF hicl hli hlb hbc hbase hctor hs ht (by have hww := hvw.weak hD; simp only [Value.WeakWellFormed] at hww; exact hww.1)
    exact ⟨ζ, hc, .cyclicMutLoan (β := none) rfl (List.mem_cons_self)
      (.of_ext (BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hm.1
        (BC.SubtypeM.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl))) hs)),
      ht⟩
  by_cases hreservedBase : ∃ σ, v.reservedViewBase = some σ
  · obtain ⟨σ, he⟩ := hreservedBase
    have hs := hold.reserved_constructor_base hm he hvw hD hli hheadI
    have ht := hnew.reserved_constructor_base hm he hvw hD hlt hheadT
    obtain ⟨ζ, hc, hζ, ht⟩ :=
      BC.ExtSubtype.constructor_pullback hm hD hwF hicl hli hlb hbc hbase hctor hs ht
          ((SharedSubtypeVT.reservedViewBase (m := m) he hvw).wellFormedWF hD hvw)
    exact ⟨ζ, hc, SharedSubtypeVT.trans hm.1 hD hvw
        hprov.satBelowMode
        (.reservedViewBase he hvw) hζ, ht⟩
  by_cases hreserved : (∃ α p c β f, initial = .resLoan α p c β f) ∨
      (∃ α p β f, initial = .resBorrow α p β f)
  · rcases hreserved with ⟨α, p, c, β, f, rfl⟩ | ⟨α, p, β, f, rfl⟩
    · cases β with
      | some β => exact hheadI.elim
      | none =>
          cases α with
          | none =>
              have hh := BC.Value.WellFormedV.resLoan_iff.mp hw
              have hhF := BC.Value.WellFormed.resLoan_iff.mp hwF
              have hforward : BC.SharedSubtype D Δ.toBC Γ f (.resLoan none p c none f) :=
                .transRule (.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl))
                  (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) .empty hh.1
                    (hh.1.symm.trans hh.2.1))
              have hback := (BC.InitialLoanPath.resLoan (Γ := Γ) (α := none) (β := none) rfl .empty
                (.refl rfl)).toShared hwF
              have hs := SharedSubtypeVT.trans hm.1 hD hvw
                  hprov.satBelowMode
                  hold (BC.SharedSubtype.toExt hm.1 hback)
              obtain ⟨ζ, hc, hv, ht⟩ := constructor_pullback hwf hr hm hprov hh.2.2.2.2.1
                hli.unfoldStep.2.2.2.2 hlb hbc (.transRule hforward hbase) hctor hs hnew
              have hζ := hc.sharedSubtypeRec (Γ := Γ) hD hhF.2.2.2.2.1
              have hcomp := hζ.toCompatRec hD (hv.wellFormed hD hvw)
              have hcf := (hh.1.symm.trans hh.2.1).trans hcomp.symm
              exact ⟨_, hc.resLoan_future,
                .resLoanDeadRight (α := none) (β := none) rfl .empty hh.1 hcf
                  (SharedSubtypeVT.trans hm.1 hD hvw
                      hprov.satBelowMode
                      hv (BC.SharedSubtype.toExt hm.1
                    (BC.SubtypeM.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl)))),
                .transRule (.sharedResLoanActivate rfl (α := none) (β := none) rfl rfl .empty hh.1
                    hcf)
                  (.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty ht)⟩
          | some observer =>
              obtain ⟨observer, rfl⟩ := BC.LftVar.free_of_LC_nil hw.1.1
              have hobs : BC.LftLive Γ observer := BC.LftLiveOptV_free.mp hli.unfoldStep.1
              exact (hold.resLoan_observer_absurd hm hvl hobs hactiveL hactiveB hghost hchild
                hcyclic hreservedBase).elim
    · cases β with
      | none => exact hheadI.elim
      | some β =>
          obtain ⟨β, rfl⟩ := BC.LftVar.free_of_LC_nil hw.1.2.2.1
          obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hicl.1
          have hαSize : 0 < sizeOf (BC.LftVar.ofOpt a₀) := by
            cases a₀ with
            | none => simp [BC.LftVar.ofOpt]
            | some a => simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec]; omega
          have hβl : BC.LftLive Γ β := BC.LftLiveOptV_free.mp hli.unfoldStep.2.1
          have hmutable : SharedSubtypeVT D Δ Γ m v (.mutBorrow (some β) f p) :=
            hold.resBorrow_target_mutable hm hvl hβl hactiveL hactiveB hghost hchild hcyclic
              hreservedBase
          have hproxy : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some β) f p)
              (.resBorrow (a₀ >>= fun x => pure (BC.LftVar.free x)) p (some β) f) := by
            exact .transRule (.resBorrowRight (α := none) (β := some β) rfl rfl)
              (.resBorrow (α := none) (α' := a₀) (β := some β) (β' := some β) rfl rfl
                (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
          have hproxyF : (BC.Value.mutBorrow (some β) f p).WellFormed D Δ.toBC := by
            obtain ⟨hpf, hp, hf, -, hβ⟩ := BC.Value.WellFormed.resBorrow_iff.mp hwF
            exact BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hf, hp, hβ⟩
          have hproxyW : (BC.Value.mutBorrow (some β) f p).WellFormedV D Δ.toBC := hproxyF.toV
          obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback hwf hr hm hprov hproxyW
            (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hli.unfoldStep.2.1, hli.unfoldStep.2.2.2, hli.unfoldStep.2.2.1⟩) hlb hbc (.transRule hproxy hbase) hctor hmutable hnew
          have hold' := BC.SubtypeM.transRule (hc.sharedSubtypeRec hD hproxyF) hproxy
          obtain ⟨ζ, hζ, hs, ht⟩ :=
            BC.SharedSubtype.constructor_pullback hD hwF hicl hli hlb hbc hbase hctor hold' ht (hv.wellFormedWF hD hvw)
          exact ⟨ζ, hζ, SharedSubtypeVT.trans hm.1 hD hvw
              hprov.satBelowMode
              hv (BC.SharedSubtype.toExt hm.1 hs), ht⟩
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
  have hna : ∀ α p c β f child ηs, v ≠ .activatedResLoan α p c β f child ηs :=
    fun α p c β f child ηs he => hactiveL ⟨α, p, c, β, f, child, ηs, he⟩
  have hnb : ∀ α p β f child, v ≠ .activatedResBorrow α p β f child :=
    fun α p β f child he => hactiveB ⟨α, p, β, f, child, he⟩
  have hng : ∀ child ηs, v ≠ .ghost child ηs :=
    fun child ηs he => hghost ⟨child, ηs, he⟩
  unfold BC.ConstructorRefines at hctor
  split at hctor
  case h_1 =>
      rename_i oldChild newChild
      obtain ⟨i, rfl, hbi⟩ := hbase.box_source hmi hsi hri
      obtain ⟨child, rfl⟩ := hold.constructor_source hm hvw hvl hli hheadI hnc hncy hna hnb hconditional hng
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback (initial := i) (base := oldChild) (target := newChild)
          hwf (hr.append (Read.derefBox rfl rfl (.base rfl rfl))) hm
          (hprov.ofRead1 (Read.derefBox rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv))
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
      rcases hold.constructor_source hm hvw hvl hli hheadI hnc hncy hna hnb hconditional hng with
        ⟨ℓ, α₀, α, promise₀, promise, child, rfl⟩ |
        ⟨ℓ, A, α, promise₀, promise, current₀, current, child, rfl⟩ |
        ⟨ℓ, A, β₀, β, future₀, future, promise, suffix, rfl⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.mutBorrow_components hm.1
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.mutBorrow_components hm.1
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback hwf (hr.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
            (ExtModeLive.sharedStrict Γ) Value.ShcProv.sharedStrict
            (BC.Value.WellFormed.mutBorrow_iff.mp hwF).2.2.1.toV
            hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hsI hsT
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        exact ⟨_, hc', .mutBorrow rfl rfl hgeS (by rw [hm.1.strict_eq]; exact hpS)
            (by rw [hm.1.strict_eq]; exact hs),
          .mutBorrow rfl rfl hgeI hpI
              ht.of_empty_alpha⟩
      · -- TODO(exadt-w3): SharedSubtype-CyclicMutableBorrow(-Exists): the pinned current
        -- views of the two comparisons are extended subtypings in two pinned contexts
        -- `⟨Γ, X, ∅⟩`, `⟨Γ, X', ∅⟩` (different bindable sets); needs the extended
        -- constructor pullback (`BC.ExtSubtype.constructor_pullback`) in a pinned context
        -- with a common bindable set.
        sorry
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.crb_components hm.1 hvw
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.crb_components hm.1 hvw
        obtain ⟨ζ, hc, hs, ht⟩ :=
          BC.ExtSubtype.constructor_pullback (ExtModeLive.sharedStrict Γ) hD
            (BC.Value.WellFormed.mutBorrow_iff.mp hwF).2.2.1 hicl.2.2
            hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hbi hctor hsI hsT (by have hww := hvw.weak hD; simp only [Value.WeakWellFormed] at hww; exact hww.2.2.2.2.1)
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        exact ⟨_, hc', .cyclicResBorrow rfl rfl hgeS (List.mem_cons_self)
            (by rw [hm.1.strict_eq]; exact hpS) (by rw [hm.1.strict_eq]; exact hs),
          .mutBorrow rfl rfl hgeI hpI
              ht.of_empty_alpha⟩
  case h_3 =>
      rename_i αb oldChild βt newChild
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨o, ho⟩ := BC.LftVar.free_of_LC_nil hbc.1
      subst ho
      obtain ⟨a, i, rfl, hgeI, hbi⟩ :=
        hbase.shrBorrow_source (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hlb.unfoldStep.1)) hmi hsi hri
      obtain ⟨ℓ, α₀, stored, α, current, rfl⟩ :=
        hold.constructor_source hm hvw hvl hli hheadI hnc hncy hna hnb hconditional hng
      obtain ⟨hgeS, hsI⟩ := hold.shrBorrow_components
      obtain ⟨hgeT, hsT⟩ := hnew.shrBorrow_components
      have hview : SharedSubtypeVT D Δ Γ m (.shrBorrow ℓ α₀ stored α current)
          (.shrBorrow (some α₀) stored) :=
        .shrBorrow rfl rfl (BC.LftLe.refl rfl) (BC.ExtSubtype.refl_ext _)
      have hctor' : BC.ConstructorRefines D (.shrBorrow (some (.free o)) oldChild)
          (.shrBorrow (some (.free o)) newChild) := by
        rw [BC.ConstructorRefines]
        exact ⟨rfl, hctor⟩
      obtain ⟨ζ, hc, hs, ht⟩ :=
        BC.ExtSubtype.constructor_pullback hm hD hwF hicl hli hlb hbc hbase hctor' hsI hsT
          (hview.wellFormedWF hD hvw)
      exact ⟨ζ, hc, SharedSubtypeVT.trans hm.1 hD hvw
          hprov.satBelowMode
          hview hs, ht⟩
  case h_4 =>
      have hb := BC.SubtypeM.transRule hbase
        (BC.SubtypeM.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl))
      have ht := SharedSubtypeVT.trans hm.1 hD hvw
          hprov.satBelowMode
          hnew (BC.SharedSubtype.toExt hm.1
        (BC.SubtypeM.mutLoanDeadLeft (α := none) rfl rfl (by decide) (.empty) (.refl rfl)))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hwf hr hm hprov hw hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .sharedMutLoanRight rfl (α := none) rfl rfl (ht.mono (BC.Ctx.Le.kill_self
          Γ none))⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨b₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
      have hb := BC.SubtypeM.transRule hbase
        (BC.SubtypeM.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
      have ht := SharedSubtypeVT.trans hm.1 hD hvw
          hprov.satBelowMode
          hnew (BC.SharedSubtype.toExt hm.1
        (BC.SubtypeM.sharedShrLoanLeft rfl rfl rfl (.refl rfl)))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hwf hr hm hprov hw hli hlb.unfoldStep.2 hbc.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .shrLoanRight rfl rfl ht.of_empty_alpha⟩
  case h_6 =>
      obtain ⟨hlenBT, hcf⟩ := hctor
      rename_i baseFields targetFields
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi hri
      obtain ⟨values, rfl⟩ := hold.constructor_source hm hvw hvl hli hheadI hnc hncy hna hnb hconditional hng
      obtain ⟨hlenVI, hsI⟩ := hold.tuple_fields
      obtain ⟨hlenVT, hsT⟩ := hnew.tuple_fields
      have hresult (i : Fin values.length) :
          ∃ ζ, BC.ConstructorRefines D initialFields[i.val] ζ ∧
            SharedSubtypeVT D Δ Γ m values[i.val] ζ ∧
            BC.SharedSubtype D Δ.toBC Γ ζ targetFields[i.val] := by
        have hiInitial : i.val < initialFields.length := by omega
        have hiBase : i.val < baseFields.length := by omega
        have hiNew : i.val < targetFields.length := by omega
        exact constructor_pullback hwf
          (hr.append (Read.fieldTuple rfl (List.getElem?_eq_getElem i.isLt) rfl (.base rfl rfl))) hm
          (hprov.ofRead1 (Read.fieldTuple rfl (List.getElem?_eq_getElem i.isLt) rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv))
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
        hbase.cons_pullback_form hD hwF hmi hsi hri (BC.SubtypeM.refl rfl) hbase hwF
      obtain ⟨cons, αv, τv, values, ηs, rfl⟩ :=
        hnew.constructor_source hm hvw hvl hlt hheadT hnc hncy hna hnb hconditional hng
      have hold' := SharedSubtypeVT.trans hm.1 hD hvw
          hprov.satBelowMode
          hold (BC.SharedSubtype.toExt hm.1 hnorm)
      have hw' := hform.wellFormed hD hwF
      have hli' := (hform.initial_supportRec hD hw).1 Γ hli
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hwF).closed_iff hD).mpr hicl
      obtain ⟨hT, hc, hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb
      obtain ⟨hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields
      obtain ⟨hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew.cons_fields
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew hlenτ hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback hwf
            (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))) hm
            (hprov.ofRead1 (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp)
              (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv))
            ((BC.Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial)).toV
            (BC.Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (BC.Values.AllValidLifetimes.getElem hlb.unfoldStep i hiBase)
            (BC.Values.LC_iff.mp hbc.2 _ (List.getElem_mem hiBase))
            (hbi i hiInitial) (hcf i hiNew hiBase) (hsI i hiValue) (hsT i hiValue))
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, γs, hlenBT, hcf⟩ := hctor
      rename_i βs U n υs targetFields
      obtain ⟨βs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hbc.1
      simp only [BC.map_toFree?_map_ofOpt] at hlenBT hcf
      obtain ⟨cons, αv, τv, values, ηs, rfl⟩ :=
        hnew.constructor_source hm hvw hvl hlt hheadT hnc hncy hna hnb hconditional hng
      by_cases hex : T_d.ctorExists n = []
      case neg =>
        -- TODO(exadt-w3): unfolding the base ADT at a constructor with existential
        -- lifetimes (instantiation `γs`): the LLBCα value is only viewed at its own
        -- hidden lifetimes `η⃗` or at `existsArgs n ρ^?` (SharedSubtype-Adt(-View)), and
        -- `SharedSubtypeVT.adt_constructor` needs `ctorExists n = []`.
        sorry
      have hγ : T_d.fieldTypes n βs υs γs = T_d.fieldTypes n βs υs [] := by
        rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex,
          BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
      have hlenBT' : (T_d.fieldTypes n βs υs []).length = targetFields.length := hγ ▸ hlenBT
      have hcf' : ∀ i (hi : i < targetFields.length)
          (hi' : i < (T_d.fieldTypes n βs υs []).length),
          BC.ConstructorRefines D (T_d.fieldTypes n βs υs [])[i] targetFields[i] := by
        intro i hi hi'
        have hγi : i < (T_d.fieldTypes n βs υs γs).length := by rw [hγ]; exact hi'
        rw [← List.getElem_of_eq hγ hγi]
        exact hcf i hi hγi
      clear hlenBT hcf
      obtain ⟨τs, initialFields, hform, hbase', hold'⟩ :=
        hold.adt_pullback_form hwf hm hr hwF hicl hmi hsi hri hT hc hex hbase hnew
      have hw' := hform.wellFormed hD hwF
      have hli' := (hform.initial_supportRec hD hw).1 Γ hli
      have hicl' := ((hform.sharedSubtypeRec (Γ := Γ) hD hwF).closed_iff hD).mpr hicl
      have hlb' :=
        ((BC.ConstructorRefines.fold (γs := []) hT hc).initial_supportRec hD hwbF.toV).1 Γ hlb
      obtain ⟨hT', hc', hlenτ, hheader, hlenIB, hbi⟩ :=
        hbase'.structural_componentsRec hD hw' hicl' hlb'
      obtain ⟨hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields
      obtain ⟨hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew.cons_fields
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew hlenτ hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < (T_d.fieldTypes n βs υs []).length := by omega
          exact constructor_pullback hwf
            (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl))) hm
            (hprov.ofRead1 (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp)
              (fun _ _ _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv))
            ((BC.Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial)).toV
            (BC.Values.AllValidLifetimes.getElem hli'.unfoldStep i hiInitial)
            (BC.Values.AllValidLifetimes.getElem hlb'.unfoldStep i hiBase)
            (BC.TypeDecl.fieldTypes_closed_of_wellFormedV hD hT hwbF.toV i hiBase)
            (hbi i hiInitial) (hcf' i hiNew hiBase) (hsI i hiValue) (hsT i hiValue))
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, hctor⟩ := hctor
      rename_i old observer promise current new
      obtain ⟨o₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
      cases o₀ with
      | some observer =>
          obtain ⟨a, p, c, b, f, hp, hrest⟩ :=
            hbase.resLoan_initial_projection hD (BC.LftLiveOptV_free.mp hlb.unfoldStep.1)
          cases hp with
          | refl he => exact (hri a p c b f he.symm).elim
          | mutLoan he => exact (hmi _ _ he).elim
          | shrLoan he => exact (hsi _ _ he).elim
          | resLoan he => exact (hri _ _ _ _ _ he).elim
      | none =>
          have hb := BC.SubtypeM.transRule hbase
            ((BC.InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
              (.refl rfl)).toShared (hbase.wf_fwd hD hwF))
          have hback :=
            (BC.InitialLoanPath.resLoan (Γ := Γ) (α := none) (β := none) rfl .empty
              (.refl rfl)).toShared hwtF
          have hn := SharedSubtypeVT.trans hm.1 hD hvw
              hprov.satBelowMode
              hnew (BC.SharedSubtype.toExt hm.1 hback)
          obtain ⟨ν, hc, hv, ht⟩ :=
            constructor_pullback hwf hr hm hprov hw hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hb hctor hold hn
          have hh := BC.Value.WellFormed.resLoan_iff.mp hwtF
          exact ⟨ν, hc, hv, .transRule
            (.sharedMutLoanRight rfl (α := none) rfl rfl (ht.mono (BC.Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) .empty hh.1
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
      have hn : SharedSubtypeVT D Δ Γ m v (.mutBorrow (some (.free β')) fnew pnew) :=
        SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hm hvw hvl hold hli hlt hnew
      have hb' : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some a) p i)
          (.mutBorrow (some (.free β')) fnew old) :=
        .mutBorrow rfl rfl hβ hf hb.of_empty_alpha
      have hc' : BC.ConstructorRefines D (.mutBorrow (some (.free β')) fnew old)
          (.mutBorrow (some (.free β')) fnew pnew) := by
        rw [BC.ConstructorRefines]
        exact ⟨rfl, rfl, hctor⟩
      have hfinal : BC.SharedSubtype D Δ.toBC Γ (.mutBorrow (some (.free β')) fnew pnew)
          (.resBorrow (r₀ >>= fun x => pure (BC.LftVar.free x)) pnew (some (.free β')) fnew) := by
        exact .transRule (.resBorrowRight (α := none) (β := some β') rfl rfl)
          (.resBorrow (α := none) (α' := r₀) (β := some β') (β' := some β') rfl rfl
            (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
      obtain ⟨ν, hc, hv, ht⟩ := constructor_pullback
        (base := .mutBorrow (some (.free β')) fnew old)
        (target := .mutBorrow (some (.free β')) fnew pnew)
        hwf hr hm hprov hw hli
        (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hlb.unfoldStep.2.1, hlb.unfoldStep.2.2.2, hlb.unfoldStep.2.2.1⟩) ⟨hbc.2.2.1, hbc.2.2.2, hbc.2.1⟩ hb' hc' hold hn
      exact ⟨ν, hc, hv, .transRule ht hfinal⟩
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
