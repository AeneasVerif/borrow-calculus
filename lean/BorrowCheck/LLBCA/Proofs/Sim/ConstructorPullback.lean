module

public import BorrowCheck.LLBCA.Proofs.Sim.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Sim.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Sim.SharedConstructorAgreement

@[expose] public section

namespace BorrowCheck.BC

/-- A common source that exposes c can expose the SAME c at the other
    observation's own arguments. This is a type-level pullback, not a
    compatibility-to-subtyping conversion. -/
theorem SharedSubtype.select_constructor
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs βs : List (Option Lifetime)} {τs υs fields : List Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hold : SharedSubtype D Δ Γ source (.adt T αs τs))
    (hnew : SharedSubtype D Δ Γ source (.cons T c βs υs fields)) :
    SharedSubtype D Δ Γ source (.cons T c αs τs (T_d.fieldTypes c αs τs)) := by
  have hsource := (hold.wellFormed_iff hD).mpr hw
  cases hnew with
  | refl he =>
      subst source
      exact hold.constructor_target hT
  | cons hv ht hh hlen hs =>
      subst source
      cases ht
      exact hold.constructor_target hT
  | adtStruct hv ht hd hn hh hf hlen hs =>
      subst source
      cases ht
      cases hd.unique hT
      refine SharedSubtype.trans hD hsource ?_ (hold.unfold_constructor hD hT hsource)
      exact .adtStruct rfl rfl hT hn (.refl rfl) rfl rfl (fun i hi => .refl rfl)
  | mutLoanDeadLeft hv ht hd hs =>
      subst source
      subst ht
      obtain ⟨hdead, hold'⟩ := hold.mutLoan_adt_inv
      exact .mutLoanDeadLeft rfl rfl hd (hold'.select_constructor hD hT hw hs)
  | shrLoanLeft hv ht hs =>
      subst source
      subst ht
      have hold' := SharedSubtype.trans hD (Value.WellFormed.shrLoan_iff.mp hsource)
        (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hold
      exact .shrLoanLeft rfl rfl (hold'.select_constructor hD hT hw hs)
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRight | shrLoanRight | adt | consAdt =>
      simp_all only [reduceCtorEq]
termination_by sizeOf source
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

theorem SharedSubtype.exposed_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs βs : List (Option Lifetime)} {τs υs fields : List Value}
    (h : SharedSubtype D Δ Γ (.adt T αs τs) (.cons T c βs υs fields))
    (hT : D.HasTypeDecl T T_d) :
    SharedSubtype D Δ Γ (.cons T c αs τs (T_d.fieldTypes c αs τs))
      (.cons T c βs υs fields) := by
  cases h with
  | adtStruct hv ht hd hn hh hf hlen hs =>
      cases hv
      cases ht
      cases hd.unique hT
      subst hf
      exact .cons rfl rfl hh hlen hs
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
  | mutLoanRight | shrLoanRight | adt | cons | consAdt => simp_all only [reduceCtorEq]

private theorem SharedSubtype.common_cons_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {c : Nat} {αs βs : List (Option Lifetime)}
    {τs υs initialFields targetFields : List Value}
    (hΓ : LLBCA.LftCtxWellFormed Γ)
    (hl : (Value.cons T c βs υs targetFields).AllValidLifetimes Γ)
    (hmut : ∀ α v, source ≠ .mutLoan α v)
    (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hold : SharedSubtype D Δ Γ source (.cons T c αs τs initialFields))
    (hnew : SharedSubtype D Δ Γ source (.cons T c βs υs targetFields)) :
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
        SharedSubtype D Δ Γ source (.cons T c αs τs newFields)) := by
  cases hold with
  | refl he =>
      subst source
      obtain ⟨hT, hc, hh, hlen, hs⟩ := hnew.structural_components hΓ hl
      refine ⟨initialFields, ⟨rfl, fun i hi => .refl rfl⟩, ⟨hlen, hs⟩, ?_⟩
      intro newFields hlen' hfields
      exact .cons rfl rfl (.refl rfl) hlen' hfields
  | cons hv ht hh hlen hs =>
      subst source
      cases ht
      obtain ⟨hT, hc, hh', hlen', hs'⟩ := hnew.structural_components hΓ hl
      refine ⟨_, ⟨hlen, hs⟩, ⟨hlen', hs'⟩, ?_⟩
      intro newFields hlenNew hfields
      exact .cons rfl rfl hh hlenNew hfields
  | adtStruct hv ht hd hn hh hf hlen hs =>
      subst source
      cases ht
      subst hf
      obtain ⟨hT, hc, hh', hlen', hs'⟩ :=
        (hnew.exposed_fields hd).structural_components hΓ hl
      refine ⟨_, ⟨hlen, hs⟩, ⟨hlen', hs'⟩, ?_⟩
      intro newFields hlenNew hfields
      exact .adtStruct rfl rfl hd hn hh rfl hlenNew hfields
  | mutLoanDeadLeft hv ht hd hs => exact (hmut _ _ hv).elim
  | shrLoanLeft hv ht hs => exact (hshared _ _ hv).elim
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRight | shrLoanRight
  | adt | consAdt => simp_all only [reduceCtorEq]

private theorem SharedSubtype.lift_cons_pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T : String} {c : Nat} {αs βs : List (Option Lifetime)}
    {τs υs initialFields targetFields : List Value}
    (hΓ : LLBCA.LftCtxWellFormed Γ)
    (hl : (Value.cons T c βs υs targetFields).AllValidLifetimes Γ)
    (hmut : ∀ α v, source ≠ .mutLoan α v)
    (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hold : SharedSubtype D Δ Γ source (.cons T c αs τs initialFields))
    (hnew : SharedSubtype D Δ Γ source (.cons T c βs υs targetFields))
    (hheader : SharedSubtype D Δ Γ (.adt T αs τs) (.adt T βs υs))
    (hfields : ∀ i (hi : i < initialFields.length) (hi' : i < targetFields.length)
      (field : Value), SharedSubtype D Δ Γ field initialFields[i] →
      SharedSubtype D Δ Γ field targetFields[i] →
      ∃ ζ, ConstructorRefines D initialFields[i] ζ ∧
        SharedSubtype D Δ Γ field ζ ∧ SharedSubtype D Δ Γ ζ targetFields[i]) :
    ∃ ζ, ConstructorRefines D (.cons T c αs τs initialFields) ζ ∧
      SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ (.cons T c βs υs targetFields) := by
  obtain ⟨sourceFields, ⟨hlen₀, hs₀⟩, ⟨hlen₁, hs₁⟩, hrebuild⟩ :=
    hold.common_cons_fields hΓ hl hmut hshared hnew
  have hresult (i : Fin sourceFields.length) :
      ∃ ζ, ConstructorRefines D initialFields[i.val] ζ ∧
        SharedSubtype D Δ Γ sourceFields[i.val] ζ ∧
        SharedSubtype D Δ Γ ζ targetFields[i.val] :=
    hfields i.val (by omega) (by omega) sourceFields[i.val] (hs₀ i.val i.isLt) (hs₁ i.val i.isLt)
  choose values hctor hsource htarget using hresult
  let newFields := List.ofFn values
  have hlenNew : sourceFields.length = newFields.length := by simp [newFields]
  have hcr : ConstructorRefines D (.cons T c αs τs initialFields)
      (.cons T c αs τs newFields) := by
    rw [ConstructorRefines]
    refine ⟨rfl, rfl, rfl, rfl, hlen₀.symm.trans hlenNew, ?_⟩
    intro i hi hi'
    have hiSource : i < sourceFields.length := by omega
    simpa only [newFields, List.getElem_ofFn] using hctor ⟨i, hiSource⟩
  refine ⟨_, hcr, hrebuild newFields hlenNew ?_, ?_⟩
  · intro i hi
    simpa only [newFields, List.getElem_ofFn] using hsource ⟨i, hi⟩
  · refine .cons rfl rfl hheader (hlenNew.symm.trans hlen₁) ?_
    intro i hi
    have hiSource : i < sourceFields.length := by omega
    simpa only [newFields, List.getElem_ofFn] using htarget ⟨i, hiSource⟩

private theorem SharedSubtype.cons_pullback_form
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial : Value}
    {T : String} {c : Nat} {βs : List (Option Lifetime)}
    {υs oldFields targetFields : List Value}
    (hD : D.WellFormed) (hw : initial.WellFormed D Δ)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hbase : SharedSubtype D Δ Γ initial (.cons T c βs υs oldFields))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.cons T c βs υs targetFields)) :
    ∃ αs τs initialFields,
      ConstructorRefines D initial (.cons T c αs τs initialFields) ∧
      SharedSubtype D Δ Γ (.cons T c αs τs initialFields) (.cons T c βs υs oldFields) ∧
      SharedSubtype D Δ Γ source (.cons T c αs τs initialFields) := by
  cases hbase with
  | refl he =>
      subst initial
      exact ⟨_, _, _, .refl D _, .refl rfl, hold⟩
  | cons hv ht hh hlen hs =>
      subst initial
      cases ht
      exact ⟨_, _, _, .refl D _, .cons rfl rfl hh hlen hs, hold⟩
  | adtStruct hv ht hd hn hh hf hlen hs =>
      subst initial
      cases ht
      subst hf
      refine ⟨_, _, _, ConstructorRefines.fold hd (by omega),
        .cons rfl rfl hh hlen hs, ?_⟩
      exact hold.select_constructor hD hd hw hnew
  | mutLoanDeadLeft hv ht hd hs => exact (hmut _ _ hv).elim
  | shrLoanLeft hv ht hs => exact (hshared _ _ hv).elim
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRight | shrLoanRight
  | adt | consAdt => simp_all only [reduceCtorEq]

private theorem SharedSubtype.adt_pullback_form
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial : Value}
    {T : String} {T_d : TypeDecl} {c : Nat} {βs : List (Option Lifetime)}
    {υs targetFields : List Value}
    (hD : D.WellFormed) (hw : initial.WellFormed D Δ)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hbase : SharedSubtype D Δ Γ initial (.adt T βs υs))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.cons T c βs υs targetFields)) :
    ∃ αs τs initialFields,
      ConstructorRefines D initial (.cons T c αs τs initialFields) ∧
      SharedSubtype D Δ Γ (.cons T c αs τs initialFields)
        (.cons T c βs υs (T_d.fieldTypes c βs υs)) ∧
      SharedSubtype D Δ Γ source (.cons T c αs τs initialFields) := by
  have hwhole := hbase
  cases hbase with
  | refl he =>
      subst initial
      exact ⟨_, _, _, ConstructorRefines.fold hT hc, .refl rfl,
        hold.select_constructor hD hT hw hnew⟩
  | adt hv ht hd hla ha hlt hτ =>
      subst initial
      cases ht
      exact ⟨_, _, _, ConstructorRefines.fold hT hc,
        hwhole.unfold_constructor hD hT hw, hold.select_constructor hD hT hw hnew⟩
  | consAdt hv ht hd hh hn hf hlen hs =>
      subst initial
      cases ht
      cases hold.common_source_cons_index hnew
      exact ⟨_, _, _, .refl D _, hwhole.constructor_target hT, hold⟩
  | mutLoanDeadLeft hv ht hd hs => exact (hmut _ _ hv).elim
  | shrLoanLeft hv ht hs => exact (hshared _ _ hv).elim
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRight | shrLoanRight
  | cons | adtStruct => simp_all only [reduceCtorEq]

private theorem SharedSubtype.box_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (h : SharedSubtype D Δ Γ source (.box target)) :
    ∃ inner, source = .box inner ∧ SharedSubtype D Δ Γ inner target := by
  cases h with
  | refl he => exact ⟨target, he, .refl rfl⟩
  | box hv ht hs => cases ht; exact ⟨_, hv, hs⟩
  | mutLoanDeadLeft hv ht hd hs => exact (hmut _ _ hv).elim
  | shrLoanLeft hv ht hs => exact (hshared _ _ hv).elim
  | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

private theorem SharedSubtype.mutBorrow_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise target : Value} {β : Lifetime}
    (hΓ : LLBCA.LftCtxWellFormed Γ) (hl : LftLive Γ β)
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise target)) :
    ∃ α p inner, source = .mutBorrow (some α) p inner ∧
      LftGe Γ (some α) (some β) ∧ Compat D p promise ∧ SharedSubtype D Δ Γ inner target := by
  cases h with
  | refl he => exact ⟨β, promise, target, he, .refl rfl, .refl rfl, .refl rfl⟩
  | mutBorrow hv ht hge hc hs =>
      cases ht
      rename_i α p inner
      cases α with
      | none => exact (hΓ.not_le_none hl hge).elim
      | some α => exact ⟨α, p, inner, hv, hge, hc, hs⟩
  | mutBorrowDeadRight ht hd hc =>
      cases ht
      exact (hΓ.not_live_of_dead hd hl).elim
  | mutLoanDeadLeft hv ht hd hs => exact (hmut _ _ hv).elim
  | shrLoanLeft hv ht hs => exact (hshared _ _ hv).elim
  | shrBorrow | mutLoan | shrLoan | box | tuple | bot | shrBorrowDeadRight
  | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtype.shrBorrow_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {β : Lifetime}
    (hΓ : LLBCA.LftCtxWellFormed Γ) (hl : LftLive Γ β)
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some β) target)) :
    ∃ α inner, source = .shrBorrow (some α) inner ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ inner target := by
  cases h with
  | refl he => exact ⟨β, target, he, .refl rfl, .refl rfl⟩
  | shrBorrow hv ht hge hs =>
      cases ht
      rename_i α inner
      cases α with
      | none => exact (hΓ.not_le_none hl hge).elim
      | some α => exact ⟨α, inner, hv, hge, hs⟩
  | shrBorrowDeadRight ht hd hc =>
      cases ht
      exact (hΓ.not_live_of_dead hd hl).elim
  | mutLoanDeadLeft hv ht hd hs => exact (hmut _ _ hv).elim
  | shrLoanLeft hv ht hs => exact (hshared _ _ hv).elim
  | mutBorrow | mutLoan | shrLoan | box | tuple | bot | mutBorrowDeadRight
  | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [reduceCtorEq]

private theorem SharedSubtype.tuple_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value} {types : List Value}
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (h : SharedSubtype D Δ Γ source (.tuple types)) :
    ∃ fields, source = .tuple fields ∧ ∃ hlen : fields.length = types.length,
      ∀ i (hi : i < fields.length), SharedSubtype D Δ Γ fields[i] types[i] := by
  cases h with
  | refl he => exact ⟨types, he, rfl, fun i hi => .refl rfl⟩
  | tuple hv ht hlen hs => cases ht; exact ⟨_, hv, hlen, hs⟩
  | mutLoanDeadLeft hv ht hd hs => exact (hmut _ _ hv).elim
  | shrLoanLeft hv ht hs => exact (hshared _ _ hv).elim
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRight | shrLoanRight
  | adt | cons | consAdt | adtStruct => simp_all only [reduceCtorEq]

/-- Pull constructor-only information into a second, already narrower view,
    retaining its own arguments. The common source rules out incompatible
    constructor choices. -/
theorem SharedSubtype.constructor_pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source initial base target : Value}
    (hD : D.WellFormed) (hΓ : LLBCA.LftCtxWellFormed Γ)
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
  have hhead := hbase.constructor_head hΓ hli hlb (hctor.head_of_ne hchanged)
  have hws := (hold.wellFormed_iff hD).mpr hw
  have hwb := (hbase.wellFormed_iff hD).mp hw
  have hlt := (hctor.initial_support hD hwb).1 Γ hlb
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
          constructor_pullback hD hΓ hwi hli.2 hlb hb hctor hs hnew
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
      constructor_pullback hD hΓ hwi hli.2 hlb hb hctor hs hnew
    have hc' : ConstructorRefines D (.shrLoan α inner) (.shrLoan α ζ) := by
      rw [ConstructorRefines]
      exact ⟨rfl, hc⟩
    exact ⟨_, hc', .shrLoanRight rfl rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hmutS : ∃ α v, source = .mutLoan α v
  · obtain ⟨α, inner, rfl⟩ := hmutS
    have hd := hold.constructor_mutLoan_dead rfl hΓ hli hhead
    have hwi := Value.WellFormed.mutLoan_iff.mp hws
    have hs := SharedSubtype.trans hD hwi
      (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hold
    have ht := SharedSubtype.trans hD hwi
      (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hΓ hw hli hlb hbase hctor hs ht
    exact ⟨ζ, hc, .mutLoanDeadLeft rfl rfl hd hs, ht⟩
  by_cases hshrS : ∃ α v, source = .shrLoan α v
  · obtain ⟨α, inner, rfl⟩ := hshrS
    have hwi := Value.WellFormed.shrLoan_iff.mp hws
    have hs := SharedSubtype.trans hD hwi
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hold
    have ht := SharedSubtype.trans hD hwi
      (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hnew
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hD hΓ hw hli hlb hbase hctor hs ht
    exact ⟨ζ, hc, .shrLoanLeft rfl rfl hs, ht⟩
  have hmi : ∀ α v, initial ≠ .mutLoan α v := fun α v he => hmutI ⟨α, v, he⟩
  have hsi : ∀ α v, initial ≠ .shrLoan α v := fun α v he => hshrI ⟨α, v, he⟩
  have hms : ∀ α v, source ≠ .mutLoan α v := fun α v he => hmutS ⟨α, v, he⟩
  have hss : ∀ α v, source ≠ .shrLoan α v := fun α v he => hshrS ⟨α, v, he⟩
  unfold ConstructorRefines at hctor
  split at hctor
  case h_1 =>
      rename_i oldChild newChild
      obtain ⟨i, rfl, hbi⟩ := hbase.box_source hmi hsi
      obtain ⟨s, rfl, hsi⟩ := hold.box_source hms hss
      have hst := hnew.structural_components hΓ hlt
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback (source := s) (initial := i) (base := oldChild) (target := newChild)
          hD hΓ (Value.WellFormed.box_iff.mp hw)
          hli hlb hbi hctor hsi hst
      have hc' : ConstructorRefines D (.box i) (.box ζ) := by
        rw [ConstructorRefines]
        exact hc
      exact ⟨_, hc', .box rfl rfl hs, .box rfl rfl ht⟩
  case h_2 =>
      obtain ⟨rfl, rfl, hctor⟩ := hctor
      obtain ⟨a, p, i, rfl, hgeI, hpI, hbi⟩ := hbase.mutBorrow_source hΓ hlb.1 hmi hsi
      obtain ⟨b, q, s, rfl, hgeS, hpS, hsi⟩ := hold.mutBorrow_source hΓ hli.1 hms hss
      obtain ⟨hgeT, hpT, hst⟩ := hnew.structural_components hΓ hlt
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hΓ (Value.WellFormed.mutBorrow_iff.mp hw).2.2
          hli.2.2 hlb.2.2 hbi hctor hsi hst
      have hc' : ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, rfl, hc⟩
      exact ⟨_, hc', .mutBorrow rfl rfl hgeS hpS hs, .mutBorrow rfl rfl hgeI hpI ht⟩
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨a, i, rfl, hgeI, hbi⟩ := hbase.shrBorrow_source hΓ hlb.1 hmi hsi
      obtain ⟨b, s, rfl, hgeS, hsi⟩ := hold.shrBorrow_source hΓ hli.1 hms hss
      obtain ⟨hgeT, hst⟩ := hnew.structural_components hΓ hlt
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hΓ (Value.WellFormed.shrBorrow_iff.mp hw)
          hli.2 hlb.2 hbi hctor hsi hst
      have hc' : ConstructorRefines D (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        rw [ConstructorRefines]
        exact ⟨rfl, hc⟩
      exact ⟨_, hc', .shrBorrow rfl rfl hgeS hs, .shrBorrow rfl rfl hgeI ht⟩
  case h_4 =>
      have hb := SharedSubtype.trans hD hw hbase
        (SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      have ht := SharedSubtype.trans hD hws hnew
        (SharedSubtype.mutLoanDeadLeft rfl rfl (.empty) (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hΓ hw hli hlb.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩
  case h_5 =>
      obtain ⟨rfl, hctor⟩ := hctor
      have hb := SharedSubtype.trans hD hw hbase
        (SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      have ht := SharedSubtype.trans hD hws hnew
        (SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      obtain ⟨ζ, hc, hs, ht⟩ :=
        constructor_pullback hD hΓ hw hli hlb.2 hb hctor hold ht
      exact ⟨ζ, hc, hs, .shrLoanRight rfl rfl ht⟩
  case h_6 =>
      obtain ⟨hlenBT, hcf⟩ := hctor
      rename_i baseFields targetFields
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi
      obtain ⟨sourceFields, rfl, hlenSI, hsi⟩ := hold.tuple_source hms hss
      obtain ⟨hlenST, hst⟩ := hnew.structural_components hΓ hlt
      have hresult (i : Fin targetFields.length) :
          ∃ ζ, ConstructorRefines D initialFields[i.val] ζ ∧
            SharedSubtype D Δ Γ sourceFields[i.val] ζ ∧
            SharedSubtype D Δ Γ ζ targetFields[i.val] := by
        have hiNew := i.isLt
        have hiInitial : i.val < initialFields.length := by omega
        have hiBase : i.val < baseFields.length := by omega
        have hiSource : i.val < sourceFields.length := by omega
        exact constructor_pullback hD hΓ
          ((Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hiInitial))
          (Values.AllValidLifetimes.getElem hli i.val hiInitial)
          (Values.AllValidLifetimes.getElem hlb i.val hiBase)
          (hbi i.val hiInitial) (hcf i.val hiNew hiBase)
          (hsi i.val hiSource) (hst i.val hiSource)
      choose values hcr hs ht using hresult
      let newFields := List.ofFn values
      have hlenNew : newFields.length = targetFields.length := by simp [newFields]
      have hc : ConstructorRefines D (.tuple initialFields) (.tuple newFields) := by
        rw [ConstructorRefines]
        refine ⟨by omega, ?_⟩
        intro i hi hi'
        have hiNew : i < targetFields.length := by omega
        simpa only [newFields, List.getElem_ofFn] using hcr ⟨i, hiNew⟩
      refine ⟨_, hc, .tuple rfl rfl (by omega) ?_, .tuple rfl rfl hlenNew ?_⟩
      · intro i hi
        have hiNew : i < targetFields.length := by omega
        simpa only [newFields, List.getElem_ofFn] using hs ⟨i, hiNew⟩
      · intro i hi
        have hiNew : i < targetFields.length := by omega
        simpa only [newFields, List.getElem_ofFn] using ht ⟨i, hiNew⟩
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, rfl, hlenBT, hcf⟩ := hctor
      rename_i baseFields U n βs υs targetFields
      obtain ⟨αs, τs, initialFields, hform, hbase', hold'⟩ :=
        hbase.cons_pullback_form hD hw hmi hsi hold hnew
      have hw' := (hform.sharedSubtype (Δ := Δ) (Γ := Γ) |>.wellFormed_iff hD).mpr hw
      have hli' := (hform.initial_support hD hw).1 Γ hli
      obtain ⟨hT, hc, hheader, hlenIB, hbi⟩ := hbase'.structural_components hΓ hlb
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hΓ hlt hms hss hnew hheader (by
          intro i hiInitial hiNew field hs ht
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback hD hΓ
            ((Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli'.2.2 i hiInitial)
            (Values.AllValidLifetimes.getElem hlb.2.2 i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) hs ht)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, rfl, T_d, hT, hc, hlenBT, hcf⟩ := hctor
      rename_i U n βs υs targetFields
      obtain ⟨αs, τs, initialFields, hform, hbase', hold'⟩ :=
        hbase.adt_pullback_form hD hw hmi hsi hT hc hold hnew
      have hw' := (hform.sharedSubtype (Δ := Δ) (Γ := Γ) |>.wellFormed_iff hD).mpr hw
      have hli' := (hform.initial_support hD hw).1 Γ hli
      have hlb' := ((ConstructorRefines.fold hT hc).initial_support hD hwb).1 Γ hlb
      obtain ⟨hT', hc', hheader, hlenIB, hbi⟩ := hbase'.structural_components hΓ hlb'
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hΓ hlt hms hss hnew hheader (by
          intro i hiInitial hiNew field hs ht
          have hiBase : i < (T_d.fieldTypes n βs υs).length := by omega
          exact constructor_pullback hD hΓ
            ((Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (Values.AllValidLifetimes.getElem hli'.2.2 i hiInitial)
            (Values.AllValidLifetimes.getElem hlb'.2.2 i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) hs ht)
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_9 =>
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
    (hΓ : LftCtxWellFormed Γ) (hw : v.WellFormed D Δ Γ Α allow)
    (hvl : v.AllValidLifetimes Γ) (htl : τ.AllValidLifetimes Γ) (hh : τ.ConstructorHead)
    (hchild : ∀ e child, v.preparationChild ≠ some (e, child))
    (hcyclic : ∀ vis ℓ α future suffix, v ≠ .cyclicMutLoan vis ℓ α future suffix)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    match τ with
    | .box _ => ∃ child, v = .box child
    | .tuple _ => ∃ fields, v = .tuple fields
    | .mutBorrow (some _) _ _ =>
        (∃ ℓ α₀ α promise child, v = .mutBorrow ℓ α₀ α promise child) ∨
        (∃ ℓ α promise current child, v = .cyclicMutBorrow ℓ α promise current child)
    | .shrBorrow (some _) _ =>
        ∃ ℓ P α₀ initial α current, v = .shrBorrow ℓ P α₀ initial α current
    | .cons T c _ _ _ => ∃ cons αs τs fields, v = .adt T (some c) cons αs τs fields
    | _ => True := by
  cases h with
  | lit hv ht => simp only [BC.Literal.Val.toType] at ht; cases ht; trivial
  | var hv ht hx | adt hv ht hd hc hn hi hf hlen hs
  | fakeMutLoan hv ht hle hs | shrLoan hv ht hs | botBot hv ht hc
  | bot ht hc | mutLoanRight ht hs | shrLoanRight ht hs =>
      cases ht
      trivial
  | tuple hv ht hlen hs => cases ht; exact ⟨_, hv⟩
  | box hv ht hs => cases ht; exact ⟨_, hv⟩
  | cons hv ht hc hlen hs => cases ht; exact ⟨_, _, _, _, hv⟩
  | mutBorrow hv ht hge hc hs =>
      cases ht
      rename_i ℓ α₀ α β promise promise' target child
      cases β with
      | none => trivial
      | some β => exact .inl ⟨ℓ, α₀, α, promise, child, hv⟩
  | cyclicMutBorrow hv ht hge hc hs =>
      cases ht
      rename_i ℓ α β promise current promise' target child
      cases β with
      | none => trivial
      | some β => exact .inr ⟨ℓ, α, promise, current, child, hv⟩
  | shrBorrow hv ht hge hs =>
      cases ht
      rename_i ℓ P α₀ initial α β current target
      cases β with
      | none => trivial
      | some β => exact ⟨ℓ, P, α₀, initial, α, current, hv⟩
  | deadMutBorrow hv ht hge hc hs =>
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
          exact (hΓ.not_live_of_dead (.leDead hd hge) htl.1).elim
  | deadShrBorrow hv ht hge hs =>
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
          exact (hΓ.not_live_of_dead (.leDead hd hge) htl.1).elim
  | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs =>
      exact (hchild _ _ (by rw [hv]; rfl)).elim
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
      subst v
      exact (UsableSharedLifetime.not_dead hΓ ⟨_, hvl.1, hle⟩
        (hs.constructor_mutLoan_dead rfl hΓ htl hh)).elim
  | cyclicMutLoan hv hm hs => exact (hcyclic _ _ _ _ _ hv).elim
  | mutBorrowDeadRight ht hd hc =>
      cases ht
      rename_i α promise current
      cases α with
      | none => trivial
      | some α => exact (hΓ.not_live_of_dead hd htl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      cases ht
      rename_i α current
      cases α with
      | none => trivial
      | some α => exact (hΓ.not_live_of_dead hd htl.1).elim

private theorem SharedSubtypeVT.box_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.box v) (.box τ)) :
    SharedSubtypeVT D Δ Γ v τ := by
  cases h with
  | box hv ht hs => cases hv; cases ht; exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
  | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.mutBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {α : Option Lifetime} {promise p τ : BC.Value} {child : Value}
    (hΓ : LftCtxWellFormed Γ) (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ (.mutBorrow ℓ α₀ α promise child) (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ BC.Compat D promise p ∧ SharedSubtypeVT D Δ Γ child τ := by
  cases h with
  | mutBorrow hv ht hge hc hs => cases hv; cases ht; exact ⟨hge, hc, hs⟩
  | mutBorrowDeadRight ht hd hc => cases ht; exact (hΓ.not_live_of_dead hd hl).elim
  | lit | var | tuple | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
  | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | shrBorrowDeadRight => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.cmb_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {β : Lifetime}
    {α : Option Lifetime} {promise current p τ : BC.Value} {child : Value}
    (hΓ : LftCtxWellFormed Γ) (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutBorrow ℓ α promise current child) (.mutBorrow (some β) p τ)) :
    BC.LftGe Γ α (some β) ∧ BC.Compat D promise p ∧ BC.SharedSubtype D Δ.toBC Γ current τ := by
  cases h with
  | cyclicMutBorrow hv ht hge hc hs => cases hv; cases ht; exact ⟨hge, hc, hs⟩
  | mutBorrowDeadRight ht hd hc => cases ht; exact (hΓ.not_live_of_dead hd hl).elim
  | lit | var | tuple | mutBorrow | deadMutBorrow | deadMutBorrowSkip
  | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | shrBorrowDeadRight => simp_all only [reduceCtorEq]

theorem SharedSubtypeVT.shrBorrow_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β : Lifetime}
    {P : Projs} {α : Option Lifetime} {initial current τ : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hl : BC.LftLive Γ β)
    (h : SharedSubtypeVT D Δ Γ (.shrBorrow ℓ P α₀ initial α current) (.shrBorrow (some β) τ)) :
    BC.LftGe Γ (some α₀) (some β) ∧ BC.SharedSubtype D Δ.toBC Γ initial τ := by
  cases h with
  | shrBorrow hv ht hge hs => cases hv; cases ht; exact ⟨hge, hs⟩
  | shrBorrowDeadRight ht hd hc => cases ht; exact (hΓ.not_live_of_dead hd hl).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
  | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
  | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.lift_cons_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {c : Nat} {cons : Bool} {αv αs βs : List (Option Lifetime)}
    {τv τs υs initialFields targetFields : List BC.Value} {values : List Value}
    (hold : SharedSubtypeVT D Δ Γ (.adt T (some c) cons αv τv values)
      (.cons T c αs τs initialFields))
    (hnew : SharedSubtypeVT D Δ Γ (.adt T (some c) cons αv τv values)
      (.cons T c βs υs targetFields))
    (hheader : BC.SharedSubtype D Δ.toBC Γ (.adt T αs τs) (.adt T βs υs))
    (hfields : ∀ i (hi : i < values.length) (hiI : i < initialFields.length)
      (hiNew : i < targetFields.length),
      ∃ ζ, BC.ConstructorRefines D initialFields[i] ζ ∧
        SharedSubtypeVT D Δ Γ values[i] ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ targetFields[i]) :
    ∃ ζ, BC.ConstructorRefines D (.cons T c αs τs initialFields) ζ ∧
      SharedSubtypeVT D Δ Γ (.adt T (some c) cons αv τv values) ζ ∧
      BC.SharedSubtype D Δ.toBC Γ ζ (.cons T c βs υs targetFields) := by
  obtain ⟨hc, hlenI, hsI⟩ := hold.cons_fields
  obtain ⟨hc', hlenNew, hsNew⟩ := hnew.cons_fields
  have hresult (i : Fin values.length) :
      ∃ ζ, BC.ConstructorRefines D initialFields[i.val] ζ ∧
        SharedSubtypeVT D Δ Γ values[i.val] ζ ∧
        BC.SharedSubtype D Δ.toBC Γ ζ targetFields[i.val] :=
    hfields i.val i.isLt (by omega) (by omega)
  choose types hctor hsource htarget using hresult
  let newFields := List.ofFn types
  have hlen : values.length = newFields.length := by simp [newFields]
  have hcr : BC.ConstructorRefines D (.cons T c αs τs initialFields)
      (.cons T c αs τs newFields) := by
    rw [BC.ConstructorRefines]
    refine ⟨rfl, rfl, rfl, rfl, hlenI.symm.trans hlen, ?_⟩
    intro i hi hi'
    have hiValue : i < values.length := by omega
    simpa only [newFields, List.getElem_ofFn] using hctor ⟨i, hiValue⟩
  refine ⟨_, hcr, .cons rfl rfl hc hlen ?_,
    .cons rfl rfl hheader (hlen.symm.trans hlenNew) ?_⟩
  · intro i hi
    simpa only [newFields, List.getElem_ofFn] using hsource ⟨i, hi⟩
  · intro i hi
    have hiValue : i < values.length := by omega
    simpa only [newFields, List.getElem_ofFn] using htarget ⟨i, hiValue⟩

private theorem SharedSubtypeVT.adt_pullback_form
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αv βs : List (Option Lifetime)} {τv υs targetFields : List BC.Value}
    {values : List Value} {initial : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hr : EnvRead Ω pre (.adt T (some c) cons αv τv values))
    (hw : initial.WellFormed D Δ.toBC)
    (hmut : ∀ α v, initial ≠ .mutLoan α v)
    (hshared : ∀ α v, initial ≠ .shrLoan α v)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial (.adt T βs υs))
    (hold : SharedSubtypeVT D Δ Γ (.adt T (some c) cons αv τv values) initial)
    (hnew : SharedSubtypeVT D Δ Γ (.adt T (some c) cons αv τv values)
      (.cons T c βs υs targetFields)) :
    ∃ αs τs initialFields,
      BC.ConstructorRefines D initial (.cons T c αs τs initialFields) ∧
      BC.SharedSubtype D Δ.toBC Γ (.cons T c αs τs initialFields)
        (.cons T c βs υs (T_d.fieldTypes c βs υs)) ∧
      SharedSubtypeVT D Δ Γ (.adt T (some c) cons αv τv values)
        (.cons T c αs τs initialFields) := by
  have hwhole := hbase
  cases hbase with
  | refl he =>
      subst initial
      exact ⟨_, _, _, BC.ConstructorRefines.fold hT hc, .refl rfl, hold.adt_constructor hT⟩
  | adt hv ht hd hla ha hlt hτ =>
      subst initial
      cases ht
      exact ⟨_, _, _, BC.ConstructorRefines.fold hT hc,
        hwhole.unfold_constructor hwf.declsWf hT hw, hold.adt_constructor hT⟩
  | consAdt hv ht hd hh hn hf hlen hs =>
      subst initial
      cases ht
      cases hold.cons_index_eq hwf hr hnew
      exact ⟨_, _, _, .refl D _, hwhole.constructor_target hT, hold⟩
  | mutLoanDeadLeft hv ht hd hs => exact (hmut _ _ hv).elim
  | shrLoanLeft hv ht hs => exact (hshared _ _ hv).elim
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRight | shrLoanRight
  | cons | adtStruct => simp_all only [reduceCtorEq]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Supported constructor information pulls back into the actual intermediate
    initial, including retained and transparent runtime values. -/
theorem SharedSubtypeVT.constructor_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path}
    {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω pre v)
    (hw : initial.WellFormed D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.ConstructorRefines D base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.ConstructorRefines D initial ζ ∧ SharedSubtypeVT D Δ Γ v ζ ∧
      BC.SharedSubtype D Δ.toBC Γ ζ target := by
  classical
  by_cases hready : BC.SharedSubtype D Δ.toBC Γ initial target
  · exact ⟨initial, .refl D initial, hold, hready⟩
  have hD := hwf.declsWf
  have hΓ := hwf.lftWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  have hchanged : target ≠ base := by
    intro he
    subst target
    exact hready hbase
  have hheadB := hctor.head_of_ne hchanged
  have hheadI := hbase.constructor_head hΓ hli hlb hheadB
  have hwb := (hbase.wellFormed_iff hD).mp hw
  have hlt := (hctor.initial_support hD hwb).1 Γ hlb
  have hheadT :=
    (hctor.sharedSubtype (Δ := Δ.toBC)).constructor_head hΓ hlt hlb hheadB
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
  by_cases hchild : ∃ e child, v.preparationChild = some (e, child)
  · obtain ⟨e, child, hdesc⟩ := hchild
    have hs := hold.constructor_child hdesc hvw hvl hΓ hli hheadI
    have ht := hnew.constructor_child hdesc hvw hvl hΓ hlt hheadT
    have hsize := Value.preparationChild_size hdesc
    obtain ⟨ζ, hc, hs, ht⟩ :=
      constructor_pullback hwf (hr.append (Value.preparationChild_read hdesc))
        hw hli hlb hbase hctor hs ht
    exact ⟨ζ, hc, hs.preparation_parent hdesc, ht⟩
  by_cases hcyclic : ∃ vis ℓ α future suffix, v = .cyclicMutLoan vis ℓ α future suffix
  · obtain ⟨vis, ℓ, α, future, suffix, rfl⟩ := hcyclic
    have hs := hold.cml_constructor_base rfl hvw hD hΓ hli hheadI
    have ht := hnew.cml_constructor_base rfl hvw hD hΓ hlt hheadT
    obtain ⟨ζ, hc, hs, ht⟩ :=
      BC.SharedSubtype.constructor_pullback hD hΓ hw hli hlb hbase hctor hs ht
    exact ⟨ζ, hc, .cyclicMutLoan (β := none) rfl (List.mem_cons_self)
      (.mutLoanDeadLeft rfl rfl (.empty) hs), ht⟩
  have hmi : ∀ α v, initial ≠ .mutLoan α v := fun α v he => hmutI ⟨α, v, he⟩
  have hsi : ∀ α v, initial ≠ .shrLoan α v := fun α v he => hshrI ⟨α, v, he⟩
  have hnc : ∀ e child, v.preparationChild ≠ some (e, child) :=
    fun e child he => hchild ⟨e, child, he⟩
  have hncy : ∀ vis ℓ α future suffix, v ≠ .cyclicMutLoan vis ℓ α future suffix :=
    fun vis ℓ α future suffix he => hcyclic ⟨vis, ℓ, α, future, suffix, he⟩
  unfold BC.ConstructorRefines at hctor
  split at hctor
  case h_1 =>
      rename_i oldChild newChild
      obtain ⟨i, rfl, hbi⟩ := hbase.box_source hmi hsi
      obtain ⟨child, rfl⟩ := hold.constructor_source hΓ hvw hvl hli hheadI hnc hncy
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
      obtain ⟨a, p, i, rfl, hgeI, hpI, hbi⟩ := hbase.mutBorrow_source hΓ hlb.1 hmi hsi
      rcases hold.constructor_source hΓ hvw hvl hli hheadI hnc hncy with
        ⟨ℓ, α₀, α, promise, child, rfl⟩ | ⟨ℓ, α, promise, current, child, rfl⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.mutBorrow_components hΓ hli.1
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.mutBorrow_components hΓ hlt.1
        obtain ⟨ζ, hc, hs, ht⟩ :=
          constructor_pullback hwf (hr.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
            (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2
            hli.2.2 hlb.2.2 hbi hctor hsI hsT
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        exact ⟨_, hc', .mutBorrow rfl rfl hgeS hpS hs, .mutBorrow rfl rfl hgeI hpI ht⟩
      · obtain ⟨hgeS, hpS, hsI⟩ := hold.cmb_components hΓ hli.1
        obtain ⟨hgeT, hpT, hsT⟩ := hnew.cmb_components hΓ hlt.1
        obtain ⟨ζ, hc, hs, ht⟩ :=
          BC.SharedSubtype.constructor_pullback hD hΓ
            (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2
            hli.2.2 hlb.2.2 hbi hctor hsI hsT
        have hc' :
            BC.ConstructorRefines D (.mutBorrow (some a) p i) (.mutBorrow (some a) p ζ) := by
          rw [BC.ConstructorRefines]
          exact ⟨rfl, rfl, hc⟩
        exact ⟨_, hc', .cyclicMutBorrow rfl rfl hgeS hpS hs, .mutBorrow rfl rfl hgeI hpI ht⟩
  case h_3 =>
      obtain ⟨rfl, hctor⟩ := hctor
      obtain ⟨a, i, rfl, hgeI, hbi⟩ := hbase.shrBorrow_source hΓ hlb.1 hmi hsi
      obtain ⟨ℓ, P, α₀, stored, α, current, rfl⟩ :=
        hold.constructor_source hΓ hvw hvl hli hheadI hnc hncy
      obtain ⟨hgeS, hsI⟩ := hold.shrBorrow_components hΓ hli.1
      obtain ⟨hgeT, hsT⟩ := hnew.shrBorrow_components hΓ hlt.1
      obtain ⟨ζ, hc, hs, ht⟩ :=
        BC.SharedSubtype.constructor_pullback hD hΓ
          (BC.Value.WellFormed.shrBorrow_iff.mp hw) hli.2 hlb.2 hbi hctor hsI hsT
      have hc' : BC.ConstructorRefines D (.shrBorrow (some a) i) (.shrBorrow (some a) ζ) := by
        rw [BC.ConstructorRefines]
        exact ⟨rfl, hc⟩
      exact ⟨_, hc', .shrBorrow rfl rfl hgeS hs, .shrBorrow rfl rfl hgeI ht⟩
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
      obtain ⟨initialFields, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmi hsi
      obtain ⟨values, rfl⟩ := hold.constructor_source hΓ hvw hvl hli hheadI hnc hncy
      obtain ⟨hlenVI, hsI⟩ := hold.tuple_fields
      obtain ⟨hlenVT, hsT⟩ := hnew.tuple_fields
      have hresult (i : Fin values.length) :
          ∃ ζ, BC.ConstructorRefines D initialFields[i.val] ζ ∧
            SharedSubtypeVT D Δ Γ values[i.val] ζ ∧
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
      obtain ⟨rfl, rfl, rfl, rfl, hlenBT, hcf⟩ := hctor
      rename_i baseFields U n βs υs targetFields
      obtain ⟨αs, τs, initialFields, hform, hbase', hnorm⟩ :=
        hbase.cons_pullback_form hD hw hmi hsi (BC.SharedSubtype.refl rfl) hbase
      obtain ⟨cons, αv, τv, values, rfl⟩ :=
        hnew.constructor_source hΓ hvw hvl hlt hheadT hnc hncy
      have hold' := SharedSubtypeVT.trans hD hvw hold hnorm
      have hw' := (hform.sharedSubtype (Δ := Δ.toBC) (Γ := Γ) |>.wellFormed_iff hD).mpr hw
      have hli' := (hform.initial_support hD hw).1 Γ hli
      obtain ⟨hT, hc, hheader, hlenIB, hbi⟩ := hbase'.structural_components hΓ hlb
      obtain ⟨hcompI, hlenVI, hsI⟩ := hold'.cons_fields
      obtain ⟨hcompT, hlenVT, hsT⟩ := hnew.cons_fields
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < baseFields.length := by omega
          exact constructor_pullback hwf
            (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)))
            ((BC.Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (BC.Values.AllValidLifetimes.getElem hli'.2.2 i hiInitial)
            (BC.Values.AllValidLifetimes.getElem hlb.2.2 i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) (hsI i hiValue) (hsT i hiValue))
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_8 =>
      obtain ⟨rfl, rfl, rfl, T_d, hT, hc, hlenBT, hcf⟩ := hctor
      rename_i U n βs υs targetFields
      obtain ⟨cons, αv, τv, values, rfl⟩ :=
        hnew.constructor_source hΓ hvw hvl hlt hheadT hnc hncy
      obtain ⟨αs, τs, initialFields, hform, hbase', hold'⟩ :=
        hold.adt_pullback_form hwf hr hw hmi hsi hT hc hbase hnew
      have hw' := (hform.sharedSubtype (Δ := Δ.toBC) (Γ := Γ) |>.wellFormed_iff hD).mpr hw
      have hli' := (hform.initial_support hD hw).1 Γ hli
      have hlb' := ((BC.ConstructorRefines.fold hT hc).initial_support hD hwb).1 Γ hlb
      obtain ⟨hT', hc', hheader, hlenIB, hbi⟩ := hbase'.structural_components hΓ hlb'
      obtain ⟨hcompI, hlenVI, hsI⟩ := hold'.cons_fields
      obtain ⟨hcompT, hlenVT, hsT⟩ := hnew.cons_fields
      obtain ⟨ζ, hc, hs, ht⟩ :=
        hold'.lift_cons_pullback hnew hheader (by
          intro i hiValue hiInitial hiNew
          have hiBase : i < (T_d.fieldTypes n βs υs).length := by omega
          exact constructor_pullback hwf
            (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiValue) rfl (.base rfl rfl)))
            ((BC.Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hiInitial))
            (BC.Values.AllValidLifetimes.getElem hli'.2.2 i hiInitial)
            (BC.Values.AllValidLifetimes.getElem hlb'.2.2 i hiBase)
            (hbi i hiInitial) (hcf i hiNew hiBase) (hsI i hiValue) (hsT i hiValue))
      exact ⟨ζ, hform.trans hc, hs, ht⟩
  case h_9 =>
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
