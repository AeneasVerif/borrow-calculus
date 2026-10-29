module

public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.ExtMonoMu
public import BorrowCheck.BC.Proofs.ExtSubtyping

@[expose] public section

/-!
# Forgettability of the instantiated field types of a constructor with existential lifetimes

`TypeDecl.fieldTypes_forgettableLC` (Substitution.lean) hands the forgettability of a folded ADT
down to its instantiated field types, for constructors without existential lifetimes. Here the
existential lifetimes are instantiated by arbitrary optional lifetimes `γ?⃗`: the well-formed
forgettability conditions check the declared fields in `Γ_n` (`TypeDecl.ctorLftCtx`), where the
existential lifetimes are live and unconstrained, so the instantiation needs no condition on
`γ?⃗` (in particular, a field borrowing at an existential lifetime instantiated by a hidden
lifetime needs no condition on it). The instantiation is `Value.substDecl` at the binders
`T_d.ctorBinders n` of the constructor.

Proof-only. -/

namespace BorrowCheck.BC

/-- The lifetime arguments of the binders of a constructor at a bound lifetime of the
    declaration are those of the declaration. -/
theorem TypeDecl.lftArg_ctorBinders_bound {T_d : TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)} {a : Lifetime} (ha : a ∈ T_d.boundLifetimes) :
    (T_d.ctorBinders n).lftArg (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) a =
      T_d.lftArg αs a := by
  simp only [TypeDecl.lftArg, TypeDecl.ctorBinders, List.findIdx?_append]
  cases hidx : T_d.lifetimes.findIdx? (fun b => b.name = a) with
  | some i =>
      have hi : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hidx).1
      simp only [Option.some_or, List.getElem?_append_left
        (show i < (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none)).length by simpa),
        List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  | none =>
      exfalso
      rw [List.findIdx?_eq_none_iff] at hidx
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      simpa using hidx b hb

/-- **The lifetime side of the instantiation of a constructor's binders**: the lifetime
    context `Γ_n` of the `n`-th constructor (bound and existential lifetimes live, the declared
    constraints) is simulated by any context entailing the declared constraints at the lifetime
    arguments `α?⃗`, whatever the instantiation `γ?⃗` of the existential lifetimes. -/
theorem LftSubstOk.of_entailed_ctor {T_d : TypeDecl} {hc : T_d.Consistent} {n : Nat}
    {Γ : LftCtx} {αs γs : List (Option Lifetime)}
    (hlft : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer)) :
    LftSubstOk (T_d.ctorBinders n) (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)
      (T_d.ctorLftCtx n hc) Γ := by
  have hdead : ∀ {α : Option Lifetime}, LftDead (T_d.ctorLftCtx n hc) α →
      LftDead Γ (α.bind ((T_d.ctorBinders n).lftArg
        (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs))) := by
    intro α hd
    cases hd with
    | @mem x hnot =>
        have hx : x ∉ (T_d.ctorBinders n).boundLifetimes := by
          rw [TypeDecl.boundLifetimes_ctorBinders]
          exact hnot
        simp only [Option.bind_some, TypeDecl.lftArg_none_of_not_bound hx]
        exact .empty
    | empty => exact .empty
  refine ⟨fun h => ?_, hdead⟩
  induction h with
  | refl heq => exact .refl (by rw [heq])
  | @assum a b hmem =>
      have hab := (LftConstraint.mem_toFinset T_d.boundLifetimes T_d.lifetimeConstraints
        hc.2.2.1 ⟨a, b⟩).mp hmem
      have hbound := hc.2.2.1 ⟨a, b⟩ hab
      simp only [Option.bind_some, TypeDecl.lftArg_ctorBinders_bound hbound.1,
        TypeDecl.lftArg_ctorBinders_bound hbound.2]
      exact hlft ⟨a, b⟩ hab
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

/-- The binders of the `n`-th constructor of a well-formed declaration have distinct names. -/
theorem TypeDecl.ctorBinders_nodup {T_d : TypeDecl} (hc : T_d.Consistent) {n : Nat}
    (hn : n < T_d.constructors.length) :
    ((T_d.ctorBinders n).lifetimes.map LftBinder.name).Nodup := by
  have hmem := TypeDecl.ctor_mem hn
  simp only [TypeDecl.ctorBinders, List.map_append, List.map_map]
  refine List.nodup_append.mpr ⟨hc.2.2.2.2.2.1, ?_, ?_⟩
  · simpa [Function.comp_def, TypeDecl.ctorExists] using (hc.2.2.2.1 _ hmem).1
  · intro a ha b hb hab
    subst hab
    simp only [List.mem_map, Function.comp_apply] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact (hc.2.2.2.1 _ hmem).2 _ hb (by simpa [TypeDecl.boundLifetimes] using ha)

/-- Every declared field type of a constructor is a `WfDeclTy` of the binders of the
    constructor, at covariant polarity (`DeclCtx.WellFormed.ctor_wfDeclTy` for a constructor
    with existential lifetimes). -/
theorem DeclCtx.WellFormed.ctor_wfDeclTy_binders {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) {n : Nat}
    (hn : n < U_d.constructors.length) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    WfDeclTy D .covariant (U_d.ctorBinders n) τ := by
  have hmem := TypeDecl.ctor_mem hn
  refine ⟨WfVariance.extendLfts (γs := U_d.ctorExists n) _ _ (Nat.lt_succ_self _)
      (hD.ctor_wfVariance hd n hτ), hD.ctor_wellFormed hd n hτ,
    hD.ctor_noEmptyLifetime hd n hτ, fun a ha => ?_, hD.ctor_fnVars hd n hτ⟩
  rw [TypeDecl.boundLifetimes_ctorBinders]
  exact ((hD.consistent hd).1 _ hmem τ hτ).1 ha

/-- **Every instantiated field type of a declared ADT is forgettable outside an indirection**,
    for any constructor and any instantiation `γ?⃗` of its existential lifetimes, as soon as the
    use site satisfies the mandatory constraints of the declaration (the premises of
    Forgettable-Adt): the counterpart of `TypeDecl.fieldTypes_forgettableLC` for constructors
    with existential lifetimes. No condition on `γ?⃗` is needed: the declared fields are
    forgettable in `Γ_n`, where the existential lifetimes are unconstrained. -/
theorem TypeDecl.fieldTypes_forgettable_exists {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs γs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ)
    (hτlc : ∀ v ∈ τs, v.ClosedIn [])
    (hlft : AdtLftForgettable D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → Forgettable D Δ Γ ∅ false τs[j])
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs γs) :
    Forgettable D Δ Γ ∅ false τ := by
  have hc := hD.consistent hd
  simp only [TypeDecl.fieldTypes] at hτ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp only [TypeDecl.ctor, List.getElem?_eq_none (Nat.le_of_not_lt hn),
      Option.getD_none] at hf
    simp at hf
  have hdecl : Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hc) ∅ false f :=
    (hD.1 T T_d hd).2.2.2.2.2.1.1 n hn f hf
  have hfw : f.WellFormed D T_d.tyVarCtx := hD.ctor_wellFormed hd n hf
  /- `AdtLftForgettable` only entails the declared constraints at a witness `αs'` the
     arguments may be weakened to: forgettability is obtained there first and pulled back
     along the resulting subtyping, the existential lifetimes being instantiated by `γs` on
     both sides. -/
  obtain ⟨T_dl, hdl, αs', hlenα, hcompα, hcons⟩ := hlft
  rw [hdl.unique hd] at hcompα hcons
  have hwτ : ∀ v ∈ τs, v.WellFormed D Δ := fun v hv =>
    Value.WellFormed.iff_closed_L.mpr ⟨hτlc v hv, hargs v hv⟩
  have hnd := TypeDecl.ctorBinders_nodup hc hn
  have hpad : ∀ (ls : List (Option Lifetime)) i, i < T_d.lifetimes.length →
      ((T_d.lifetimes.mapIdx (fun i _ => (ls[i]?).getD none) ++ γs)[i]?).getD none =
        (ls[i]?).getD none := by
    intro ls i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
  have hcomp : ∀ i (hi : i < (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).length),
      LftComp Γ ((T_d.ctorBinders n).lftVariance i)
        (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)[i]
        ((T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs)[i]'(by
          simpa using hi)) := by
    intro i hi
    have hi' : i < (T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs).length := by
      simpa using hi
    by_cases hiL : i < T_d.lifetimes.length
    case pos =>
      have h1 := hpad αs i hiL
      have h2 := hpad αs' i hiL
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at h1
      rw [List.getElem?_eq_getElem hi', Option.getD_some] at h2
      rw [h1, h2]
      have hv : (T_d.ctorBinders n).lftVariance i = T_d.lftVariance i := by
        simp only [TypeDecl.lftVariance, TypeDecl.ctorBinders,
          List.getElem?_append_left hiL]
      rw [hv]
      by_cases hlt : i < αs.length
      case pos =>
        rw [List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (show i < αs'.length by omega)]
        exact hcompα i hlt
      case neg =>
        rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (show αs'.length ≤ i by omega)]
        exact LftComp.refl_self
    case neg =>
      have hiL' : T_d.lifetimes.length ≤ i := by omega
      rw [List.getElem_append_right (by simpa using hiL'),
        List.getElem_append_right (by simpa using hiL')]
      simp only [List.length_mapIdx]
      exact LftComp.refl_self
  have hbridge := TypeDecl.lftArg_bridge (T_d := T_d.ctorBinders n) (Γ := Γ) hnd
    (αs := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)
    (αs' := T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs)
    (by simp) hcomp
  refine (Forgettable.substDeclTrans (Δ := Δ) hD
    (SubstHdrT.ofLft (T_d := T_d.ctorBinders n) (τs := τs)
      ⟨hD, hlen.symm, hlen.symm, hargs, hargs, rfl,
        fun v hv => hτlc v hv, fun v hv => hτlc v hv⟩ hwτ hc.2.2.2.2.2.2.1 hbridge)
    (Γ₀ := Γ) (Α₀ := ∅) (ins₀ := false)
    (g₀ := f.substDecl (T_d.ctorBinders n)
      ((T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs).map LftVar.ofOpt) τs) ?_
    (Ctx.Le.refl Γ) (hD.ctor_wfDeclTy_binders hd hn hf)).1 Variance.le_refl rfl
  refine Forgettable.substDeclCS_empty (Δ := Δ) hD hdecl Γ
    ⟨LftSubstOk.of_entailed_ctor hcons, ?_, le_of_eq hlen.symm,
      hwτ,
      fun a ha => Or.inl (by
        simpa [TypeDecl.tyVarCtx, TypeDecl.ctorBinders, TypeDecl.boundTypeVars] using ha)⟩ hfw
  intro a hb
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
  rcases hb with ⟨i, hi, _, _, _, heq⟩ | ⟨i, hi, hvi, heq⟩
  case inl => exact absurd heq (by simp)
  case inr =>
    injection heq with hname hcap
    subst hname
    have hiρ : i < τs.length := by omega
    have harg : (T_d.ctorBinders n).tyArg τs T_d.typeVars[i].name =
        T_d.tyArg τs T_d.typeVars[i].name := rfl
    rw [harg, TypeDecl.tyArg_getElem (T_d := T_d) hc.2.2.2.2.2.2.1 hi,
      List.getElem?_eq_getElem hiρ, Option.getD_some]
    exact hvars i hiρ hvi

/-- The lifetime premise of ExtForgettable-Adt in `ext(Γ)` is the one of Forgettable-Adt. -/
theorem ExtAdtLftForgettable.toPlain {D : DeclCtx} {Γ : ExtLftCtx} {T : String}
    {αs : List (Option Lifetime)} (h : ExtAdtLftForgettable D Γ T αs) :
    AdtLftForgettable D Γ.ctx T αs := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, -, hcons⟩ := h
  exact ⟨T_d, hd, αs', hlen, hcomp, hcons⟩

/-- **Forgettability of a folded ADT gives the extended forgettability of its instantiated field
    types** in `ext(Γ)`, for any constructor `n` and any instantiation `γ?⃗` of its existential
    lifetimes (with no condition on `γ?⃗`), at any `μ^?`. From ExtForgettable-Struct, the
    fields are forgotten as the premises say; from ExtForgettable-Adt, through the well-formed
    forgettability conditions of the declaration (`TypeDecl.fieldTypes_forgettable_exists`).

    The type arguments selected by the forget clause are required plainly forgettable
    (`hplain`): ExtForgettable-Adt only gives their extended forgettability in `ext(Γ)`, which
    does not imply the plain one (an extended kill chain may unfold a structure with existential
    lifetimes through a shared borrow, ExtSubtype-Shared-Adt-Struct-View, which plain subtyping
    cannot: `&β mut (&a S::0{&a int} | &a S)` with `struct S<∃e> { f: &'e int }`). Dropping
    `hplain` needs the instantiation of a declared field's plain forgettability by arguments
    that are only extended-forgettable (an extended counterpart of `Forgettable.substDeclCS`). -/
theorem ExtForgettable.adt_fieldTypes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {T : String}
    {T_d : TypeDecl} {αs γs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hf : ExtForgettable D Δ (.ext Γ) μ Α inside (.adt T (αs.map LftVar.ofOpt) τs))
    (hplain : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → Forgettable D Δ Γ ∅ false τs[j])
    (n : Nat) (μ' : Option Lifetime) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs γs) :
    ExtForgettable D Δ (.ext Γ) μ' Α inside τ := by
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hwτ, -⟩ := Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd'.unique hd
  cases hf with
  | adt hv _ _ _ _ _ hent _ =>
      injection hv with hT hα hτs
      rw [LftVar.map_ofOpt_inj] at hα
      subst hT hα hτs
      have hp := TypeDecl.fieldTypes_forgettable_exists hD hd hlenτ.symm
        (fun v hv => (hwτ v hv).toL) (fun v hv => (hwτ v hv).closed _) hent.toPlain hplain n hτ
      have hx := (hp.toExt.mu_plain ⟨rfl, rfl⟩ μ').change_alpha (Α' := Α)
        (fun β hβ => absurd hβ (Finset.notMem_empty β))
      cases inside with
      | false => exact hx
      | true => exact hx.inside_true
  | struct hv hd₂ _ _ hone hex _ _ hτf hsplit hlenΓ hfields =>
      injection hv with hT hα hτs
      rw [LftVar.map_ofOpt_inj] at hα
      subst hT hα hτs
      obtain rfl := hd.unique hd₂
      subst hτf
      have hn0 : n = 0 := by
        by_contra hn
        have hempty : T_d'.ctor n = ⟨[], []⟩ := by
          simp only [TypeDecl.ctor,
            List.getElem?_eq_none (show T_d'.constructors.length ≤ n by omega),
            Option.getD_none]
        simp [TypeDecl.fieldTypes, hempty] at hτ
      subst hn0
      rw [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτ
      rw [TypeDecl.fieldTypes_of_ctorExists_nil (γs := []) hex] at hfields
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
      have hkf : k < (T_d'.ctor 0).fields.length := by simpa using hk
      have hkΓ := hlenΓ ▸ hkf
      have hPk := ExtLftCtx.Plain.split ⟨rfl, rfl⟩ hsplit k hkΓ
      have hfk := hfields k hkΓ hk
      rw [hPk.eq_ext, hsplit.ctx_eq k hkΓ] at hfk
      exact hfk.mu_plain ⟨rfl, rfl⟩ μ'
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
  | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | cons hv | consExists hv
  | symbolic hv | ifThenElse hv => cases hv

end BorrowCheck.BC

end
