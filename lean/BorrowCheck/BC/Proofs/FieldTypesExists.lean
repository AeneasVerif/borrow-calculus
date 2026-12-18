/-
  BorrowCheck.BC.Proofs.FieldTypesExists — facts on `TypeDecl.fieldTypesExists` /
  `TypeDecl.substParamsExists` (the instantiation of the existential lifetimes of a
  constructor), ported from the self-referential branch, where they were stated on its
  5-argument `TypeDecl.fieldTypes`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.VarianceFnPtr

@[expose] public section

namespace BorrowCheck.BC

/-- The completion of an argument list of the declared arity is the list itself. -/
theorem TypeDecl.mapIdx_getD_of_length {T_d : TypeDecl} {L : Type} {αs : List (Option L)}
    (hlen : αs.length = T_d.lifetimes.length) :
    T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) = αs := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => ?_)
  simp [List.getElem?_eq_getElem h₂]

/-- A nonempty entry of the completion of an argument list is an entry of the list. -/
theorem TypeDecl.mem_of_mem_mapIdx_getD {T_d : TypeDecl} {L : Type} {αs : List (Option L)}
    {a : L} (h : some a ∈ T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none)) :
    some a ∈ αs := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_mapIdx] at he
  cases hαi : αs[i]? with
  | none => rw [hαi] at he; cases he
  | some b =>
      rw [hαi, Option.getD_some] at he
      subst he
      exact List.mem_of_getElem? hαi

/-- Without existential lifetimes, the instantiation of the binders of a constructor is the
    instantiation of the binders of the declaration, whatever the existential arguments. -/
theorem TypeDecl.substParamsExists_of_ctorExists_nil {T_d : TypeDecl} {n : Nat}
    (hex : T_d.ctorExists n = []) (αs : List (Option Lifetime)) (τs : List Ty)
    (γs : List (Option Lifetime)) :
    T_d.substParamsExists n αs τs γs = T_d.substParams αs τs := by
  simp only [TypeDecl.substParamsExists, TypeDecl.substParams, hex, List.append_nil,
    Subst.ofParams, Subst.mk.injEq, and_true]
  funext α
  split
  · rename_i i hi
    have hlt : i < T_d.lifetimes.length := by
      have := (List.findIdx?_eq_some_iff_getElem.mp hi).1
      simpa using this
    rw [List.getElem?_append_left (by simpa using hlt)]
    simp [hlt]
  · rfl

/-- **The instantiated field types of a constructor without existential lifetime** do not
    depend on the existential arguments. -/
theorem TypeDecl.fieldTypes_of_ctorExists_nil {T_d : TypeDecl} {n : Nat}
    (hex : T_d.ctorExists n = []) (αs : List (Option Lifetime)) (τs : List Ty)
    (γs : List (Option Lifetime)) :
    T_d.fieldTypesExists n αs τs γs = T_d.fieldTypes n αs τs := by
  simp only [TypeDecl.fieldTypesExists, TypeDecl.fieldTypes,
    TypeDecl.substParamsExists_of_ctorExists_nil hex]

/-- Instantiating the existential lifetimes with `∅`s is instantiating them with no
    argument: the instantiation of the binders of the declaration. -/
theorem TypeDecl.substParamsExists_replicate_none (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) (m : Nat) :
    T_d.substParamsExists n αs τs (List.replicate m none) = T_d.substParams αs τs := by
  simp only [TypeDecl.substParamsExists, TypeDecl.substParams, Subst.ofParams, Subst.mk.injEq,
    and_true]
  funext α
  rw [List.findIdx?_append]
  cases hi : (T_d.lifetimes.map LftBinder.name).findIdx? (fun β => decide (β = α)) with
  | some i =>
      have hlt : i < T_d.lifetimes.length := by
        have := (List.findIdx?_eq_some_iff_getElem.mp hi).1
        simpa using this
      simp only [Option.some_or]
      rw [List.getElem?_append_left (by simpa using hlt)]
      simp [hlt]
  | none =>
      simp only [Option.none_or]
      cases (T_d.ctorExists n).findIdx? (fun β => decide (β = α)) with
      | none => rfl
      | some j =>
          simp only [Option.map_some]
          rw [List.getElem?_append_right (by simp)]
          simp only [List.length_mapIdx, List.getElem?_replicate]
          split
          · rfl
          · rfl

/-- `fieldTypesExists` at `∅`-instantiated existential lifetimes is `fieldTypes`. -/
theorem TypeDecl.fieldTypesExists_replicate_none (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) (m : Nat) :
    T_d.fieldTypesExists n αs τs (List.replicate m none) = T_d.fieldTypes n αs τs := by
  simp only [TypeDecl.fieldTypesExists, TypeDecl.fieldTypes,
    TypeDecl.substParamsExists_replicate_none]

/-- There are as many instantiated field types as declared fields. -/
theorem TypeDecl.length_fieldTypesExists (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) (γs : List (Option Lifetime)) :
    (T_d.fieldTypesExists n αs τs γs).length = (T_d.ctor n).types.length := by
  simp [TypeDecl.fieldTypesExists]

/-- The binders instantiated in the fields of the `n`-th constructor of `T_d`: the
    lifetimes of `T_d` followed by the existential lifetimes of `T_d.C_n`, packaged as a
    type declaration (the variance of the existential lifetimes is never observed). -/
def TypeDecl.ctorBinders (T_d : TypeDecl) (n : Nat) : TypeDecl :=
  { T_d with
    lifetimes := T_d.lifetimes ++ (T_d.ctorExists n).map (fun γ => ⟨γ, .invariant⟩) }

/-- The instantiation of the binders of a constructor is the instantiation of the binders
    of `T_d.ctorBinders n`. -/
theorem TypeDecl.substParamsExists_eq_ctorBinders (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) (γs : List (Option Lifetime)) :
    T_d.substParamsExists n αs τs γs =
      (T_d.ctorBinders n).substParams
        (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) τs := by
  simp only [TypeDecl.substParamsExists, TypeDecl.substParams, TypeDecl.ctorBinders,
    List.map_append, List.map_map]
  congr 2
  exact (List.map_id' _).symm

/-- `fieldTypesExists` in the `substDecl` form of the self-referential branch. -/
theorem TypeDecl.fieldTypesExists_eq_substDecl (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) (γs : List (Option Lifetime)) :
    T_d.fieldTypesExists n αs τs γs =
      (T_d.ctor n).types.map (fun τ => τ.substDecl (T_d.ctorBinders n)
        ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt) τs) := by
  simp only [TypeDecl.fieldTypesExists, TypeDecl.substParamsExists_eq_ctorBinders]
  exact List.map_congr_left fun τ _ => Ty.subst_substParams _ _ τs τ

/-- The binders of a constructor of a consistent declaration have pairwise distinct
    names: those of the declaration, then its existential lifetimes. -/
theorem TypeDecl.ctorBinders_lifetimes_nodup {T_d : TypeDecl} (hcons : T_d.Consistent)
    {n : Nat} (hn : n < T_d.constructors.length) :
    ((T_d.ctorBinders n).lifetimes.map LftBinder.name).Nodup := by
  have hC := hcons.2.1 _ (TypeDecl.ctor_mem hn)
  simp only [TypeDecl.ctorBinders, TypeDecl.ctorExists, List.map_append, List.map_map]
  rw [List.nodup_append]
  refine ⟨hcons.2.2.2.2.1, by simpa [Function.comp_def] using hC.1, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_map, Function.comp_apply] at hb
  obtain ⟨γ, hγ, rfl⟩ := hb
  exact hC.2 _ hγ (by simpa [TypeDecl.boundLifetimes] using ha)

/-- `TypeDecl.lftArg_bridge` at the binders of a constructor, whose existential lifetimes
    are instantiated by the same arguments `γs` on both sides. -/
theorem TypeDecl.lftArg_bridge_ctorBinders {Γ : LftCtx} {T_d : TypeDecl}
    (hcons : T_d.Consistent) {n : Nat} (hn : n < T_d.constructors.length)
    {αs αs' : List (Option Lifetime)} (hlen : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (γs : List (Option Lifetime)) :
    ∀ l (hl : l < (T_d.ctorBinders n).lifetimes.length),
      LftComp Γ ((T_d.ctorBinders n).lifetimes[l]).variance
        ((T_d.ctorBinders n).lftArg (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)
          ((T_d.ctorBinders n).lifetimes[l]).name)
        ((T_d.ctorBinders n).lftArg (T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs)
          ((T_d.ctorBinders n).lifetimes[l]).name) := by
  refine TypeDecl.lftArg_bridge (TypeDecl.ctorBinders_lifetimes_nodup hcons hn) (by simp) ?_
  intro i hi
  simp only [List.length_append, List.length_mapIdx] at hi
  by_cases hi₀ : i < T_d.lifetimes.length
  · have hv : (T_d.ctorBinders n).lftVariance i = T_d.lftVariance i := by
      simp [TypeDecl.lftVariance, TypeDecl.ctorBinders, List.getElem?_append_left hi₀]
    rw [hv, List.getElem_append_left (by simpa using hi₀),
      List.getElem_append_left (by simpa using hi₀)]
    simp only [List.getElem_mapIdx]
    by_cases hia : i < αs.length
    · rw [List.getElem?_eq_getElem hia, List.getElem?_eq_getElem (hlen ▸ hia)]
      exact hα i hia
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      exact LftComp.refl_self
  · have he : (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)[i]? =
        (T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs)[i]? := by
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hi₀),
        List.getElem?_append_right (by simpa using Nat.le_of_not_lt hi₀)]
      simp
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by simpa using hi),
      Option.some.injEq] at he
    rw [he]
    exact LftComp.refl_self

/-- `SubstWfOk` only reads the type variables of the declaration, which the binders of a
    constructor keep. -/
theorem SubstWfOk.ctorBinders {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Ty} (h : SubstWfOk D T_d Δ τs τs') (n : Nat) :
    SubstWfOk D (T_d.ctorBinders n) Δ τs τs' :=
  ⟨h.decls, h.len, h.len', h.args, h.args', h.shape, h.closed, h.closed'⟩

/-- `SubstWfOkC` at the binders of a constructor. -/
theorem SubstWfOkC.ctorBinders {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Ty} (h : SubstWfOkC D T_d Δ τs τs') (n : Nat) :
    SubstWfOkC D (T_d.ctorBinders n) Δ τs τs' :=
  ⟨h.toSubstWfOk.ctorBinders n, h.argsWF, h.argsWF', h.nodup⟩

/-- `TypeDecl.fieldTypes_subtype` with the existential lifetimes of the constructor
    instantiated by the same arguments `γs` on both sides. -/
theorem TypeDecl.fieldTypesExists_subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {T_d : TypeDecl} (hcons : T_d.Consistent)
    (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D) (hcall : T_d.WfCall D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ)
    {γs : List (Option Lifetime)} :
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs γs).length),
      Subtype D Δ Γ Α (T_d.fieldTypesExists n αs τs γs)[k]
        ((T_d.fieldTypesExists n αs' τs' γs)[k]'(by
          simpa only [TypeDecl.length_fieldTypesExists] using hk)) := by
  have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toShape
  intro k hk
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] at hk
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨none, [], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D .covariant (T_d.ctorBinders n) ((T_d.ctor n).types[k]'hk) :=
    WfVariance.extendLfts (γs := T_d.ctorExists n) _ _ (Nat.lt_succ_self _)
      (hvar.types (TypeDecl.ctor_mem hn) (List.getElem_mem hk))
  have hwff : ((T_d.ctor n).types[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors.types (TypeDecl.ctor_mem hn) k hk
  exact (hwf.substDecl (hcall.field hctors (TypeDecl.ctor_mem hn) (List.getElem_mem hk)) hshape
    (TypeDecl.lftArg_bridge_ctorBinders hcons hn hlenα hα γs)
    (TypeDecl.tyArg_bridge (T_d := T_d) hcons.2.2.2.2.2.1 hlenτ hτ)
    ((SubstWfOkC.of_positional hok hargs hargs' hcons.2.2.2.2.2.1).ctorBinders n) hwff
    (Ty.WellFormed.arityOk hwff)
    (hcons.2.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov.of_empty_alpha

/-- Instantiating the type variables only reads the type variables of the declaration. -/
theorem Ty.substTy_ctorBinders (T_d : TypeDecl) (n : Nat) (τs : List Ty) :
    ∀ τ : Ty, τ.substTy (T_d.ctorBinders n) τs = τ.substTy T_d τs := by
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _; simp only [Ty.substTy]
  case symbolic => intro _ _; simp only [Ty.substTy]
  case var => intro _; simp only [Ty.substTy]; rfl
  case tuple =>
    intro vs ih
    simp only [Ty.substTy]
    exact congrArg Ty.tuple (List.map_congr_left ih)
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Ty.substTy, ihp, ihc]
  case shrBorrow =>
    intro α τ ih
    simp only [Ty.substTy, ih]
  case mutLoan =>
    intro α τ ih
    simp only [Ty.substTy, ih]
  case shrLoan =>
    intro α τ ih
    simp only [Ty.substTy, ih]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Ty.substTy, ihp, ihc, ihf]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Ty.substTy, ihp, ihf]
  case box =>
    intro τ ih
    simp only [Ty.substTy, ih]
  case bot =>
    intro τ ih
    simp only [Ty.substTy, ih]
  case adt =>
    intro U βs vs ih
    simp only [Ty.substTy]
    exact congrArg _ (List.map_congr_left ih)
  case cons =>
    intro U n vs us ihv ihu
    simp only [Ty.substTy]
    rw [List.map_congr_left ihv, List.map_congr_left ihu]
  case fnPtr =>
    intro n C vs τ ihs ih
    simp only [Ty.substTy]
    rw [List.map_congr_left ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Ty.substTy, ih₀, ih₁]
  case variants =>
    intro U vs V ih ihV
    rw [Ty.substTy_variants, Ty.substTy_variants, List.map_congr_left ih,
      Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)]


/-- **The instantiated field types of a constructor are well formed**, at well-formed type
    arguments and arbitrary lifetime and existential arguments. -/
theorem TypeDecl.fieldTypesExists_wellFormed_of_args {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)}
    (hd : D.HasTypeDecl T T_d) (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs γs).length),
      (T_d.fieldTypesExists n αs τs γs)[k].WellFormed D Δ := by
  intro k hk
  have hkf : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.length_fieldTypesExists] using hk
  have hP := Ty.WellFormed.substTy_of hD (T_d := T_d) (le_of_eq hlen) hargs
    (fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha))
    _ (hD.ctor_wellFormed hd n (List.getElem_mem hkf))
  refine hP.of_eraseFree hD ?_
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map]
  rw [Ty.eraseFree_substDecl (T_d := T_d.ctorBinders n) (fun v hv => (hargs v hv).closed) _ _ ?_,
    Ty.substTy_ctorBinders]
  intro α hα
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
  exact LftVar.LC_ofOpt [] a

end BorrowCheck.BC

end
