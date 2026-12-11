module

public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.ExpandSubtyping
public import BorrowCheck.BC.Proofs.HR.LCvSubst
public import BorrowCheck.BC.Proofs.StrongEnd.SubstDecl
import all BorrowCheck.BC.Proofs.SubstDeclSyntax

/-!
# BC facts on `TypeDecl.fieldTypesExists` used by the LLBCα proofs

Ours' (self-referential branch) versions of the BC field-type lemmas were stated on its
5-argument `TypeDecl.fieldTypes … γs`; after the merge with main, the existential
instantiation is `TypeDecl.fieldTypesExists`, and main's BC lemmas are stated on the 4-argument
`fieldTypes`. This file restates the ones the LLBCα proofs need. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- `TypeDecl.fieldTypes_wellFormedLayout_of_args` at any instantiation of the existential
    lifetimes. -/
theorem TypeDecl.fieldTypesExists_wellFormedLayout_of_args {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)}
    (hd : D.HasTypeDecl T T_d) (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormedLayout D Δ) :
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs γs).length),
      (T_d.fieldTypesExists n αs τs γs)[k].WellFormedLayout D Δ := by
  intro k hk
  have hkf : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.length_fieldTypesExists] using hk
  have hP := Ty.WellFormedLayout.substTy hD (T_d := T_d) hlen hargs _
    (hD.ctor_wellFormedLayout hd n (List.getElem_mem hkf))
  refine hP.of_eraseFree hD ?_
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map]
  rw [Ty.eraseFree_substDecl (T_d := T_d.ctorBinders n) (fun v hv => (hargs v hv).closed _) _ _
    ?_, Ty.substTy_ctorBinders]
  intro α hα
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
  exact LftVar.LC_ofOpt [] a

/-- `TypeDecl.fieldTypes_wellFormedL` at any instantiation of the existential lifetimes. -/
theorem TypeDecl.fieldTypesExists_wellFormedL {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs τs γs).length)
    (hc : Tys.ClosedIn [] τs := by lcv_close) :
      (T_d.fieldTypesExists n αs τs γs)[k].WellFormedL D Δ := by
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs⟩ := Ty.WellFormedL.adt_iff.mp hadt
  obtain rfl := hd.unique hd'
  have hcl := Tys.LC_iff.mp hc
  exact (TypeDecl.fieldTypesExists_wellFormedLayout_of_args hD hd (by simpa using hlenτ)
    (fun v hv => (hargs v hv).toLayout (hcl v hv)) k hk).toL

/-- The instantiated field types of a constructor at the same type arguments are compatible,
    whatever the lifetime and existential arguments. -/
theorem TypeDecl.fieldTypesExists_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    {αs αs' : List (Option Lifetime)} {τs : List Ty} {γs γs' : List (Option Lifetime)}
    (hlenτ : T_d.typeVars.length = τs.length) (hw : ∀ v ∈ τs, v.WellFormedLayout D Δ)
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs τs γs).length)
    (hk' : k < (T_d.fieldTypesExists n αs' τs γs').length) :
    Compat D (T_d.fieldTypesExists n αs τs γs)[k] (T_d.fieldTypesExists n αs' τs γs')[k] := by
  have h₀ := TypeDecl.fieldTypesExists_wellFormedLayout_of_args hD hd hlenτ hw k hk
  have h₁ := TypeDecl.fieldTypesExists_wellFormedLayout_of_args hD hd hlenτ hw k hk'
  refine Compat.ofShapeRec h₀.toL h₁.toL (h₀.closed _) (h₁.closed _) ?_
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map]
  exact Ty.shape_substDecl rfl _

/-- `TypeDecl.fieldTypesExists_compat` against the 4-argument `fieldTypes`. -/
theorem TypeDecl.fieldTypesExists_compat_fieldTypes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    {αs αs' : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)}
    (hlenτ : T_d.typeVars.length = τs.length) (hw : ∀ v ∈ τs, v.WellFormedLayout D Δ)
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs τs γs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs).length) :
    Compat D (T_d.fieldTypesExists n αs τs γs)[k] (T_d.fieldTypes n αs' τs)[k] := by
  have h := TypeDecl.fieldTypesExists_compat hD hd (αs' := αs') (γs' := List.replicate 0 none)
    hlenτ hw k hk (by simpa only [TypeDecl.fieldTypesExists_replicate_none] using hk')
  simpa only [TypeDecl.fieldTypesExists_replicate_none] using h

/-- `TypeDecl.fieldTypes_shape` at any instantiations of the existential lifetimes. -/
theorem TypeDecl.fieldTypesExists_shape {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' τf : List Ty} {γs γs' : List (Option Lifetime)}
    (hτ : τs.map Ty.shape = τs'.map Ty.shape)
    (h : T_d.fieldTypesExists n αs' τs' γs' = τf) :
    (T_d.fieldTypesExists n αs τs γs).map Ty.shape = τf.map Ty.shape := by
  subst h
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.map_map]
  apply List.map_congr_left
  intro τ _
  exact Ty.shape_substDecl hτ τ

/-- `TypeDecl.fieldTypes_wellFormedLayout` at any instantiation of the existential
    lifetimes. -/
theorem TypeDecl.fieldTypesExists_wellFormedLayout {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedLayout D Δ) :
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs γs).length),
      (T_d.fieldTypesExists n αs τs γs)[k].WellFormedLayout D Δ := by
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs, -⟩ := Ty.WellFormedLayout.adt_iff.mp hadt
  obtain rfl := hd.unique hd'
  exact TypeDecl.fieldTypesExists_wellFormedLayout_of_args hD hd hlenτ hargs

/-- `TypeDecl.fieldTypes_LCv` at any instantiation of the existential lifetimes. -/
theorem TypeDecl.fieldTypesExists_LCv {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List Ty}
    {γs : List (Option Lifetime)}
    (hd : D.HasTypeDecl T T_d) (hτ : Tys.LCv [] τs) :
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs γs).length),
      (T_d.fieldTypesExists n αs τs γs)[k].LCv [] := by
  intro k hk
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.length_fieldTypesExists] using hk
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  have hfield := (hD.typeDecl hd).2.1.types hmem k hk'
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map]
  exact Ty.LCv_substDecl _ [] _ τs
    (Ty.ClosedIn.toLCv hfield.closed) (fun α hα => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
      exact LftVar.closed_ofOpt a) hτ

/-- `TypeDecl.fieldTypes_expand_subtypesRec` at any instantiation of the existential
    lifetimes. -/
theorem TypeDecl.fieldTypesExists_expand_subtypesRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Ty} (s : SymbolicId) (b : Bool)
    (hd : D.HasTypeDecl T T_d) (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hτs : ∀ τ ∈ τs, τ.Closed)
    {n : Nat} (hn : n < T_d.constructors.length) {γs : List (Option Lifetime)}
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs τs γs).length)
    (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α ((T_d.fieldTypesExists n αs τs γs)[k].expandFn s b)
        ((T_d.fieldTypesExists n αs (τs.map (Ty.expandFn s b)) γs)[k]'(by
          simpa only [TypeDecl.length_fieldTypesExists] using hk)) := by
  have hρ : ∀ {Δ : TyVarCtx} {τ : Ty}, τ.WellFormedL D Δ → τ.LCv [] →
      Compat D τ (τ.expandFn s b) := fun hw hlc => (Ty.compat_expandRec s b _ hw hlc).symm
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := Ty.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hu
  have hexpL : ∀ {τ : Ty}, τ.WellFormedL D Δ → τ.Closed → (τ.expandFn s b).WellFormedL D Δ :=
    fun hw hc => (Compat.wellFormedL_iff hD (hρ hw (Ty.ClosedIn.toLCv hc)) hc).mp hw
  have hok : SubstWfOk D T_d Δ τs (τs.map (Ty.expandFn s b)) := by
    refine ⟨hD, hlenτ, by simpa using hlenτ, hargs, ?_, ?_, hτs, ?_⟩
    · intro τ hτ
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
      exact hexpL (hargs v hv) (hτs v hv)
    · rw [List.map_map]
      apply List.map_congr_left
      intro v hv
      exact (hρ (hargs v hv) (Ty.ClosedIn.toLCv (hτs v hv))).toShape
    · intro τ hτ
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
      exact Ty.ClosedIn.expandFn s b (hτs v hv)
  have hctor : T_d.ctor n ∈ T_d.constructors := TypeDecl.ctor_mem hn
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.length_fieldTypesExists] using hk
  obtain ⟨hconsistent, hctors, -⟩ := hD.typeDecl hd
  have hwf := hctors.types hctor k hk'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hs⟩ := hconsistent
  have hs' := hs _ hctor _ (List.getElem_mem hk')
  have hle := Ty.substDecl_expand_layoutEquivalent
    (T_d := T_d.ctorBinders n)
    (αs := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) s b
    (hok.ctorBinders n) hwf.toLayoutBound.toL hwf.closed hs'
  have hfield := TypeDecl.fieldTypesExists_wellFormedLayout_of_args (γs := γs) hD hd hlenτ
    (fun v hv => (hargs v hv).toLayout (hτs v hv)) k hk
  have hw' : (Ty.adt T (αs.map LftVar.ofOpt) (τs.map (Ty.expandFn s b))).WellFormedL D Δ :=
    Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypesExists_wellFormedL (γs := γs) hD hd hw' k
    (by simpa only [TypeDecl.length_fieldTypesExists] using hk)
  have hvL := hexpL hfield.toL (hfield.closed _)
  have hvC := Ty.ClosedIn.expandFn s b (hfield.closed _)
  have hwC : ((T_d.fieldTypesExists n αs (τs.map (Ty.expandFn s b)) γs)[k]'(by
      simpa only [TypeDecl.length_fieldTypesExists] using hk)).ClosedIn [] :=
    (TypeDecl.fieldTypesExists_wellFormedLayout_of_args (γs := γs) hD hd hok.len'
      (fun v hv => (hok.args' v hv).toLayout (hok.closed' v hv)) k
      (by simpa only [TypeDecl.length_fieldTypesExists] using hk)).closed _
  have key := (hle.subtypeRecCS hD .regular Δ Γ Α)
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map] at hvL hvC hwC hfield' ⊢
  exact (key hvC hwC hvL hfield').1

/-- Valid lifetimes move to a context in which every live lifetime of the type stays live. -/
theorem Ty.ValidLifetimes.mono_on {Γ Γ' : LftCtx} {τ : Ty} (h : τ.ValidLifetimes Γ)
    (hm : ∀ a ∈ τ.lifetimes, a ∈ Γ.live → a ∈ Γ'.live) : τ.ValidLifetimes Γ' := by
  unfold Ty.ValidLifetimes at h ⊢
  rw [Ty.allLifetimes_iff_lifetimes (by simp [LftVar.toFree?]) (fun _ => trivial)] at h ⊢
  intro a ha
  have h1 := h a ha
  simp only [LftVar.toFree?, LftValid_some, LftLive] at h1 ⊢
  exact hm a ha h1

/-- `TypeDecl.fieldTypes_closed` at any instantiation of the existential lifetimes. -/
theorem TypeDecl.fieldTypesExists_closed {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    {τs : List Ty} {γs : List (Option Lifetime)} (hτs : ∀ τ ∈ τs, τ.Closed) :
    ∀ τ ∈ T_d.fieldTypesExists n αs τs γs, τ.Closed := by
  intro τ hτ
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.mem_map] at hτ
  obtain ⟨f, hf, rfl⟩ := hτ
  exact Ty.LC_substDecl f [] _ τs (hD.ctor_wellFormed hd n hf).closed
    (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) (Tys.LC_iff.mpr hτs)

/-- The lifetime arguments of `TypeDecl.fieldTypes` for the binders of the declaration:
    `αs` completed with `∅` (or truncated) to the arity of `T_d`. A map fixing `∅`
    commutes with the completion. (Ported from the self-referential branch.) -/
theorem TypeDecl.mapIdx_getD_map (T_d : TypeDecl) {L L' : Type} (αs : List (Option L))
    {f : Option L → Option L'} (hf : f none = none) :
    T_d.lifetimes.mapIdx (fun i _ => ((αs.map f)[i]?).getD none) =
      (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none)).map f := by
  refine List.ext_getElem (by simp) (fun i h₁ h₂ => ?_)
  simp only [List.getElem_mapIdx, List.getElem_map, List.getElem?_map]
  cases αs[i]? with
  | none => exact hf.symm
  | some a => rfl

/-- `TypeDecl.fieldTypes_endLifetimes` at any instantiation of the existential lifetimes, which
    are ended with the other lifetime arguments. -/
theorem TypeDecl.fieldTypesExists_endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx} {n : Nat}
    {αs : List (Option Lifetime)} {τs τs' τf : List Ty}
    (hctors : T_d.WellFormedCtors D) (hok : SubstWfOk D T_d Δ τs τs')
    (hann : AnnOk D T_d T_d.tyVarCtx Δ τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Ty.EndLifetimes D Γ τs[j] (τs'[j]'(by omega)))
    {γs : List (Option Lifetime)}
    (h : T_d.fieldTypesExists n αs τs γs = τf) :
    ∃ _hlenf : τf.length =
        (T_d.fieldTypesExists n (endLftArgs Γ αs) τs' (endLftArgs Γ γs)).length,
      ∀ k (hk : k < τf.length),
        Ty.EndLifetimes D Γ τf[k]
          ((T_d.fieldTypesExists n (endLftArgs Γ αs) τs' (endLftArgs Γ γs))[k]'(by omega)) := by
  subst h
  have hnone : Γ.endLft none = none := by simp [LftCtx.endLft]
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, endLftArgs_eq_map]
  refine ⟨by simp, fun k hk => ?_⟩
  have hk' : k < (T_d.ctor n).types.length := by simpa using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  simp only [List.getElem_map]
  have hres := Ty.substDecl_endLifetimes (T_d := T_d.ctorBinders n)
    (αs := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) (hok.ctorBinders n)
    ⟨hann.len, hann.argsWF, hann.vars⟩ hlen hends _
    (hctors.types hmemC k hk').toLayoutBound (hctors.types hmemC k hk')
  rwa [endLftArgs_eq_map, List.map_append (f := Γ.endLft),
    ← TypeDecl.mapIdx_getD_map T_d αs hnone] at hres


/-- `TypeDecl.fieldTypes_substLifetimes` at any instantiation of the existential lifetimes,
    which are renamed with the other lifetime arguments. -/
theorem TypeDecl.fieldTypesExists_substLifetimes {T_d : TypeDecl}
    {n : Nat} {αs : List (Option Lifetime)} {τs τf : List Ty}
    {γs : List (Option Lifetime)} {σ : Lifetime → Lifetime}
    (h : T_d.fieldTypesExists n αs τs γs = τf) :
    T_d.fieldTypesExists n (αs.map (Option.map σ))
        (τs.map (Ty.substLifetimes σ)) (γs.map (Option.map σ)) =
      τf.map (Ty.substLifetimes σ) := by
  subst h
  have hα : (T_d.lifetimes.mapIdx (fun i _ => ((αs.map (Option.map σ))[i]?).getD none) ++
        γs.map (Option.map σ)).map LftVar.ofOpt =
      ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt).map
        (Option.map (LftVar.rename σ)) := by
    rw [TypeDecl.mapIdx_getD_map T_d αs rfl, ← List.map_append]
    simp only [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    rcases a with _ | a
    · rfl
    · rfl
  rw [TypeDecl.fieldTypesExists_eq_substDecl, TypeDecl.fieldTypesExists_eq_substDecl, hα]
  conv_rhs => rw [List.map_map]
  refine (List.map_congr_left ?_).symm
  intro τ _
  exact Ty.substDecl_substLifetimes (τs := τs) τ

/-- Every instantiated field type (existentials at `γs`) of an ADT with valid arguments has
    valid lifetimes (`TypeDecl.fieldTypes_allLive` with the existential lifetimes). -/
theorem TypeDecl.fieldTypesExists_allLive {Γ : LftCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    {γs : List (Option Lifetime)} (hαs : ∀ α ∈ αs, LftValid Γ α)
    (hτs : Tys.ValidLifetimes Γ τs) (n : Nat) (hγs : ∀ γ ∈ γs, LftValid Γ γ) {τ : Ty}
    (hτ : τ ∈ T_d.fieldTypesExists n αs τs γs) : Ty.ValidLifetimes Γ τ := by
  rw [TypeDecl.fieldTypesExists_eq_substDecl] at hτ
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hτ
  refine Ty.substDecl_allValid f (fun α hα => ?_) hτs
  rcases List.mem_append.mp hα with hα | hα
  · rcases α with _ | a
    · exact Or.inl rfl
    · exact hαs _ (TypeDecl.mem_of_mem_mapIdx_getD hα)
  · exact hγs α hα

/-- `TypeDecl.fieldTypes_substSymbolicIds_layoutEquivalent` with the existential lifetimes of
    the constructor instantiated at `γs`. -/
theorem TypeDecl.fieldTypesExists_substSymbolicIds_layoutEquivalent
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat} {γs : List (Option Lifetime)}
    (ρ : SymbolicId → SymbolicId)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Ty.substSymbolicIds ρ)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs τs γs).length) :
    Ty.LayoutEquivalent D ((T_d.fieldTypesExists n αs τs γs)[k].substSymbolicIds ρ)
      ((T_d.fieldTypesExists n αs (τs.map (Ty.substSymbolicIds ρ)) γs)[k]'(by
        simpa only [TypeDecl.length_fieldTypesExists] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := TypeDecl.ctor_mem hn
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.length_fieldTypesExists] using hk
  obtain ⟨hconsistent, hctors, -⟩ := hok.decls.typeDecl hd
  have hw := hctors.types hctor k hk'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hs⟩ := hconsistent
  have hs' := hs _ hctor _ (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map] using
    Ty.substDecl_substSymbolicIds_layoutEquivalent (T_d := T_d.ctorBinders n)
      (αs := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)
      ρ (hok.ctorBinders n) hw.toLayoutBound.toL hw.closed hs'

open private Ty.substDecl_substDecl_aux DeclCtx.WellFormed.ctor_typeVars
  from BorrowCheck.BC.Proofs.SubstDeclSyntax in
/-- `TypeDecl.fieldTypes_substDecl` at any instantiation of the existential lifetimes, which
    the substitution instantiates with the other lifetime arguments. -/
theorem TypeDecl.fieldTypesExists_substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {U : String} {U_d : TypeDecl} {n : Nat}
    {βs : List (Option Lifetime)} {υs : List Ty}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl U U_d) {γs : List (Option Lifetime)}
    (hυ : U_d.typeVars.length ≤ υs.length) :
    (U_d.fieldTypesExists n βs υs γs).map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs) =
      U_d.fieldTypesExists n
        (βs.map (fun b => b.bind (T_d.lftArg αs)))
        (υs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs))
        (γs.map (fun b => b.bind (T_d.lftArg αs))) := by
  have hβ : (U_d.lifetimes.mapIdx
          (fun i _ => ((βs.map (fun b => b.bind (T_d.lftArg αs)))[i]?).getD none) ++
        γs.map (fun b => b.bind (T_d.lftArg αs))).map LftVar.ofOpt =
      ((U_d.lifetimes.mapIdx (fun i _ => (βs[i]?).getD none) ++ γs).map LftVar.ofOpt).map
        (T_d.substLftVar (αs.map LftVar.ofOpt)) := by
    rw [TypeDecl.mapIdx_getD_map U_d βs rfl, ← List.map_append]
    simp only [List.map_map]
    exact List.map_congr_left fun b _ => (TypeDecl.substLftVar_ofOpt T_d αs b).symm
  rw [TypeDecl.fieldTypesExists_eq_substDecl, TypeDecl.fieldTypesExists_eq_substDecl, hβ]
  conv_lhs => rw [List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  exact Ty.substDecl_substDecl_aux (U_d := U_d.ctorBinders n) τ _ υs _ τs hυ
    (hD.ctor_typeVars hd n hτ)

end BorrowCheck.BC

end
