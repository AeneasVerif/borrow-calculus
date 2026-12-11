module

public import BorrowCheck.BC.Proofs.AnnotationEquivalenceCore

@[expose] public section

/-!
# Filling the empty lifetimes (proof-only)

`TypeDecl.Consistent` only binds the lifetimes of the declared fields outside their
layout annotations, and instantiating a declared field sends a lifetime it does not
bind to `∅`: an instantiated field may carry `∅` in its layout annotations.
`Ty.fillEmpty η` replaces every `∅` by a lifetime `η`. Outside the layout
annotations an instantiated field has no `∅`, so filling only changes its layout
annotations (`Ty.eraseLayout_fillEmpty`); and for `η` not bound by a declaration
`T_d`, filling does not change an instantiation of `T_d` (`Ty.substDecl_fillEmpty`),
which sends both `∅` and `η` to `∅`.
-/

namespace BorrowCheck.BC

/-- `τ` with every empty lifetime replaced by `η`. Proof-only. -/
def Ty.fillEmpty (η : Lifetime) (τ : Ty) : Ty :=
  τ.mapOptLifetimes (fun o => some (o.getD η))

/-- Filling never produces an empty lifetime. -/
theorem LftVar.mapFree_fill_ne_none (η : Lifetime) :
    ∀ α : Option LftVar, LftVar.mapFree (fun o => some (o.getD η)) α ≠ none
  | none => by simp [LftVar.mapFree, LftVar.ofOpt]
  | some (.free _) => by simp [LftVar.mapFree, LftVar.ofOpt]
  | some (.bound _) => by simp [LftVar.mapFree]

/-- A filled type has no empty lifetime. -/
theorem Ty.noEmptyLifetime_fillEmpty (η : Lifetime) :
    ∀ τ : Ty, (τ.fillEmpty η).noEmptyLifetime := by
  have hne := LftVar.mapFree_fill_ne_none η
  unfold Ty.fillEmpty
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _; simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
  case var => intro _; simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
  case symbolic => intro _ _; simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
  case mutBorrow =>
    intro α _ _ ihp ihc
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
    exact ⟨hne α, ihp, ihc⟩
  case mutLoan =>
    intro α _ ih
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
    exact ⟨hne α, ih⟩
  case shrBorrow =>
    intro α _ ih
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
    exact ⟨hne α, ih⟩
  case shrLoan =>
    intro α _ ih
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
    exact ⟨hne α, ih⟩
  case resBorrow =>
    intro α _ β _ ihp ihf
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
    exact ⟨hne α, hne β, ihp, ihf⟩
  case resLoan =>
    intro α _ _ β _ ihp ihc ihf
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
    exact ⟨hne α, hne β, ihp, ihc, ihf⟩
  case box =>
    intro _ ih
    simpa only [Ty.mapOptLifetimes, Ty.noEmptyLifetime] using ih
  case bot =>
    intro _ ih
    simpa only [Ty.mapOptLifetimes, Ty.noEmptyLifetime] using ih
  case tuple =>
    intro τs ih
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime, List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ
  case adt =>
    intro _ αs τs ih
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, -, rfl⟩
      exact hne α
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ
  case cons =>
    intro _ _ τs υs ihτ ihυ
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ihτ τ hτ
    · rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ
  case fnPtr =>
    intro _ C τs _ ihs ih
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime, LftVarConstraint.mapFree,
      List.mem_map]
    refine ⟨?_, ?_, ih⟩
    · rintro _ ⟨c, -, rfl⟩
      exact ⟨hne _, hne _⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ihs τ hτ
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁
    simp only [Ty.mapOptLifetimes, Ty.noEmptyLifetime]
    exact ⟨ih₀, ih₁⟩
  case variants =>
    intro _ τs V ihτ ihV
    rw [Ty.mapOptLifetimes_variants]
    simp only [Ty.noEmptyLifetime]
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
      exact ihτ τ hτ
    · intro υs' hυs' υ' hυ'
      obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihV υs h₀ υ hυ

/-- A map fixing every lifetime fixes a nonempty optional lifetime of a type. -/
theorem LftVar.mapFree_eq_self_of_ne_none {g : Option Lifetime → Option Lifetime}
    (hg : ∀ x, g (some x) = some x) : ∀ α : Option LftVar, α ≠ none → LftVar.mapFree g α = α
  | none, h => absurd rfl h
  | some (.free x), _ => by simp [LftVar.mapFree, LftVar.ofOpt, hg x]
  | some (.bound _), _ => rfl

/-- A map fixing every lifetime fixes a type without empty lifetime. -/
theorem Ty.mapOptLifetimes_eq_self {g : Option Lifetime → Option Lifetime}
    (hg : ∀ x, g (some x) = some x) :
    ∀ τ : Ty, τ.noEmptyLifetime → τ.mapOptLifetimes g = τ := by
  have hα := LftVar.mapFree_eq_self_of_ne_none hg
  have hlist : ∀ τs : List Ty, (∀ τ ∈ τs, τ.noEmptyLifetime → τ.mapOptLifetimes g = τ) →
      (∀ τ ∈ τs, τ.noEmptyLifetime) → τs.map (Ty.mapOptLifetimes g) = τs := by
    intro τs ih h
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left fun τ hτ => ih τ hτ (h τ hτ)
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _ _; simp only [Ty.mapOptLifetimes]
  case var => intro _ _; simp only [Ty.mapOptLifetimes]
  case symbolic => intro _ _ _; simp only [Ty.mapOptLifetimes]
  case mutBorrow =>
    intro α _ _ ihp ihc h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, hα α h.1, ihp h.2.1, ihc h.2.2]
  case mutLoan =>
    intro α _ ih h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, hα α h.1, ih h.2]
  case shrBorrow =>
    intro α _ ih h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, hα α h.1, ih h.2]
  case shrLoan =>
    intro α _ ih h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, hα α h.1, ih h.2]
  case resBorrow =>
    intro α _ β _ ihp ihf h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, hα α h.1, hα β h.2.1, ihp h.2.2.1, ihf h.2.2.2]
  case resLoan =>
    intro α _ _ β _ ihp ihc ihf h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, hα α h.1, hα β h.2.1, ihp h.2.2.1, ihc h.2.2.2.1,
      ihf h.2.2.2.2]
  case box =>
    intro _ ih h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, ih h]
  case bot =>
    intro _ ih h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, ih h]
  case tuple =>
    intro τs ih h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, hlist τs ih h]
  case adt =>
    intro _ αs τs ih h
    simp only [Ty.noEmptyLifetime] at h
    have hαs : αs.map (LftVar.mapFree g) = αs := by
      conv_rhs => rw [← List.map_id αs]
      exact List.map_congr_left fun α hα' => hα α (h.1 α hα')
    simp only [Ty.mapOptLifetimes, hαs, hlist τs ih h.2]
  case cons =>
    intro _ _ τs υs ihτ ihυ h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, hlist τs ihτ h.1, hlist υs ihυ h.2]
  case fnPtr =>
    intro _ C τs _ ihs ih h
    simp only [Ty.noEmptyLifetime] at h
    have hC : LftVarConstraint.mapFree g C = C := by
      unfold LftVarConstraint.mapFree
      conv_rhs => rw [← List.map_id C]
      refine List.map_congr_left fun c hc => ?_
      rw [hα _ (h.1 c hc).1, hα _ (h.1 c hc).2]
      rfl
    simp only [Ty.mapOptLifetimes, hC, hlist τs ihs h.2.1, ih h.2.2]
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁ h
    simp only [Ty.noEmptyLifetime] at h
    simp only [Ty.mapOptLifetimes, ih₀ h.1, ih₁ h.2]
  case variants =>
    intro _ τs V ihτ ihV h
    simp only [Ty.noEmptyLifetime] at h
    rw [Ty.mapOptLifetimes_variants, hlist τs ihτ h.1,
      Variants.map_optMap_id fun υs hυs => hlist υs (ihV υs hυs) (h.2 υs hυs)]

/-- Filling a type without empty lifetime outside its layout annotations only changes its
    layout annotations. -/
theorem Ty.eraseLayout_fillEmpty {η : Lifetime} {τ : Ty}
    (h : τ.eraseLayout.noEmptyLifetime) : (τ.fillEmpty η).eraseLayout = τ.eraseLayout := by
  rw [Ty.fillEmpty, Ty.eraseLayout_mapOptLifetimes]
  exact Ty.mapOptLifetimes_eq_self (fun _ => rfl) _ h

/-- A lifetime not bound by `T_d` and the empty lifetime are instantiated alike. -/
theorem TypeDecl.substLftVar_fill {T_d : TypeDecl} {η : Lifetime}
    (hη : η ∉ T_d.boundLifetimes) (αs : List (Option LftVar)) :
    ∀ α : Option LftVar,
      T_d.substLftVar αs (LftVar.mapFree (fun o => some (o.getD η)) α) = T_d.substLftVar αs α
  | none => by
      have hnone : T_d.lifetimes.findIdx? (fun b => b.name = η) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro b hb
        simp only [decide_eq_false_iff_not]
        intro he
        apply hη
        simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
        exact ⟨b, hb, he⟩
      simp [LftVar.mapFree, LftVar.ofOpt, TypeDecl.substLftVar, TypeDecl.lftArg, hnone]
  | some (.free _) => by simp [LftVar.mapFree, LftVar.ofOpt]
  | some (.bound _) => rfl

/-- **Filling does not change an instantiation of a declaration not binding `η`.** -/
theorem Ty.substDecl_fillEmpty {T_d : TypeDecl} {η : Lifetime}
    (hη : η ∉ T_d.boundLifetimes) :
    ∀ (τ : Ty) (αs : List (Option LftVar)) (τs : List Ty),
      (τ.fillEmpty η).substDecl T_d αs τs = τ.substDecl T_d αs τs := by
  have hα := TypeDecl.substLftVar_fill hη
  unfold Ty.fillEmpty
  have hlist : ∀ vs : List Ty, (∀ v ∈ vs, ∀ (αs : List (Option LftVar)) (τs : List Ty),
      (v.mapOptLifetimes (fun o => some (o.getD η))).substDecl T_d αs τs =
        v.substDecl T_d αs τs) → ∀ αs τs,
      (vs.map (Ty.mapOptLifetimes (fun o => some (o.getD η)))).map
          (Ty.substDecl T_d αs τs) = vs.map (Ty.substDecl T_d αs τs) := by
    intro vs ih αs τs
    simp only [List.map_map]
    exact List.map_congr_left fun v hv => ih v hv αs τs
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _ _ _; simp only [Ty.mapOptLifetimes]
  case var => intro _ _ _; simp only [Ty.mapOptLifetimes]
  case symbolic => intro _ _ _ _; simp only [Ty.mapOptLifetimes]
  case mutBorrow =>
    intro α _ _ ihp ihc αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hα, ihp, ihc]
  case mutLoan =>
    intro α _ ih αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hα, ih]
  case shrBorrow =>
    intro α _ ih αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hα, ih]
  case shrLoan =>
    intro α _ ih αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hα, ih]
  case resBorrow =>
    intro α _ β _ ihp ihf αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hα, ihp, ihf]
  case resLoan =>
    intro α _ _ β _ ihp ihc ihf αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hα, ihp, ihc, ihf]
  case box =>
    intro _ ih αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, ih]
  case bot =>
    intro _ ih αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, ih]
  case tuple =>
    intro vs ih αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hlist vs ih]
  case adt =>
    intro _ βs vs ih αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hlist vs ih, List.map_map,
      Function.comp_def, hα]
  case cons =>
    intro _ _ vs ws ihv ihw αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hlist vs ihv, hlist ws ihw]
  case fnPtr =>
    intro _ C vs _ ihv ih αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, hlist vs ihv, ih,
      TypeDecl.substConstraints, LftVarConstraint.mapFree, List.map_map, Function.comp_def, hα]
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁ αs τs
    simp only [Ty.mapOptLifetimes, Ty.substDecl, ih₀, ih₁]
  case variants =>
    intro _ ws V ihw ihV αs τs
    rw [Ty.mapOptLifetimes_variants, Ty.substDecl_variants, Ty.substDecl_variants, hlist ws ihw,
      Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => by
      rw [← List.map_map]
      exact hlist υs (ihV υs hυs) αs τs

/-- Lifetime maps do not change the type variables. -/
theorem Ty.typeVars_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimes g).typeVars = τ.typeVars := by
  have hlist : ∀ vs : List Ty, (∀ v ∈ vs, (v.mapOptLifetimes g).typeVars = v.typeVars) →
      (vs.map (Ty.mapOptLifetimes g)).foldl (fun acc τ => acc ∪ τ.typeVars) ∅ =
        vs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ := by
    intro vs ih
    ext x
    simp only [mem_foldl_union (f := Ty.typeVars), List.mem_map]
    constructor
    · rintro (hx | ⟨τ, ⟨v, hv, rfl⟩, hx⟩)
      · exact .inl hx
      · exact .inr ⟨v, hv, by rwa [ih v hv] at hx⟩
    · rintro (hx | ⟨v, hv, hx⟩)
      · exact .inl hx
      · exact .inr ⟨_, ⟨v, hv, rfl⟩, by rwa [ih v hv]⟩
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _; simp only [Ty.mapOptLifetimes]
  case var => intro _; simp only [Ty.mapOptLifetimes]
  case symbolic => intro _ _; simp only [Ty.mapOptLifetimes]
  case mutBorrow =>
    intro _ _ _ ihp ihc; simp only [Ty.mapOptLifetimes, Ty.typeVars, ihp, ihc]
  case mutLoan => intro _ _ ih; simp only [Ty.mapOptLifetimes, Ty.typeVars, ih]
  case shrBorrow => intro _ _ ih; simp only [Ty.mapOptLifetimes, Ty.typeVars, ih]
  case shrLoan => intro _ _ ih; simp only [Ty.mapOptLifetimes, Ty.typeVars, ih]
  case resBorrow =>
    intro _ _ _ _ ihp ihf; simp only [Ty.mapOptLifetimes, Ty.typeVars, ihp, ihf]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf
    simp only [Ty.mapOptLifetimes, Ty.typeVars, ihp, ihc, ihf]
  case box => intro _ ih; simp only [Ty.mapOptLifetimes, Ty.typeVars, ih]
  case bot => intro _ _; simp only [Ty.mapOptLifetimes, Ty.typeVars]
  case tuple => intro vs ih; simp only [Ty.mapOptLifetimes, Ty.typeVars, hlist vs ih]
  case adt => intro _ _ vs ih; simp only [Ty.mapOptLifetimes, Ty.typeVars, hlist vs ih]
  case cons =>
    intro _ _ _ ws _ ihw; simp only [Ty.mapOptLifetimes, Ty.typeVars, hlist ws ihw]
  case fnPtr =>
    intro _ _ vs _ ihv ih; simp only [Ty.mapOptLifetimes, Ty.typeVars, hlist vs ihv, ih]
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁; simp only [Ty.mapOptLifetimes, Ty.typeVars, ih₀, ih₁]
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.mapOptLifetimes_variants, Ty.typeVars_variants, Ty.typeVars_variants,
      Variants.unionMap_map_optMap]
    exact Variants.unionMap_congr fun υs hυs => hlist υs (ihV υs hυs)

/-- Filling preserves well-formedness. -/
theorem Ty.WellFormed.fillEmpty {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ : Ty} (h : τ.WellFormed D Δ) (η : Lifetime) : (τ.fillEmpty η).WellFormed D Δ :=
  Ty.WellFormed.iff_closed_L.mpr
    ⟨(Ty.closedIn_mapOptLifetimes_iff _ τ).mpr h.closed,
      (Ty.WellFormedL.mapOptLifetimes_iff hD τ _ h.closed).mpr h.toL⟩

/-- Filling a type without empty lifetime outside its layout annotations keeps its
    lifetimes. -/
theorem Ty.lifetimes_fillEmpty {η : Lifetime} {τ : Ty}
    (h : τ.eraseLayout.noEmptyLifetime) : (τ.fillEmpty η).lifetimes = τ.lifetimes := by
  rw [← Ty.lifetimes_eraseLayout_eq, Ty.eraseLayout_fillEmpty h,
    Ty.lifetimes_eraseLayout_eq]

/-- An optional lifetime of a type mapped to an optional free lifetime is itself an optional
    free lifetime. -/
theorem LftVar.ofOpt_toFree?_of_mapFree {g : Option Lifetime → Option Lifetime}
    {α : Option LftVar} {β : Option Lifetime} (h : LftVar.mapFree g α = LftVar.ofOpt β) :
    LftVar.ofOpt (LftVar.toFree? α) = α := by
  rcases α with _ | ⟨x⟩ | b
  · rfl
  · rfl
  · rcases β with _ | y
    · simp [LftVar.mapFree, LftVar.ofOpt] at h
    · simp [LftVar.mapFree, LftVar.ofOpt] at h

/-- **Lifetime maps do not add type variables compared in the `fnptr` mode.** -/
theorem Ty.InFnVars.of_mapOptLifetimes {D : DeclCtx} {g : Option Lifetime → Option Lifetime} :
    ∀ τ : Ty, ∀ {a : String}, Ty.InFnVars D (τ.mapOptLifetimes g) a →
      Ty.InFnVars D τ a := by
  have hfree : ∀ {α : Option LftVar} {β : Option Lifetime}, LftVar.mapFree g α = LftVar.ofOpt β →
      α = LftVar.ofOpt (LftVar.toFree? α) := fun h => (LftVar.ofOpt_toFree?_of_mapFree h).symm
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit =>
    intro _ a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | _ => contradiction
  case var =>
    intro _ a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | _ => contradiction
  case symbolic =>
    intro _ _ a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | _ => contradiction
  case bot =>
    intro _ _ a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | _ => contradiction
  case box =>
    intro _ ih a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | box heq h' =>
        injection heq with e
        subst e
        exact .box rfl (ih h')
    | _ => contradiction
  case shrBorrow =>
    intro α _ ih a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | shrBorrow heq h' =>
        injection heq with e₁ e₂
        subst e₂
        simp only [LftVar.monadLift_eq_ofOpt] at e₁
        refine .shrBorrow (α := LftVar.toFree? α) ?_ (ih h')
        rw [LftVar.monadLift_eq_ofOpt, ← hfree e₁]
    | _ => contradiction
  case mutLoan =>
    intro α _ ih a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | mutLoan heq h' =>
        injection heq with e₁ e₂
        subst e₂
        simp only [LftVar.monadLift_eq_ofOpt] at e₁
        refine .mutLoan (α := LftVar.toFree? α) ?_ (ih h')
        rw [LftVar.monadLift_eq_ofOpt, ← hfree e₁]
    | _ => contradiction
  case shrLoan =>
    intro α _ ih a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | shrLoan heq h' =>
        injection heq with e₁ e₂
        subst e₂
        simp only [LftVar.monadLift_eq_ofOpt] at e₁
        refine .shrLoan (α := LftVar.toFree? α) ?_ (ih h')
        rw [LftVar.monadLift_eq_ofOpt, ← hfree e₁]
    | _ => contradiction
  case mutBorrow =>
    intro α p c ihp ihc a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | mutBorrowPromised heq h' =>
        injection heq with e₁ e₂ e₃
        subst e₂
        simp only [LftVar.monadLift_eq_ofOpt] at e₁
        refine .mutBorrowPromised (α := LftVar.toFree? α) (τ_c := c) ?_ (ihp h')
        rw [LftVar.monadLift_eq_ofOpt, ← hfree e₁]
    | mutBorrowCurrent heq h' =>
        injection heq with e₁ e₂ e₃
        subst e₃
        simp only [LftVar.monadLift_eq_ofOpt] at e₁
        refine .mutBorrowCurrent (α := LftVar.toFree? α) (τ_p := p) ?_ (ihc h')
        rw [LftVar.monadLift_eq_ofOpt, ← hfree e₁]
    | _ => contradiction
  case resBorrow =>
    intro α p β f ihp ihf a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | resBorrowPromised heq h' =>
        injection heq with e₁ e₂ e₃ e₄
        subst e₂
        simp only [LftVar.monadLift_eq_ofOpt] at e₁ e₃
        refine .resBorrowPromised (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_f := f) ?_ (ihp h')
        rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, ← hfree e₁, ← hfree e₃]
    | resBorrowFuture heq h' =>
        injection heq with e₁ e₂ e₃ e₄
        subst e₄
        simp only [LftVar.monadLift_eq_ofOpt] at e₁ e₃
        refine .resBorrowFuture (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := p) ?_ (ihf h')
        rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, ← hfree e₁, ← hfree e₃]
    | _ => contradiction
  case resLoan =>
    intro α p c β f ihp ihc ihf a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | resLoanPromised heq h' =>
        injection heq with e₁ e₂ e₃ e₄ e₅
        subst e₂
        simp only [LftVar.monadLift_eq_ofOpt] at e₁ e₄
        refine .resLoanPromised (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_c := c)
          (τ_f := f) ?_ (ihp h')
        rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, ← hfree e₁, ← hfree e₄]
    | resLoanCurrent heq h' =>
        injection heq with e₁ e₂ e₃ e₄ e₅
        subst e₃
        simp only [LftVar.monadLift_eq_ofOpt] at e₁ e₄
        refine .resLoanCurrent (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := p)
          (τ_f := f) ?_ (ihc h')
        rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, ← hfree e₁, ← hfree e₄]
    | resLoanFuture heq h' =>
        injection heq with e₁ e₂ e₃ e₄ e₅
        subst e₅
        simp only [LftVar.monadLift_eq_ofOpt] at e₁ e₄
        refine .resLoanFuture (α := LftVar.toFree? α) (β := LftVar.toFree? β) (τ_p := p)
          (τ_c := c) ?_ (ihf h')
        rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, ← hfree e₁, ← hfree e₄]
    | _ => contradiction
  case ifThenElse =>
    intro _ t₀ t₁ ih₀ ih₁ a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | ifThenElseLeft heq h' =>
        injection heq with e₁ e₂ e₃
        subst e₁ e₂
        exact .ifThenElseLeft (τ₁ := t₁) rfl (ih₀ h')
    | ifThenElseRight heq h' =>
        injection heq with e₁ e₂ e₃
        subst e₁ e₃
        exact .ifThenElseRight (τ₀ := t₀) rfl (ih₁ h')
    | _ => contradiction
  case tuple =>
    intro τs ih a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | tuple heq hi h' =>
        injection heq with e
        subst e
        rw [List.getElem_map] at h'
        rw [List.length_map] at hi
        exact .tuple rfl hi (ih _ (List.getElem_mem hi) h')
    | _ => contradiction
  case cons =>
    intro _ _ τs υs _ ihυ a h
    simp only [Ty.mapOptLifetimes] at h
    cases h with
    | cons heq hk h' =>
        injection heq with e₁ e₂ e₃ e₄
        subst e₁ e₂ e₄
        rw [List.getElem_map] at h'
        rw [List.length_map] at hk
        exact .cons rfl hk (ihυ _ (List.getElem_mem hk) h')
    | _ => contradiction
  case adt =>
    intro T αs τs ih a h
    simp only [Ty.mapOptLifetimes] at h
    have hαs : ∀ {αs' : List (Option Lifetime)}, αs.map (LftVar.mapFree g) = αs'.map LftVar.ofOpt →
        αs = (αs.map LftVar.toFree?).map LftVar.ofOpt := by
      intro αs' he
      rw [List.map_map]
      conv_lhs => rw [← List.map_id αs]
      refine List.map_congr_left fun α hα => ?_
      have hm : LftVar.mapFree g α ∈ αs'.map LftVar.ofOpt := he ▸ List.mem_map_of_mem hα
      obtain ⟨β, -, hβ⟩ := List.mem_map.mp hm
      exact hfree hβ.symm
    cases h with
    | adtCall heq hd hj hcall hmem =>
        injection heq with e₁ e₂ e₃
        subst e₁ e₃
        rw [List.getElem_map, Ty.typeVars_mapOptLifetimes] at hmem
        exact .adtCall (αs := αs.map LftVar.toFree?) (by rw [← hαs e₂]) hd (by simpa using hj) hcall hmem
    | adtNotCall heq hd hj hcall h' =>
        injection heq with e₁ e₂ e₃
        subst e₁ e₃
        rw [List.getElem_map] at h'
        rw [List.length_map] at hj
        exact .adtNotCall (αs := αs.map LftVar.toFree?) (by rw [← hαs e₂]) hd hj hcall
          (ih _ (List.getElem_mem hj) h')
    | _ => contradiction
  case fnPtr =>
    intro n C τs τ _ _ a h
    have ht := Ty.typeVars_mapOptLifetimes g (.fnPtr n C τs τ)
    simp only [Ty.mapOptLifetimes] at h ht
    cases h with
    | fnPtr heq hmem =>
        injection heq with e₁ e₂ e₃ e₄
        subst e₁ e₂ e₃ e₄
        rw [ht] at hmem
        exact .fnPtr rfl hmem
    | _ => contradiction
  case variants =>
    intro _ τs V _ ihV a h
    rw [Ty.mapOptLifetimes_variants] at h
    cases h with
    | variants heq hn hk h' =>
        injection heq with e₁ e₂ e₃
        subst e₁ e₂ e₃
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
        rw [List.getElem_map] at h'
        exact .variants rfl h₀ (by simpa using hk)
          (ihV υs₀ (Variants.lookup_mem h₀) _ (List.getElem_mem _) h')
    | _ => contradiction

end BorrowCheck.BC

end
