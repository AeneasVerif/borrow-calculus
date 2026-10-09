module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.DeclWellFormed

@[expose] public section

/-!
# Commuting declaration instantiation with a lifetime renaming

`Value.substDecl` instantiates the binders of a declaration inside a *declared*
field type; `Value.substLifetimes` renames the lifetimes of a value. The two
commute unconditionally: `lftArg` defaults to the empty lifetime and `tyArg`
defaults to the original variable, both fixed by lifetime renaming.
Constructor substitutions traverse layout arguments as well as current fields,
although semantic lifetime collection inspects only current fields.
-/

namespace BorrowCheck.BC

/-- `findIdx?` of a bound lifetime is in range. -/
private theorem TypeDecl.findIdx?_of_mem_boundLifetimes {T_d : TypeDecl} {α : Lifetime}
    (h : α ∈ T_d.boundLifetimes) :
    ∃ i, T_d.lifetimes.findIdx? (fun b => b.name = α) = some i ∧
      i < T_d.lifetimes.length := by
  simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at h
  obtain ⟨b, hb, hname⟩ := h
  have hany : T_d.lifetimes.any (fun b => b.name = α) = true := by
    simp only [List.any_eq_true]
    exact ⟨b, hb, by simpa using hname⟩
  have hsome : (T_d.lifetimes.findIdx? (fun b => b.name = α)).isSome = true := by
    rw [List.findIdx?_isSome]; exact hany
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨i, hi, (List.findIdx?_eq_some_iff_findIdx_eq.mp hi).1⟩

/-- A bound lifetime's argument is one of the supplied arguments, provided the
    argument list has the declared arity. -/
theorem TypeDecl.lftArg_mem {T_d : TypeDecl} {α : Lifetime}
    {αs : List (Option Lifetime)}
    (h : α ∈ T_d.boundLifetimes) (hlen : T_d.lifetimes.length = αs.length) :
    T_d.lftArg αs α ∈ αs := by
  obtain ⟨i, hi, hlt⟩ := TypeDecl.findIdx?_of_mem_boundLifetimes h
  simp only [TypeDecl.lftArg, hi]
  rw [List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

/-- The lifetime-argument lookup commutes with a renaming, *unconditionally*.

    Both of `lftArg`'s total-lookup defaults (an undeclared lifetime, and a
    bound lifetime whose argument is missing) yield the empty lifetime, which
    every renaming fixes, so no boundedness or arity hypothesis is needed —
    exactly as for `TypeDecl.tyArg_substLifetimes`. -/
theorem TypeDecl.lftArg_map {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {f : Option Lifetime → Option Lifetime}
    (hf : f none = none) {α : Lifetime} :
    f (T_d.lftArg αs α) = T_d.lftArg (αs.map f) α := by
  cases hidx : T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | none => simp [TypeDecl.lftArg, hidx, hf]
  | some i =>
      by_cases hi : i < αs.length
      · simp only [TypeDecl.lftArg, hidx,
          List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (show i < (αs.map f).length by
            simpa using hi),
          Option.getD_some, List.getElem_map]
      · have hge : αs.length ≤ i := by omega
        simp only [TypeDecl.lftArg, hidx,
          List.getElem?_eq_none hge,
          List.getElem?_eq_none (show (αs.map f).length ≤ i by
            simpa using hge),
          Option.getD_none, hf]

private theorem TypeDecl.lftArg_substLifetimes {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {σ : Lifetime → Lifetime} {α : Lifetime} :
    (T_d.lftArg αs α).map σ =
      T_d.lftArg (αs.map (Option.map σ)) α :=
  TypeDecl.lftArg_map (f := Option.map σ) rfl

/-- The type-argument lookup commutes with a renaming unconditionally. -/
private theorem TypeDecl.tyArg_substLifetimes {T_d : TypeDecl} {τs : List Value}
    {σ : Lifetime → Lifetime} {a : String} :
    ((T_d.tyArg τs a).getD (.var a)).substLifetimes σ =
      (T_d.tyArg (τs.map (Value.substLifetimes σ)) a).getD (.var a) := by
  cases hidx : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, hidx, Value.substLifetimes]
  | some j =>
      by_cases hj : j < τs.length
      · simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem (show j < (τs.map (Value.substLifetimes σ)).length by simpa using hj),
          Option.getD_some, List.getElem_map]
      · have hge : τs.length ≤ j := by omega
        simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_none hge,
          List.getElem?_eq_none (show (τs.map (Value.substLifetimes σ)).length ≤ j by simpa using hge),
          Option.getD_none, Value.substLifetimes]

/-- Every lifetime of a sub-value of a value is a lifetime of the value.
    Stated in the `foldl` shape used by `Value.allLifetimes` for lists. -/
theorem Values.mem_foldl_allLifetimes {α : Lifetime} {τs : List Value}
    {acc : Finset Lifetime} {τ : Value} (hmem : τ ∈ τs)
    (h : α ∈ τ.allLifetimes) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) acc := by
  induction τs generalizing acc with
  | nil => simp at hmem
  | cons τ₀ τs ih =>
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · -- the accumulator only ever grows
        have hgrow : ∀ (τs : List Value) (a b : Finset Lifetime), a ⊆ b →
            τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) a ⊆
              τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) b := by
          intro τs
          induction τs with
          | nil => intro a b hab; exact hab
          | cons τ₁ τs ihg =>
              intro a b hab
              exact ihg _ _ (Finset.union_subset_union hab subset_rfl)
        have hstart : α ∈ acc ∪ τ.allLifetimes := Finset.mem_union_right acc h
        have hbase : ∀ (τs : List Value) (a : Finset Lifetime), α ∈ a →
            α ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) a := by
          intro τs
          induction τs with
          | nil => intro a ha; exact ha
          | cons τ₁ τs ihb =>
              intro a ha
              exact ihb _ (Finset.mem_union_left _ ha)
        exact hbase τs _ hstart
      · exact ih hmem'

/-- **Declaration instantiation commutes with a lifetime renaming.**

    No hypothesis is needed: `TypeDecl.lftArg` and `TypeDecl.tyArg` are total
    lookups whose defaults (the empty lifetime, resp. the type variable itself)
    are fixed by every renaming. -/
theorem Value.substDecl_substLifetimes {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value} {σ : Lifetime → Lifetime} :
    ∀ τ : Value,
      (τ.substDecl T_d αs τs).substLifetimes σ =
        τ.substDecl T_d (αs.map (Option.map σ))
          (τs.map (Value.substLifetimes σ)) := by
  have hopt : ∀ {a : Option Lifetime},
      (a.bind (T_d.lftArg αs)).map σ =
        a.bind (T_d.lftArg (αs.map (Option.map σ))) := by
    intro a
    cases a with
    | none => rfl
    | some α => exact TypeDecl.lftArg_substLifetimes
  have hmap : ∀ vs : List Value,
      (∀ v ∈ vs, (v.substDecl T_d αs τs).substLifetimes σ =
        v.substDecl T_d (αs.map (Option.map σ))
          (τs.map (Value.substLifetimes σ))) →
      (vs.map (Value.substDecl T_d αs τs)).map (Value.substLifetimes σ) =
        vs.map (Value.substDecl T_d (αs.map (Option.map σ))
          (τs.map (Value.substLifetimes σ))) := by
    intro vs ih
    simp only [List.map_map]
    exact List.map_congr_left (fun v hv => ih v hv)
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic => intro s l; simp only [Value.substDecl, Value.substLifetimes]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁
      simp only [Value.substDecl, Value.substLifetimes, ih₀, ih₁]
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf
      simp only [Value.substDecl, Value.substLifetimes, hopt, ihp, ihc, ihf]
  case cResBorrow =>
      intro _ _ _ _ ihp ihf
      simp only [Value.substDecl, Value.substLifetimes, hopt, ihp, ihf]
  case cLit => intro _; simp only [Value.substDecl, Value.substLifetimes]
  case cVar =>
      intro a
      simpa only [Value.substDecl] using
        TypeDecl.tyArg_substLifetimes (T_d := T_d) (τs := τs) (σ := σ) (a := a)
  case cTuple =>
      intro vs ih
      simp only [Value.substDecl, Value.substLifetimes]
      exact congrArg Value.tuple (hmap vs ih)
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc
      simp only [Value.substDecl, Value.substLifetimes]
      rw [hopt, ihp, ihc]
  case cShrBorrow
  | cMutLoan
  | cShrLoan =>
      intro a τ ih
      simp only [Value.substDecl, Value.substLifetimes]
      rw [hopt, ih]
  case cBox | cBot =>
      intro τ ih
      simp only [Value.substDecl, Value.substLifetimes]
      rw [ih]
  case cAdt =>
      intro T as vs ih
      simp only [Value.substDecl, Value.substLifetimes, Value.adt.injEq,
        true_and]
      refine ⟨?_, hmap vs ih⟩
      simp only [List.map_map]
      exact List.map_congr_left (fun a _ => hopt)
  case cCons =>
      intro T n vs υs ihτ ihυ
      simp only [Value.substDecl, Value.substLifetimes, Value.cons.injEq,
        true_and]
      exact ⟨hmap vs ihτ, hmap υs ihυ⟩
  case cFnPtr =>
      intro vs τ ihs ih
      simp only [Value.substDecl, Value.substLifetimes]
      rw [hmap vs ihs, ih]

/-! ### Instantiation only introduces the lifetimes it is given -/

/-- Membership in a `foldl`-shaped union of `Value.lifetimes`. -/
theorem Values.mem_foldl_lifetimes_iff {α : Lifetime} {τs : List Value}
    {acc : Finset Lifetime} :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc ↔
      α ∈ acc ∨ ∃ τ ∈ τs, α ∈ τ.lifetimes := by
  induction τs generalizing acc with
  | nil => simp
  | cons τ τs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨v, hv, hα⟩)
        · exact Or.inl h
        · exact Or.inr ⟨τ, Or.inl rfl, h⟩
        · exact Or.inr ⟨v, Or.inr hv, hα⟩
      · rintro (h | ⟨v, hv | hv, hα⟩)
        · exact Or.inl (Or.inl h)
        · subst hv; exact Or.inl (Or.inr hα)
        · exact Or.inr ⟨v, hv, hα⟩

/-- **Instantiation introduces no new lifetime.**

    Because `TypeDecl.lftArg` is a total lookup whose default is the *empty*
    lifetime, every lifetime of an instantiated declared type comes either from
    the lifetime arguments or from the type arguments — never from the
    declaration itself. -/
theorem Value.mem_substDecl_lifetimes {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value} {α : Lifetime} :
    ∀ τ : Value, α ∈ (τ.substDecl T_d αs τs).lifetimes →
      some α ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes := by
  have hopt : ∀ {a : Option Lifetime},
      α ∈ (a.bind (T_d.lftArg αs)).toList.toFinset → some α ∈ αs := by
    intro a ha
    cases a with
    | none => simp at ha
    | some β =>
        replace ha : α ∈ (T_d.lftArg αs β).toList.toFinset := ha
        cases hb : T_d.lftArg αs β with
        | none => rw [hb] at ha; simp at ha
        | some γ =>
            rw [hb] at ha
            simp only [Option.toList_some, List.toFinset_cons,
              List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
              or_false] at ha
            subst ha
            -- `lftArg` returned an actual lifetime, so it read it off `αs`
            simp only [TypeDecl.lftArg] at hb
            split at hb
            · rename_i i _
              cases hi : αs[i]? with
              | none => rw [hi] at hb; simp at hb
              | some a' =>
                  rw [hi] at hb
                  simp only [Option.getD_some] at hb
                  subst hb
                  exact List.mem_of_getElem? hi
            · simp at hb
  have hlist : ∀ vs : List Value,
      (∀ v ∈ vs, α ∈ (v.substDecl T_d αs τs).lifetimes →
        some α ∈ αs ∨ ∃ w ∈ τs, α ∈ w.lifetimes) →
      α ∈ (vs.map (Value.substDecl T_d αs τs)).foldl
            (fun acc τ => acc ∪ τ.lifetimes) ∅ →
      some α ∈ αs ∨ ∃ w ∈ τs, α ∈ w.lifetimes := by
    intro vs ih hmem
    rcases Values.mem_foldl_lifetimes_iff.mp hmem with h | ⟨v, hv, hα⟩
    · simp at h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ih w hw hα
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic => intro s l h; simp [Value.substDecl, Value.lifetimes] at h
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ h
      simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
      exact h.elim ih₀ ih₁
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf h
      simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
      rcases h with (((h | h) | h) | h) | h
      · exact Or.inl (hopt h)
      · exact ihp h
      · exact ihc h
      · exact Or.inl (hopt h)
      · exact ihf h
  case cResBorrow =>
      intro _ _ _ _ ihp ihf h
      simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
      rcases h with ((h | h) | h) | h
      · exact Or.inl (hopt h)
      · exact ihp h
      · exact Or.inl (hopt h)
      · exact ihf h
  case cLit => intro _ h; simp [Value.substDecl, Value.lifetimes] at h
  case cBot => intro _ _ h; simp [Value.substDecl, Value.lifetimes] at h
  case cVar =>
      intro a h
      simp only [Value.substDecl, TypeDecl.tyArg] at h
      split at h
      · rename_i j _
        cases hj : τs[j]? with
        | none => rw [hj] at h; simp [Value.lifetimes] at h
        | some v =>
            rw [hj] at h
            simp only [Option.getD_some] at h
            exact Or.inr ⟨v, List.mem_of_getElem? hj, h⟩
      · simp [Value.lifetimes] at h
  case cTuple =>
      intro vs ih h
      simp only [Value.substDecl, Value.lifetimes] at h
      exact hlist vs ih h
  case cFnPtr =>
      intro vs τ ihs ih h
      simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
      rcases h with h | h
      · exact hlist vs ihs h
      · exact ih h
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc h
      simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
      rcases h with (h | h) | h
      · exact Or.inl (hopt h)
      · exact ihp h
      · exact ihc h
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro a τ ih h
      simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
      rcases h with h | h
      · exact Or.inl (hopt h)
      · exact ih h
  case cBox =>
      intro τ ih h
      simp only [Value.substDecl, Value.lifetimes] at h
      exact ih h
  case cAdt =>
      intro T as vs ih h
      simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
      rcases h with h | h
      · simp only [List.mem_toFinset, List.mem_flatMap] at h
        obtain ⟨b, hb, hα⟩ := h
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact Or.inl (hopt (by simpa using hα))
      · exact hlist vs ih h
  case cCons =>
      intro T n vs υs ihτ ihυ h
      simp only [Value.substDecl, Value.lifetimes] at h
      exact hlist υs ihυ h

/-- The instantiated field types of a constructor commute with a lifetime
    renaming. Like `Value.substDecl_substLifetimes`, this needs no hypothesis:
    in particular neither the declared arity of `ᾱ?` nor `𝒟.WellFormed`. -/
theorem TypeDecl.fieldTypes_substLifetimes {T_d : TypeDecl}
    {n : Nat} {αs : List (Option Lifetime)} {τs τf : List Value}
    {σ : Lifetime → Lifetime}
    (h : T_d.fieldTypes n αs τs = τf) :
    T_d.fieldTypes n (αs.map (Option.map σ))
        (τs.map (Value.substLifetimes σ)) =
      τf.map (Value.substLifetimes σ) := by
  subst h
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine (List.map_congr_left ?_).symm
  intro τ _
  simp only [Function.comp_apply]
  exact Value.substDecl_substLifetimes (τs := τs) τ

/-! ### Composing two instantiations

A *declared* field type of `U` may itself mention `U`'s binders; instantiating
`U` and then instantiating an outer declaration `T_d` is the same as
instantiating `U` at the already-instantiated arguments.

The lifetime half needs no hypothesis at all — `TypeDecl.lftArg_map` is
unconditional, because both of `lftArg`'s total-lookup defaults are the empty
lifetime, which every substitution fixes. The type-variable half does need
hypotheses: `tyArg`'s default is the *variable itself*, which the outer
substitution may capture. So we ask that the declared type only mentions `U`'s
binders, and that enough type arguments were supplied. -/

/-- Membership in a `foldl`-shaped union of `Value.typeVars`. -/
private theorem Values.mem_foldl_typeVars_iff {a : String} {τs : List Value}
    {acc : Finset String} :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.typeVars) acc ↔
      a ∈ acc ∨ ∃ τ ∈ τs, a ∈ τ.typeVars := by
  induction τs generalizing acc with
  | nil => simp
  | cons τ τs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨v, hv, ha⟩)
        · exact Or.inl h
        · exact Or.inr ⟨τ, Or.inl rfl, h⟩
        · exact Or.inr ⟨v, Or.inr hv, ha⟩
      · rintro (h | ⟨v, hv | hv, ha⟩)
        · exact Or.inl (Or.inl h)
        · subst hv; exact Or.inl (Or.inr ha)
        · exact Or.inr ⟨v, hv, ha⟩

/-- A member of a list whose type variables are all bound has its own type
    variables bound. -/
private theorem Values.typeVars_subset_of_mem {U_d : TypeDecl} {τs : List Value}
    (h : τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ⊆ U_d.boundTypeVars)
    {τ : Value} (hτ : τ ∈ τs) : τ.typeVars ⊆ U_d.boundTypeVars :=
  fun _ ha => h (Values.mem_foldl_typeVars_iff.mpr (Or.inr ⟨τ, hτ, ha⟩))

/-- `findIdx?` of a bound type variable is in range. -/
private theorem TypeDecl.findIdx?_of_mem_boundTypeVars {U_d : TypeDecl}
    {a : String} (h : a ∈ U_d.boundTypeVars) :
    ∃ j, U_d.typeVars.findIdx? (fun b => b.name = a) = some j ∧
      j < U_d.typeVars.length := by
  simp only [TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at h
  obtain ⟨b, hb, hname⟩ := h
  have hany : U_d.typeVars.any (fun b => b.name = a) = true := by
    simp only [List.any_eq_true]
    exact ⟨b, hb, by simpa using hname⟩
  have hsome : (U_d.typeVars.findIdx? (fun b => b.name = a)).isSome = true := by
    rw [List.findIdx?_isSome]; exact hany
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨j, hj, (List.findIdx?_eq_some_iff_findIdx_eq.mp hj).1⟩

/-- **Instantiation composes.** -/
private theorem Value.substDecl_substDecl {U_d T_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hυ : U_d.typeVars.length ≤ υs.length) :
    ∀ τ : Value, τ.typeVars ⊆ U_d.boundTypeVars →
      (τ.substDecl U_d βs υs).substDecl T_d αs τs
        = τ.substDecl U_d (βs.map (fun β => β.bind (T_d.lftArg αs)))
            (υs.map (Value.substDecl T_d αs τs)) := by
  have hopt : ∀ {a : Option Lifetime},
      (a.bind (U_d.lftArg βs)).bind (T_d.lftArg αs) =
        a.bind (U_d.lftArg (βs.map (fun β => β.bind (T_d.lftArg αs)))) := by
    intro a
    cases a with
    | none => rfl
    | some β =>
        exact TypeDecl.lftArg_map
          (f := fun β => β.bind (T_d.lftArg αs)) rfl
  have hmap : ∀ vs : List Value,
      (∀ v ∈ vs, v.typeVars ⊆ U_d.boundTypeVars →
        (v.substDecl U_d βs υs).substDecl T_d αs τs =
          v.substDecl U_d (βs.map (fun β => β.bind (T_d.lftArg αs)))
            (υs.map (Value.substDecl T_d αs τs))) →
      vs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ⊆ U_d.boundTypeVars →
      (vs.map (Value.substDecl U_d βs υs)).map (Value.substDecl T_d αs τs) =
        vs.map (Value.substDecl U_d (βs.map (fun β => β.bind (T_d.lftArg αs)))
          (υs.map (Value.substDecl T_d αs τs))) := by
    intro vs ih hsub
    simp only [List.map_map]
    exact List.map_congr_left
      (fun v hv => ih v hv (Values.typeVars_subset_of_mem hsub hv))
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic => intro s l h; simp only [Value.substDecl]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ h
      simp only [Value.typeVars, Finset.union_subset_iff] at h
      simp only [Value.substDecl, ih₀ h.1, ih₁ h.2]
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf hsub
      simp only [Value.typeVars, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, hopt, ihp hsub.1.1, ihc hsub.1.2, ihf hsub.2]
  case cResBorrow =>
      intro _ _ _ _ ihp ihf hsub
      simp only [Value.typeVars, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, hopt, ihp hsub.1, ihf hsub.2]
  case cLit => intro _ _; simp only [Value.substDecl]
  case cVar =>
      intro a ha
      have hmem : a ∈ U_d.boundTypeVars := ha (by simp [Value.typeVars])
      obtain ⟨j, hfind, hj⟩ := TypeDecl.findIdx?_of_mem_boundTypeVars hmem
      have hjlen : j < υs.length := by omega
      simp only [Value.substDecl, TypeDecl.tyArg, hfind,
        List.getElem?_eq_getElem hjlen,
        List.getElem?_eq_getElem (show j < (υs.map
          (Value.substDecl T_d αs τs)).length by simpa using hjlen),
        Option.getD_some, List.getElem_map]
  case cTuple =>
      intro vs ih hsub
      simp only [Value.substDecl, Value.typeVars] at *
      exact congrArg Value.tuple (hmap vs ih hsub)
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc hsub
      simp only [Value.typeVars, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl]
      rw [hopt, ihp hsub.1, ihc hsub.2]
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro a τ ih hsub
      simp only [Value.typeVars] at hsub
      simp only [Value.substDecl]
      rw [hopt, ih hsub]
  case cBox | cBot =>
      intro τ ih hsub
      simp only [Value.typeVars] at hsub
      simp only [Value.substDecl]
      rw [ih hsub]
  case cAdt =>
      intro T as vs ih hsub
      simp only [Value.typeVars] at hsub
      simp only [Value.substDecl, Value.adt.injEq, true_and]
      refine ⟨?_, hmap vs ih hsub⟩
      simp only [List.map_map]
      exact List.map_congr_left (fun a _ => hopt)
  case cCons =>
      intro T n vs υs' ihτ ihυ hsub
      simp only [Value.typeVars, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, Value.cons.injEq, true_and]
      exact ⟨hmap vs ihτ hsub.1, hmap υs' ihυ hsub.2⟩
  case cFnPtr =>
      intro vs τ ihs ih hsub
      simp only [Value.typeVars, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, Value.fnPtr.injEq]
      exact ⟨hmap vs ihs hsub.1, ih hsub.2⟩

/-- A declaration whose constructors are consistent has, for every constructor
    index, declared field types mentioning only its own binders. -/
private theorem DeclCtx.WellFormed.ctor_typeVars {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.typeVars ⊆ U_d.boundTypeVars := by
  refine ((hD.1 U U_d hd).1.1 (U_d.ctor n) ?_ τ hτ).2
  simp only [TypeDecl.ctor] at hτ ⊢
  cases hn : U_d.constructors[n]? with
  | none => rw [hn] at hτ; simp at hτ
  | some C => simpa using List.mem_of_getElem? hn

/-- Public composition API, retaining the original private proof. -/
theorem Value.substituteDecl_comp {U_d T_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value} {τ : Value}
    (hυ : U_d.typeVars.length ≤ υs.length) (hscope : τ.typeVars ⊆ U_d.boundTypeVars) :
    (τ.substDecl U_d βs υs).substDecl T_d αs τs =
      τ.substDecl U_d (βs.map (fun β => β.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d αs τs)) :=
  Value.substDecl_substDecl hυ τ hscope

/-- **The instantiated field types of a constructor compose.** -/
theorem TypeDecl.fieldTypes_substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {U : String} {U_d : TypeDecl} {n : Nat}
    {βs : List (Option Lifetime)} {υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hυ : U_d.typeVars.length ≤ υs.length) :
    (U_d.fieldTypes n βs υs).map (Value.substDecl T_d αs τs) =
      U_d.fieldTypes n
        (βs.map (fun β => β.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d αs τs)) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  exact Value.substDecl_substDecl hυ τ (hD.ctor_typeVars hd n hτ)

/-! ### The arity invariant carried by the substitution lemma

`Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare their fields against
`fieldTypes`, and `Value.substDecl_substDecl` only composes when enough type
arguments were supplied. `WellTyped` records that, but it also records the
field *layout*, which the subtyping induction would then have to re-establish.
`ArityOk` keeps only what is needed, and is consequently closed under
instantiation with no side conditions. -/

mutual
/-- Every ADT node is applied to exactly its declared number of type
    arguments. -/
def Value.ArityOk (D : DeclCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.ArityOk D τs
  | .mutBorrow _ τ_p τ_c => τ_p.ArityOk D ∧ τ_c.ArityOk D
  | .shrBorrow _ τ => τ.ArityOk D
  | .mutLoan _ τ => τ.ArityOk D
  | .shrLoan _ τ => τ.ArityOk D
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.ArityOk D ∧ τ_c.ArityOk D ∧ τ_f.ArityOk D
  | .resBorrow _ τ_p _ τ_f => τ_p.ArityOk D ∧ τ_f.ArityOk D
  | .box τ => τ.ArityOk D
  | .adt T _ τs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧ Values.ArityOk D τs
  | .cons T _ τs υs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        Values.ArityOk D τs ∧ Values.ArityOk D υs
  | .bot τ => τ.ArityOk D
  | .fnPtr τs τ => Values.ArityOk D τs ∧ τ.ArityOk D
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.ArityOk D ∧ τ₁.ArityOk D

def Values.ArityOk (D : DeclCtx) : List Value → Prop
  | [] => True
  | τ :: τs => τ.ArityOk D ∧ Values.ArityOk D τs
end

theorem Values.ArityOk.get {D : DeclCtx} {τs : List Value}
    (h : Values.ArityOk D τs) (i : Nat) (hi : i < τs.length) :
    τs[i].ArityOk D := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Values.ArityOk.of_forall {D : DeclCtx} {τs : List Value}
    (h : ∀ τ ∈ τs, τ.ArityOk D) : Values.ArityOk D τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun w hw => h w (by simp [hw]))⟩

theorem Values.ArityOk.mem {D : DeclCtx} {τs : List Value}
    (h : Values.ArityOk D τs) {τ : Value} (hτ : τ ∈ τs) : τ.ArityOk D := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h.get i hi

private theorem Values.ArityOk.congr {D : DeclCtx} {τs τs' : List Value}
    (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].ArityOk D ↔ τs'[i].ArityOk D) :
    Values.ArityOk D τs ↔ Values.ArityOk D τs' := by
  constructor
  · intro ha
    apply Values.ArityOk.of_forall
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i (by omega)).mp (ha.get i (by omega))
  · intro ha
    apply Values.ArityOk.of_forall
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i hi).mpr (ha.get i (by omega))

/-- Well-formed values satisfy the arity invariant: `Value.WellFormed` records
    the declared arity of every ADT node exactly, which is (strictly more than)
    what `Value.ArityOk` asks for. -/
theorem Value.WellFormed.arityOk {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {τ : Value}, τ.WellFormed D Δ → τ.ArityOk D := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro _; trivial
  | var _ => intro _; trivial
  | tuple τs ih =>
      intro h
      rw [Value.WellFormed.tuple_iff] at h
      exact Values.ArityOk.of_forall (fun w hw => ih w hw (h w hw))
  | mutBorrow _ τ_p τ_c ihp ihc =>
      intro h
      rw [Value.WellFormed.mutBorrow_iff] at h
      exact ⟨ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih => intro h; rw [Value.WellFormed.shrBorrow_iff] at h; exact ih h
  | mutLoan _ _ ih => intro h; rw [Value.WellFormed.mutLoan_iff] at h; exact ih h
  | shrLoan _ _ ih => intro h; rw [Value.WellFormed.shrLoan_iff] at h; exact ih h
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      rw [Value.WellFormed.resLoan_iff] at h
      exact ⟨ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      rw [Value.WellFormed.resBorrow_iff] at h
      exact ⟨ihp h.2.1, ihf h.2.2⟩
  | box _ ih => intro h; rw [Value.WellFormed.box_iff] at h; exact ih h
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormed.adt_iff] at h
      obtain ⟨⟨T_d, hd, _, hlenτ⟩, hargs⟩ := h
      exact ⟨T_d, hd, hlenτ,
        Values.ArityOk.of_forall (fun w hw => ih w hw (hargs w hw))⟩
  | cons T n τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormed.cons_iff] at h
      obtain ⟨hargs, ⟨T_d, hd, hlenτ, -⟩, hfields⟩ := h
      exact ⟨T_d, hd, hlenτ,
        Values.ArityOk.of_forall (fun w hw => ihτ w hw (hargs w hw)),
        Values.ArityOk.of_forall (fun w hw => ihυ w hw (hfields w hw))⟩
  | bot _ ih => intro h; rw [Value.WellFormed.bot_iff] at h; exact ih h
  | fnPtr τs τ ihs ih =>
      intro h
      rw [Value.WellFormed.fnPtr_iff] at h
      exact ⟨Values.ArityOk.of_forall (fun w hw => ihs w hw (h.1 w hw)), ih h.2⟩
  | symbolic s l => intro h; trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Value.WellFormed.ifThenElse_iff] at h
      exact ⟨ih₀ h.2.1, ih₁ h.2.2⟩

/-- The arity invariant is closed under instantiation. -/
private theorem Value.ArityOk.substDecl {D : DeclCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hargs : Values.ArityOk D τs) :
    ∀ τ : Value, τ.ArityOk D → (τ.substDecl T_d αs τs).ArityOk D := by
  have hmap : ∀ vs : List Value,
      (∀ v ∈ vs, v.ArityOk D → (v.substDecl T_d αs τs).ArityOk D) →
      Values.ArityOk D vs →
      Values.ArityOk D (vs.map (Value.substDecl T_d αs τs)) := by
    intro vs ih h
    refine Values.ArityOk.of_forall (fun w hw => ?_)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv (h.mem hv)
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic => intro s l h; simp only [Value.substDecl, Value.ArityOk]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp h.1, ihc h.2.1, ihf h.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp h.1, ihf h.2⟩
  case cLit => intro _ _; simp only [Value.substDecl, Value.ArityOk]
  case cVar =>
      intro a _
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp only [Option.getD_none, Value.ArityOk]
        | some τ' =>
            simp only [Option.getD_some]
            exact hargs.mem (List.mem_of_getElem? hj)
      · trivial
  case cTuple =>
      intro vs ih h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact hmap vs ih h
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp h.1, ihc h.2⟩
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ih h
  case cBox | cBot =>
      intro τ ih h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ih h
  case cAdt =>
      intro T as vs ih h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs'⟩ := h
      exact ⟨U_d, hd, by simpa using hlen, hmap vs ih hargs'⟩
  case cCons =>
      intro T n vs υs ihτ ihυ h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs', hfields⟩ := h
      exact ⟨U_d, hd, by simpa using hlen, hmap vs ihτ hargs', hmap υs ihυ hfields⟩
  case cFnPtr =>
      intro vs τ ihs ih h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨hmap vs ihs h.1, ih h.2⟩

/-- Every declared field type of every constructor satisfies the arity
    invariant. -/
theorem DeclCtx.WellFormed.ctor_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.ArityOk D := by
  have hmemC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact Value.WellFormed.arityOk ((hD.1 U U_d hd).2.1 (U_d.ctor n) hmemC k hk)

/-- Every declared field type of every constructor is well formed at the
    declaration's own binders. -/
theorem DeclCtx.WellFormed.ctor_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.WellFormed D U_d.boundTyVarCtx := by
  have hmemC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact (hD.1 U U_d hd).2.1 (U_d.ctor n) hmemC k hk

theorem DeclCtx.WellFormed.wellFormedCtors {D : DeclCtx} (h : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) :
    T_d.WellFormedCtors D :=
  (h.1 T T_d hd).2.1

/-- The instantiated field types of a constructor satisfy the arity
    invariant. -/

theorem TypeDecl.fieldTypes_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hargs : Values.ArityOk D τs) :
    Values.ArityOk D (U_d.fieldTypes n αs τs) := by
  refine Values.ArityOk.of_forall (fun w hw => ?_)
  simp only [TypeDecl.fieldTypes] at hw
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
  exact Value.ArityOk.substDecl hargs τ (hD.ctor_arityOk hd n hτ)

/-- Compatible values agree on the ADT arity invariant.

It has to be stated as an *equivalence*: `Compat-Symm` is a primitive rule, so
any induction on `Compat` that concluded in one direction only would not go
through. Stating it as an `Iff` also supplies the missing hypothesis in the
`Compat-Trans` case, where nothing is known a priori about the middle value. -/
private theorem Compat.arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') : τ.ArityOk D ↔ τ'.ArityOk D := by
  induction h with
  | refl hv => subst hv; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp [Literal.Val.toType, Value.ArityOk]
  | symbolic hv _ ih =>
      subst hv
      simpa only [Value.ArityOk] using ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      exact ⟨fun h => ih₀.mp h.1, fun h => ⟨ih₀.mpr h, ih₁.mpr h⟩⟩
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      constructor
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih i (by omega)).mp (hk.get i (by omega))
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih i hi).mpr (hk.get i (by omega))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      exact and_congr ihp ihc
  | shrBorrow hv₀ hv₁ _ ih => subst hv₀; subst hv₁; simpa only [Value.ArityOk] using ih
  | box hv₀ hv₁ _ ih => subst hv₀; subst hv₁; simpa only [Value.ArityOk] using ih
  | mutLoan hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | shrLoan hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | resLoan hv₀ hpc hcf hc ihpc ihcf ih =>
      subst hv₀
      constructor
      · exact fun hw => ih.mp hw.2.1
      · intro hw
        have hwc := ih.mpr hw
        exact ⟨ihpc.mpr hwc, hwc, ihcf.mp hwc⟩
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simpa only [Value.ArityOk, and_comm] using ih
  | bot hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨U_d, hd, harity, hargs⟩
        refine ⟨U_d, hd, by omega, Values.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨U_d, hd, harity, hargs⟩
        refine ⟨U_d, hd, by omega, Values.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j hj).mpr (hargs.get j (by omega))
  | consAdt hv₀ hv₁ hd hlenα hlenτ hargs hn hf hlenυ hfields ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨U_d', hd', harity, hargs, -⟩
        refine ⟨U_d', hd', by omega, Values.ArityOk.of_forall ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨U_d', hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst U_d'
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall ?_,
          Values.ArityOk.of_forall ?_⟩
        · intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj).mpr (hargs'.get j (by omega))
        · intro w hw
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ih k hk).mpr
            ((TypeDecl.fieldTypes_arityOk hD hd hargs').get k (by omega))
  | fnPtr hv₀ hv₁ hlen _ _ ihs ih =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      refine and_congr ?_ ih
      constructor
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i (by omega)).mp (hk.get i (by omega))
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i hi).mpr (hk.get i (by omega))

/-- Compatibility is preserved by instantiating a declaration's binders.

`Compat-Cons-Adt` compares the fields against the *declared* field types, so the
instantiation has to be pushed through `TypeDecl.fieldTypes`; that is
`TypeDecl.fieldTypes_substDecl`, whence the declaration-context well-formedness
hypothesis. -/
theorem Compat.substDecl {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    {τ τ' : Value} (h : Compat D τ τ') (ha : τ.ArityOk D) :
    Compat D (τ.substDecl T_d αs τs) (τ'.substDecl T_d αs τs) := by
  revert ha
  induction h with
  | refl hv => subst hv; intro _; exact .refl rfl
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      intro ha
      simp only [Value.substDecl, Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv h ih =>
      subst hv
      intro ha
      simp only [Value.substDecl]
      exact .symbolic rfl (by simpa only [Value.substDecl] using ih ha)
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      intro ha
      simp only [Value.substDecl]
      exact .ifThenElse rfl (ih₀ ha.1) (ih₁ ha.2)
  | symm hsym ih => intro ha; exact .symm (ih ((Compat.arityOk_iff hD hsym).mpr ha))
  | trans h₀ h₁ ih₀ ih₁ =>
      intro ha
      exact .trans (ih₀ ha) (ih₁ ((Compat.arityOk_iff hD h₀).mp ha))
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (ha.get i (by simpa using hi)))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .mutBorrow rfl rfl (ihp ha.1) (ihc ha.2)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .shrBorrow rfl rfl (ih ha)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .box rfl rfl (ih ha)
  | mutLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .mutLoan rfl (ih ha)
  | shrLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .shrLoan rfl (ih ha)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      intro ha
      simp only [Value.substDecl]
      exact .resLoan rfl (ihpc ha.1) (ihcf ha.2.1) (ih ha.2.1)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      intro ha
      simp only [Value.substDecl]
      exact .resBorrow rfl (by
        simpa only [Value.substDecl] using ih ⟨ha.2, ha.1⟩)
  | bot hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .bot rfl (ih ha)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      obtain ⟨_, _, _, hargs⟩ := ha
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) (hargs.get j (by simpa using hj)))
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs hargs hn hf hlenυ _ ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      simp only [Value.substDecl]
      obtain ⟨U_d', hd', hlenSource, hargsSource, hfieldsSource⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ ts'.length := by omega
      refine .consAdt (τf := (U_d.fieldTypes n as' ts').map
          (Value.substDecl T_d αs τs)) rfl rfl hd
        (by simpa using hlenα) (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) (hargsSource.get j (by simpa using hj))
      · exact (TypeDecl.fieldTypes_substDecl hD (T_d := T_d) (αs := αs)
          (τs := τs) (βs := as') hd hlenτ).symm
      · simpa using hlenυ
      · intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) (hfieldsSource.get k (by simpa using hk))
  | fnPtr hv₀ hv₁ hlen _ _ ihs ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .fnPtr rfl rfl (by simpa using hlen)
        (fun k hk => by
          simp only [List.getElem_map]
          exact ihs k (by simpa using hk) (ha.1.get k (by simpa using hk)))
        (ih ha.2)




/-! ### Well-formedness survives instantiation

Instantiating a declaration's binders inside a *declared* type yields a type
that is well formed in the ambient context. The type-variable case is exactly
why `Value.WellFormed` carries a type-variable context: a declared type may
mention the declaration's own type variables, and instantiation replaces each of
them by one of the supplied arguments, whose well-formedness is a hypothesis. -/

/-- Well-formedness is preserved by instantiating a declaration's binders. -/
theorem Value.WellFormed.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    ∀ {τ : Value}, τ.WellFormed D T_d.boundTyVarCtx → τ.ArityOk D →
      (τ.substDecl T_d αs τs).WellFormed D Δ := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro _ _; simp only [Value.substDecl, Value.WellFormed]
  | symbolic s l => intro h ha; simp [Value.substDecl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h ha
      rw [Value.WellFormed.ifThenElse_iff] at h
      simp only [Value.substDecl, Value.WellFormed.ifThenElse_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, ih₀ h.2.1 ha.1, ih₁ h.2.2 ha.2⟩
  | var a =>
      intro hv _
      -- The only interesting case. A *declared* type is well formed at the
      -- declaration's own binders, so `a` is one of them and the lookup
      -- succeeds; instantiation then replaces it by one of the arguments, whose
      -- well-formedness is the hypothesis `hargs`.
      rw [Value.WellFormed.var_iff] at hv
      simp only [TypeDecl.boundTyVarCtx, Set.mem_ofPred_eq,
        TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      simp only [Value.substDecl, TypeDecl.tyArg]
      -- `b.name` is bound by `T_d`, so the index lookup succeeds, and the arity
      -- hypothesis makes the argument lookup succeed too
      cases hidx : T_d.typeVars.findIdx? (fun c => c.name = b.name) with
      | none =>
          exact absurd (List.findIdx?_eq_none_iff.mp hidx b hb) (by simp)
      | some j =>
          have hj : j < τs.length := by
            obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
            omega
          simp only [List.getElem?_eq_getElem hj, Option.getD_some]
          exact hargs τs[j] (List.getElem_mem hj)
  | tuple τs' ih =>
      intro h ha
      rw [Value.WellFormed.tuple_iff] at h
      simp only [Value.substDecl, Value.WellFormed.tuple_iff]
      intro w hw
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
      exact ih τ' hτ' (h τ' hτ') (ha.mem hτ')
  | fnPtr τs' τ' ihs ih =>
      intro h ha
      rw [Value.WellFormed.fnPtr_iff] at h
      simp only [Value.substDecl, Value.WellFormed.fnPtr_iff]
      refine ⟨fun w hw => ?_, ih h.2 ha.2⟩
      obtain ⟨τ'', hτ'', rfl⟩ := List.mem_map.mp hw
      exact ihs τ'' hτ'' (h.1 τ'' hτ'') (ha.1.mem hτ'')
  | mutBorrow _ τ_p τ_c ihp ihc =>
      intro h ha
      rw [Value.WellFormed.mutBorrow_iff] at h
      simp only [Value.substDecl, Value.WellFormed.mutBorrow_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, ihp h.2.1 ha.1, ihc h.2.2 ha.2⟩
  | shrBorrow _ _ ih =>
      intro h ha
      rw [Value.WellFormed.shrBorrow_iff] at h
      simpa only [Value.substDecl, Value.WellFormed.shrBorrow_iff] using ih h ha
  | mutLoan _ _ ih =>
      intro h ha
      rw [Value.WellFormed.mutLoan_iff] at h
      simpa only [Value.substDecl, Value.WellFormed.mutLoan_iff] using ih h ha
  | shrLoan _ _ ih =>
      intro h ha
      rw [Value.WellFormed.shrLoan_iff] at h
      simpa only [Value.substDecl, Value.WellFormed.shrLoan_iff] using ih h ha
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h ha
      rw [Value.WellFormed.resLoan_iff] at h
      simp only [Value.substDecl, Value.WellFormed.resLoan_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, Compat.substDecl hD h.2.1 ha.1,
        ihp h.2.2.1 ha.1, ihc h.2.2.2.1 ha.2.1, ihf h.2.2.2.2 ha.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro h ha
      rw [Value.WellFormed.resBorrow_iff] at h
      simp only [Value.substDecl, Value.WellFormed.resBorrow_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, ihp h.2.1 ha.1, ihf h.2.2 ha.2⟩
  | box _ ih =>
      intro h ha
      rw [Value.WellFormed.box_iff] at h
      simpa only [Value.substDecl, Value.WellFormed.box_iff] using ih h ha
  | adt T αs' τs' ih =>
      intro h ha
      rw [Value.WellFormed.adt_iff] at h
      simp only [Value.substDecl, Value.WellFormed.adt_iff]
      obtain ⟨⟨U_d, hd, hlenα, hlenτ⟩, hwf⟩ := h
      obtain ⟨U_d', hd', _, hargs'⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      refine ⟨⟨U_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
      intro w hw
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
      exact ih τ' hτ' (hwf τ' hτ') (hargs'.mem hτ')
  | cons T n τs' υs ihτ ihυ =>
      intro h ha
      rw [Value.WellFormed.cons_iff] at h
      obtain ⟨hargsWf, ⟨U_d, hd, hlenτ', hn, hlen, hfields⟩, hυ⟩ := h
      obtain ⟨U_d', hd', _, hargsArity, hfieldsArity⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ τs'.length :=
        le_of_eq hlenτ'
      have hmap : (U_d.fieldTypes n (List.replicate U_d.lifetimes.length none) τs').map
            (Value.substDecl T_d αs τs)
          = U_d.fieldTypes n
              (List.replicate U_d.lifetimes.length none)
              (τs'.map (Value.substDecl T_d αs τs)) := by
        simpa using (TypeDecl.fieldTypes_substDecl hD (T_d := T_d)
          (αs := αs) (τs := τs) (βs := List.replicate U_d.lifetimes.length none) hd hlenτ)
      simp only [Value.substDecl, Value.WellFormed.cons_iff]
      refine ⟨?_, ⟨U_d, hd, by simpa using hlenτ', hn, ?_, ?_⟩, ?_⟩
      · intro w hw
        obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
        exact ihτ τ' hτ' (hargsWf τ' hτ') (hargsArity.mem hτ')
      · rw [← hmap]; simpa using hlen
      · -- rewrite the goal wholesale rather than under the index, so that the
        -- index bounds stay type-correct
        simp only [← hmap, List.getElem_map, List.length_map]
        intro k hk hk'
        exact Compat.substDecl hD (hfields k hk (by simpa using hk'))
          ((TypeDecl.fieldTypes_arityOk hD hd hargsArity).get k hk)
      · intro w hw
        obtain ⟨υ, hυ', rfl⟩ := List.mem_map.mp hw
        exact ihυ υ hυ' (hυ υ hυ') (hfieldsArity.mem hυ')
  | bot _ ih =>
      intro h ha
      rw [Value.WellFormed.bot_iff] at h
      simpa only [Value.substDecl, Value.WellFormed.bot_iff] using ih h ha
/-- **The instantiated field types of a constructor are well formed.**

This is what lets a proof descend through `Subtype-Cons-Adt` and
`Subtype-Adt-Struct`, whose field premises compare a value against the *declared*
field types instantiated at the ADT's arguments. -/
theorem TypeDecl.fieldTypes_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormed D Δ := by
  intro k hk
  have hadtIff := hadt
  rw [Value.WellFormed.adt_iff] at hadtIff
  obtain ⟨⟨T_d', hd', hlenα, hlenτ⟩, hargs⟩ := hadtIff
  have heq := hd.unique hd'
  subst T_d'
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  -- the declared field is well formed at the declaration's own binders …
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) hmemC k hk'
  -- … and instantiation transports it to the ambient context
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.WellFormed.substDecl hD hlenτ hargs hfield
    (hD.ctor_arityOk hd n (List.getElem_mem hk'))

/-- The side conditions under which two instantiations of a *declared* type are
    both well formed, bundled so that they can be threaded through an induction
    without multiplying the antecedents. -/
structure SubstWfOk (D : DeclCtx) (T_d : TypeDecl) (Δ : TyVarCtx)
    (τs τs' : List Value) : Prop where
  /-- the declarations are well formed -/
  decls : D.WellFormed
  /-- both argument lists have the declared arity -/
  len : T_d.typeVars.length = τs.length
  /-- … -/
  len' : T_d.typeVars.length = τs'.length
  /-- both argument lists are well formed in the ambient context -/
  args : ∀ v ∈ τs, v.WellFormed D Δ
  /-- … -/
  args' : ∀ v ∈ τs', v.WellFormed D Δ
  /-- corresponding arguments have the same shape -/
  shape : τs.map Value.shape = τs'.map Value.shape

/-- **Two instantiations of the same declared type are compatible** as soon as
the type arguments have the same shapes.

This is the `Compat` companion of `Value.shape_substDecl`: shapes alone do not
give compatibility (`Compat.ofShape` needs well-formedness), but both
instantiations of a *declared* type are well formed by
`Value.WellFormed.substDecl`, which supplies exactly the missing premises. -/
theorem Value.compat_substDecl {D : DeclCtx}
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    {τ : Value} (hwf : τ.WellFormed D T_d.boundTyVarCtx) (ha : τ.ArityOk D) :
    Compat D (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') :=
  Compat.ofShape
    (Value.WellFormed.substDecl hok.decls hok.len hok.args hwf ha)
    (Value.WellFormed.substDecl hok.decls hok.len' hok.args' hwf ha)
    (Value.shape_substDecl hok.shape τ)

/-- **The instantiated field types of a constructor are compatible across two
    instantiations of the same declared type.**  This is `Value.compat_substDecl`
    read at the declared field types. -/
theorem TypeDecl.fieldTypes_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormed D Δ)
    (hadt' : (Value.adt T αs' τs').WellFormed D Δ)
    (hshape : τs.map Value.shape = τs'.map Value.shape)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k]
      (T_d.fieldTypes n αs' τs')[k] := by
  obtain ⟨⟨T_d₀, hd₀, -, hlenτ⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hadt
  obtain ⟨⟨T_d₁, hd₁, -, hlenτ'⟩, hargs'⟩ := Value.WellFormed.adt_iff.mp hadt'
  have heq₀ := hd.unique hd₀
  have heq₁ := hd.unique hd₁
  subst T_d₀
  subst T_d₁
  have hk₀ : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk₀ ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk₀; simp at hk₀
    | some C => simpa using List.mem_of_getElem? hn
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) hmemC k hk₀
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.compat_substDecl
    ⟨hD, hlenτ, hlenτ', hargs, hargs', hshape⟩ hfield
    (Value.WellFormed.arityOk hfield)

/-! ### Subtyping preserves the ADT arity invariant

With `Compat-Cons` gone, every rule that relates two constructor applications
relates their type-argument lists pointwise (directly, or through the field
types the declaration prescribes), so the arity invariant travels along a
derivation with no well-formedness premise at all. As for `Compat` the
statement has to be an equivalence, because `Subtype-Adt` compares its type
arguments at a *variance*. -/


/-- The forgettability motive of `subtypeBlock_arityOk_iff`. -/
private def arityForgetMotive (D : DeclCtx) (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c => τ_c.ArityOk D ↔ τ_p.ArityOk D
  | _ => True

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun _ _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ _ v _ => arityForgetMotive D v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ _ v _ => arityForgetMotive D v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue =>
      intros; subst_vars
      simp [Literal.Val.toType, Value.ArityOk]
  case sSymbolicElim => intros; subst_vars; exact Iff.rfl
  case sSymbolicSubtype => intros; subst_vars; exact Iff.rfl
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact and_congr ih₀ ih₁
  case sRefl => intro _ _ _ heq; subst heq; exact Iff.rfl
  case sResLoan =>
      intros; rename_i he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁
      exact and_congr (Compat.arityOk_iff hD hp) (and_congr ihc ihf)
  case sResBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact and_congr ihp ihf.symm
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf
      subst he₀; subst he₁
      constructor
      · exact fun hw => hw.2.2
      · intro hf
        have hc := (Compat.arityOk_iff hD hcf).mpr hf
        exact ⟨(Compat.arityOk_iff hD hpc).mpr hc, hc, hf⟩
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact and_comm
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      have hp := Compat.arityOk_iff hD hpc
      have hc := Compat.arityOk_iff hD hcf
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case sResBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact and_comm
  case sTransRule =>
      intro _ _ _ _ _ _ ih₀ ih₁
      exact ih₀.trans ih₁
  case sMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr ihp.symm ih
  case sShrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sMutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sShrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sBox =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sTuple =>
      intro _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).mp (hw.get i (by omega))
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).mpr (hw.get i (by omega))
  case sBot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      simpa only [Value.ArityOk] using Compat.arityOk_iff hD hc
  case sMutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sShrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sMutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sShrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sAdt =>
      intros
      rename_i he0 he1 hd _ _ hlenτ _ _ ihc ihs
      have ih := forall_of_callableSplit ihc ihs
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hargs.get j (by omega))
  case sCons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ, hargsIff.mp hargs, hfieldsIff.mp hfields⟩
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs, hfieldsIff.mpr hfields⟩
  case sConsAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ, hargsIff.mp hargs⟩
      · rintro ⟨T_d, hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs',
          hfieldsIff.mpr (TypeDecl.fieldTypes_arityOk hD hd hargs')⟩
  case sAdtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ, hargsIff.mp hargs,
          hfieldsIff.mp (TypeDecl.fieldTypes_arityOk hD hd hargs)⟩
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ.symm, hargsIff.mpr hargs⟩
  case sCovariant => intro _ _ _ _ ih; exact ih
  case sContravariant => intro _ _ _ _ ih; exact ih.symm
  case sInvariant => intro _ _ _ _ _ ih _; exact ih
  case sFnPtr =>
      intros; rename_i he0 he1 hlen _ _ ihs ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr (Values.ArityOk.congr hlen (fun i hi => (ihs i hi).symm)) ih
  case literalValue =>
      intros; subst_vars
      simp [Literal.Val.toType, Value.ArityOk]
  case symbolicElim => intros; subst_vars; exact Iff.rfl
  case symbolicSubtype => intros; subst_vars; exact Iff.rfl
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact and_congr ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse => intros; subst_vars; trivial
  case refl =>
      intro _ _ _ _ he₀; subst he₀; exact Iff.rfl
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      exact and_congr ihp.symm (and_congr ihc ihf)
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact and_congr ihp ihf.symm
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf ih
      subst he₀; subst he₁
      constructor
      · exact fun hw => hw.2.2
      · intro hw
        have hc := (Compat.arityOk_iff hD hcf).mpr hw
        exact ⟨ih.mp hc, hc, hw⟩
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact and_comm
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      have hp := Compat.arityOk_iff hD hpc
      have hc := Compat.arityOk_iff hD hcf
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact and_comm
  case fResLoan => intros; subst_vars; trivial
  case fResBorrow => intros; subst_vars; trivial
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁
      exact ih₀.trans ih₁
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr ihp.symm ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Value.ArityOk] using ih
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case box =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case tuple =>
      intro _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).mp (hw.get i (by omega))
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).mpr (hw.get i (by omega))
  case bot =>
      intro _ _ _ _ _ _ he0 he1 _ hc _
      subst he0; subst he1
      simpa only [Value.ArityOk] using (Compat.arityOk_iff hD hc).symm
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih _
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case adt =>
      intros
      rename_i he0 he1 hd _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hargs.get j (by omega))
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ, hargsIff.mp hargs, hfieldsIff.mp hfields⟩
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs, hfieldsIff.mpr hfields⟩
  case consAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ, hargsIff.mp hargs⟩
      · rintro ⟨T_d, hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs',
          hfieldsIff.mpr (TypeDecl.fieldTypes_arityOk hD hd hargs')⟩
  case adtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ, hargsIff.mp hargs,
          hfieldsIff.mp (TypeDecl.fieldTypes_arityOk hD hd hargs)⟩
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ.symm, hargsIff.mpr hargs⟩
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant => intro _ _ _ _ ih; exact ih.symm
  case invariant => intro _ _ _ _ _ ih _; exact ih
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan => intros; subst_vars; trivial
  case fShrLoan => intros; subst_vars; trivial
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fnPtr =>
      intros; rename_i he0 he1 hlen _ _ ihs ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr (Values.ArityOk.congr hlen (fun i hi => (ihs i hi).symm)) ih
  case fFnPtr => intros; subst_vars; trivial

/-- **Shared subtyping preserves the ADT arity invariant.** -/
private theorem SharedSubtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  exact (subtypeBlock_arityOk_iff hD).1 h

/-- **Subtyping preserves the ADT arity invariant.** -/
theorem Subtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  exact (subtypeBlock_arityOk_iff hD).2 h

/-! ### Compatibility preserves well-formedness

Compatibility is an equivalence relation whose ADT-shaped rules mirror the
subtyping ones, so it relates only values that agree on every condition
`Value.WellFormed` records. The statement has to be an **equivalence**:
`Compat-Symm` is a primitive rule, and `Compat-Trans` says nothing about the
middle value, so a one-directional statement would not survive its own
induction. -/

/-- **`Compat` preserves well-formedness.** -/
theorem Compat.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Value} (h : Compat D τ τ') :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ := by
  induction h with
  | refl hv => subst hv; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp [Literal.Val.toType]
  | symbolic hv h ih =>
      subst hv
      simpa only [Value.WellFormed.symbolic_iff, Value.WellFormed.lit_iff] using ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      rw [Value.WellFormed.ifThenElse_iff]
      exact ⟨fun h => ih₀.mp h.2.1,
        fun h => ⟨h₀.trans h₁.symm, ih₀.mpr h, ih₁.mpr h⟩⟩
  | @tuple _ _ τs τs' hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormed.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | mutBorrow hv₀ hv₁ hp hc ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormed.mutBorrow_iff]
      constructor
      · exact fun hw => ⟨hp.symm.trans (hw.1.trans hc), ihp.mp hw.2.1, ihc.mp hw.2.2⟩
      · exact fun hw => ⟨hp.trans (hw.1.trans hc.symm), ihp.mpr hw.2.1, ihc.mpr hw.2.2⟩
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; simpa only [Value.WellFormed.shrBorrow_iff] using ih
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; simpa only [Value.WellFormed.box_iff] using ih
  | mutLoan hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormed.mutLoan_iff] using ih
  | shrLoan hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormed.shrLoan_iff] using ih
  | resLoan hv₀ hpc hcf hc ihpc ihcf ih =>
      subst hv₀
      constructor
      · intro hw
        exact ih.mp (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1
      · intro hw
        have hwc := ih.mpr hw
        exact Value.WellFormed.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, ihpc.mpr hwc, hwc, ihcf.mp hwc⟩
  | resBorrow hv₀ _ ih =>
      subst hv₀
      rw [Value.WellFormed.resBorrow_iff]
      rw [Value.WellFormed.mutBorrow_iff] at ih
      constructor
      · rintro ⟨hpf, hp, hf⟩
        exact ih.mp ⟨hpf.symm, hf, hp⟩
      · intro hw
        obtain ⟨hfp, hf, hp⟩ := ih.mpr hw
        exact ⟨hfp.symm, hp, hf⟩
  | bot hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormed.bot_iff] using ih
  | @fnPtr _ _ τs τs' _ _ hv₀ hv₁ hlen _ _ ihs ih =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormed.fnPtr_iff]
      refine and_congr ⟨fun hw w hw' => ?_, fun hw w hw' => ?_⟩ ih
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihs i (by omega)).mp (hw τs[i] (List.getElem_mem (by omega)))
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihs i hi).mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | @adt _ _ T αs αs' τs τs' hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormed.adt_iff]
      constructor
      · rintro ⟨⟨T_d, hd, hlenα', hlenτ⟩, hwf⟩
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hwf τs[j] (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d, hd, hlenα', hlenτ⟩, hwf⟩
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hwf τs'[j] (List.getElem_mem (by omega)))
  | @consAdt _ _ T T_d n αs' τs τs' υs τf
      hv₀ hv₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihargs ihf =>
      subst hv₀; subst hv₁; subst hf
      have hshape : τs.map Value.shape = τs'.map Value.shape := by
        apply List.ext_getElem
        · simpa using hlenτ
        · intro j hj hj'
          simpa only [List.getElem_map] using (hcompat j (by simpa using hj)).toShape
      rw [Value.WellFormed.cons_iff]
      constructor
      · rintro ⟨hargs, ⟨T_d', hd', harity, -⟩, -⟩
        have heq := hd.unique hd'
        subst T_d'
        apply Value.WellFormed.adt_iff.mpr
        refine ⟨⟨T_d, hd, hlenα.symm, by omega⟩, ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega)).mp (hargs τs[j] (List.getElem_mem (by omega)))
      · intro hw
        obtain ⟨⟨T_d', hd', harityα, harityτ⟩, hargs'⟩ := Value.WellFormed.adt_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        have hargs : Values.WellFormed D Δ τs := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj).mpr (hargs' τs'[j] (List.getElem_mem (by omega)))
        have hadtL : (Value.adt T (List.replicate T_d.lifetimes.length none) τs).WellFormed D Δ :=
          Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp, by omega⟩, hargs⟩
        have hlenf : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length
            = (T_d.fieldTypes n αs' τs').length := by
          simp only [TypeDecl.fieldTypes, List.length_map]
        have hυwf : ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := fun k hk =>
          (ihf k hk).mpr (TypeDecl.fieldTypes_wellFormed hD hd hw k (by omega))
        refine ⟨hargs, ⟨T_d, hd, by omega, hn, by omega, fun k hk hk' => ?_⟩,
          fun w hw' => ?_⟩
        · exact (TypeDecl.fieldTypes_compat hD hd hadtL hw hshape k hk
            (by omega)).trans (Compat.symm (‹∀ k (hk : k < υs.length),
              Compat D υs[k] (T_d.fieldTypes n αs' τs')[k]› k hk'))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact hυwf k hk

private theorem wellFormed_compat_of_both {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {v w : Value}
    (hf : v.WellFormed D Δ → Compat D v w)
    (hb : w.WellFormed D Δ → Compat D v w) :
    (v.WellFormed D Δ ↔ w.WellFormed D Δ) ∧
      (v.WellFormed D Δ → Compat D v w) :=
  ⟨⟨fun hw => (Compat.wellFormed_iff hD (hf hw)).mp hw,
    fun hw => (Compat.wellFormed_iff hD (hb hw)).mpr hw⟩, hf⟩

private theorem resBorrow_wellFormed_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option Lifetime} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormed D Δ ↔
      (Value.mutBorrow β τ_f τ_p).WellFormed D Δ := by
  simp only [Value.WellFormed.resBorrow_iff, Value.WellFormed.mutBorrow_iff]
  exact ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩,
    fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

private theorem resLoan_wellFormed_compat {D : DeclCtx}
    {Δ : TyVarCtx} {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hp : (τ_p.WellFormed D Δ ↔ τ'_p.WellFormed D Δ) ∧
      (τ_p.WellFormed D Δ → Compat D τ_p τ'_p))
    (hc : (τ_c.WellFormed D Δ ↔ τ'_c.WellFormed D Δ) ∧
      (τ_c.WellFormed D Δ → Compat D τ_c τ'_c))
    (hf : (τ_f.WellFormed D Δ ↔ τ'_f.WellFormed D Δ) ∧
      (τ_f.WellFormed D Δ → Compat D τ_f τ'_f)) :
    ((Value.resLoan α τ_p τ_c β τ_f).WellFormed D Δ ↔
      (Value.resLoan α' τ'_p τ'_c β' τ'_f).WellFormed D Δ) ∧
    ((Value.resLoan α τ_p τ_c β τ_f).WellFormed D Δ →
      Compat D (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f)) := by
  have forward : (Value.resLoan α τ_p τ_c β τ_f).WellFormed D Δ →
      (Value.resLoan α' τ'_p τ'_c β' τ'_f).WellFormed D Δ := by
    intro hw
    have h := Value.WellFormed.resLoan_iff.mp hw
    exact Value.WellFormed.resLoan_iff.mpr
      ⟨(hp.2 h.2.2.1).symm.trans (h.1.trans (hc.2 h.2.2.2.1)),
        (hp.2 h.2.2.1).symm.trans (h.2.1.trans (hf.2 h.2.2.2.2)),
        hp.1.mp h.2.2.1, hc.1.mp h.2.2.2.1, hf.1.mp h.2.2.2.2⟩
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · intro hw
    have h := Value.WellFormed.resLoan_iff.mp hw
    exact Value.WellFormed.resLoan_iff.mpr
      ⟨(hp.2 (hp.1.mpr h.2.2.1)).trans (h.1.trans (hc.2 (hc.1.mpr h.2.2.2.1)).symm),
        (hp.2 (hp.1.mpr h.2.2.1)).trans (h.2.1.trans (hf.2 (hf.1.mpr h.2.2.2.2)).symm),
        hp.1.mpr h.2.2.1, hc.1.mpr h.2.2.2.1, hf.1.mpr h.2.2.2.2⟩
  · intro hw
    have h := Value.WellFormed.resLoan_iff.mp hw
    have h' := Value.WellFormed.resLoan_iff.mp (forward hw)
    exact .resLoan rfl h.1 (h.1.symm.trans h.2.1)
      ((hc.2 h.2.2.2.1).trans
        (.symm (.resLoan rfl h'.1 (h'.1.symm.trans h'.2.1) (.refl rfl))))

private theorem resBorrow_wellFormed_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hp : (τ_p.WellFormed D Δ ↔ τ'_p.WellFormed D Δ) ∧
      (τ_p.WellFormed D Δ → Compat D τ_p τ'_p))
    (hf : (τ_f.WellFormed D Δ ↔ τ'_f.WellFormed D Δ) ∧
      (τ_f.WellFormed D Δ → Compat D τ_f τ'_f)) :
    ((Value.resBorrow α τ_p β τ_f).WellFormed D Δ ↔
      (Value.resBorrow α' τ'_p β' τ'_f).WellFormed D Δ) ∧
    ((Value.resBorrow α τ_p β τ_f).WellFormed D Δ →
      Compat D (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f)) := by
  apply wellFormed_compat_of_both hD
  · intro hw
    have hw' := Value.WellFormed.resBorrow_iff.mp hw
    exact .resBorrow rfl (.trans (.mutBorrow rfl rfl (hf.2 hw'.2.2) (hp.2 hw'.2.1))
      (.symm (.resBorrow rfl (.refl rfl))))
  · intro hw
    have hw' := Value.WellFormed.resBorrow_iff.mp hw
    exact .resBorrow rfl (.trans
      (.mutBorrow rfl rfl (hf.2 (hf.1.mpr hw'.2.2)) (hp.2 (hp.1.mpr hw'.2.1)))
      (.symm (.resBorrow rfl (.refl rfl))))

private theorem Compat.cons_of_wellFormed {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hw : (Value.cons T n τs υs).WellFormed D Δ)
    (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (hfields : ∀ k (hk : k < υs.length), Compat D υs[k] υs'[k]) :
    Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
  obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, -⟩ :=
    Value.WellFormed.cons_iff.mp hw
  apply Compat.trans (τ'' := .adt T (List.replicate T_d.lifetimes.length none) τs)
  · exact .consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl)
      hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm)
  · apply Compat.symm
    refine .consAdt rfl rfl hd (by simp) hlenτ.symm
      (fun j hj => (hargs j (by omega)).symm) hn rfl (by omega) ?_
    intro k hk
    exact (hfields k (by omega)).symm.trans (hlayout k (by omega) (by omega)).symm

/-! ### Shared subtyping preserves well-formedness

`Value.WellFormed` records, for a constructor application, that its fields are
compatible with the field types its declaration prescribes. Establishing that
for the *target* of a `SharedSubtype-Cons` step needs the compatibility of the
corresponding fields, i.e. `SharedSubtype.toCompat` at a strict sub-derivation —
so preservation and `toCompat` are proved by a single recursion. -/

private theorem ifThenElse_wellFormed_compat {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ τ'₀ τ'₁ : Value}
    (ih₀ : (τ₀.WellFormed D Δ ↔ τ'₀.WellFormed D Δ) ∧
      (τ₀.WellFormed D Δ → Compat D τ₀ τ'₀))
    (ih₁ : (τ₁.WellFormed D Δ ↔ τ'₁.WellFormed D Δ) ∧
      (τ₁.WellFormed D Δ → Compat D τ₁ τ'₁)) :
    ((Value.ifThenElse s τ₀ τ₁).WellFormed D Δ ↔
      (Value.ifThenElse s τ'₀ τ'₁).WellFormed D Δ) ∧
    ((Value.ifThenElse s τ₀ τ₁).WellFormed D Δ →
      Compat D (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁)) := by
  have hw : (Value.ifThenElse s τ₀ τ₁).WellFormed D Δ ↔
      (Value.ifThenElse s τ'₀ τ'₁).WellFormed D Δ := by
    simp only [Value.WellFormed.ifThenElse_iff]
    constructor
    · intro h
      exact ⟨(ih₀.2 h.2.1).symm.trans (h.1.trans (ih₁.2 h.2.2)),
        ih₀.1.mp h.2.1, ih₁.1.mp h.2.2⟩
    · intro h
      exact ⟨(ih₀.2 (ih₀.1.mpr h.2.1)).trans
          (h.1.trans (ih₁.2 (ih₁.1.mpr h.2.2)).symm),
        ih₀.1.mpr h.2.1, ih₁.1.mpr h.2.2⟩
  refine ⟨hw, fun h => Compat.ofShape h (hw.mp h) ?_⟩
  simpa only [Value.shape] using (ih₀.2 (Value.WellFormed.ifThenElse_iff.mp h).2.1).toShape


/-! ### Subtyping preserves well-formedness

Same statement, same proof shape as for shared subtyping. `Subtype-SharedBorrow`
appeals to `SharedSubtype.wellFormed_compat`, and `Subtype-MutableBorrow`
recovers the target's borrow compatibility from the source's by composing the
contravariant promise premise with the covariant current one. -/

/-- The forgettability motive of `subtypeBlock_wellFormed_compat`. -/
private def wfForgetMotive (D : DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c =>
      (τ_c.WellFormed D Δ ↔ τ_p.WellFormed D Δ) ∧
        (τ_c.WellFormed D Δ → Compat D τ_c τ_p)
  | _ => True

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_wellFormed_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun _ v₀ v₁ _ =>
      (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
        (v₀.WellFormed D Δ → Compat D v₀ v₁)) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun _ _ v₀ v₁ _ =>
      (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
        (v₀.WellFormed D Δ → Compat D v₀ v₁)) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ =>
      (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
        (v₀.WellFormed D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
        (τ.WellFormed D Δ → Compat D τ τ'))
      (fun _ _ v₀ v₁ _ =>
      (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
        (v₀.WellFormed D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
        (τ.WellFormed D Δ → Compat D τ τ'))
      (fun _ _ _ v _ => wfForgetMotive D Δ v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun _ v₀ v₁ _ =>
      (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
        (v₀.WellFormed D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
        (τ.WellFormed D Δ → Compat D τ τ'))
      (fun _ _ v₀ v₁ _ =>
      (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
        (v₀.WellFormed D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
        (τ.WellFormed D Δ → Compat D τ τ'))
      (fun _ _ _ v _ => wfForgetMotive D Δ v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue =>
      intros; rename_i he₀ he₁
      have hc : Compat D _ _ := .literalValue he₀ he₁
      exact ⟨hc.wellFormed_iff hD, fun _ => hc⟩
  case sSymbolicElim =>
      intros; subst_vars
      exact ⟨by simp, fun _ => .symbolic rfl (.refl rfl)⟩
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ h ih
      subst he₀; subst he₁
      exact ⟨by simp, fun _ => .symbolic rfl
        ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl rfl)).symm)⟩
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact ifThenElse_wellFormed_compat ih₀ ih₁
  case sResLoan =>
      intros; rename_i he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁
      exact resLoan_wellFormed_compat ⟨Compat.wellFormed_iff hD hp, fun _ => hp⟩ ihc ihf
  case sResBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact resBorrow_wellFormed_compat hD ihp
        ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf
      subst he₀; subst he₁
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Value.WellFormed.mutLoan_iff.mpr
          (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Value.WellFormed.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormed_iff hD hcf).mpr hwf
        exact Value.WellFormed.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, (Compat.wellFormed_iff hD hpc).mpr hwc, hwc, hwf⟩
      · intro hw
        have hr := Value.WellFormed.resLoan_iff.mp hw
        exact .resLoan rfl hpc hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl rfl))))
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormed_iff, fun _ => .resBorrow rfl (.refl rfl)⟩
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      exact ⟨Compat.wellFormed_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))),
        fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case sResBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormed_iff.symm, fun _ => .symm (.resBorrow rfl (.refl rfl))⟩
  case sRefl =>
      intro _ _ _ heq; subst heq
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case sTransRule =>
      intro _ _ _ _ _ _ ih₀ ih₁
      exact ⟨ih₀.1.trans ih₁.1, fun hw => (ih₀.2 hw).trans (ih₁.2 (ih₀.1.mp hw))⟩
  case sMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ih
      subst he0; subst he1
      have hpc := fun hwp => (ihp.2 (ihp.1.mpr hwp)).symm
      refine ⟨?_, fun hw => .mutBorrow rfl rfl
        (hpc (Value.WellFormed.mutBorrow_iff.mp hw).2.1)
        (ih.2 (Value.WellFormed.mutBorrow_iff.mp hw).2.2)⟩
      simp only [Value.WellFormed.mutBorrow_iff]
      constructor
      · intro hw
        have hp := hpc hw.2.1
        exact ⟨hp.symm.trans (hw.1.trans (ih.2 hw.2.2)),
          ihp.1.mpr hw.2.1, ih.1.mp hw.2.2⟩
      · intro hw
        have hp := hpc (ihp.1.mp hw.2.1)
        have hc : Compat D _ _ := ih.2 (ih.1.mpr hw.2.2)
        exact ⟨hp.trans (hw.1.trans hc.symm),
          ihp.1.mp hw.2.1, ih.1.mpr hw.2.2⟩
  case sShrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl
          (ih.2 (Value.WellFormed.shrBorrow_iff.mp hw))⟩
  case sMutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormed.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case sShrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormed.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case sBox =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormed.box_iff.mp hw))⟩
  case sTuple =>
      intro _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormed.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormed.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  case sBot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.bot_iff] using Compat.wellFormed_iff hD hc,
        fun _ => (Compat.bot rfl hc.symm).symm⟩
  case sMutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormed.mutLoan_iff.mp hw))⟩
  case sShrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormed.shrLoan_iff.mp hw))⟩
  case sMutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case sShrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case sAdt =>
      intros
      rename_i he0 he1 hd hlenα _ hlenτ _ _ ihc ihs
      have ih := forall_of_callableSplit ihc ihs
      subst he0; subst he1
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormed.adt_iff.mp hw).2 _
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormed.adt_iff]
      constructor
      · rintro ⟨⟨T_d, hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨⟨_, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).1.mp (hwf _ (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d, hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨⟨_, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).1.mpr (hwf _ (List.getElem_mem (by omega)))
  case sCons =>
      intro _ _ _ T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have fwd : (Value.cons T n τs υs).WellFormed D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        exact Compat.cons_of_wellFormed hw hlenτ hargs hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.cons T n τs' υs').WellFormed D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        apply Compat.symm
        refine Compat.cons_of_wellFormed hw hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormed_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormed_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case sConsAdt =>
      intro _ _ _ T T_d n αs' τs τs' υs τf
        he0 he1 hd hlenα hlenτ hargs hn hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have fwd : (Value.cons T n τs υs).WellFormed D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.adt T αs' τs').WellFormed D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((ihf k hk).1.mpr
            (TypeDecl.fieldTypes_wellFormed hD hd hw k (by omega))))
      exact ⟨⟨fun hw => (Compat.wellFormed_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormed_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case sAdtStruct =>
      intro _ _ _ T T_d αs τs τs' υs τf
        he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hn : 0 < T_d.constructors.length := by omega
      have fwd : (Value.adt T αs τs).WellFormed D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        exact .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm (fun k hk =>
            ((ihf k (by omega)).2
              (TypeDecl.fieldTypes_wellFormed hD hd hw k (by omega))).symm)
      have bwd : (Value.cons T 0 τs' υs).WellFormed D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        refine .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormed_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormed_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case sCovariant => intro _ _ _ _ ih; exact ih
  case sContravariant =>
      intro _ _ _ _ ih
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case sInvariant => intro _ _ _ _ _ ih _; exact ih
  case sFnPtr =>
      intro _ _ _ τs τs' _ _ he0 he1 hlen _ _ ihs ih
      subst he0; subst he1
      have hiff : (∀ w ∈ τs, w.WellFormed D Δ) ↔ (∀ w ∈ τs', w.WellFormed D Δ) := by
        constructor
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihs i (by omega)).1.mpr (hw _ (List.getElem_mem (by omega)))
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihs i hi).1.mp (hw _ (List.getElem_mem (by omega)))
      simp only [Value.WellFormed.fnPtr_iff]
      refine ⟨and_congr hiff ih.1, fun hw => .fnPtr rfl rfl hlen (fun k hk => ?_) (ih.2 hw.2)⟩
      have hwk : τs'[k].WellFormed D Δ :=
        (ihs k hk).1.mpr (hw.1 _ (List.getElem_mem hk))
      exact ((ihs k hk).2 hwk).symm
  case literalValue =>
      intros; rename_i he₀ he₁
      have hc : Compat D _ _ := .literalValue he₀ he₁
      exact ⟨hc.wellFormed_iff hD, fun _ => hc⟩
  case symbolicElim =>
      intros; subst_vars
      exact ⟨by simp, fun _ => .symbolic rfl (.refl rfl)⟩
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih
      subst he₀; subst he₁
      exact ⟨by simp, fun _ => .symbolic rfl
        ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl rfl)).symm)⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact ifThenElse_wellFormed_compat ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse => intros; subst_vars; trivial
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      exact resLoan_wellFormed_compat
        ⟨ihp.1.symm, fun hw => (ihp.2 (ihp.1.mpr hw)).symm⟩ ihc ihf
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact resBorrow_wellFormed_compat hD ihp
        ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf ih
      subst he₀; subst he₁
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Value.WellFormed.mutLoan_iff.mpr
          (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Value.WellFormed.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormed_iff hD hcf).mpr hwf
        have hpc := (ih.2 hwc).symm
        exact Value.WellFormed.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, ih.1.mp hwc, hwc, hwf⟩
      · intro hw
        have hr := Value.WellFormed.resLoan_iff.mp hw
        exact .resLoan rfl hr.1 hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl rfl))))
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormed_iff, fun _ => .resBorrow rfl (.refl rfl)⟩
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      exact ⟨Compat.wellFormed_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))),
        fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormed_iff.symm, fun _ => .symm (.resBorrow rfl (.refl rfl))⟩
  case fResLoan => intros; subst_vars; trivial
  case fResBorrow => intros; subst_vars; trivial
  case refl =>
      intro _ _ _ _ he₀; subst he₀
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁
      exact ⟨ih₀.1.trans ih₁.1,
        fun hw => (ih₀.2 hw).trans (ih₁.2 (ih₀.1.mp hw))⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Value.WellFormed.mutBorrow_iff]
        constructor
        · intro hw
          have hp' := ihp.1.mpr hw.2.1
          exact ⟨(ihp.2 hp').trans (hw.1.trans (ihc.2 hw.2.2)), hp', ihc.1.mp hw.2.2⟩
        · intro hw
          have hpc := ihp.2 hw.2.1
          have hcc := ihc.2 (ihc.1.mpr hw.2.2)
          exact ⟨hpc.symm.trans (hw.1.trans hcc.symm), ihp.1.mp hw.2.1,
            ihc.1.mpr hw.2.2⟩
      · rw [Value.WellFormed.mutBorrow_iff] at hw
        exact .mutBorrow rfl rfl (ihp.2 (ihp.1.mpr hw.2.1)).symm (ihc.2 hw.2.2)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormed.shrBorrow_iff.mp hw))⟩
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormed.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormed.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source's shared loan is simply
         dropped by `Compat-SharedLoan`. -/
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormed.shrLoan_iff.mp hw))⟩
  case box =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormed.box_iff.mp hw))⟩
  case tuple =>
      intro _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormed.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormed.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  case bot =>
      intro _ _ _ _ _ _ he0 he1 _ hc _
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.bot_iff]
          using (Compat.wellFormed_iff hD hc).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormed.mutLoan_iff.mp hw))⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormed.shrLoan_iff.mp hw))⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih _
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case adt =>
      intro _ _ _ _ T T_d αs αs' τs τs' he0 he1 hd hlenα _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormed.adt_iff.mp hw).2 _
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormed.adt_iff]
      constructor
      · rintro ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d'
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).1.mp (hwf _ (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d'
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).1.mpr (hwf _ (List.getElem_mem (by omega)))
  case cons =>
      intro _ _ _ _ T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have fwd : (Value.cons T n τs υs).WellFormed D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        exact Compat.cons_of_wellFormed hw hlenτ hargs hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.cons T n τs' υs').WellFormed D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        apply Compat.symm
        refine Compat.cons_of_wellFormed hw hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormed_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormed_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case consAdt =>
      intro _ _ _ _ T T_d n αs' τs τs' υs τf
        he0 he1 hd hlenα hlenτ hargs hn hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have fwd : (Value.cons T n τs υs).WellFormed D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.adt T αs' τs').WellFormed D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((ihf k hk).1.mpr
            (TypeDecl.fieldTypes_wellFormed hD hd hw k (by omega))))
      exact ⟨⟨fun hw => (Compat.wellFormed_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormed_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case adtStruct =>
      intro _ _ _ _ T T_d αs τs τs' υs τf
        he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hn : 0 < T_d.constructors.length := by omega
      have fwd : (Value.adt T αs τs).WellFormed D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        exact .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm (fun k hk =>
            ((ihf k (by omega)).2
              (TypeDecl.fieldTypes_wellFormed hD hd hw k (by omega))).symm)
      have bwd : (Value.cons T 0 τs' υs).WellFormed D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        refine .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormed_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormed_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant =>
      intro _ _ _ _ ih
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case invariant => intro _ _ _ _ _ ih _; exact ih
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan => intros; subst_vars; trivial
  case fShrLoan => intros; subst_vars; trivial
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fFnPtr => intros; subst_vars; trivial
  case fnPtr =>
      intro _ _ _ _ τs τs' _ _ he0 he1 hlen _ _ ihs ih
      subst he0; subst he1
      have hiff : (∀ w ∈ τs, w.WellFormed D Δ) ↔ (∀ w ∈ τs', w.WellFormed D Δ) := by
        constructor
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihs i (by omega)).1.mpr (hw _ (List.getElem_mem (by omega)))
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihs i hi).1.mp (hw _ (List.getElem_mem (by omega)))
      simp only [Value.WellFormed.fnPtr_iff]
      refine ⟨and_congr hiff ih.1, fun hw => .fnPtr rfl rfl hlen (fun k hk => ?_) (ih.2 hw.2)⟩
      have hwk : τs'[k].WellFormed D Δ :=
        (ihs k hk).1.mpr (hw.1 _ (List.getElem_mem hk))
      exact ((ihs k hk).2 hwk).symm

/-- **Shared subtyping preserves well-formedness, and a shared-subtyping
derivation between well-formed values is a compatibility.**

The preservation half is an equivalence because `SharedSubtype-Adt` compares its
type arguments at a *variance*, so a contravariant argument is related in the
opposite direction. -/
theorem SharedSubtype.wellFormed_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
      (v₀.WellFormed D Δ → Compat D v₀ v₁) := by
  exact (subtypeBlock_wellFormed_compat hD).1 h

/-- **Subtyping preserves well-formedness, and a subtyping derivation between
well-formed values is a compatibility.** -/
theorem Subtype.wellFormed_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
      (v₀.WellFormed D Δ → Compat D v₀ v₁) := by
  exact (subtypeBlock_wellFormed_compat hD).2 h

/-- **Shared subtyping preserves well-formedness.** -/
theorem SharedSubtype.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ :=
  (h.wellFormed_compat hD).1

/-- **Variance-indexed shared subtyping preserves well-formedness.** -/
theorem SharedSubtypeV.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p τ τ') :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ := by
  cases h with
  | covariant h => exact h.wellFormed_iff hD
  | contravariant h => exact (h.wellFormed_iff hD).symm
  | invariant h _ => exact h.wellFormed_iff hD

/-- Shared subtyping implies compatibility. Only the *source* needs to be well
    formed: shared subtyping preserves well-formedness. -/
theorem SharedSubtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  (h.wellFormed_compat hD).2 h₀

/-- `SharedSubtype.toCompat` read from the *target*: preservation is an
    equivalence, so either endpoint's well-formedness will do. -/
theorem SharedSubtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  (h.wellFormed_compat hD).2 ((h.wellFormed_compat hD).1.mpr h₁)

/-- **Subtyping preserves well-formedness.** -/
theorem Subtype.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ :=
  (h.wellFormed_compat hD).1

/-- **Variance-indexed subtyping preserves well-formedness.** -/
theorem SubtypeV.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') : τ.WellFormed D Δ ↔ τ'.WellFormed D Δ := by
  cases h with
  | covariant h => exact h.wellFormed_iff hD
  | contravariant h => exact (h.wellFormed_iff hD).symm
  | invariant h _ => exact h.wellFormed_iff hD

/-- Subtyping implies compatibility. Only the *source* needs to be well formed:
    subtyping preserves well-formedness. -/
theorem Subtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormed D Δ) : Compat D v₀ v₁ :=
  (h.wellFormed_compat hD).2 h₀

/-- `Subtype.toCompat` read from the *target*. -/
theorem Subtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormed D Δ) : Compat D v₀ v₁ :=
  (h.wellFormed_compat hD).2 ((h.wellFormed_compat hD).1.mpr h₁)

end BorrowCheck.BC

end
