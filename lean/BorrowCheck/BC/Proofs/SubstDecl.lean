import BorrowCheck.BC.Proofs.Subtyping
import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.DeclWellFormed

/-!
# Commuting declaration instantiation with a lifetime renaming

`Value.substDecl` instantiates the binders of a declaration inside a *declared*
field type; `Value.substLifetimes` renames the lifetimes of a value.  The two
commute — but only under the hypotheses that a well-formed declaration context
supplies:

* every lifetime occurring in a declared field type is **bound** by the
  declaration (`TypeDecl.Consistent`'s first clause).  Otherwise `lftArg` sends
  it through untouched, the left-hand side renames it and the right-hand side
  does not;
* the lifetime argument list is at least as long as the declared arity.
  Otherwise `lftArg`'s `getD` falls back on the binder's own name, and again
  only one side renames it.

Type arguments need no hypothesis: `tyArg` returns `τs[j]?`, and both the
out-of-range and the unbound case degrade to the same variable on both sides.
-/

namespace BorrowCheck.BC

/-- `findIdx?` of a bound lifetime is in range. -/
theorem TypeDecl.findIdx?_of_mem_boundLifetimes {T_d : TypeDecl} {α : Lifetime}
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

theorem TypeDecl.lftArg_substLifetimes {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {σ : Lifetime → Lifetime} {α : Lifetime} :
    (T_d.lftArg αs α).map σ =
      T_d.lftArg (αs.map (Option.map σ)) α :=
  TypeDecl.lftArg_map (f := Option.map σ) rfl

/-- The type-argument lookup commutes with a renaming unconditionally. -/
theorem TypeDecl.tyArg_substLifetimes {T_d : TypeDecl} {τs : List Value}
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
    ?cShrLoan ?cBox ?cAdt ?cCons ?cBot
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
      intro T n as vs υs ihτ ihυ
      simp only [Value.substDecl, Value.substLifetimes, Value.cons.injEq,
        true_and]
      refine ⟨?_, hmap vs ihτ, hmap υs ihυ⟩
      simp only [List.map_map]
      exact List.map_congr_left (fun a _ => hopt)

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
    ?cShrLoan ?cBox ?cAdt ?cCons ?cBot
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
      intro T n as vs υs ihτ ihυ h
      simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
      rcases h with (h | h) | h
      · simp only [List.mem_toFinset, List.mem_flatMap] at h
        obtain ⟨b, hb, hα⟩ := h
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact Or.inl (hopt (by simpa using hα))
      · exact hlist vs ihτ h
      · exact hlist υs ihυ h

/-- The instantiated field types of a constructor commute with a lifetime
    renaming.  Like `Value.substDecl_substLifetimes`, this needs no hypothesis:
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
lifetime, which every substitution fixes.  The type-variable half does need
hypotheses: `tyArg`'s default is the *variable itself*, which the outer
substitution may capture.  So we ask that the declared type only mentions `U`'s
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
theorem Value.substDecl_substDecl {U_d T_d : TypeDecl}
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
    ?cShrLoan ?cBox ?cAdt ?cCons ?cBot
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
      intro T n as vs υs' ihτ ihυ hsub
      simp only [Value.typeVars, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, Value.cons.injEq, true_and]
      refine ⟨?_, hmap vs ihτ hsub.1, hmap υs' ihυ hsub.2⟩
      simp only [List.map_map]
      exact List.map_congr_left (fun a _ => hopt)

/-- A declaration whose constructors are consistent has, for every constructor
    index, declared field types mentioning only its own binders.  Undeclared
    types are covered too: the default declaration has no constructors. -/
theorem DeclCtx.WellFormed.ctor_typeVars {D : DeclCtx} (hD : D.WellFormed)
    (U : String) (n : Nat) {τ : Value} (hτ : τ ∈ ((D.lookup U).ctor n).fields) :
    τ.typeVars ⊆ (D.lookup U).boundTypeVars := by
  by_cases hmem : D.Mem U
  · refine ((hD U hmem).1.1 ((D.lookup U).ctor n) ?_ τ hτ).2
    -- the constructor at index `n` is either a real one or the empty default
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : (D.lookup U).constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  · exfalso
    have : D.lookup U = TypeDecl.default := by
      simp only [DeclCtx.lookup]
      cases hU : D.types U with
      | none => rfl
      | some _ => exact absurd (by simp [DeclCtx.Mem, hU]) hmem
    rw [this] at hτ
    simp [TypeDecl.ctor, TypeDecl.default] at hτ

/-- **The instantiated field types of a constructor compose.** -/
theorem TypeDecl.fieldTypes_substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {U : String} {n : Nat}
    {βs : List (Option Lifetime)} {υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hυ : (D.lookup U).typeVars.length ≤ υs.length) :
    ((D.lookup U).fieldTypes n βs υs).map (Value.substDecl T_d αs τs) =
      (D.lookup U).fieldTypes n
        (βs.map (fun β => β.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d αs τs)) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  simp only [Function.comp_apply]
  exact Value.substDecl_substDecl hυ τ (hD.ctor_typeVars U n hτ)

/-! ### The arity invariant carried by the substitution lemma

`Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare their fields against
`fieldTypes`, and `Value.substDecl_substDecl` only composes when enough type
arguments were supplied.  `WellTyped` records that, but it also records the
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
  | .box τ => τ.ArityOk D
  | .adt T _ τs =>
      (D.lookup T).typeVars.length = τs.length ∧ Values.ArityOk D τs
  | .cons T _ _ τs υs =>
      (D.lookup T).typeVars.length = τs.length ∧
        Values.ArityOk D τs ∧ Values.ArityOk D υs
  | .bot τ => τ.ArityOk D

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

theorem Values.ArityOk.of_forall {D : DeclCtx} {τs : List Value}
    (h : ∀ τ ∈ τs, τ.ArityOk D) : Values.ArityOk D τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun w hw => h w (by simp [hw]))⟩

theorem Values.ArityOk.mem {D : DeclCtx} {τs : List Value}
    (h : Values.ArityOk D τs) {τ : Value} (hτ : τ ∈ τs) : τ.ArityOk D := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h.get i hi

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
  | box _ ih => intro h; rw [Value.WellFormed.box_iff] at h; exact ih h
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormed.adt_iff] at h
      exact ⟨h.1.2.2, Values.ArityOk.of_forall (fun w hw => ih w hw (h.2 w hw))⟩
  | cons T n αs τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormed.cons_iff] at h
      have hadt := h.1
      rw [Value.WellFormed.adt_iff] at hadt
      exact ⟨hadt.1.2.2,
        Values.ArityOk.of_forall (fun w hw => ihτ w hw (hadt.2 w hw)),
        Values.ArityOk.of_forall (fun w hw => ihυ w hw (h.2.2 w hw))⟩
  | bot _ ih => intro h; rw [Value.WellFormed.bot_iff] at h; exact ih h

/-- The arity invariant is closed under instantiation. -/
theorem Value.ArityOk.substDecl {D : DeclCtx} {T_d : TypeDecl}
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
    ?cShrLoan ?cBox ?cAdt ?cCons ?cBot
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
      exact ⟨by simpa using h.1, hmap vs ih h.2⟩
  case cCons =>
      intro T n as vs υs ihτ ihυ h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨by simpa using h.1, hmap vs ihτ h.2.1, hmap υs ihυ h.2.2⟩

/-- Every declared field type of every constructor satisfies the arity
    invariant.  Undeclared types are covered: the default declaration has no
    constructors. -/
theorem DeclCtx.WellFormed.ctor_arityOk {D : DeclCtx} (hD : D.WellFormed)
    (U : String) (n : Nat) {τ : Value} (hτ : τ ∈ ((D.lookup U).ctor n).fields) :
    τ.ArityOk D := by
  by_cases hmem : D.Mem U
  · have hmemC : (D.lookup U).ctor n ∈ (D.lookup U).constructors := by
      simp only [TypeDecl.ctor] at hτ ⊢
      cases hn : (D.lookup U).constructors[n]? with
      | none => rw [hn] at hτ; simp at hτ
      | some C => simpa using List.mem_of_getElem? hn
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact Value.WellFormed.arityOk ((hD U hmem).2.1 ((D.lookup U).ctor n) hmemC k hk)
  · exfalso
    have hdef : D.lookup U = TypeDecl.default := by
      simp only [DeclCtx.lookup]
      cases hU : D.types U with
      | none => rfl
      | some _ => exact absurd (by simp [DeclCtx.Mem, hU]) hmem
    rw [hdef] at hτ
    simp [TypeDecl.ctor, TypeDecl.default] at hτ

/-- Every declared field type of every constructor is well formed at the
    declaration's own binders.  Undeclared types are covered: the default
    declaration has no constructors. -/
theorem DeclCtx.WellFormed.ctor_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    (U : String) (n : Nat) {τ : Value} (hτ : τ ∈ ((D.lookup U).ctor n).fields) :
    τ.WellFormed D (D.lookup U).boundTyVarCtx := by
  by_cases hmem : D.Mem U
  · have hmemC : (D.lookup U).ctor n ∈ (D.lookup U).constructors := by
      simp only [TypeDecl.ctor] at hτ ⊢
      cases hn : (D.lookup U).constructors[n]? with
      | none => rw [hn] at hτ; simp at hτ
      | some C => simpa using List.mem_of_getElem? hn
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact (hD U hmem).2.1 ((D.lookup U).ctor n) hmemC k hk
  · exfalso
    have hdef : D.lookup U = TypeDecl.default := by
      simp only [DeclCtx.lookup]
      cases hU : D.types U with
      | none => rfl
      | some _ => exact absurd (by simp [DeclCtx.Mem, hU]) hmem
    rw [hdef] at hτ
    simp [TypeDecl.ctor, TypeDecl.default] at hτ

theorem DeclCtx.WellFormed.wellFormedCtors {D : DeclCtx} (h : D.WellFormed)
    (T : String) : (D.lookup T).WellFormedCtors D := by
  by_cases hm : D.Mem T
  · exact (h T hm).2.1
  · have hdef : D.lookup T = TypeDecl.default := by
      simp only [DeclCtx.lookup]
      cases hU : D.types T with
      | none => rfl
      | some _ => exact absurd (by simp [DeclCtx.Mem, hU]) hm
    rw [hdef]
    intro C hC
    simp [TypeDecl.default] at hC

/-- The instantiated field types of a constructor satisfy the arity
    invariant. -/

theorem TypeDecl.fieldTypes_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List Value}
    (hargs : Values.ArityOk D τs) :
    Values.ArityOk D ((D.lookup U).fieldTypes n αs τs) := by
  refine Values.ArityOk.of_forall (fun w hw => ?_)
  simp only [TypeDecl.fieldTypes] at hw
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
  exact Value.ArityOk.substDecl hargs τ (hD.ctor_arityOk U n hτ)

/-- Compatible values agree on the ADT arity invariant.

It has to be stated as an *equivalence*: `Compat-Symm` is a primitive rule, so
any induction on `Compat` that concluded in one direction only would not go
through.  Stating it as an `Iff` also supplies the missing hypothesis in the
`Compat-Trans` case, where nothing is known a priori about the middle value. -/
theorem Compat.arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') : τ.ArityOk D ↔ τ'.ArityOk D := by
  induction h with
  | refl hv => subst hv; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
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
  | bot hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨harity, hargs⟩
        refine ⟨by omega, Values.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨harity, hargs⟩
        refine ⟨by omega, Values.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j hj).mpr (hargs.get j (by omega))
  | @consAdt _ _ T n as as' ts ts' υs τf hv₀ hv₁ hadt hn hf hlenυ hfields ihadt ih =>
      subst hv₀; subst hv₁; subst hf
      simp only [Value.ArityOk] at ihadt ⊢
      constructor
      · rintro ⟨harity, hargs, -⟩
        exact ihadt.mp ⟨harity, hargs⟩
      · intro hadt'
        obtain ⟨harity, hargs⟩ := ihadt.mpr hadt'
        refine ⟨harity, hargs, Values.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih k hk).mpr
          ((TypeDecl.fieldTypes_arityOk hD (U := T) (n := n) (αs := as')
            hadt'.2).get k (by omega))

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
  | bot hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .bot rfl (ih ha)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) (ha.2.get j (by simpa using hj)))
  | @consAdt _ _ T n as as' ts ts' υs τf hv₀ hv₁ hadt hn hf hlenυ _ ihadt ih =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      simp only [Value.substDecl]
      -- the arity needed to compose the two instantiations comes from the
      -- `Compat-Adt` premise, which pins the target's type-argument count
      have hlenτ : (D.lookup T).typeVars.length ≤ ts'.length :=
        le_of_eq ((Compat.arityOk_iff hD hadt).mp ⟨ha.1, ha.2.1⟩).1
      refine .consAdt (τf := ((D.lookup T).fieldTypes n as' ts').map
          (Value.substDecl T_d αs τs)) rfl rfl
        (by simpa only [Value.substDecl] using ihadt ⟨ha.1, ha.2.1⟩) hn ?_
        ?_ ?_
      · exact (TypeDecl.fieldTypes_substDecl hD (T_d := T_d) (αs := αs)
          (τs := τs) (n := n) (βs := as') hlenτ).symm
      · simpa using hlenυ
      · intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) (ha.2.2.get k (by simpa using hk))




/-! ### Well-formedness survives instantiation

Instantiating a declaration's binders inside a *declared* type yields a type
that is well formed in the ambient context.  The type-variable case is exactly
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
  | var a =>
      intro hv _
      -- The only interesting case.  A *declared* type is well formed at the
      -- declaration's own binders, so `a` is one of them and the lookup
      -- succeeds; instantiation then replaces it by one of the arguments, whose
      -- well-formedness is the hypothesis `hargs`.
      rw [Value.WellFormed.var_iff] at hv
      simp only [TypeDecl.boundTyVarCtx, Set.mem_setOf_eq,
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
  | box _ ih =>
      intro h ha
      rw [Value.WellFormed.box_iff] at h
      simpa only [Value.substDecl, Value.WellFormed.box_iff] using ih h ha
  | adt T αs' τs' ih =>
      intro h ha
      rw [Value.WellFormed.adt_iff] at h
      simp only [Value.substDecl, Value.WellFormed.adt_iff]
      refine ⟨⟨h.1.1, by simpa using h.1.2.1, by simpa using h.1.2.2⟩, ?_⟩
      intro w hw
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
      exact ih τ' hτ' (h.2 τ' hτ') (ha.2.mem hτ')
  | cons T n αs' τs' υs ihτ ihυ =>
      intro h ha
      rw [Value.WellFormed.cons_iff] at h
      obtain ⟨hadt, ⟨hn, hlen, hfields⟩, hυ⟩ := h
      have hadtIff := hadt
      rw [Value.WellFormed.adt_iff] at hadtIff
      have hlenτ : (D.lookup T).typeVars.length ≤ τs'.length :=
        le_of_eq hadtIff.1.2.2
      have hmap : ((D.lookup T).fieldTypes n αs' τs').map (Value.substDecl T_d αs τs)
          = (D.lookup T).fieldTypes n
              (αs'.map (fun β => β.bind (T_d.lftArg αs)))
              (τs'.map (Value.substDecl T_d αs τs)) :=
        TypeDecl.fieldTypes_substDecl hD hlenτ
      simp only [Value.substDecl, Value.WellFormed.cons_iff]
      refine ⟨?_, ⟨hn, ?_, ?_⟩, ?_⟩
      · rw [Value.WellFormed.adt_iff]
        refine ⟨⟨hadtIff.1.1, by simpa using hadtIff.1.2.1,
          by simpa using hadtIff.1.2.2⟩, ?_⟩
        intro w hw
        obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
        exact ihτ τ' hτ' (hadtIff.2 τ' hτ') (ha.2.1.mem hτ')
      · rw [← hmap]; simpa using hlen
      · -- rewrite the goal wholesale rather than under the index, so that the
        -- index bounds stay type-correct
        simp only [← hmap, List.getElem_map, List.length_map]
        intro k hk hk'
        exact Compat.substDecl hD (hfields k hk (by simpa using hk'))
          ((TypeDecl.fieldTypes_arityOk hD (U := T) (n := n) (αs := αs') ha.2.1).get k hk)
      · intro w hw
        obtain ⟨υ, hυ', rfl⟩ := List.mem_map.mp hw
        exact ihυ υ hυ' (hυ υ hυ') (ha.2.2.mem hυ')
  | bot _ ih =>
      intro h ha
      rw [Value.WellFormed.bot_iff] at h
      simpa only [Value.substDecl, Value.WellFormed.bot_iff] using ih h ha
/-- **The instantiated field types of a constructor are well formed.**

This is what lets a proof descend through `Subtype-Cons-Adt` and
`Subtype-Adt-Struct`, whose field premises compare a value against the *declared*
field types instantiated at the ADT's arguments. -/
theorem TypeDecl.fieldTypes_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hadt : (Value.adt T αs τs).WellFormed D Δ) :
    ∀ k (hk : k < ((D.lookup T).fieldTypes n αs τs).length),
      ((D.lookup T).fieldTypes n αs τs)[k].WellFormed D Δ := by
  intro k hk
  have hadtIff := hadt
  rw [Value.WellFormed.adt_iff] at hadtIff
  obtain ⟨⟨hmem, hlenα, hlenτ⟩, hargs⟩ := hadtIff
  have hk' : k < ((D.lookup T).ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hmemC : (D.lookup T).ctor n ∈ (D.lookup T).constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : (D.lookup T).constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  -- the declared field is well formed at the declaration's own binders …
  have hfield := (hD T hmem).2.1 ((D.lookup T).ctor n) hmemC k hk'
  -- … and instantiation transports it to the ambient context
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.WellFormed.substDecl hD hlenτ hargs hfield
    (hD.ctor_arityOk T n (List.getElem_mem hk'))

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

This is the `Compat` companion of `Value.shape_substDecl`: shapes alone no longer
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
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hadt : (Value.adt T αs τs).WellFormed D Δ)
    (hadt' : (Value.adt T αs' τs').WellFormed D Δ)
    (hshape : τs.map Value.shape = τs'.map Value.shape)
    (k : Nat) (hk : k < ((D.lookup T).fieldTypes n αs τs).length)
    (hk' : k < ((D.lookup T).fieldTypes n αs' τs').length) :
    Compat D ((D.lookup T).fieldTypes n αs τs)[k]
      ((D.lookup T).fieldTypes n αs' τs')[k] := by
  obtain ⟨⟨hmem, -, hlenτ⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hadt
  obtain ⟨⟨-, -, hlenτ'⟩, hargs'⟩ := Value.WellFormed.adt_iff.mp hadt'
  have hk₀ : k < ((D.lookup T).ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hmemC : (D.lookup T).ctor n ∈ (D.lookup T).constructors := by
    simp only [TypeDecl.ctor] at hk₀ ⊢
    cases hn : (D.lookup T).constructors[n]? with
    | none => rw [hn] at hk₀; simp at hk₀
    | some C => simpa using List.mem_of_getElem? hn
  have hfield := (hD T hmem).2.1 ((D.lookup T).ctor n) hmemC k hk₀
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.compat_substDecl
    ⟨hD, hlenτ, hlenτ', hargs, hargs', hshape⟩ hfield
    (Value.WellFormed.arityOk hfield)

/-! ### Subtyping preserves the ADT arity invariant

With `Compat-Cons` gone, every rule that relates two constructor applications
relates their type-argument lists pointwise (directly, or through the field
types the declaration prescribes), so the arity invariant travels along a
derivation with no well-formedness premise at all.  As for `Compat` the
statement has to be an equivalence, because `Subtype-Adt` compares its type
arguments at a *variance*. -/

/-- **Shared subtyping preserves the ADT arity invariant.** -/
theorem SharedSubtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  refine SharedSubtype.rec
    (motive_1 := fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
    (motive_2 := fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h
  case refl => intro _ _ _ heq; subst heq; exact Iff.rfl
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ hp _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr (Compat.arityOk_iff hD hp) ih
  case shrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case box =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case tuple =>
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
  case bot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      simpa only [Value.ArityOk] using Compat.arityOk_iff hD hc
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ he1 _ hc
      subst he1; exact Compat.arityOk_iff hD hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ he1 _ hc
      subst he1; exact Compat.arityOk_iff hD hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case adt =>
      intro _ _ _ T αs αs' τs τs' he0 he1 _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · refine fun hw => ⟨by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hw.2.get j (by omega))
      · refine fun hw => ⟨by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hw.2.get j (by omega))
  case cons =>
      intro _ _ _ T n αs αs' τs τs' υs υs' he0 he1 _ hlenυ _ ihadt ihf
      subst he0; subst he1
      simp only [Value.ArityOk] at ihadt ⊢
      constructor
      · refine fun hw => ⟨(ihadt.mp ⟨hw.1, hw.2.1⟩).1,
          (ihadt.mp ⟨hw.1, hw.2.1⟩).2, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihf k (by omega)).mp (hw.2.2.get k (by omega))
      · refine fun hw => ⟨(ihadt.mpr ⟨hw.1, hw.2.1⟩).1,
          (ihadt.mpr ⟨hw.1, hw.2.1⟩).2, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihf k (by omega)).mpr (hw.2.2.get k (by omega))
  case consAdt =>
      intro _ _ _ T n αs αs' τs τs' υs τf he0 he1 _ _ hf hlenυ _ ihadt ihf
      subst he0; subst he1; subst hf
      simp only [Value.ArityOk] at ihadt ⊢
      constructor
      · exact fun hw => ihadt.mp ⟨hw.1, hw.2.1⟩
      · intro hw
        have hadt := ihadt.mpr hw
        have hτf := TypeDecl.fieldTypes_arityOk (U := T) (n := n) (αs := αs') hD hw.2
        refine ⟨hadt.1, hadt.2, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihf k hk).mpr (hτf.get k (by omega))
  case adtStruct =>
      intro _ _ _ T αs αs' τs τs' υs τf he0 he1 _ _ hf hlenυ _ ihadt ihf
      subst he0; subst he1; subst hf
      simp only [Value.ArityOk] at ihadt ⊢
      constructor
      · intro hw
        have hadt' := ihadt.mp hw
        have hτf := TypeDecl.fieldTypes_arityOk (U := T) (n := 0) (αs := αs) hD hw.2
        refine ⟨hadt'.1, hadt'.2, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihf k (by omega)).mp (hτf.get k (by omega))
      · exact fun hw => ihadt.mpr ⟨hw.1, hw.2.1⟩
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant => intro _ _ _ _ ih; exact ih.symm
  case invariant => intro _ _ _ _ _ ih _; exact ih

/-- **Subtyping preserves the ADT arity invariant.** -/
theorem Subtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : Subtype D Δ Γ v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  refine Subtype.rec
    (motive_1 := fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
    (motive_2 := fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
    (motive_3 := fun _ _ _ _ => True)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h
  case refl => intro _ _ _ heq; subst heq; exact Iff.rfl
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr ihp.symm ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ hss
      subst he0; subst he1
      simpa only [Value.ArityOk] using hss.arityOk_iff hD
  case mutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case box =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case tuple =>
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
  case bot =>
      intro _ _ _ _ _ he0 he1 _ hc _
      subst he0; subst he1
      simpa only [Value.ArityOk] using (Compat.arityOk_iff hD hc).symm
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ he1 _ _ _ hc _
      subst he1; exact Compat.arityOk_iff hD hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ he1 _ _ hc _
      subst he1; exact Compat.arityOk_iff hD hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih _
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoanSame =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case adt =>
      intro _ _ _ T αs αs' τs τs' he0 he1 _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · refine fun hw => ⟨by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hw.2.get j (by omega))
      · refine fun hw => ⟨by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hw.2.get j (by omega))
  case cons =>
      intro _ _ _ T n αs αs' τs τs' υs υs' he0 he1 _ hlenυ _ ihadt ihf
      subst he0; subst he1
      simp only [Value.ArityOk] at ihadt ⊢
      constructor
      · refine fun hw => ⟨(ihadt.mp ⟨hw.1, hw.2.1⟩).1,
          (ihadt.mp ⟨hw.1, hw.2.1⟩).2, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihf k (by omega)).mp (hw.2.2.get k (by omega))
      · refine fun hw => ⟨(ihadt.mpr ⟨hw.1, hw.2.1⟩).1,
          (ihadt.mpr ⟨hw.1, hw.2.1⟩).2, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihf k (by omega)).mpr (hw.2.2.get k (by omega))
  case consAdt =>
      intro _ _ _ T n αs αs' τs τs' υs τf he0 he1 _ _ hf hlenυ _ ihadt ihf
      subst he0; subst he1; subst hf
      simp only [Value.ArityOk] at ihadt ⊢
      constructor
      · exact fun hw => ihadt.mp ⟨hw.1, hw.2.1⟩
      · intro hw
        have hadt := ihadt.mpr hw
        have hτf := TypeDecl.fieldTypes_arityOk (U := T) (n := n) (αs := αs') hD hw.2
        refine ⟨hadt.1, hadt.2, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihf k hk).mpr (hτf.get k (by omega))
  case adtStruct =>
      intro _ _ _ T αs αs' τs τs' υs τf he0 he1 _ _ hf hlenυ _ ihadt ihf
      subst he0; subst he1; subst hf
      simp only [Value.ArityOk] at ihadt ⊢
      constructor
      · intro hw
        have hadt' := ihadt.mp hw
        have hτf := TypeDecl.fieldTypes_arityOk (U := T) (n := 0) (αs := αs) hD hw.2
        refine ⟨hadt'.1, hadt'.2, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihf k (by omega)).mp (hτf.get k (by omega))
      · exact fun hw => ihadt.mpr ⟨hw.1, hw.2.1⟩
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant => intro _ _ _ _ ih; exact ih.symm
  case invariant => intro _ _ _ _ _ ih _; exact ih
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fMutBorrowEndable => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial

/-! ### Compatibility preserves well-formedness

Compatibility is an equivalence relation whose ADT-shaped rules mirror the
subtyping ones, so it relates only values that agree on every condition
`Value.WellFormed` records.  The statement has to be an **equivalence**:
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
  | bot hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormed.bot_iff] using ih
  | @adt _ _ T αs αs' τs τs' hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormed.adt_iff]
      constructor
      · refine fun hw => ⟨⟨hw.1.1, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hw.2 τs[j] (List.getElem_mem (by omega)))
      · refine fun hw => ⟨⟨hw.1.1, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hw.2 τs'[j] (List.getElem_mem (by omega)))
  | @consAdt _ _ T n αs αs' τs τs' υs τf hv₀ hv₁ hadt hn hf hlenυ hfields ihadt ihf =>
      subst hv₀; subst hv₁; subst hf
      have hshape : τs.map Value.shape = τs'.map Value.shape := by
        have := hadt.toShape
        simpa only [Value.shape, Shape.adt.injEq, true_and] using this
      rw [Value.WellFormed.cons_iff]
      constructor
      · exact fun hw => ihadt.mp hw.1
      · intro hw
        have hadtL := ihadt.mpr hw
        have hlenf : ((D.lookup T).fieldTypes n αs τs).length
            = ((D.lookup T).fieldTypes n αs' τs').length := by
          simp only [TypeDecl.fieldTypes, List.length_map]
        have hυwf : ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := fun k hk =>
          (ihf k hk).mpr (TypeDecl.fieldTypes_wellFormed hD hw k (by omega))
        refine ⟨hadtL, ⟨hn, by omega, fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (TypeDecl.fieldTypes_compat hD hadtL hw hshape k hk
            (by omega)).trans (Compat.symm (‹∀ k (hk : k < υs.length),
              Compat D υs[k] ((D.lookup T).fieldTypes n αs' τs')[k]› k hk'))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact hυwf k hk

/-! ### Shared subtyping preserves well-formedness

`Value.WellFormed` records, for a constructor application, that its fields are
compatible with the field types its declaration prescribes.  Establishing that
for the *target* of a `SharedSubtype-Cons` step needs the compatibility of the
corresponding fields, i.e. `SharedSubtype.toCompat` at a strict sub-derivation —
so preservation and `toCompat` are proved by a single recursion. -/

/-- **Shared subtyping preserves well-formedness, and a shared-subtyping
derivation between well-formed values is a compatibility.**

The preservation half is an equivalence because `SharedSubtype-Adt` compares its
type arguments at a *variance*, so a contravariant argument is related in the
opposite direction. -/
theorem SharedSubtype.wellFormed_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
      (v₀.WellFormed D Δ → Compat D v₀ v₁) := by
  have hargShape : ∀ {T : String} {αs αs' : List (Option Lifetime)}
      {τs τs' : List Value}, Compat D (.adt T αs τs) (.adt T αs' τs') →
      τs.map Value.shape = τs'.map Value.shape := by
    intro T αs αs' τs τs' hc
    have := hc.toShape
    simpa only [Value.shape, Shape.adt.injEq, true_and] using this
  refine SharedSubtype.rec
    (motive_1 := fun _ v₀ v₁ _ =>
      (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
        (v₀.WellFormed D Δ → Compat D v₀ v₁))
    (motive_2 := fun _ _ τ τ' _ =>
      (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
        (τ.WellFormed D Δ → Compat D τ τ'))
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h
  case refl =>
      intro _ _ _ heq; subst heq
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ hp _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .mutBorrow rfl rfl hp
        (ih.2 (Value.WellFormed.mutBorrow_iff.mp hw).2.2)⟩
      simp only [Value.WellFormed.mutBorrow_iff]
      constructor
      · intro hw
        exact ⟨hp.symm.trans (hw.1.trans (ih.2 hw.2.2)),
          (Compat.wellFormed_iff hD hp).mp hw.2.1, ih.1.mp hw.2.2⟩
      · intro hw
        have hc : Compat D _ _ := ih.2 (ih.1.mpr hw.2.2)
        exact ⟨hp.trans (hw.1.trans hc.symm),
          (Compat.wellFormed_iff hD hp).mpr hw.2.1, ih.1.mpr hw.2.2⟩
  case shrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl
          (ih.2 (Value.WellFormed.shrBorrow_iff.mp hw))⟩
  case mutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormed.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case shrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormed.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case box =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormed.box_iff.mp hw))⟩
  case tuple =>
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
  case bot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.bot_iff] using Compat.wellFormed_iff hD hc,
        fun _ => (Compat.bot rfl hc.symm).symm⟩
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ he1 _ hc
      subst he1
      exact ⟨Compat.wellFormed_iff hD hc, fun _ => hc⟩
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ he1 _ hc
      subst he1
      exact ⟨Compat.wellFormed_iff hD hc, fun _ => hc⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormed.mutLoan_iff.mp hw))⟩
  case shrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormed.shrLoan_iff.mp hw))⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case adt =>
      intro _ _ _ T αs αs' τs τs' he0 he1 hlenα _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormed.adt_iff.mp hw).2 τs[j]
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormed.adt_iff]
      constructor
      · refine fun hw => ⟨⟨hw.1.1, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).1.mp (hw.2 τs[j] (List.getElem_mem (by omega)))
      · refine fun hw => ⟨⟨hw.1.1, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).1.mpr (hw.2 τs'[j] (List.getElem_mem (by omega)))
  case cons =>
      intro _ _ _ T n αs αs' τs τs' υs υs' he0 he1 _ hlenυ _ ihadt ihf
      subst he0; subst he1
      have hlenf : ((D.lookup T).fieldTypes n αs τs).length
          = ((D.lookup T).fieldTypes n αs' τs').length := by
        simp only [TypeDecl.fieldTypes, List.length_map]
      -- forward: the target's fields are compatible with the target's field
      -- types, via the source's own compatibility and the header transport
      have fwd : (Value.cons T n αs τs υs).WellFormed D Δ →
          (Value.cons T n αs' τs' υs').WellFormed D Δ := by
        intro hw
        obtain ⟨hadt, ⟨hn, hlf, hfields⟩, hυ⟩ := Value.WellFormed.cons_iff.mp hw
        have hadt' := ihadt.1.mp hadt
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hadt hadt'
          (hargShape (ihadt.2 hadt))
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt', ⟨hn, by omega, fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k (by omega) hk).symm.trans
            ((hfields k (by omega) (by omega)).trans
              ((ihf k (by omega)).2 (hυ υs[k] (List.getElem_mem (by omega)))))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihf k (by omega)).1.mp (hυ υs[k] (List.getElem_mem (by omega)))
      have bwd : (Value.cons T n αs' τs' υs').WellFormed D Δ →
          (Value.cons T n αs τs υs).WellFormed D Δ := by
        intro hw
        obtain ⟨hadt', ⟨hn, hlf, hfields⟩, hυ⟩ := Value.WellFormed.cons_iff.mp hw
        have hadt := ihadt.1.mpr hadt'
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hadt hadt'
          (hargShape (ihadt.2 hadt))
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt, ⟨hn, by omega, fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · have hwk : υs[k].WellFormed D Δ :=
            (ihf k (by omega)).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
          exact (hc1 k hk (by omega)).trans
            ((hfields k (by omega) (by omega)).trans
              ((ihf k (by omega)).2 hwk).symm)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihf k hk).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
      refine ⟨⟨fwd, bwd⟩, fun hw => ?_⟩
      -- `Compat` has no constructor-to-constructor rule: route through the
      -- folded ADT with `Compat-Cons-Adt` on each side
      obtain ⟨hadt, ⟨hn, hlf, hfields⟩, hυ⟩ := Value.WellFormed.cons_iff.mp hw
      obtain ⟨hadt', ⟨hn', hlf', hfields'⟩, hυ'⟩ := Value.WellFormed.cons_iff.mp (fwd hw)
      have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hadt hadt'
        (hargShape (ihadt.2 hadt))
      refine Compat.trans (Compat.consAdt (τf := (D.lookup T).fieldTypes n αs' τs')
        rfl rfl (ihadt.2 hadt) hn rfl (by omega) (fun k hk => ?_))
        (Compat.symm (Compat.consAdt (τf := (D.lookup T).fieldTypes n αs' τs')
          rfl rfl (.refl rfl) hn rfl (by omega) (fun k hk => ?_)))
      · exact ((hfields k (by omega) (by omega)).symm).trans (hc1 k (by omega) (by omega))
      · exact (hfields' k (by omega) (by omega)).symm
  case consAdt =>
      intro _ _ _ T n αs αs' τs τs' υs τf he0 he1 _ hn hf hlenυ _ ihadt ihf
      subst he0; subst he1; subst hf
      have fwd : (Value.cons T n αs τs υs).WellFormed D Δ →
          (Value.adt T αs' τs').WellFormed D Δ := fun hw =>
        ihadt.1.mp (Value.WellFormed.cons_iff.mp hw).1
      refine ⟨⟨fwd, fun hw => ?_⟩, fun hw => ?_⟩
      · have hadt := ihadt.1.mpr hw
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hadt hw
          (hargShape (ihadt.2 hadt))
        have hυ : ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := fun k hk =>
          (ihf k hk).1.mpr (TypeDecl.fieldTypes_wellFormed hD hw k (by omega))
        have hlenfe : ((D.lookup T).fieldTypes n αs τs).length = υs.length := by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlenυ ⊢
          omega
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt, ⟨hn, hlenfe, fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k hk (by omega)).trans ((ihf k hk').2 (hυ k hk')).symm
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact hυ k hk
      · obtain ⟨hadt, -, hυ⟩ := Value.WellFormed.cons_iff.mp hw
        exact Compat.consAdt rfl rfl (ihadt.2 hadt) hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 (hυ υs[k] (List.getElem_mem hk)))
  case adtStruct =>
      intro _ _ _ T αs αs' τs τs' υs τf he0 he1 hone _ hf hlenυ _ ihadt ihf
      subst he0; subst he1; subst hf
      have hn : 0 < (D.lookup T).constructors.length := by omega
      have fwd : (Value.adt T αs τs).WellFormed D Δ →
          (Value.cons T 0 αs' τs' υs).WellFormed D Δ := by
        intro hw
        have hadt' := ihadt.1.mp hw
        have hc1 := TypeDecl.fieldTypes_compat hD (n := 0) hw hadt'
          (hargShape (ihadt.2 hw))
        have hτf : ∀ k (hk : k < ((D.lookup T).fieldTypes 0 αs τs).length),
            ((D.lookup T).fieldTypes 0 αs τs)[k].WellFormed D Δ :=
          TypeDecl.fieldTypes_wellFormed hD hw
        have hlenfe : ((D.lookup T).fieldTypes 0 αs' τs').length = υs.length := by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlenυ ⊢
          omega
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt', ⟨hn, hlenfe, fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k (by omega) hk).symm.trans
            ((ihf k (by omega)).2 (hτf k (by omega)))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihf k (by omega)).1.mp (hτf k (by omega))
      refine ⟨⟨fwd, fun hw => ihadt.1.mpr (Value.WellFormed.cons_iff.mp hw).1⟩,
        fun hw => ?_⟩
      have hτf : ∀ k (hk : k < ((D.lookup T).fieldTypes 0 αs τs).length),
          ((D.lookup T).fieldTypes 0 αs τs)[k].WellFormed D Δ :=
        TypeDecl.fieldTypes_wellFormed hD hw
      exact Compat.symm (Compat.consAdt (τf := (D.lookup T).fieldTypes 0 αs τs)
        rfl rfl (ihadt.2 hw).symm hn rfl hlenυ.symm (fun k hk =>
          ((ihf k (by omega)).2 (hτf k (by omega))).symm))
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant =>
      intro _ _ _ _ ih
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case invariant => intro _ _ _ _ _ ih _; exact ih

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

/-- Shared subtyping implies compatibility.  Only the *source* needs to be well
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

/-! ### Subtyping preserves well-formedness

Same statement, same proof shape as for shared subtyping.  `Subtype-SharedBorrow`
appeals to `SharedSubtype.wellFormed_compat`, and `Subtype-MutableBorrow`
recovers the target's borrow compatibility from the source's by composing the
contravariant promise premise with the covariant current one. -/

/-- **Subtyping preserves well-formedness, and a subtyping derivation between
well-formed values is a compatibility.** -/
theorem Subtype.wellFormed_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : Subtype D Δ Γ v₀ v₁) :
    (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
      (v₀.WellFormed D Δ → Compat D v₀ v₁) := by
  have hargShape : ∀ {T : String} {αs αs' : List (Option Lifetime)}
      {τs τs' : List Value}, Compat D (.adt T αs τs) (.adt T αs' τs') →
      τs.map Value.shape = τs'.map Value.shape := by
    intro T αs αs' τs τs' hc
    have := hc.toShape
    simpa only [Value.shape, Shape.adt.injEq, true_and] using this
  refine Subtype.rec
    (motive_1 := fun _ v₀ v₁ _ =>
      (v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ) ∧
        (v₀.WellFormed D Δ → Compat D v₀ v₁))
    (motive_2 := fun _ _ τ τ' _ =>
      (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
        (τ.WellFormed D Δ → Compat D τ τ'))
    (motive_3 := fun _ _ _ _ => True)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h
  case refl =>
      intro _ _ _ heq; subst heq
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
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
      intro _ _ _ _ _ _ _ he0 he1 _ hss
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrBorrow_iff]
          using hss.wellFormed_iff hD,
        fun hw => .shrBorrow rfl rfl
          (hss.toCompat hD (Value.WellFormed.shrBorrow_iff.mp hw))⟩
  case mutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormed.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case shrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormed.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case box =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormed.box_iff.mp hw))⟩
  case tuple =>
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
  case bot =>
      intro _ _ _ _ _ he0 he1 _ hc _
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.bot_iff]
          using (Compat.wellFormed_iff hD hc).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ he1 _ _ _ hc _
      subst he1
      exact ⟨Compat.wellFormed_iff hD hc, fun _ => hc⟩
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ he1 _ _ hc _
      subst he1
      exact ⟨Compat.wellFormed_iff hD hc, fun _ => hc⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormed.mutLoan_iff.mp hw))⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormed.shrLoan_iff.mp hw))⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih _
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case mutLoanSame =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case adt =>
      intro _ _ _ T αs αs' τs τs' he0 he1 hlenα _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormed.adt_iff.mp hw).2 τs[j]
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormed.adt_iff]
      constructor
      · refine fun hw => ⟨⟨hw.1.1, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).1.mp (hw.2 τs[j] (List.getElem_mem (by omega)))
      · refine fun hw => ⟨⟨hw.1.1, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).1.mpr (hw.2 τs'[j] (List.getElem_mem (by omega)))
  case cons =>
      intro _ _ _ T n αs αs' τs τs' υs υs' he0 he1 _ hlenυ _ ihadt ihf
      subst he0; subst he1
      have fwd : (Value.cons T n αs τs υs).WellFormed D Δ →
          (Value.cons T n αs' τs' υs').WellFormed D Δ := by
        intro hw
        obtain ⟨hadt, ⟨hn, hlf, hfields⟩, hυ⟩ := Value.WellFormed.cons_iff.mp hw
        have hadt' := ihadt.1.mp hadt
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hadt hadt'
          (hargShape (ihadt.2 hadt))
        have hlenfe : ((D.lookup T).fieldTypes n αs' τs').length = υs'.length := by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt', ⟨hn, hlenfe, fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k (by omega) hk).symm.trans
            ((hfields k (by omega) (by omega)).trans
              ((ihf k (by omega)).2 (hυ υs[k] (List.getElem_mem (by omega)))))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihf k (by omega)).1.mp (hυ υs[k] (List.getElem_mem (by omega)))
      have bwd : (Value.cons T n αs' τs' υs').WellFormed D Δ →
          (Value.cons T n αs τs υs).WellFormed D Δ := by
        intro hw
        obtain ⟨hadt', ⟨hn, hlf, hfields⟩, hυ⟩ := Value.WellFormed.cons_iff.mp hw
        have hadt := ihadt.1.mpr hadt'
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hadt hadt'
          (hargShape (ihadt.2 hadt))
        have hlenfe : ((D.lookup T).fieldTypes n αs τs).length = υs.length := by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt, ⟨hn, hlenfe, fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · have hwk : υs[k].WellFormed D Δ :=
            (ihf k (by omega)).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
          exact (hc1 k hk (by omega)).trans
            ((hfields k (by omega) (by omega)).trans
              ((ihf k (by omega)).2 hwk).symm)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihf k hk).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
      refine ⟨⟨fwd, bwd⟩, fun hw => ?_⟩
      obtain ⟨hadt, ⟨hn, hlf, hfields⟩, hυ⟩ := Value.WellFormed.cons_iff.mp hw
      obtain ⟨hadt', ⟨hn', hlf', hfields'⟩, hυ'⟩ := Value.WellFormed.cons_iff.mp (fwd hw)
      have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hadt hadt'
        (hargShape (ihadt.2 hadt))
      refine Compat.trans (Compat.consAdt (τf := (D.lookup T).fieldTypes n αs' τs')
        rfl rfl (ihadt.2 hadt) hn rfl (by omega) (fun k hk => ?_))
        (Compat.symm (Compat.consAdt (τf := (D.lookup T).fieldTypes n αs' τs')
          rfl rfl (.refl rfl) hn rfl (by omega) (fun k hk => ?_)))
      · exact ((hfields k (by omega) (by omega)).symm).trans (hc1 k (by omega) (by omega))
      · exact (hfields' k (by omega) (by omega)).symm
  case consAdt =>
      intro _ _ _ T n αs αs' τs τs' υs τf he0 he1 _ hn hf hlenυ _ ihadt ihf
      subst he0; subst he1; subst hf
      have fwd : (Value.cons T n αs τs υs).WellFormed D Δ →
          (Value.adt T αs' τs').WellFormed D Δ := fun hw =>
        ihadt.1.mp (Value.WellFormed.cons_iff.mp hw).1
      refine ⟨⟨fwd, fun hw => ?_⟩, fun hw => ?_⟩
      · have hadt := ihadt.1.mpr hw
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hadt hw
          (hargShape (ihadt.2 hadt))
        have hυ : ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := fun k hk =>
          (ihf k hk).1.mpr (TypeDecl.fieldTypes_wellFormed hD hw k (by omega))
        have hlenfe : ((D.lookup T).fieldTypes n αs τs).length = υs.length := by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlenυ ⊢
          omega
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt, ⟨hn, hlenfe, fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k hk (by omega)).trans ((ihf k hk').2 (hυ k hk')).symm
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact hυ k hk
      · obtain ⟨hadt, -, hυ⟩ := Value.WellFormed.cons_iff.mp hw
        exact Compat.consAdt rfl rfl (ihadt.2 hadt) hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 (hυ υs[k] (List.getElem_mem hk)))
  case adtStruct =>
      intro _ _ _ T αs αs' τs τs' υs τf he0 he1 hone _ hf hlenυ _ ihadt ihf
      subst he0; subst he1; subst hf
      have hn : 0 < (D.lookup T).constructors.length := by omega
      have fwd : (Value.adt T αs τs).WellFormed D Δ →
          (Value.cons T 0 αs' τs' υs).WellFormed D Δ := by
        intro hw
        have hadt' := ihadt.1.mp hw
        have hc1 := TypeDecl.fieldTypes_compat hD (n := 0) hw hadt'
          (hargShape (ihadt.2 hw))
        have hτf : ∀ k (hk : k < ((D.lookup T).fieldTypes 0 αs τs).length),
            ((D.lookup T).fieldTypes 0 αs τs)[k].WellFormed D Δ :=
          TypeDecl.fieldTypes_wellFormed hD hw
        have hlenfe : ((D.lookup T).fieldTypes 0 αs' τs').length = υs.length := by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlenυ ⊢
          omega
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt', ⟨hn, hlenfe, fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k (by omega) hk).symm.trans
            ((ihf k (by omega)).2 (hτf k (by omega)))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihf k (by omega)).1.mp (hτf k (by omega))
      refine ⟨⟨fwd, fun hw => ihadt.1.mpr (Value.WellFormed.cons_iff.mp hw).1⟩,
        fun hw => ?_⟩
      have hτf : ∀ k (hk : k < ((D.lookup T).fieldTypes 0 αs τs).length),
          ((D.lookup T).fieldTypes 0 αs τs)[k].WellFormed D Δ :=
        TypeDecl.fieldTypes_wellFormed hD hw
      exact Compat.symm (Compat.consAdt (τf := (D.lookup T).fieldTypes 0 αs τs)
        rfl rfl (ihadt.2 hw).symm hn rfl hlenυ.symm (fun k hk =>
          ((ihf k (by omega)).2 (hτf k (by omega))).symm))
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant =>
      intro _ _ _ _ ih
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case invariant => intro _ _ _ _ _ ih _; exact ih
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fMutBorrowEndable => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial

/-- **Subtyping preserves well-formedness.** -/
theorem Subtype.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : Subtype D Δ Γ v₀ v₁) :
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

/-- Subtyping implies compatibility.  Only the *source* needs to be well formed:
    subtyping preserves well-formedness. -/
theorem Subtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormed D Δ) : Compat D v₀ v₁ :=
  (h.wellFormed_compat hD).2 h₀

/-- `Subtype.toCompat` read from the *target*. -/
theorem Subtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormed D Δ) : Compat D v₀ v₁ :=
  (h.wellFormed_compat hD).2 ((h.wellFormed_compat hD).1.mpr h₁)

/-- Every subtyping derivation is also a shared-subtyping derivation: on every
    shape, the shared judgement has the same or weaker premises. The two rules
    that have no exact shared counterpart are still covered:
    `Subtype-SharedLoan-Dead-Left` maps to `SharedSubtype-SharedLoan-Left`,
    which drops the deadness premise, and `Subtype-MutableLoan-Same` maps to
    `SharedSubtype-MutableLoan-Right` after weakening the context with
    `SharedSubtype.kill_mono`. -/
theorem Subtype.toShared {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormed D Δ) :
    SharedSubtype D Δ Γ v₀ v₁ := by
  have h₁ : v₁.WellFormed D Δ := (h.wellFormed_iff hD).mp h₀
  refine Subtype.rec
    (motive_1 := fun Γ v₀ v₁ _ =>
      v₀.WellFormed D Δ → v₁.WellFormed D Δ → SharedSubtype D Δ Γ v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ =>
      τ.WellFormed D Δ → τ'.WellFormed D Δ → SharedSubtypeV D Δ Γ p τ τ')
    (motive_3 := fun _ _ _ _ => True)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h h₀ h₁
  case refl => intros; rename_i heq _ _; exact .refl heq
  case mutBorrow =>
      intros; rename_i he0 he1 hle hp _ _ ihc hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutBorrow_iff] at hw₀ hw₁
      exact .mutBorrow rfl rfl hle
        ((hp.toCompat hD hw₁.2.1).symm) (ihc hw₀.2.2 hw₁.2.2)
  case shrBorrow =>
      intros; rename_i he0 he1 hle hss _ _
      exact .shrBorrow he0 he1 hle hss
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutLoan_iff] at hw₀ hw₁
      exact .mutLoan rfl rfl hle (ih hw₀ hw₁)
  case shrLoan =>
      intros; rename_i he0 he1 _ _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.shrLoan_iff] at hw₀ hw₁
      exact .shrLoan rfl rfl (ih hw₀ hw₁)
  case box =>
      intros; rename_i he0 he1 _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.box_iff] at hw₀ hw₁
      exact .box rfl rfl (ih hw₀ hw₁)
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.tuple_iff] at hw₀ hw₁
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (hw₀ _ (List.getElem_mem hi))
          (hw₁ _ (List.getElem_mem (by omega))))
  case bot =>
      intros; rename_i he0 he1 _ hcompat _ _ _
      exact .bot he0 he1 hcompat.symm
  case mutBorrowDeadRight =>
      intros; rename_i he1 hdead _ _ hc _ _ _
      exact .mutBorrowDeadRight he1 hdead hc
  case shrBorrowDeadRight =>
      intros; rename_i he1 hdead _ hc _ _ _
      exact .shrBorrowDeadRight he1 hdead hc
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutLoan_iff] at hw₀
      exact .mutLoanDeadLeft rfl rfl hdead (ih hw₀ hw₁)
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 _ _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.shrLoan_iff] at hw₀
      exact .shrLoanLeft rfl rfl (ih hw₀ hw₁)
  case mutLoanRight =>
      intros; rename_i he0 he1 _ _ ih _ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutLoan_iff] at hw₁
      exact .mutLoanRight rfl rfl (ih hw₀ hw₁)
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.mutLoan_iff] at hw₁
      exact .mutLoanRight rfl rfl (SharedSubtype.kill_mono _ (ih hw₀ hw₁))
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.shrLoan_iff] at hw₁
      exact .shrLoanRight rfl rfl (ih hw₀ hw₁)
  case adt =>
      intros
      rename_i he0 he1 hlenα hlft hlenτ _ ih hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.adt_iff] at hw₀ hw₁
      exact .adt rfl rfl hlenα hlft hlenτ
        (fun j hj => ih j hj (hw₀.2 _ (List.getElem_mem hj))
          (hw₁.2 _ (List.getElem_mem (by omega))))
  case cons =>
      intros; rename_i he0 he1 _ hlenυ _ ihadt ihυ hw₀ hw₁
      subst he0; subst he1
      rw [Value.WellFormed.cons_iff] at hw₀ hw₁
      exact .cons rfl rfl (ihadt hw₀.1 hw₁.1) hlenυ
        (fun k hk => ihυ k hk (hw₀.2.2 _ (List.getElem_mem hk))
          (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case consAdt =>
      intros; rename_i he0 he1 _ hn hfields hlenυ _ ihadt ihυ hw₀ hw₁
      subst he0; subst he1; subst hfields
      rw [Value.WellFormed.cons_iff] at hw₀
      exact .consAdt rfl rfl (ihadt hw₀.1 hw₁) hn rfl hlenυ
        (fun k hk => ihυ k hk (hw₀.2.2 _ (List.getElem_mem hk))
          (TypeDecl.fieldTypes_wellFormed hD hw₁ k (by omega)))
  case adtStruct =>
      intros
      rename_i he0 he1 hone _ hfields hlenυ _ ihadt ihυ hw₀ hw₁
      subst he0; subst he1; subst hfields
      rw [Value.WellFormed.cons_iff] at hw₁
      exact .adtStruct rfl rfl hone (ihadt hw₀ hw₁.1) rfl hlenυ
        (fun k hk => ihυ k hk
          (TypeDecl.fieldTypes_wellFormed hD hw₀ k hk)
          (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case covariant => intros; rename_i _ ih hw₀ hw₁; exact .covariant (ih hw₀ hw₁)
  case contravariant =>
      intros; rename_i _ ih hw₀ hw₁; exact .contravariant (ih hw₁ hw₀)
  case invariant =>
      intros; rename_i _ _ ih ih' hw₀ hw₁
      exact .invariant (ih hw₀ hw₁) (ih' hw₁ hw₀)
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fMutBorrowEndable => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial

theorem SubtypeV.toShared {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') (h₀ : τ.WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p τ τ' := by
  have h₁ : τ'.WellFormed D Δ := (h.wellFormed_iff hD).mp h₀
  cases h with
  | covariant h => exact .covariant (h.toShared hD h₀)
  | contravariant h => exact .contravariant (h.toShared hD h₁)
  | invariant h h' =>
      exact .invariant (h.toShared hD h₀) (h'.toShared hD h₁)

/-- Subtyping implies shared subtyping, read from the *target*. -/
theorem Subtype.toShared_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormed D Δ) :
    SharedSubtype D Δ Γ v₀ v₁ :=
  h.toShared hD ((h.wellFormed_iff hD).mpr h₁)

/-! ## The head constructor of a declared type, and what instantiation does to it

`Value.shape` (`BC/Proofs/Subtyping.lean`) deliberately **erases** loans and `⊥`:
`mut_loan α τ`, `shr_loan α τ` and `⊥ τ` all carry `τ`'s shape, because `Compat`
cannot see them.  The transitivity construction needs the opposite reading.  A
`Gen.subst` block over a declared type `σ` has, as its two endpoints, `σ`
instantiated at the two argument lists; and the local-rewrite layer
(`Step/Loans.lean`) keys its rows on whether the endpoint shared by an adjacent
pair is a *loan* or a *borrow*.  So what is needed is one tag per `Value`
constructor, loans and `⊥` included, with no recursion — a strictly coarser and
strictly more constructor-faithful reading than `Value.shape`. -/

/-- **The head constructor of a value**, one tag per `Value` constructor.

    ⚠ Deliberately **not** `Value.shape`, which erases `mut_loan`, `shr_loan`
    and `⊥` down to the value underneath.  Keeping those three apart is the
    whole point of this tag. -/
inductive Value.HeadTag where
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | box
  | adt | cons | bot
  deriving DecidableEq

/-- The head constructor of a value (see `Value.HeadTag`). -/
def Value.headTag : Value → Value.HeadTag
  | .lit _ => .lit
  | .var _ => .var
  | .tuple _ => .tuple
  | .mutBorrow _ _ _ => .mutBorrow
  | .shrBorrow _ _ => .shrBorrow
  | .mutLoan _ _ => .mutLoan
  | .shrLoan _ _ => .shrLoan
  | .box _ => .box
  | .adt _ _ _ => .adt
  | .cons _ _ _ _ _ => .cons
  | .bot _ => .bot

/-- **Instantiating a declared type preserves its head constructor** — unless the
    declared type *is* a type variable, the one arm of `Value.substDecl` that
    replaces a value outright instead of rebuilding it with the same head.

    This is what bounds where a `Gen.subst` block can sit in a chain.  The
    block's two endpoints are `σ` instantiated at the two argument lists, so both
    present `σ`'s own head; and when `σ` is a variable the block carries no
    structure of its own and normalisation replaces it by the corresponding
    type-argument premise. -/
theorem Value.headTag_substDecl (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs : List Value) :
    ∀ σ : Value, σ.headTag = .var ∨ (σ.substDecl T_d αs τs).headTag = σ.headTag
  | .lit _ => Or.inr (by simp only [Value.substDecl, Value.headTag])
  | .var _ => Or.inl rfl
  | .tuple _ => Or.inr (by simp only [Value.substDecl, Value.headTag])
  | .mutBorrow _ _ _ => Or.inr (by simp only [Value.substDecl, Value.headTag])
  | .shrBorrow _ _ => Or.inr (by simp only [Value.substDecl, Value.headTag])
  | .mutLoan _ _ => Or.inr (by simp only [Value.substDecl, Value.headTag])
  | .shrLoan _ _ => Or.inr (by simp only [Value.substDecl, Value.headTag])
  | .box _ => Or.inr (by simp only [Value.substDecl, Value.headTag])
  | .adt _ _ _ => Or.inr (by simp only [Value.substDecl, Value.headTag])
  | .cons _ _ _ _ _ => Or.inr (by simp only [Value.substDecl, Value.headTag])
  | .bot _ => Or.inr (by simp only [Value.substDecl, Value.headTag])

/-- **The inversion a consumer actually uses.**  If an instantiated declared type
    presents a head other than a type variable's, then the declared type itself
    presents either that head or a type variable.  Reading a `Gen.subst` block's
    endpoint therefore identifies the block's declared type up to one extra,
    normalisable case. -/
theorem Value.headTag_of_substDecl_eq {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value} {σ : Value}
    {tag : Value.HeadTag} (h : (σ.substDecl T_d αs τs).headTag = tag) :
    σ.headTag = .var ∨ σ.headTag = tag := by
  rcases Value.headTag_substDecl T_d αs τs σ with hvar | heq
  · exact Or.inl hvar
  · exact Or.inr (heq ▸ h)

end BorrowCheck.BC
