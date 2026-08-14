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
private theorem Values.mem_foldl_lifetimes_iff {α : Lifetime} {τs : List Value}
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

end BorrowCheck.BC
