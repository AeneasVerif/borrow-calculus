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

/-- The lifetime-argument lookup commutes with a renaming, provided the lifetime
    is declared and the argument list has at least the declared arity. -/
theorem TypeDecl.lftArg_substLifetimes {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {σ : Lifetime → Lifetime} {α : Lifetime}
    (hbound : α ∈ T_d.boundLifetimes)
    (hlen : T_d.lifetimes.length ≤ αs.length) :
    (T_d.lftArg αs α).map σ =
      T_d.lftArg (αs.map (Option.map σ)) α := by
  obtain ⟨i, hidx, hi⟩ := TypeDecl.findIdx?_of_mem_boundLifetimes hbound
  have hiαs : i < αs.length := lt_of_lt_of_le hi hlen
  simp only [TypeDecl.lftArg, hidx]
  rw [List.getElem?_eq_getElem hiαs,
    List.getElem?_eq_getElem (by simpa using hiαs)]
  simp only [Option.getD_some, List.getElem_map]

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

    The hypotheses are exactly what a well-formed declaration context supplies
    for a declared field type: every lifetime of `τ` is bound by `T_d`
    (`TypeDecl.Consistent`), and the lifetime arguments have at least the
    declared arity (from the well-formedness of the instantiated value). -/
theorem Value.substDecl_substLifetimes {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value} {σ : Lifetime → Lifetime}
    (hlen : T_d.lifetimes.length ≤ αs.length) :
    ∀ τ : Value, τ.allLifetimes ⊆ T_d.boundLifetimes →
      (τ.substDecl T_d αs τs).substLifetimes σ =
        τ.substDecl T_d (αs.map (Option.map σ))
          (τs.map (Value.substLifetimes σ)) := by
  have hopt : ∀ {a : Option Lifetime},
      (∀ α ∈ a.toList.toFinset, α ∈ T_d.boundLifetimes) →
      (a.bind (T_d.lftArg αs)).map σ =
        a.bind (T_d.lftArg (αs.map (Option.map σ))) := by
    intro a ha
    cases a with
    | none => rfl
    | some α =>
        exact TypeDecl.lftArg_substLifetimes (ha α (by simp)) hlen
  have hmap : ∀ vs : List Value,
      (∀ v ∈ vs, v.allLifetimes ⊆ T_d.boundLifetimes) →
      (∀ v ∈ vs, (v.substDecl T_d αs τs).substLifetimes σ =
        v.substDecl T_d (αs.map (Option.map σ))
          (τs.map (Value.substLifetimes σ))) →
      (vs.map (Value.substDecl T_d αs τs)).map (Value.substLifetimes σ) =
        vs.map (Value.substDecl T_d (αs.map (Option.map σ))
          (τs.map (Value.substLifetimes σ))) := by
    intro vs _ ih
    simp only [List.map_map]
    exact List.map_congr_left (fun v hv => ih v hv)
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cBox ?cAdt ?cCons ?cBot
  case cLit => intro _ _; simp only [Value.substDecl, Value.substLifetimes]
  case cVar =>
      intro a _
      simpa only [Value.substDecl] using
        TypeDecl.tyArg_substLifetimes (T_d := T_d) (τs := τs) (σ := σ) (a := a)
  case cTuple =>
      intro vs ih hsub
      simp only [Value.substDecl, Value.substLifetimes, Value.allLifetimes] at *
      exact congrArg Value.tuple (hmap vs
        (fun v hv => fun α hα => hsub (Values.mem_foldl_allLifetimes hv hα))
        (fun v hv => ih v hv (fun α hα =>
          hsub (Values.mem_foldl_allLifetimes hv hα))))
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc hsub
      simp only [Value.allLifetimes, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, Value.substLifetimes]
      rw [hopt (fun α hα => hsub.1.1 hα), ihp hsub.1.2, ihc hsub.2]
  case cShrBorrow =>
      intro a τ ih hsub
      simp only [Value.allLifetimes, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, Value.substLifetimes]
      rw [hopt (fun α hα => hsub.1 hα), ih hsub.2]
  case cMutLoan =>
      intro a τ ih hsub
      simp only [Value.allLifetimes, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, Value.substLifetimes]
      rw [hopt (fun α hα => hsub.1 hα), ih hsub.2]
  case cShrLoan =>
      intro a τ ih hsub
      simp only [Value.allLifetimes, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, Value.substLifetimes]
      rw [hopt (fun α hα => hsub.1 hα), ih hsub.2]
  case cBox =>
      intro τ ih hsub
      simp only [Value.allLifetimes] at hsub
      simp only [Value.substDecl, Value.substLifetimes]
      rw [ih hsub]
  case cAdt =>
      intro T as vs ih hsub
      simp only [Value.allLifetimes, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, Value.substLifetimes, Value.adt.injEq,
        true_and]
      constructor
      · simp only [List.map_map]
        apply List.map_congr_left
        intro a ha
        exact hopt (fun α hα => hsub.1 (by
          simp only [List.mem_toFinset, List.mem_flatMap]
          simp only [Option.mem_toList, List.mem_toFinset] at hα
          exact ⟨a, ha, by simpa using hα⟩))
      · exact hmap vs
          (fun v hv => fun α hα => hsub.2 (Values.mem_foldl_allLifetimes hv hα))
          (fun v hv => ih v hv (fun α hα =>
            hsub.2 (Values.mem_foldl_allLifetimes hv hα)))
  case cCons =>
      intro T n as vs υs ihτ ihυ hsub
      simp only [Value.allLifetimes, Finset.union_subset_iff] at hsub
      simp only [Value.substDecl, Value.substLifetimes, Value.cons.injEq,
        true_and]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_map]
        apply List.map_congr_left
        intro a ha
        exact hopt (fun α hα => hsub.1.1 (by
          simp only [List.mem_toFinset, List.mem_flatMap]
          simp only [Option.mem_toList, List.mem_toFinset] at hα
          exact ⟨a, ha, by simpa using hα⟩))
      · exact hmap vs
          (fun v hv => fun α hα =>
            hsub.1.2 (Values.mem_foldl_allLifetimes hv hα))
          (fun v hv => ihτ v hv (fun α hα =>
            hsub.1.2 (Values.mem_foldl_allLifetimes hv hα)))
      · exact hmap υs
          (fun v hv => fun α hα => hsub.2 (Values.mem_foldl_allLifetimes hv hα))
          (fun v hv => ihυ v hv (fun α hα =>
            hsub.2 (Values.mem_foldl_allLifetimes hv hα)))
  case cBot =>
      intro τ ih hsub
      simp only [Value.allLifetimes] at hsub
      simp only [Value.substDecl, Value.substLifetimes]
      rw [ih hsub]

/-- The instantiated field types of a constructor commute with a lifetime
    renaming, under the same hypotheses lifted to the declaration context. -/
theorem TypeDecl.fieldTypes_substLifetimes {D : DeclCtx} {T_d : TypeDecl}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs τf : List Value}
    {σ : Lifetime → Lifetime}
    (hD : D.WellFormed) (hlookup : D.lookup T = some T_d)
    (hlen : T_d.lifetimes.length ≤ αs.length)
    (h : T_d.fieldTypes n αs τs = some τf) :
    T_d.fieldTypes n (αs.map (Option.map σ))
        (τs.map (Value.substLifetimes σ)) =
      some (τf.map (Value.substLifetimes σ)) := by
  simp only [TypeDecl.fieldTypes, Option.map_eq_some_iff] at h ⊢
  obtain ⟨C, hC, hfields⟩ := h
  refine ⟨C, hC, ?_⟩
  subst hfields
  simp only [List.map_map]
  refine (List.map_congr_left ?_).symm
  intro τ hτ
  simp only [Function.comp_apply]
  -- `TypeDecl.Consistent` (from `𝒟.WellFormed`) bounds the lifetimes of every
  -- declared field type by the declaration's own binders
  have hconsistent := (hD T T_d hlookup).1
  have hbound : τ.allLifetimes ⊆ T_d.boundLifetimes :=
    (hconsistent.1 C (by
      simpa only [TypeDecl.ctor] using List.mem_of_getElem? hC) τ hτ).1
  exact Value.substDecl_substLifetimes (τs := τs) hlen τ hbound

end BorrowCheck.BC
