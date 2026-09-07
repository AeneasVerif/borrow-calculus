module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrows

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.endHardShrBorrows_eq_map
    (Alpha : Finset Lifetime) (vs : List Value) :
    Values.endHardShrBorrows Alpha vs =
      vs.map (Value.endHardShrBorrows Alpha) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp [Values.endHardShrBorrows, ih]

@[simp] theorem Value.childAt_endHardShrBorrows
    (Alpha : Finset Lifetime) (v : Value) (e : PathElem) :
    (v.endHardShrBorrows Alpha).childAt e =
      Option.map (Value.endHardShrBorrows Alpha) (v.childAt e) := by
  cases v with
  | lit => rfl
  | var =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i => rfl
  | tuple vs =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i =>
          simp [Value.endHardShrBorrows, Value.childAt,
            Values.endHardShrBorrows_eq_map, List.getElem?_map]
  | adt T n? cns αs τs vs =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i =>
          simp [Value.endHardShrBorrows, Value.childAt,
            Values.endHardShrBorrows_eq_map, List.getElem?_map]
  | mutLoan => rfl
  | mutBorrow =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i => rfl
  | cyclicMutLoan => rfl
  | cyclicMutBorrow =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i => rfl
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none => rfl
      | some inner =>
          cases e with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field i => rfl
  | virtualMutLoan =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i => rfl
  | fakeMutLoan =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i => rfl
  | shrLoan =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i => rfl
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      by_cases hmem : α₀ ∈ Alpha
      · simp [Value.endHardShrBorrows, Value.childAt, hmem]
      · simp [Value.endHardShrBorrows, Value.childAt, hmem]
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => rfl
      | some inner =>
          cases e with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field i => rfl
  | box =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i => rfl
  | bot inner τ =>
      cases inner with
      | none => rfl
      | some inner =>
          cases e with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field i => rfl

private theorem Read.endHardShrBorrows
    {Alpha : Finset Lifetime} {v r : Value}
    {Q : PathElems}
    (hread : Read v Q r) :
    Read (v.endHardShrBorrows Alpha) Q
      (r.endHardShrBorrows Alpha) := by
  induction hread with
  | base hQ hr =>
      subst hr
      exact .base hQ rfl
  | var hsource hQ hinner ih =>
      subst hsource
      exact .var rfl hQ ih
  | derefBox hsource hQ hinner ih =>
      subst hsource
      exact .derefBox rfl hQ ih
  | derefMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact .derefMutBorrow rfl hQ ih
  | deadMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact .deadMutBorrow rfl hQ ih
  | cyclicMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact .cyclicMutBorrow rfl hQ ih
  | deadShrBorrow hsource hQ hinner ih =>
      subst hsource
      exact .deadShrBorrow rfl hQ ih
  | virtualMutLoan hsource hQ hinner ih =>
      subst hsource
      exact .virtualMutLoan rfl hQ ih
  | fakeMutLoan hsource hQ hinner ih =>
      subst hsource
      exact .fakeMutLoan rfl hQ ih
  | bot hsource hQ hinner ih =>
      subst hsource
      exact .bot rfl hQ ih
  | shrLoan hsource hQ hinner ih =>
      subst hsource
      exact .shrLoan rfl hQ ih
  | fieldTuple hsource hlookup hQ hinner ih =>
      subst hsource
      apply Read.fieldTuple rfl
      · rw [Values.endHardShrBorrows_eq_map,
          List.getElem?_map, hlookup]
        rfl
      · exact hQ
      · exact ih

  | fieldAdt hsource hlookup hQ hinner ih =>
      subst hsource
      apply Read.fieldAdt rfl
      · rw [Values.endHardShrBorrows_eq_map,
          List.getElem?_map, hlookup]
        rfl
      · exact hQ
      · exact ih

private theorem Read.endHardShrBorrows_inv
    (Alpha : Finset Lifetime) :
    ∀ {v r' : Value} {Q : PathElems},
      Read (v.endHardShrBorrows Alpha) Q r' →
      ∃ r, Read v Q r ∧ r' = r.endHardShrBorrows Alpha := by
  intro v r' Q hread
  induction Q generalizing v r' with
  | nil =>
      have hr := Read.det hread (.base rfl rfl)
      exact ⟨v, .base rfl rfl, hr⟩
  | cons e Q ih =>
      rw [Read.cons_iff] at hread
      obtain ⟨child', hchild', hinner'⟩ := hread
      rw [Value.childAt_endHardShrBorrows] at hchild'
      obtain ⟨child, hchild, htarget⟩ :=
        Option.map_eq_some_iff.mp hchild'
      subst child'
      obtain ⟨r, hinner, hr⟩ := ih hinner'
      exact ⟨r, Read.cons_iff.mpr ⟨child, hchild, hinner⟩, hr⟩

theorem EnvRead.endHardShrBorrows
    {Alpha : Finset Lifetime} {Ω : Env}
    {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    EnvRead (Ω.endHardShrBorrows Alpha) π
      (v.endHardShrBorrows Alpha) := by
  cases hread with
  | @base root hlook hinner =>
      unfold Env.lookup at hlook
      obtain ⟨p, hp, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      change p.2 = root at hvalue
      subst root
      refine .base ?_ hinner.endHardShrBorrows
      unfold Env.lookup
      rw [Env.bindings_endHardShrBorrows, List.getElem?_map, hp]
      rfl

theorem EnvRead.endHardShrBorrows_inv
    {Alpha : Finset Lifetime} {Ω : Env}
    {π : Path} {v' : Value}
    (hread : EnvRead (Ω.endHardShrBorrows Alpha) π v') :
    ∃ v, EnvRead Ω π v ∧
      v' = v.endHardShrBorrows Alpha := by
  cases hread with
  | base hlook hinner =>
      unfold Env.lookup at hlook
      rw [Env.bindings_endHardShrBorrows, List.getElem?_map] at hlook
      simp only [Option.map_map] at hlook
      obtain ⟨p, hp, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      simp only [Function.comp_apply] at hvalue
      rw [← hvalue] at hinner
      obtain ⟨r, hsource, hr⟩ :=
        Read.endHardShrBorrows_inv Alpha hinner
      exact ⟨r, EnvRead.base (by
        unfold Env.lookup
        rw [hp]
        rfl) hsource, hr⟩

end BorrowCheck.LLBCA

end
