module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrows

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.endHardShrBorrows_eq_map
    (Γ : BC.LftCtx) (vs : List Value) :
    Values.endHardShrBorrows Γ vs =
      vs.map (Value.endHardShrBorrows Γ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp [Values.endHardShrBorrows, ih]

@[simp] theorem Value.childAt_endHardShrBorrows
    (Γ : BC.LftCtx) (v : Value) (e : PathElem) :
    (v.endHardShrBorrows Γ).childAt e =
      Option.map (Value.endHardShrBorrows Γ) (v.childAt e) := by
  cases v with
  | resBorrow | cyclicResBorrow => rfl
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  | lit => rfl
  | fnPtr =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  | ifThenElse =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  | var =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i | ifThenElse => rfl
  | tuple vs =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | ifThenElse => rfl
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
      | ifThenElse => rfl
      | field i =>
          simp [Value.endHardShrBorrows, Value.childAt,
            Values.endHardShrBorrows_eq_map, List.getElem?_map]
  | variants T n? τs vs V =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | ifThenElse => rfl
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
      | field i | ifThenElse => rfl
  | cyclicMutLoan => rfl
  | cyclicMutBorrow =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i | ifThenElse => rfl
  | pinnedMutBorrow =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i | ifThenElse => rfl
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
      cases inner with
      | none => rfl
      | some inner =>
          cases e with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field i | ifThenElse => rfl
  | virtualMutLoan =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i | ifThenElse => rfl
  | fakeMutLoan =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i | ifThenElse => rfl
  | shrLoan =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i | ifThenElse => rfl
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases! hmem : ¬ BC.LftLive Γ α₀
      · simp [Value.endHardShrBorrows, Value.childAt, hmem]
      · simp [Value.endHardShrBorrows, Value.childAt, hmem]
  | deadShrBorrow α τ₀ τ inner =>
      cases inner with
      | none => rfl
      | some inner =>
          cases e with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field i | ifThenElse => rfl
  | box =>
      cases e with
      | var => rfl
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | cycle => rfl
      | field i | ifThenElse => rfl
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
          | field i | ifThenElse => rfl

private theorem Read.endHardShrBorrows
    {Γ : BC.LftCtx} {v r : Value}
    {Q : PathElems}
    (hread : Read v Q r) :
    Read (v.endHardShrBorrows Γ) Q
      (r.endHardShrBorrows Γ) := by
  induction hread with
  | ifThenElse hs hp hi ih =>
      subst hs
      exact .ifThenElse rfl hp ih
  | resLoan hs hp hi ih =>
      subst hs
      exact .resLoan rfl hp ih
  | activatedResLoan hs hp hi ih =>
      subst hs
      exact .activatedResLoan rfl hp ih
  | activatedResBorrow hs hp hi ih =>
      subst hs
      exact .activatedResBorrow rfl hp ih
  | cyclicResLoan hs hp hi ih =>
      subst hs
      exact .cyclicResLoan rfl hp ih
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
  | pinnedMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact .pinnedMutBorrow rfl hQ ih
  | cyclicMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact .cyclicMutBorrow rfl hQ ih
  | virtualMutLoan hsource hQ hinner ih =>
      subst hsource
      exact .virtualMutLoan rfl hQ ih
  | fakeMutLoan hsource hQ hinner ih =>
      subst hsource
      exact .fakeMutLoan rfl hQ ih
  | bot hsource hQ hinner ih =>
      subst hsource
      exact .bot rfl hQ ih
  | deadMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact .deadMutBorrow rfl hQ ih
  | deadShrBorrow hsource hQ hinner ih =>
      subst hsource
      exact .deadShrBorrow rfl hQ ih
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
  | fieldVariants hsource hlookup hQ hinner ih =>
      subst hsource
      apply Read.fieldVariants rfl
      · rw [Values.endHardShrBorrows_eq_map,
          List.getElem?_map, hlookup]
        rfl
      · exact hQ
      · exact ih

private theorem Read.endHardShrBorrows_inv
    (Γ : BC.LftCtx) :
    ∀ {v r' : Value} {Q : PathElems},
      Read (v.endHardShrBorrows Γ) Q r' →
      ∃ r, Read v Q r ∧ r' = r.endHardShrBorrows Γ := by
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
    {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    EnvRead (Ω.endHardShrBorrows Γ) π
      (v.endHardShrBorrows Γ) := by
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
    {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {v' : Value}
    (hread : EnvRead (Ω.endHardShrBorrows Γ) π v') :
    ∃ v, EnvRead Ω π v ∧
      v' = v.endHardShrBorrows Γ := by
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
        Read.endHardShrBorrows_inv Γ hinner
      exact ⟨r, EnvRead.base (by
        unfold Env.lookup
        rw [hp]
        rfl) hsource, hr⟩

end BorrowCheck.LLBCA

end
