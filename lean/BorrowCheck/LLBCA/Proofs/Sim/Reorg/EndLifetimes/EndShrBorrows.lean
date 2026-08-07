import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBackSharedWrite

namespace BorrowCheck.LLBCA

noncomputable def Value.endHardShrBorrows
    (Alpha : Finset Lifetime) : Value → Value
  | .lit lv => .lit lv
  | .pair left right =>
      .pair (left.endHardShrBorrows Alpha)
        (right.endHardShrBorrows Alpha)
  | .mutLoan ℓ α₀ α τ_f τs =>
      .mutLoan ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p current =>
      .mutBorrow ℓ α₀ α τ_p
        (current.endHardShrBorrows Alpha)
  | .deadMutBorrow α τ_p τ_c none =>
      .deadMutBorrow α τ_p τ_c none
  | .deadMutBorrow α τ_p τ_c (some inner) =>
      .deadMutBorrow α τ_p τ_c
        (some (inner.endHardShrBorrows Alpha))
  | .virtualMutLoan α₀ α inner τ_f τs =>
      .virtualMutLoan α₀ α
        (inner.endHardShrBorrows Alpha) τ_f τs
  | .fakeMutLoan α inner =>
      .fakeMutLoan α (inner.endHardShrBorrows Alpha)
  | .shrLoan ℓ α inner =>
      .shrLoan ℓ α (inner.endHardShrBorrows Alpha)
  | .shrBorrow ℓ P α₀ τ₀ α τ =>
      if α₀ ∈ Alpha
      then .deadShrBorrow none τ none
      else .shrBorrow ℓ P α₀ τ₀ α τ
  | .deadShrBorrow α τ none =>
      .deadShrBorrow α τ none
  | .deadShrBorrow α τ (some inner) =>
      .deadShrBorrow α τ
        (some (inner.endHardShrBorrows Alpha))
  | .box inner =>
      .box (inner.endHardShrBorrows Alpha)
  | .bot none τ => .bot none τ
  | .bot (some inner) τ =>
      .bot (some (inner.endHardShrBorrows Alpha)) τ

noncomputable def Env.endHardShrBorrows
    (Alpha : Finset Lifetime) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun p =>
    (p.1, p.2.endHardShrBorrows Alpha)⟩

def Value.NoHardShrBorrow
    (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .pair left right =>
      left.NoHardShrBorrow Alpha ∧ right.NoHardShrBorrow Alpha
  | .mutLoan .. => True
  | .mutBorrow _ _ _ _ current =>
      current.NoHardShrBorrow Alpha
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some inner) =>
      inner.NoHardShrBorrow Alpha
  | .virtualMutLoan _ _ inner _ _ =>
      inner.NoHardShrBorrow Alpha
  | .fakeMutLoan _ inner =>
      inner.NoHardShrBorrow Alpha
  | .shrLoan _ _ inner =>
      inner.NoHardShrBorrow Alpha
  | .shrBorrow _ _ α₀ _ _ _ => α₀ ∉ Alpha
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some inner) =>
      inner.NoHardShrBorrow Alpha
  | .box inner => inner.NoHardShrBorrow Alpha
  | .bot none _ => True
  | .bot (some inner) _ =>
      inner.NoHardShrBorrow Alpha

@[simp] theorem Value.endHardShrBorrows_noHardShr
    {Alpha : Finset Lifetime} :
    ∀ {v : Value},
      (v.endHardShrBorrows Alpha).NoHardShrBorrow Alpha := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit | mutLoan =>
        trivial
    | pair left right =>
        exact ⟨ih (sizeOf left) (by
            simp at hsize ⊢
            omega) rfl,
          ih (sizeOf right) (by
            simp at hsize ⊢
            omega) rfl⟩
    | mutBorrow ℓ α₀ α τ_p current =>
        exact ih (sizeOf current) (by
          simp at hsize ⊢
          omega) (v := current) rfl
    | deadMutBorrow α τ_p τ_c inner
    | deadShrBorrow α τ_p inner =>
        cases inner with
        | none => trivial
        | some inner =>
            exact ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) (v := inner) rfl
    | virtualMutLoan α₀ α inner τ_f τs
    | fakeMutLoan α inner
    | shrLoan _ α inner
    | box inner =>
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) rfl
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hmem : α₀ ∈ Alpha
        · simp [Value.endHardShrBorrows,
            Value.NoHardShrBorrow, hmem]
        · simp [Value.endHardShrBorrows,
            Value.NoHardShrBorrow, hmem]
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some inner =>
            exact ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) (v := inner) rfl

theorem Value.NoHardShrBorrow.read
    {Alpha : Finset Lifetime} {v r : Value}
    {Q : BC.PathElems}
    (h : v.NoHardShrBorrow Alpha)
    (hread : Read v Q r) :
    r.NoHardShrBorrow Alpha := by
  induction hread with
  | base hQ hr =>
      subst hr
      exact h
  | derefBox hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | derefMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | deadMutBorrow hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | deadShrBorrow hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | virtualMutLoan hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | fakeMutLoan hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | bot hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | shrLoan hsource hQ hinner ih =>
      subst hsource
      exact ih h
  | fieldFst hsource hQ hinner ih =>
      subst hsource
      exact ih h.1
  | fieldSnd hsource hQ hinner ih =>
      subst hsource
      exact ih h.2

theorem Env.endHardShrBorrows_noHardShr
    {Alpha : Finset Lifetime} {Ω : Env} :
    (Ω.endHardShrBorrows Alpha).NoHardShrBorrow Alpha := by
  intro π ℓ P α₀ τ₀ α τ hread
  cases hread with
  | @base root hlook hinner =>
      unfold Env.endHardShrBorrows Env.lookup at hlook
      rw [List.getElem?_map] at hlook
      simp only [Option.map_map] at hlook
      obtain ⟨p, hget, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      simp only [Function.comp_apply] at hvalue
      subst root
      have hrootNoHard :=
        Value.endHardShrBorrows_noHardShr
          (v := p.2) (Alpha := Alpha)
      exact hrootNoHard.read hinner

end BorrowCheck.LLBCA
