module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.NoHardShrBorrow

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
noncomputable def Value.endHardShrBorrows
    (Alpha : Finset Lifetime) : Value → Value
  | .lit lv => .lit lv
  | .var name v => .var name (v.endHardShrBorrows Alpha)
  | .tuple vs => .tuple (Values.endHardShrBorrows Alpha vs)
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p current =>
      .mutBorrow ℓ α₀ α τ_p
        (current.endHardShrBorrows Alpha)
  | .deadMutBorrow α τ_p τ_c none =>
      .deadMutBorrow α τ_p τ_c none
  | .deadMutBorrow α τ_p τ_c (some inner) =>
      .deadMutBorrow α τ_p τ_c
        (some (inner.endHardShrBorrows Alpha))
  | .cyclicMutLoan vis ℓ α τ_f τs =>
      .cyclicMutLoan vis ℓ α τ_f τs
  | .cyclicMutBorrow ℓ β τ_p τ_c current =>
      .cyclicMutBorrow ℓ β τ_p τ_c
        (current.endHardShrBorrows Alpha)
  | .virtualMutLoan α₀ α inner τ_f τs =>
      .virtualMutLoan α₀ α
        (inner.endHardShrBorrows Alpha) τ_f τs
  | .fakeMutLoan α inner =>
      .fakeMutLoan α (inner.endHardShrBorrows Alpha)
  | .shrLoan vis ℓ α inner =>
      .shrLoan vis ℓ α (inner.endHardShrBorrows Alpha)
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
  | .adt T n? cons αs τs vs =>
      .adt T n? cons αs τs
        (Values.endHardShrBorrows Alpha vs)
  | .bot none τ => .bot none τ
  | .bot (some inner) τ =>
      .bot (some (inner.endHardShrBorrows Alpha)) τ

noncomputable def Values.endHardShrBorrows
    (Alpha : Finset Lifetime) : List Value → List Value
  | [] => []
  | v :: vs =>
      v.endHardShrBorrows Alpha :: Values.endHardShrBorrows Alpha vs
end

noncomputable def Env.endHardShrBorrows
    (Alpha : Finset Lifetime) (Ω : Env) : Env :=
  ⟨Ω.elems.map fun e =>
    match e with
    | .binding b v => .binding b (v.endHardShrBorrows Alpha)
    | .frame => .frame⟩

@[simp] theorem Env.bindings_endHardShrBorrows
    (Alpha : Finset Lifetime) (Ω : Env) :
    (Ω.endHardShrBorrows Alpha).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.endHardShrBorrows Alpha)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.endHardShrBorrows] using ih
          | binding b v => simpa [Env.endHardShrBorrows] using ih

@[simp] theorem Env.outFrames_bindings_endHardShrBorrows
    (Alpha : Finset Lifetime) (Ω : Env) :
    (Ω.endHardShrBorrows Alpha).outFrames.bindings =
      Ω.outFrames.bindings.map (fun p => (p.1, p.2.endHardShrBorrows Alpha)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              simpa [Env.endHardShrBorrows, Env.outFrames] using
                Env.bindings_endHardShrBorrows Alpha ⟨rest⟩
          | binding b v => exact ih

@[simp] theorem Env.curFrame_bindings_endHardShrBorrows
    (Alpha : Finset Lifetime) (Ω : Env) :
    (Ω.endHardShrBorrows Alpha).curFrame.bindings =
      Ω.curFrame.bindings.map (fun p => (p.1, p.2.endHardShrBorrows Alpha)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => simpa [Env.endHardShrBorrows] using ih

mutual
def Value.NoHardShrBorrow
    (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .var _ v => v.NoHardShrBorrow Alpha
  | .tuple vs => Values.NoHardShrBorrow Alpha vs
  | .mutLoan .. => True
  | .mutBorrow _ _ _ _ current =>
      current.NoHardShrBorrow Alpha
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some inner) =>
      inner.NoHardShrBorrow Alpha
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow _ _ _ _ current =>
      current.NoHardShrBorrow Alpha
  | .virtualMutLoan _ _ inner _ _ =>
      inner.NoHardShrBorrow Alpha
  | .fakeMutLoan _ inner =>
      inner.NoHardShrBorrow Alpha
  | .shrLoan _ _ _ inner =>
      inner.NoHardShrBorrow Alpha
  | .shrBorrow _ _ α₀ _ _ _ => α₀ ∉ Alpha
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some inner) =>
      inner.NoHardShrBorrow Alpha
  | .box inner => inner.NoHardShrBorrow Alpha
  | .adt _ _ _ _ _ vs => Values.NoHardShrBorrow Alpha vs
  | .bot none _ => True
  | .bot (some inner) _ =>
      inner.NoHardShrBorrow Alpha

def Values.NoHardShrBorrow
    (Alpha : Finset Lifetime) : List Value → Prop
  | [] => True
  | v :: vs =>
      v.NoHardShrBorrow Alpha ∧ Values.NoHardShrBorrow Alpha vs
end

private theorem Values.NoHardShrBorrow.get {Alpha : Finset Lifetime}
    {vs : List Value} (h : Values.NoHardShrBorrow Alpha vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].NoHardShrBorrow Alpha := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

@[simp] theorem Value.endHardShrBorrows_noHardShr
    {Alpha : Finset Lifetime} :
    ∀ {v : Value},
      (v.endHardShrBorrows Alpha).NoHardShrBorrow Alpha := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit | mutLoan | cyclicMutLoan =>
        trivial
    | var name v =>
        exact ih (v := v) (sizeOf v) (by
          simp only [Value.var.sizeOf_spec] at hsize
          omega) rfl
    | tuple vs =>
        have hcomponents : ∀ w ∈ vs,
            (w.endHardShrBorrows Alpha).NoHardShrBorrow Alpha := by
          intro w hw
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw
          subst w
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) rfl
        have build : ∀ xs : List Value,
            (∀ w ∈ xs,
              (w.endHardShrBorrows Alpha).NoHardShrBorrow Alpha) →
            Values.NoHardShrBorrow Alpha
              (Values.endHardShrBorrows Alpha xs) := by
          intro xs hall
          induction xs with
          | nil => trivial
          | cons head tail ihList =>
              exact ⟨hall head (by simp),
                ihList (fun w hw => hall w (by simp [hw]))⟩
        exact build vs hcomponents
    | adt T n? cns αs τs vs =>
        have hcomponents : ∀ w ∈ vs,
            (w.endHardShrBorrows Alpha).NoHardShrBorrow Alpha := by
          intro w hw
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw
          subst w
          refine ih (sizeOf vs[i]) ?_ rfl
          have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.adt.sizeOf_spec] at hsize
          omega
        have build : ∀ xs : List Value,
            (∀ w ∈ xs,
              (w.endHardShrBorrows Alpha).NoHardShrBorrow Alpha) →
            Values.NoHardShrBorrow Alpha
              (Values.endHardShrBorrows Alpha xs) := by
          intro xs hall
          induction xs with
          | nil => trivial
          | cons head tail ihList =>
              exact ⟨hall head (by simp),
                ihList (fun w hw => hall w (by simp [hw]))⟩
        exact build vs hcomponents
    | mutBorrow ℓ α₀ α τ_p current
    | cyclicMutBorrow ℓ α τ_p τ_c current =>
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
    | shrLoan _ _ α inner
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

private theorem Value.NoHardShrBorrow.read
    {Alpha : Finset Lifetime} {v r : Value}
    {Q : PathElems}
    (h : v.NoHardShrBorrow Alpha)
    (hread : Read v Q r) :
    r.NoHardShrBorrow Alpha := by
  induction hread with
  | base hQ hr =>
      subst hr
      exact h
  | var hsource hQ hinner ih =>
      subst hsource
      exact ih h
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
  | cyclicMutBorrow hsource hQ hinner ih =>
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
  | fieldTuple hsource hlookup hQ hinner ih =>
      subst hsource
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      apply ih
      rw [← hget]
      exact Values.NoHardShrBorrow.get h _ hi

  | fieldAdt hsource hlookup hQ hinner ih =>
      subst hsource
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      apply ih
      rw [← hget]
      exact Values.NoHardShrBorrow.get h _ hi

theorem Env.endHardShrBorrows_noHardShr
    {Alpha : Finset Lifetime} {Ω : Env} :
    (Ω.endHardShrBorrows Alpha).NoHardShrBorrow Alpha := by
  intro π ℓ P α₀ τ₀ α τ hread
  cases hread with
  | @base root hlook hinner =>
      unfold Env.lookup at hlook
      rw [Env.bindings_endHardShrBorrows, List.getElem?_map] at hlook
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

end
