module

public import BorrowCheck.LLBCA.Proofs.Typing.StructAlongDeadRight

/-!
# The anchor-visibility clause of the End exit's activated rewrites (round m100A)

`Env.CrossVisible_m100A` and its builders, moved here in round m137A from `ActCongAt.lean`
(deleted with the image clauses `Env.ActWrapCrossImg_m80I` / `Env.ActNormCrossImg_m96C` and the
congruence kit `Value.CongAt_m80I`, which had no reader left after design KEEP, round m133A).
The clause was recorded by `Env.ExitWrapStepAct` and `Env.ActNormStep` in an outer frame and read
by the residue row `crossGapTracked_m131A` (both deleted in round m213A; the producers now pass
it to `Env.WalkViolator.actCrossKept_outer_m209C`). The two path lemmas
`Value.StructAlong.prefix_m86I` and `PathElems.toBCS_append_m86I` moved with it. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A prefix of a structural path is structural. -/
theorem Value.StructAlong.prefix_m86I :
    ∀ {P Q : PathElems} {v : Value}, v.StructAlong (P ++ Q) → v.StructAlong P
  | [], _, _, _ => trivial
  | e :: P, Q, v, hs => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              exact ⟨c, hc, Value.StructAlong.prefix_m86I hs'⟩
          | _ => exact (show False from hs).elim
      | box d =>
          cases e with
          | deref => exact Value.StructAlong.prefix_m86I (v := d) hs
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref => exact Value.StructAlong.prefix_m86I (v := d) hs
          | _ => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hs'⟩ := hs
                  exact ⟨c, hc, Value.StructAlong.prefix_m86I hs'⟩
              | _ => exact (show False from hs).elim
          | false => simp [Value.StructAlong] at hs
      | _ => simp [Value.StructAlong] at hs

/-- The BC image of a path is taken element-wise (round m86I copy of
    `PathElems.toBCS_append_ck`, which is not importable here). -/
theorem PathElems.toBCS_append_m86I :
    ∀ (P R : PathElems), PathElems.toBCS (P ++ R) = PathElems.toBCS P ++ PathElems.toBCS R
  | [], _ => rfl
  | e :: P, R => by
      cases e with
      | field i => simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m86I P R]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m86I P R]

/-- Proof-only (round m100A, plan R3a of `reports/bc3-wC-m96.md`): **the clause an activated
    rewrite (WRAP or NORM) records in an outer frame about its anchor**: if a mutable borrow of the
    content `c` is crossed by the rewritten path `P`, the activated anchor is read at a BC-visible
    path `Q` of the binding (`root.VisibleAlong Q`). Every crossing producer of the End-exit walk
    has the visibility (`hvis` in `ExitLive.lean`); ACT-TU⁺ (`Env.TrackedActUnimaged_m96C`, deleted
    in round m133A) read only visible anchors; from round m133A to round m213A the residue row
    `crossGapTracked_m131A` (deleted) took it as a hypothesis. -/
def Env.CrossVisible_m100A (root : Value) (Q : PathElems) (c : Value) (P : PathElems) : Prop :=
  (∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), P = P₁ ++ .deref :: P₂ ∧ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) →
    root.VisibleAlong Q

/-- The visibility clause from a visible anchor. -/
theorem Env.CrossVisible_m100A.of_visible {root : Value} {Q : PathElems} {c : Value}
    {P : PathElems} (h : root.VisibleAlong Q) : Env.CrossVisible_m100A root Q c P :=
  fun _ => h

/-- The visibility clause when no mutable borrow is crossed below a fake loan. -/
theorem Env.CrossVisible_m100A.of_noCross {root : Value} {Q : PathElems} {γ : Option Lifetime}
    {v : Value} {R : PathElems}
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.CrossVisible_m100A root Q (.fakeMutLoan γ v) (.loan :: R) := by
  rintro ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, hP, hr⟩
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      exact absurd hr₁ (hnc P₁ (.deref :: P₂) hR (by simp) ℓ α₀ α τ_p_0 τ_p w)

/-- The visibility clause when no mutable borrow type is crossed above the end of a structural
    path below a fake loan (the WRAP of the topmost crossed borrow). -/
theorem Env.CrossVisible_m100A.of_noCrossBC {root : Value} {Q : PathElems} {γ : Option Lifetime}
    {v : Value} {R : PathElems} (hR : v.StructAlong R)
    (hmin : ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, PathElems.toBCS R = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt v.toBC Q₁' (.mutBorrow b p c) → False) :
    Env.CrossVisible_m100A root Q (.fakeMutLoan γ v) (.loan :: R) := by
  rintro ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, hP, hr⟩
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e R₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR₁⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      subst hR₁
      have hst := Read.structAt_toBC hr₁ (Value.StructAlong.prefix_m86I hR)
      simp only [Value.toBC] at hst
      exact (hmin _ (PathElems.toBCS P₂) _ _ _
        (by rw [PathElems.toBCS_append_m86I]; rfl) hst).elim

/-- The visibility clause from either: a visible anchor, or no crossing below a fake loan (the
    producers' `hvx`). -/
theorem Env.CrossVisible_m100A.of_or {root : Value} {Q : PathElems} {γ : Option Lifetime}
    {v : Value} {R : PathElems}
    (h : root.VisibleAlong Q ∨ ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.CrossVisible_m100A root Q (.fakeMutLoan γ v) (.loan :: R) := by
  rcases h with h | h
  · exact .of_visible h
  · exact .of_noCross h

/-- The visibility clause holds when the rewritten path is empty (nothing is crossed). -/
theorem Env.CrossVisible_m100A.of_nil {root : Value} {Q : PathElems} {c : Value} :
    Env.CrossVisible_m100A root Q c [] := by
  rintro ⟨P₁, P₂, -, -, -, -, -, -, hP, -⟩
  cases P₁ with
  | nil => cases hP
  | cons _ _ => cases hP

end BorrowCheck.LLBCA

end
