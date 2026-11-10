module

public import BorrowCheck.BC.Proofs.ReplaceBot

@[expose] public section

namespace BorrowCheck.BC

/-! # The snapshot of a mutable loan against the target type (proof lemma)

`reports/bc3-hcs-design-v17.md` Revision 18, §R18.2, lemma `killStep_loan_snapshot_le`. A
kill-step `σ ≤ τ` whose source reads a mutable loan `mutLoan β y` at a structural path `P` (box
contents, tuple components, constructor fields, mutable-borrow currents), along which the target
is structural too, compares the loan with the target's node at `P` (`SubtypeTF.structAt_le`).
That comparison is inverted without `Subtype-Trans` (`SubtypeTF.mutLoan_left_cases`): the target
node is `⊥` (the "`⊥` above" case), or the loan is dead and its snapshot `y` is below the node, or
the node is a mutable loan whose snapshot is above `y`, or the node is a loan or reserved
wrapper of the target compared with the loan itself (Subtype-MutableLoan-Right / RightForget,
Subtype-SharedLoan-Right, the reserved right rules). No BC rule is changed. -/

/-- `StructAt` is functional. -/
theorem Value.StructAt.det {τ u u' : Value} {P : PathElems} (h : Value.StructAt τ P u)
    (h' : Value.StructAt τ P u') : u = u' := by
  induction h generalizing u' with
  | nil => cases h'; rfl
  | box _ ih =>
      cases h' with
      | box h₁ => exact ih h₁
  | tuple hget _ ih =>
      cases h' with
      | tuple hget' h₁ =>
          rw [hget] at hget'
          cases hget'
          exact ih h₁
  | cons hget _ ih =>
      cases h' with
      | cons hget' h₁ =>
          rw [hget] at hget'
          cases hget'
          exact ih h₁
  | mutBorrow _ ih =>
      cases h' with
      | mutBorrow h₁ => exact ih h₁

/-- **Structural descent of a trans-free subtyping**: along a path structural on both sides, the
    nodes are compared (at a smaller shared-loan index, past mutable-borrow currents). -/
theorem SubtypeTF.structAt_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ P a}, Value.StructAt σ P a → ∀ {Α : LftSet} {τ t : Value},
      SubtypeTF D Δ Γ Α σ τ → Value.StructAt τ P t → ∃ Α', SubtypeTF D Δ Γ Α' a t := by
  intro σ P a hσ
  induction hσ with
  | nil =>
      intro Α τ t h hτ
      cases hτ
      exact ⟨Α, h⟩
  | @box σ₀ a P hσ₀ ih =>
      intro Α τ t h hτ
      cases hτ with
      | @box τ₀ _ _ hτ₀ =>
          cases h with
          | refl he =>
              cases he
              exact ⟨Α, .refl (hσ₀.det hτ₀)⟩
          | box h0 h1 hc =>
              cases h0
              cases h1
              exact ih hc hτ₀
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @tuple σs i σ₀ a P hget hσ₀ ih =>
      intro Α τ t h hτ
      cases hτ with
      | @tuple τs _ τ₀ _ _ hget' hτ₀ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'
              cases hget'
              exact ⟨Α, .refl (hσ₀.det hτ₀)⟩
          | tuple h0 h1 hlen hall =>
              cases h0
              cases h1
              obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
              obtain ⟨hi', e₁⟩ := List.getElem?_eq_some_iff.mp hget'
              have hc := hall i hi
              rw [e₀] at hc
              simp only [e₁] at hc
              exact ih hc hτ₀
          | _ => simp only [reduceCtorEq] at *
      | cons =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ a P hget hσ₀ ih =>
      intro Α τ t h hτ
      cases hτ with
      | tuple =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
      | @cons _ _ τs' υs' _ υ' _ _ hget' hτ₀ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'
              cases hget'
              exact ⟨Α, .refl (hσ₀.det hτ₀)⟩
          | cons h0 h1 _ _ hlen hall =>
              cases h0
              cases h1
              obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
              obtain ⟨hk', e₁⟩ := List.getElem?_eq_some_iff.mp hget'
              have hc := hall k hk
              rw [e₀] at hc
              simp only [e₁] at hc
              exact ih hc hτ₀
          | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c a P hσ₀ ih =>
      intro Α τ t h hτ
      cases hτ with
      | box =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
      | @mutBorrow β τ'_p τ'_c _ _ hτ₀ =>
          cases h with
          | refl he =>
              cases he
              exact ⟨Α, .refl (hσ₀.det hτ₀)⟩
          | mutBorrow h0 h1 _ _ hc _ =>
              cases h0
              cases h1
              exact ih hc hτ₀
          | _ => simp only [reduceCtorEq] at *

/-- **Trans-free inversion at a mutable loan of the source.** -/
theorem SubtypeTF.mutLoan_left_cases {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β : Option Lifetime} {y t : Value} (h : SubtypeTF D Δ Γ Α (.mutLoan β y) t) :
    (∃ τ_b, t = .bot τ_b) ∨
    (LftDead Γ β ∧ SubtypeTF D Δ Γ Α y t) ∨
    (∃ (β' : Option Lifetime), ∃ y', t = .mutLoan β' y' ∧ LftLe Γ β β' ∧ SubtypeTF D Δ Γ Α y y') ∨
    (∃ (α : Option Lifetime), ∃ t', t = .mutLoan α t' ∧
      (SubtypeTF D Δ Γ Α (.mutLoan β y) t' ∨ SubtypeTF D Δ (Γ.kill α) Α (.mutLoan β y) t')) ∨
    (∃ (α : Option Lifetime), ∃ t', t = .shrLoan α t' ∧ SubtypeTF D Δ Γ (insert α Α) (.mutLoan β y) t') ∨
    (∃ (α : Option Lifetime), ∃ τ_p τ_c, ∃ (β' : Option Lifetime), ∃ τ_f, t = .resLoan α τ_p τ_c β' τ_f ∧
      SubtypeTF D Δ Γ Α (.mutLoan β y) (.mutLoan β' τ_f)) ∨
    (∃ (α : Option Lifetime), ∃ τ_p, ∃ (β' : Option Lifetime), ∃ τ_f, t = .resBorrow α τ_p β' τ_f ∧
      SubtypeTF D Δ Γ Α (.mutLoan β y) (.mutBorrow β' τ_f τ_p)) := by
  cases h with
  | refl he =>
      subst he
      exact .inr (.inr (.inl ⟨β, y, rfl, .refl rfl, .refl rfl⟩))
  | mutLoan h0 h1 hle hc =>
      injection h0 with e₁ e₂
      rw [LftVar.monadLift_inj] at e₁
      subst e₁ e₂
      exact .inr (.inr (.inl ⟨_, _, h1, hle, hc⟩))
  | bot _ h1 =>
      exact .inl ⟨_, h1⟩
  | mutLoanDeadLeft h0 h1 hd hc =>
      injection h0 with e₁ e₂
      rw [LftVar.monadLift_inj] at e₁
      subst e₁ e₂ h1
      exact .inr (.inl ⟨hd, hc⟩)
  | mutLoanRightForget h0 h1 hc =>
      cases h0
      exact .inr (.inr (.inr (.inl ⟨_, _, h1, .inr hc⟩)))
  | mutLoanRight h0 h1 hc =>
      cases h0
      exact .inr (.inr (.inr (.inl ⟨_, _, h1, .inl hc⟩)))
  | shrLoanRight h0 h1 hc =>
      cases h0
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, h1, hc⟩))))
  | resLoanRight h1 _ _ _ hc =>
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, h1, hc⟩)))))
  | resBorrowRight h1 hc =>
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, h1, hc⟩)))))
  | _ => simp only [reduceCtorEq] at *

/-- **`killStep_loan_snapshot_le`** (design v17 R18.2): a kill-step `σ ≤ τ` (well-formed source)
    whose source reads a mutable loan `mutLoan β y` at a path `P` structural on both sides
    compares the loan with the target's node `t` at `P`, inverted as in
    `SubtypeTF.mutLoan_left_cases`: `t` is `⊥`, or `β` is dead and `y ≤ t`, or `t` is a mutable
    loan `mutLoan β' y'` with `β ≤ β'` and `y ≤ y'`, or `t` is a loan or reserved wrapper of the
    target (the comparison continues with the loan below it). -/
theorem killStep_loan_snapshot_le {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {σ τ t y : Value} {P : PathElems} {β : Option Lifetime}
    (hwf : σ.WellFormed D Δ) (h : Subtype D Δ Γ Α σ τ)
    (hσ : Value.StructAt σ P (.mutLoan β y)) (hτ : Value.StructAt τ P t) :
    ∃ Α',
      (∃ τ_b, t = .bot τ_b) ∨
      (LftDead Γ β ∧ SubtypeTF D Δ Γ Α' y t) ∨
      (∃ (β' : Option Lifetime), ∃ y', t = .mutLoan β' y' ∧ LftLe Γ β β' ∧ SubtypeTF D Δ Γ Α' y y') ∨
      (∃ (α : Option Lifetime), ∃ t', t = .mutLoan α t' ∧
        (SubtypeTF D Δ Γ Α' (.mutLoan β y) t' ∨ SubtypeTF D Δ (Γ.kill α) Α' (.mutLoan β y) t')) ∨
      (∃ (α : Option Lifetime), ∃ t', t = .shrLoan α t' ∧ SubtypeTF D Δ Γ (insert α Α') (.mutLoan β y) t') ∨
      (∃ (α : Option Lifetime), ∃ τ_p τ_c, ∃ (β' : Option Lifetime), ∃ τ_f, t = .resLoan α τ_p τ_c β' τ_f ∧
        SubtypeTF D Δ Γ Α' (.mutLoan β y) (.mutLoan β' τ_f)) ∨
      (∃ (α : Option Lifetime), ∃ τ_p, ∃ (β' : Option Lifetime), ∃ τ_f, t = .resBorrow α τ_p β' τ_f ∧
        SubtypeTF D Δ Γ Α' (.mutLoan β y) (.mutBorrow β' τ_f τ_p)) := by
  obtain ⟨Α', hl⟩ := SubtypeTF.structAt_le hσ (h.toTransFree hD hwf) hτ
  exact ⟨Α', hl.mutLoan_left_cases⟩

end BorrowCheck.BC

end
