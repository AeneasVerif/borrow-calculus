module

public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

/-! Counterexample for the function-pointer case of
`BC.Value.EndLifetimes.relatedRec` (StrongEnd/Transport.lean): its
`Value.LCv []` premise cannot be dropped.

`Value.WellFormedRec` alone does not inspect the constraints of a function
pointer. The type `τ` below carries the constraint
`'⟨0,1⟩ ≤ ∅`, whose bound lifetime is out of range for a binder of arity 1:
`Value.WellFormedRec` accepts it, `Value.LC []` (and `Value.LCv []`) rejects it.
`End-Bottom` gives `τ` two distinct endings `τ₀`, `τ₁`. They are not syntactically
equal, so `Subtype-Refl` does not relate them, and `Subtype-FnPtr` needs the
opened constraint `'⟨0,1⟩ ≤ ∅` to hold in some extended context — which no
context derives (`not_le_of_bound`). -/

namespace BorrowCheck.BC

/-- The out-of-range constraint: index 1 of a binder of arity 1. -/
abbrev relatedRecCex.C : List LftVarConstraint :=
  [⟨some (.bound ⟨0, 1⟩), none⟩]

/-- The function pointer `fn<'0> where '⟨0,1⟩ ≤ ∅ (⊥(&∅ u32)) → u32`. -/
abbrev relatedRecCex.τ : Value :=
  .fnPtr 1 relatedRecCex.C [.bot (.shrBorrow none (.lit .u32))] (.lit .u32)

/-- The ending keeping the bottom annotation. -/
noncomputable abbrev relatedRecCex.τ₀ (Ξ : LftCtx) : Value :=
  .fnPtr 1 (endConstraints Ξ relatedRecCex.C) [.bot (.shrBorrow none (.lit .u32))]
    (.lit .u32)

/-- The ending re-annotating the bottom with `&a u32`. -/
noncomputable abbrev relatedRecCex.τ₁ (Ξ : LftCtx) (a : Lifetime) : Value :=
  .fnPtr 1 (endConstraints Ξ relatedRecCex.C)
    [.bot (.shrBorrow (some (.free a)) (.lit .u32))] (.lit .u32)

example (D : DeclCtx) (Δ : TyVarCtx) : relatedRecCex.τ.WellFormedRec D Δ := by
  simp [Value.WellFormedRec.fnPtr_iff]

example (D : DeclCtx) (Ξ : LftCtx) :
    relatedRecCex.τ.EndLifetimes D Ξ (relatedRecCex.τ₀ Ξ) :=
  .fnPtr rfl rfl rfl
    (fun k hk => by
      match k, hk with
      | 0, _ => exact .bot rfl rfl (.refl rfl))
    (.lit rfl rfl)

example (D : DeclCtx) (Ξ : LftCtx) (a : Lifetime) :
    relatedRecCex.τ.EndLifetimes D Ξ (relatedRecCex.τ₁ Ξ a) :=
  .fnPtr rfl rfl rfl
    (fun k hk => by
      match k, hk with
      | 0, _ => exact .bot rfl rfl (.shrBorrow rfl rfl (.refl rfl)))
    (.lit rfl rfl)

example (Ξ : LftCtx) (a : Lifetime) : relatedRecCex.τ₀ Ξ ≠ relatedRecCex.τ₁ Ξ a := by
  simp

/-- The ended constraint list still contains the out-of-range constraint. -/
example (Ξ : LftCtx) : endConstraints Ξ relatedRecCex.C = relatedRecCex.C := by
  have hnd : ¬ LftDead Ξ (some (.bound ⟨0, 1⟩)) := fun h => by cases h
  simp [endConstraints, hnd, LftDead.empty]

/-- Opening with any `β⃗` of length 1 leaves the constraint unchanged. -/
example (βs : List Lifetime) (hlen : βs.length = 1) :
    LftVarConstraint.openBody (βs.map some) relatedRecCex.C = relatedRecCex.C := by
  match βs, hlen with
  | [β], _ =>
      simp [LftVarConstraint.openBody, LftVarConstraint.openLft, LftVar.openLft]

/-- No context derives `'b ≤ β?` for a bound `'b` and `β? ≠ 'b`. -/
theorem relatedRecCex.not_le_of_bound {Γ : LftCtx} {α β : Option LftVar}
    (h : LftLe Γ α β) : ∀ b, α = some (.bound b) → β = α := by
  induction h with
  | refl heq => intro b _; exact heq.symm
  | assum _ => intro b hb; cases hb
  | trans _ _ ih₁ ih₂ =>
      intro b hb
      have h₁ := ih₁ b hb
      rw [ih₂ b (h₁.trans hb), h₁]
  | deadLe hd =>
      intro b hb
      subst hb
      cases hd

example (Γ : LftCtx) : ¬ LftLe Γ (some (.bound ⟨0, 1⟩)) none :=
  fun h => by cases relatedRecCex.not_le_of_bound h ⟨0, 1⟩ rfl

end BorrowCheck.BC
