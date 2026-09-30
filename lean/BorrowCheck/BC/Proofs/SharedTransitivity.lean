/-
  BorrowCheck.BC.Proofs.SharedTransitivity — transitivity of *shared* subtyping.

  Shared subtyping has primitive transitivity. This module preserves the
  theorem interface and the variance-indexed composition package used by the
  full subtyping theory. Keeping it in its own module lets
  `BC.Proofs.SubtypeTransport` use it, which is what supplies the
  `Subtype-SharedBorrow` premise when both endpoints of a derivation move under
  an ADT header substitution.
-/
module

public import BorrowCheck.BC.Proofs.VarianceTransport

@[expose] public section

namespace BorrowCheck.BC

/-- The two `-Dead-Right` rules can follow *any* derivation: their only premises
    are a dead lifetime and a compatibility, and compatibility composes. -/
private theorem SharedSubtype.deadRight_comp {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {a b z : Value} (ha : a.WellFormed D Δ)
    (hbase : SharedSubtype D Δ Γ a b) (h : SharedSubtype D Δ Γ b z)
    (hz : (∃ α τ_p τ_c, z = .mutBorrow α τ_p τ_c ∧ LftDead Γ α) ∨
          (∃ α τ, z = .shrBorrow α τ ∧ LftDead Γ α)) :
    SharedSubtype D Δ Γ a z := by
  have hb : b.WellFormed D Δ := (hbase.wellFormed_iff hD).mp ha
  rcases hz with ⟨α, τ_p, τ_c, rfl, hdead⟩ | ⟨α, τ, rfl, hdead⟩
  · exact .mutBorrowDeadRight rfl hdead
      (Compat.trans (hbase.toCompat hD ha) (h.toCompat hD hb))
  · exact .shrBorrowDeadRight rfl hdead
      (Compat.trans (hbase.toCompat hD ha) (h.toCompat hD hb))

/-- The composition package carried at a variance-indexed premise by downstream
transitivity proofs.

Unlike a plain `SharedSubtypeV`, it records the four one-sided compositions
separately, each guarded by the polarity that makes it available. That is
exactly the shape of `SubstHdr`, which is what lets the `Adt ∘ Adt-Struct` case
build a header at the ambient context out of the induction hypotheses at the
rule's own type-argument premises. -/
def SharedSubtypeV.Comp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' b z → SharedSubtype D Δ Γ' a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w a → SharedSubtype D Δ Γ' w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' a z → SharedSubtype D Δ Γ' b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w b → SharedSubtype D Δ Γ' w a)

/-- Compose the package on the left of a variance-indexed partner. -/
private theorem SharedSubtypeV.Comp.compL {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SharedSubtypeV.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SharedSubtypeV D Δ Γ' q b c) : SharedSubtypeV D Δ Γ' q a c := by
  cases g with
  | covariant g => exact .covariant (h.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.2 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.1 Variance.le_invariant hΓ g)
        (h.2.2.2 Variance.le_invariant hΓ g')

/-- Compose the package on the right of a variance-indexed partner. -/
private theorem SharedSubtypeV.Comp.compR {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SharedSubtypeV.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SharedSubtypeV D Δ Γ' q c a) : SharedSubtypeV D Δ Γ' q c b := by
  cases g with
  | covariant g => exact .covariant (h.2.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.1 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.2.1 Variance.le_invariant hΓ g)
        (h.2.2.1 Variance.le_invariant hΓ g')

/-- Shared subtyping is transitive by its primitive rule. The existing WF
    hypotheses are retained in this interface and propagate WF to the target. -/
theorem SharedSubtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (hD : D.WellFormed) (hw₀ : v₀.WellFormed D Δ)
    (h₀ : SharedSubtype D Δ Γ v₀ v₁) (h₁ : SharedSubtype D Δ Γ v₁ v₂) :
    SharedSubtype D Δ Γ v₀ v₂ := by
  have result : SharedSubtype D Δ Γ v₀ v₂ ∧ v₂.WellFormed D Δ :=
    ⟨SharedSubtype.transRule h₀ h₁,
      (h₁.wellFormed_iff hD).mp ((h₀.wellFormed_iff hD).mp hw₀)⟩
  exact result.1

private theorem SharedSubtype.botTrans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ_b τ' : Value}
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (hleft : Subtype D Δ Γ Α τ (.bot τ_b))
    (hright : SharedSubtype D Δ Γ (.bot τ_b) τ') :
    SharedSubtype D Δ Γ τ τ' :=
  SharedSubtype.trans hD hw
    (.bot rfl rfl (hleft.toCompat hD hw).bot_right)
    hright

end BorrowCheck.BC

end
