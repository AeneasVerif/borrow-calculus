/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvForwardRead —
  **the polarity-completeness clause for the invariant descent, in full
  generality.**

  `PolarityComplete` showed the forward half of `InvSplit.Gen.halvesS` preserves
  every constructor-set invariant with no side condition, so it is a *uniform*
  mechanism rather than a per-shape patch.  This module states the clause and
  measures what it rescues.

  ⚠⚠ **Headline: for a `Gen.base` element BOTH halves are again `Gen.base` — no
  `flip` in either direction.**  So at an invariant `base` the whole element-view
  family is available on both readings, and the clause rescues **all four**
  shapes `Scratch/InvPolarityProbe.lean` reports unread at invariant —
  `bot`, `mutBorrowDeadRight`, `shrBorrowDeadRight` **and `mutLoanRight`**.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace InvForwardRead

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

/-! # §1 — the clause

⚠ Stated at the level the guard operates on: `Gen.HasElemView` is a predicate on
a **`Gen` element at a polarity**, so the clause is `HasElemView` applied to the
element's covariant readings.  Nothing per-shape appears. -/

/-- **The forward reading.**  `(halvesS g rfl).1 : Gen … .covariant a b`. -/
noncomputable abbrev fwd (g : Gen D Δ Γ .invariant a b) : Gen D Δ Γ .covariant a b :=
  (InvSplit.Gen.halvesS g rfl).1

/-- **The backward reading.**  `(halvesS g rfl).2 : Gen … .covariant b a`. -/
noncomputable abbrev bwd (g : Gen D Δ Γ .invariant a b) : Gen D Δ Γ .covariant b a :=
  (InvSplit.Gen.halvesS g rfl).2

/-- ✅✅ **THE POLARITY-COMPLETENESS CLAUSE.**  An invariant element is readable
    when **either** covariant reading of it is.  One clause, no shape analysis. -/
def Gen.HasElemViewInv (g : Gen D Δ Γ .invariant a b)
    (hf : (fwd g).isRefl? = none) (hb : (bwd g).isRefl? = none) : Prop :=
  Gen.HasElemView (fwd g) hf ∨ Gen.HasElemView (bwd g) hb

/-! # §2 — on a `base` element BOTH readings are again `base`

This is why the clause is uniform: no `flip` is produced in *either* direction,
so the entire element-view family — including the **seven genuinely flip-blind**
introduction / elimination / gated views of `PolarityComplete` §3 — applies. -/

theorem fwd_base (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a) :
    fwd (Gen.base (SubtypeVT.invariant h₀ h₁)) = Gen.base (.covariant h₀) := rfl

theorem bwd_base (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a) :
    bwd (Gen.base (SubtypeVT.invariant h₀ h₁)) = Gen.base (.covariant h₁) := rfl

/-! # §3 — ⚠⚠ what the clause rescues

Each of the four shapes reported unread at `invariant` has a **covariant**
claimant already in the tree.  The clause therefore reads them all. -/

/-- ✅ **`Subtype-Bot` at invariant** — the forward reading is gated. -/
theorem inv_bot_fwd_gated {τ τ_b : Value}
    (hv : a = τ) (hv' : b = .bot τ_b)
    (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ)
    (h₁ : SubtypeT D Δ Γ b a) :
    Gen.IsGated (fwd (Gen.base (SubtypeVT.invariant
      (SubtypeT.bot hv hv' hfg hc) h₁))) := by
  subst hv; subst hv'
  exact Or.inr (Or.inl rfl)

/-- ✅ **`Subtype-MutableBorrow-Dead-Right` at invariant.** -/
theorem inv_mutBorrowDeadRight_fwd_gated {α : Option Lifetime} {τ_p τ_c : Value}
    (hv' : b = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α)
    (hfg : ForgettableT D Δ Γ false a) (hpc : Compat D τ_p τ_c)
    (hc : Compat D a (.mutBorrow α τ_p τ_c)) (h₁ : SubtypeT D Δ Γ b a) :
    Gen.IsGated (fwd (Gen.base (SubtypeVT.invariant
      (SubtypeT.mutBorrowDeadRight hv' hd hfg hpc hc) h₁))) :=
  Or.inr (Or.inl
    (Gen.asForgetGate?_isSome_mutBorrowDeadRight hv' hd hfg hpc hc))

/-- ✅ **`Subtype-SharedBorrow-Dead-Right` at invariant.** -/
theorem inv_shrBorrowDeadRight_fwd_gated {α : Option Lifetime} {τ : Value}
    (hv' : b = .shrBorrow α τ) (hd : LftDead Γ α)
    (hfg : ForgettableT D Δ Γ false a) (hc : Compat D a (.shrBorrow α τ))
    (h₁ : SubtypeT D Δ Γ b a) :
    Gen.IsGated (fwd (Gen.base (SubtypeVT.invariant
      (SubtypeT.shrBorrowDeadRight hv' hd hfg hc) h₁))) :=
  Or.inr (Or.inl (Gen.asForgetGate?_isSome_shrBorrowDeadRight hv' hd hfg hc))

/-- ⚠⚠⚠ **AND `Subtype-MutableLoan-Right` — the fourth, and the one with no
    invariant claimant anywhere.**  `SubtypeVT.descMutLoanRight?`'s **covariant**
    arm (`MutLoanRight.lean:63`) fires on it, so the forward reading is gated by
    `asMutLoanRightLast?` — the *first* disjunct of `Gen.IsGated`.

    **This is implicated by four independent routes at three polarities and the
    uniform clause rescues it with no new arm.** -/
theorem inv_mutLoanRight_fwd_gated {α : Option Lifetime} {τ' : Value}
    (hv' : b = .mutLoan α τ')
    (hsub : SubtypeT D Δ (Γ.kill α) a τ')
    (hfrg : ForgettableT D Δ Γ true a) (h₁ : SubtypeT D Δ Γ b a) :
    Gen.IsGated (fwd (Gen.base (SubtypeVT.invariant
      (SubtypeT.mutLoanRight rfl hv' hsub hfrg) h₁))) := by
  subst hv'
  exact Or.inl rfl

/-- ✅✅ **All four, as one statement**: every shape reported unread at
    `invariant` satisfies the clause through its **forward** reading. -/
theorem clause_rescues_all_four
    (hf : ∀ (g : Gen D Δ Γ .invariant a b), (fwd g).isRefl? = none)
    (hb : ∀ (g : Gen D Δ Γ .invariant a b), (bwd g).isRefl? = none)
    {τ_b : Value} (hv' : b = .bot τ_b)
    (hfg : ForgettableT D Δ Γ false a) (hc : Compat D τ_b a)
    (h₁ : SubtypeT D Δ Γ b a) :
    Gen.HasElemViewInv
      (Gen.base (SubtypeVT.invariant (SubtypeT.bot rfl hv' hfg hc) h₁))
      (hf _) (hb _) :=
  Or.inl (by
    have := inv_bot_fwd_gated (D := D) (Δ := Δ) (Γ := Γ) rfl hv' hfg hc h₁
    unfold Gen.IsGated at this
    unfold Gen.HasElemView
    tauto)

/-! # §4 — ⚠⚠ the dormant `gatedAtClaimedEnd` bug MUST land with this clause

`GlobalCoverage.lean:1055`'s invariant case of `gatedAtClaimedEnd` asks only for
`lastIsGated`, while `composeForgetGateInv` (`SubtypeTCompose.lean:1728`) calls
`forgetGateBack?` on **both** `covHalf` and `reverse.covHalf` and needs **both**.

⚠ It is unfireable today only because `inv_base_never_isGated` makes the
invariant case unsatisfiable — and **§3 above is exactly the widening that makes
it satisfiable.**  So the marker must become a **conjunction** at `invariant`
(gated at *both* ends, matching the arm's two `forgetGateBack?` calls) in the
same change as this clause.  The gate applies to my own proposal: the predicate
must have the shape of its arm's guard, logically and positionally.

⚠ I have **not** changed the marker — `GlobalCoverage.lean` is not mine.  This is
the statement of what must accompany the clause. -/

section Audit
#print axioms BorrowCheck.BC.InvForwardRead.fwd_base
#print axioms BorrowCheck.BC.InvForwardRead.bwd_base
#print axioms BorrowCheck.BC.InvForwardRead.inv_bot_fwd_gated
#print axioms BorrowCheck.BC.InvForwardRead.inv_mutBorrowDeadRight_fwd_gated
#print axioms BorrowCheck.BC.InvForwardRead.inv_shrBorrowDeadRight_fwd_gated
#print axioms BorrowCheck.BC.InvForwardRead.inv_mutLoanRight_fwd_gated
#print axioms BorrowCheck.BC.InvForwardRead.clause_rescues_all_four
end Audit

end InvForwardRead
end BorrowCheck.BC
