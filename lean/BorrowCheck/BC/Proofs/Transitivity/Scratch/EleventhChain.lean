/-
  Scratch.EleventhChain — is `[mutLoan, mutLoanRight]` at contravariant
  `Reachable ∧ Fresh`?

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited (`Step/Loans.lean` untouched — its owner is mid-flight).

  The eleventh §B chain.  `SectionBAdjudication` showed disjunct 14 declines it
  and `Gen.HasElemView` had no reader; step 1 has since wired
  `asMutLoanRightFirst?` in, which fixed the element layer but left a **dispatch**
  gap: no arm reads a contravariant gate at the TAIL.

  This module settles whether that gap is reachable at all — by BUILDING the
  derivation, as `PromiseReach.entry_promise_reachable` was built.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.PromiseReach

namespace BorrowCheck.BC
namespace EleventhChain

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## 1. The two promise premises, at the shape §B reports

`Subtype-MutableBorrow`'s promise premise is an **arbitrary** `SubtypeT`
(`SubtypeT.lean:38-45`), and `GenChain.asMutBorrow?` presents it as
`SubtypeVT.contravariant hp` (`Step/Loans.lean:1188`).  So the promise chain's
element rules are free — which is what lets the §B shape be produced. -/

section Build
variable {x y z : Value} {α β : Option Lifetime}

/-- The promise premise that becomes element **0** of the promise chain: a
    `Subtype-MutableLoan` comparison. -/
noncomputable abbrev pLoan (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z) :
    SubtypeT D Δ Γ (.mutLoan α y) (.mutLoan β z) :=
  SubtypeT.mutLoan rfl rfl hle hinL

/-- The promise premise that becomes element **1**: a
    `Subtype-MutableLoan-Right` gate — the TAIL gate. -/
noncomputable abbrev pGate (hinR : SubtypeT D Δ (Γ.kill α) x y)
    (hfR : ForgettableT D Δ Γ true x) :
    SubtypeT D Δ Γ x (.mutLoan α y) :=
  SubtypeT.mutLoanRight rfl rfl hinR hfR

/-- ⚠ **The target: the eleventh chain itself**, `[mutLoan, mutLoanRight]` at
    `contravariant`, both elements `base`. -/
noncomputable abbrev target (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z)
    (hinR : SubtypeT D Δ (Γ.kill α) x y) (hfR : ForgettableT D Δ Γ true x) :
    GenChain D Δ Γ .contravariant (.mutLoan β z) x :=
  GenChain.cons
    (Gen.base (SubtypeVT.contravariant (pLoan (Γ := Γ) hle hinL)))
    (GenChain.single (Gen.base (SubtypeVT.contravariant (pGate (Γ := Γ) hinR hfR))))

/-- The covariant two-`mutBorrow` parent whose promise child is `target`. -/
noncomputable abbrev parent
    {τc τc' τc'' : Value} {a₀ a₁ a₂ : Option Lifetime}
    (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z)
    (hinR : SubtypeT D Δ (Γ.kill α) x y) (hfR : ForgettableT D Δ Γ true x)
    (hg₀ : LftGe Γ a₀ a₁) (hc₀ : SubtypeT D Δ Γ τc τc')
    (hg₁ : LftGe Γ a₁ a₂) (hc₁ : SubtypeT D Δ Γ τc' τc'') :
    GenChain D Δ Γ .covariant
      (.mutBorrow a₀ (.mutLoan β z) τc) (.mutBorrow a₂ x τc'') :=
  GenChain.cons
    (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutBorrow (v₀ := .mutBorrow a₀ (.mutLoan β z) τc)
        (v₁ := .mutBorrow a₁ (.mutLoan α y) τc')
        rfl rfl hg₀ (pLoan (Γ := Γ) hle hinL) hc₀)))
    (GenChain.single (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutBorrow (v₀ := .mutBorrow a₁ (.mutLoan α y) τc')
        (v₁ := .mutBorrow a₂ x τc'')
        rfl rfl hg₁ (pGate (Γ := Γ) hinR hfR) hc₁))))

/-- ✅ **The view fires on the parent**, by `rfl`. -/
theorem parent_asMutBorrow_isSome
    {τc τc' τc'' : Value} {a₀ a₁ a₂ : Option Lifetime}
    (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z)
    (hinR : SubtypeT D Δ (Γ.kill α) x y) (hfR : ForgettableT D Δ Γ true x)
    (hg₀ : LftGe Γ a₀ a₁) (hc₀ : SubtypeT D Δ Γ τc τc')
    (hg₁ : LftGe Γ a₁ a₂) (hc₁ : SubtypeT D Δ Γ τc' τc'') :
    ((parent (Γ := Γ) hle hinL hinR hfR hg₀ hc₀ hg₁ hc₁).asMutBorrow?).isSome
      = true := rfl

/-- ✅✅ **THE ANSWER TO ITEM 1: the eleventh chain IS `Reachable`.**
    Built, not argued: `Reachable.entry` on the parent, then
    `Reachable.mutBorrowPromise`, and the promise projection **is** `target`
    definitionally. -/
theorem target_reachable
    {τc τc' τc'' : Value} {a₀ a₁ a₂ : Option Lifetime}
    (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z)
    (hinR : SubtypeT D Δ (Γ.kill α) x y) (hfR : ForgettableT D Δ Γ true x)
    (hg₀ : LftGe Γ a₀ a₁) (hc₀ : SubtypeT D Δ Γ τc τc')
    (hg₁ : LftGe Γ a₁ a₂) (hc₁ : SubtypeT D Δ Γ τc' τc'') :
    (target (Γ := Γ) hle hinL hinR hfR).Reachable :=
  GenChain.Reachable.mutBorrowPromise
    (parent (Γ := Γ) hle hinL hinR hfR hg₀ hc₀ hg₁ hc₁) (.entry _ _) _ rfl

/-- ✅ **…and it is `Fresh` whenever the parent is.**  `Fresh` descends to the
    promise child (`PromiseReach.promise_fresh`). -/
theorem target_fresh
    {τc τc' τc'' : Value} {a₀ a₁ a₂ : Option Lifetime}
    (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z)
    (hinR : SubtypeT D Δ (Γ.kill α) x y) (hfR : ForgettableT D Δ Γ true x)
    (hg₀ : LftGe Γ a₀ a₁) (hc₀ : SubtypeT D Δ Γ τc τc')
    (hg₁ : LftGe Γ a₁ a₂) (hc₁ : SubtypeT D Δ Γ τc' τc'')
    (hf : (parent (Γ := Γ) hle hinL hinR hfR hg₀ hc₀ hg₁ hc₁).Fresh) :
    (target (Γ := Γ) hle hinL hinR hfR).Fresh :=
  PromiseReach.promise_fresh _ hf _ rfl

end Build

end EleventhChain
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.EleventhChain.parent_asMutBorrow_isSome
#print axioms BorrowCheck.BC.EleventhChain.target_reachable
#print axioms BorrowCheck.BC.EleventhChain.target_fresh
end Audit
