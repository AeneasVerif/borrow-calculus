/-
  Scratch.ForgetTotalProbe — an outside reading of `Coverage.ForgetBackTotalOn`.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  `Coverage.ForgetBackTotalOn` (`Scratch/ForgetCoverage.lean:532`) is

      ∀ {Γ' ins' a' b'} (c : GenChain D Δ Γ' .covariant a' b')
        (hf : ForgettableT D Δ Γ' ins' b') (gc : FrozenGC D Δ),
        P c → (forgetBack c hf gc).isSome = true

  ⚠⚠ **`gc` is UNIVERSALLY QUANTIFIED.**  `FrozenGC` carries a budget
  `X : Nat × Nat × Nat` (`ForgetBack.lean:312-316`), and `forgetBack`'s
  mutable-borrow arm routes through `gc.splice?` (`:1386`, `:1399`), which
  declines unless `MLt (k.comp₁, k.decl, k.mass) gc.X`.

  This module machine-checks the three facts that make that a refutation route,
  independently of any domain `P`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetCoverage

namespace BorrowCheck.BC
namespace ForgetTotalProbe

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## 1. The zero budget is a real budget -/

/-- ✅ **Nothing is `MLt`-below `(0,0,0)`.**  `MLt` is lexicographic on three
    `Nat`s, so the zero triple is a bottom element. -/
theorem not_mlt_zero (t : Nat × Nat × Nat) : ¬ MLt t (0, 0, 0) := by
  simp only [MLt]
  omega

/-- ✅ **`ComposeRec D Δ (0,0,0)` is inhabited — vacuously.**  Its last argument
    is `MLt … (0,0,0)`, which is uninhabited, so the recursion exists and can
    never be called. -/
noncomputable def zeroRec : ComposeRec D Δ (0, 0, 0) :=
  fun _ _ _ _ _ hlt => absurd hlt (not_mlt_zero _)

/-- ✅ **Hence a `FrozenGC` with an exhausted budget exists.** -/
noncomputable def zeroGC : FrozenGC D Δ := ⟨(0, 0, 0), zeroRec⟩

@[simp] theorem zeroGC_X : (zeroGC (D := D) (Δ := Δ)).X = (0, 0, 0) := rfl

/-! ## 2. At that budget the splice ALWAYS declines -/

/-- ✅✅ **`FrozenGC.splice?` answers `none` at the zero budget, on every
    chain.**  Via the shipped `FrozenGC.splice?_eq_none`: its side condition is a
    conjunction whose last component is `MLt … gc.X`, and §1 refutes that. -/
theorem splice?_none_zeroGC {Γ' : LftCtx} {x y : Value}
    (k : GenChain D Δ Γ' .covariant x y) :
    (zeroGC (D := D) (Δ := Δ)).splice? k = none :=
  FrozenGC.splice?_eq_none _ k (fun h => not_mlt_zero _ h.2.2.2.2)

/-! ## 3. What this does and does not show

**[MC]** §1–§2: there is a `FrozenGC` on which the splice is *uniformly* `none`.

⚠ **This does not by itself refute `ForgetBackTotalOn P`.**  `forgetBack`
declines only if **every** arm declines, and the splice is one arm.  What §2
establishes is that the `gc` argument is **not** a harmless parameter: it is an
adversarial budget, and `ForgetBackTotalOn` asserts totality for *all* of them.

**To complete a refutation one needs a chain `c` and an `hf` such that**

1. `c` is in the domain `P` actually used —
   `fun {_ _ _} c => c.AllUses GenKinds.allBase` (`FrontWalk.lean:238`), and
2. every non-splice arm of `forgetBack` declines on `c`, so the splice is forced.

**[I]** (2) is the work, and it is the same shape as F1's "all fourteen arms
decline" result, which already exists for the §36.2 wall — so the machinery to
do it is present. I have not done it, and I do not claim the statement is false;
I claim the `gc` quantifier is a **live** refutation route that has not been
closed off. -/

end ForgetTotalProbe
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetTotalProbe.not_mlt_zero
#print axioms BorrowCheck.BC.ForgetTotalProbe.splice?_none_zeroGC
end Audit
