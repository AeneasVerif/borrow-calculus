import BorrowCheck.BC.Proofs.Transitivity.Scratch.PartnerForgetRows
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack

/-! # ⛔⛔⛔ `ForgetBackFuel` IS **NOT** AN INDEPENDENT HOLE — it is COMPOSE-DEPENDENT through `FrozenGC`

I was tasked to **build `forgetBackFuel`**, on the ground that its cone is *"`composeFuel`-free,
0 of 14"* and therefore a **second, independent** hole.  ⛔ **Before writing an arm I opened the
only forget-back implementation in the tree, and the ground does not hold.**

## ⭐⭐⭐ THE FINDING, AT SOURCE

`ForgetBack.lean`, verbatim:

```lean
abbrev ComposeRec (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat) : Type :=
  ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
    (c' : GenChain D Δ Γ' p' a' b'), c'.Reachable → c'.Fresh → a'.WellFormed D Δ →
    b'.WellFormed D Δ → MLt (c'.comp₁, c'.decl, c'.mass) m →
    SubtypeVT D Δ Γ' p' a' b'

structure FrozenGC (D : DeclCtx) (Δ : TyVarCtx) : Type where
  X : Nat × Nat × Nat
  gcRec : ComposeRec D Δ X          -- ⛔⛔ THE COMPOSE RECURSION
```
and
```lean
noncomputable def forgetBackFuel (n₁ n₂ n₃ n₄ : Nat) … (c : GenChain …) (hf : ForgettableT …)
    (gc : FrozenGC D Δ) … : Option (ForgettableT D Δ Γ ins a)
```

⇒ ⭐⭐⭐ **Every forget-back site in the tree takes `gc : FrozenGC D Δ` as a PARAMETER, and a
`FrozenGC` IS a compose recursion.**  A census of `FrozenGC` mentions finds them all in
`ForgetBack.lean` and `ForgetBlock.lean`, and **every one is a parameter** — ⛔ **nothing supplies
one.**

## ⇒ THIS REFINES laneDemand'S MEASUREMENT RATHER THAN CONTRADICTING IT

⭐ *"0 of 14 `ForgetBackChain`-side constants reach `composeFuel`"* is **true**, and it is true for
**exactly the reason this lane's own 27 cases are `sorryAx`-free**: ⛔ **every constant takes the
recursion as a parameter.**  ⚠ That is **conditional cleanliness — doctrine 21** — and it has now
fired on the *recommendation* rather than on a leaf.

> ⛔⛔ **A dependency census over proof terms cannot see a dependency that is a PARAMETER.**
> ⭐ It measures what the constants *consume*, not what they must be *supplied with*.

## ⭐ AND THE HOLE IS ASYMMETRIC IN THE OTHER DIRECTION, NOT THIS ONE

§2 exhibits a `FrozenGC` — at budget `(0,0,0)`, where `MLt _ (0,0,0)` is unsatisfiable, so the
compose recursion is inhabited **vacuously**.  ⇒ ⭐ **a `FrozenGC` is free; a USABLE one is not.**
⛔ `FrozenGC.splice?` guards every `F → GC` splice on `MLt (k.comp₁, k.decl, k.mass) gc.X`, so at
budget `(0,0,0)` **every splice returns `none`** — which is precisely why `forgetBackFuel`'s result
type is `Option` and why `ForgetBackChain` (which demands the result **unconditionally**) is not
reachable from it.

⇒ ⭐⭐⭐ **To inhabit `ForgetBackFuel` you need a `ComposeRec D Δ X` at a budget large enough for the
splices, and the only producer of that in the tree is `ComposeRec.ofFuel ← composeFuel`** —
⛔ **banned, and `sorryAx`-tainted.**

## ⇒ THE ANSWER TO THE COMMISSION, IN ITS OWN THIRD FORM

> *"Report honestly which it is: ✅ an inhabitant · ⛔ a conditional one, with the condition named
> and its own inhabitation status · or ⛔ **the precise arm that cannot be written**, with its full
> binder list."*

⛔ **The third.**  The arm is the **`F → GC` splice**, and its full binder list is
`FrozenGC.splice?`'s guard:
```lean
    k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
      MLt (k.comp₁, k.decl, k.mass) gc.X
```
⭐ It is the `fmutBorrow` **sandwich** — `RootedForget.toChain`'s own docstring names it:
*"**`forgetBack` calling `compose`** — the `fmutBorrow` sandwich, which builds a chain and composes
it."*
⇒ ⭐⭐⭐ **That is `Forgettable-MutableBorrow`'s subtyping premise being composed** — i.e. **the
same three-leg composition** that killed the `Prop`-level route at `mutBorrow`
(`BundleGapShape.MutBorrowLeg`, `PartnerForgetStep.MutBorrowLegP`), **one language up.**

⛔ **`ForgetBackFuel` is therefore not a second, independent hole.  It is the same hole, reached
through `FrozenGC`.**
-/

namespace BorrowCheck.BC
namespace ForgetBackFuelDep

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — ⛔⛔ THE DEPENDENCY, AS A TYPE -/

/-- ⛔⛔ **Every `FrozenGC` IS a compose recursion.**  ⭐ Stated as a projection so the dependency
    is a **type**, not a reading of a structure declaration. -/
def composeRec_of_frozenGC (gc : FrozenGC D Δ) :
    Σ X : Nat × Nat × Nat, ComposeRec D Δ X :=
  ⟨gc.X, gc.gcRec⟩

/-! ## §2 — ⭐ A `FrozenGC` EXISTS, AND IT IS VACUOUS -/

/-- `MLt` is lexicographic on `Nat × Nat × Nat`, so nothing is below `(0,0,0)`. -/
theorem not_mlt_zero (m : Nat × Nat × Nat) : ¬ MLt m (0, 0, 0) := by
  intro h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (Nat.not_lt_zero _)
  · rcases h with h | ⟨_, h⟩
    · exact absurd h (Nat.not_lt_zero _)
    · exact absurd h (Nat.not_lt_zero _)

/-- ⭐ **The compose recursion at a zero budget is FREE** — every call is refuted by its own
    `MLt` premise. -/
def vacuousComposeRec (D : DeclCtx) (Δ : TyVarCtx) : ComposeRec D Δ (0, 0, 0) :=
  fun _ _ _ _ _ hlt => absurd hlt (not_mlt_zero _)

/-- ⭐⭐ …so a `FrozenGC` **exists**, and carries a recursion that **can never be called**.
    ⇒ ⛔ *"a `FrozenGC` is available"* is **not** evidence that forget-back is reachable:
    the splice guard `MLt (k.comp₁, k.decl, k.mass) gc.X` fails at every `k`. -/
def vacuousFrozenGC (D : DeclCtx) (Δ : TyVarCtx) : FrozenGC D Δ :=
  ⟨(0, 0, 0), vacuousComposeRec D Δ⟩

/-- ⛔ **The vacuity, made explicit**: at the zero budget the recursion's guard is uninhabited,
    for **every** chain measure. -/
theorem vacuousFrozenGC_guard_unsatisfiable (m : Nat × Nat × Nat) :
    ¬ MLt m (vacuousFrozenGC D Δ).X :=
  not_mlt_zero m

/-! ## §3 — ⛔ WHAT WOULD HAVE TO BE SUPPLIED, NAMED

⭐ Not *"inhabit `ForgetBackFuel`"* but, precisely:

> ⛔ **a `ComposeRec D Δ X` at an `X` strictly above every chain measure the `F → GC` splices
> reach.**

⛔ The only producer in the tree is `ComposeRec.ofFuel` applied to `composeFuel` — **banned**, and
`composeFuel` is where the project's `sorry` lives.  ⚠ **Mirroring `composeFuel`'s structure**, as
instructed, does not avoid this: the thing needed is not the *shape* of the compose recursion but a
compose recursion **at a usable budget**, which is what `composeFuel` is.

## ⛔ DOCTRINE 21, ON THIS MODULE
`vacuousFrozenGC` **is** inhabited — ⛔ and inhabiting it establishes **nothing**, which is the
point: it is a `gcCoverage_zero_vacuous`-class object, exhibited deliberately so that the next lane
does not mistake *"a `FrozenGC` exists"* for progress.
`composeRec_of_frozenGC` is unconditional.  ⛔ Nothing here inhabits `ForgetBackFuel`,
`ForgetBackChain`, or `ComposeRec` at a usable budget.
-/

end ForgetBackFuelDep
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetBackFuelDep.composeRec_of_frozenGC
#print axioms BorrowCheck.BC.ForgetBackFuelDep.not_mlt_zero
#print axioms BorrowCheck.BC.ForgetBackFuelDep.vacuousComposeRec
#print axioms BorrowCheck.BC.ForgetBackFuelDep.vacuousFrozenGC
#print axioms BorrowCheck.BC.ForgetBackFuelDep.vacuousFrozenGC_guard_unsatisfiable
end Audit
