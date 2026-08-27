import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetBackFuelDep

/-! # ⭐⭐⭐ THE ASYMMETRY IS REAL — AND THE STRENGTHENING IS **FREE**

## THE OBSERVATION (verified at source, `SubtypeTTrans.lean`)

```lean
abbrev ComposeChain : Type := … (c : GenChain …) → c.Reachable → c.Fresh → SubtypeVT …
abbrev ForgetBackChain : Type := … GenChain D Δ Γ .covariant a b → ForgettableT … b →
                                   ForgettableT … a          -- ⛔ NO `Reachable`, NO `Fresh`
```

## ⭐ AND THE REASON, FOUND BY OPENING THE SOLE CONSUMER

`GenChain.Reachable`'s **only base constructor** (`SubtypeTReachable.lean:76`) is
```lean
  | entry {Γ} {a b c} (h₀ : SubtypeVT D Δ Γ .covariant a b) (h₁ : SubtypeVT D Δ Γ .covariant b c) :
      GenChain.Reachable (.cons (.base h₀) (.single (.base h₁)))
```
⇒ it concludes on a **TWO-element** chain.  Every other constructor **descends from an existing
`Reachable`**, so `entry` is the only way in.

⛔ But `Forgettable.of_subtype_of_forgetBack` — the **sole consumer**, and `ForgetBackChain`'s only
one — builds a **ONE-element** chain:
```lean
    (.single (.base (.covariant (h.nonemptyT.some.stampAt 0))))
```
whereas its sibling `Subtype.trans_of_compose` builds the **two**-element one and supplies both side
conditions:
```lean
      (.cons (.base (.covariant (h₀.stampAt 0))) (.single (.base (.covariant (h₁.stampAt h₀.npromo)))))
      (.entry (.covariant (h₀.stampAt 0)) (.covariant (h₁.stampAt h₀.npromo)))
      (GenChain.entry_fresh h₀.nonemptyT.some h₁.nonemptyT.some)
```

⇒ ⭐⭐⭐ **`ForgetBackChain` drops `Reachable`/`Fresh` because its consumer builds a chain shape
`Reachable.entry` cannot conclude on.**  That is a **consumer-side accident**, not a fact about
forgettability.

## ⭐⭐⭐ THE ANSWER TO THE DECIDING CHECK: **YES — THE STRENGTHENING IS FREE**

§2 proves it: the consumer can build the **same two-element chain its sibling builds**, taking
`SubtypeT.refl rfl : SubtypeT D Δ Γ b b` as the second element.  The chain still runs `a ⇝ b`, the
`ForgettableT` at its right end is unchanged, and **both side conditions are then supplied by the
shipped `Reachable.entry` and `GenChain.entry_fresh`.**

⇒ ⛔ **the cone was empty for a fixable reason**, and the repair site is exactly one declaration.

## ⛔ WHAT IS AND IS NOT CLAIMED

⛔ **Nothing here inhabits `ForgetBackFuel` or `ForgetBackChainR`.**  ⭐ What is proved is that
**strengthening the hypothesis costs the consumer nothing** — the one check that had to precede any
attempt, because strengthening a hypothesis consumed as a parameter would otherwise be a **silent
weakening of the theorem**.
⛔ It does **not** overturn checkpoint 22: `ForgetBack.forgetBackFuel` still takes a `FrozenGC`,
which still carries `ComposeRec`.  ⭐ But it removes the *other* objection — that the statement was
simply too strong to prove — for the two side conditions `ComposeChain` carries.
-/

namespace BorrowCheck.BC
namespace ForgetBackR

/-! ## §1 — THE STRENGTHENED STATEMENT, SIBLING-SHAPED -/

/-- ⭐ `ForgetBackChain` **with the two side conditions its sibling `ComposeChain` carries.** -/
abbrev ForgetBackChainR : Type :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool} {a b : Value},
    D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    (c : GenChain D Δ Γ .covariant a b) → c.Reachable → c.Fresh →
    ForgettableT D Δ Γ inside b → ForgettableT D Δ Γ inside a

/-- ⭐ It is **weaker** than the shipped statement — anything proving the unconditional form proves
    this one — so strengthening cannot lose a producer. -/
def ofForgetBackChain (f : ForgetBackChain) : ForgetBackChainR :=
  fun hD hwa hwb c _ _ hf => f hD hwa hwb c hf

/-! ## §2 — ⭐⭐⭐ THE DECIDING CHECK: THE SOLE CONSUMER SUPPLIES BOTH -/

/-- ⭐⭐⭐ **`Forgettable.of_subtype_of_forgetBack`, rebuilt against the STRENGTHENED hypothesis.**

    The only change is the chain: `.single (.base h₀)` becomes
    `.cons (.base h₀) (.single (.base refl))` — **exactly the shape
    `Subtype.trans_of_compose` already builds** — after which `Reachable.entry` and
    `GenChain.entry_fresh` supply the two side conditions **off the shelf**.

    ⇒ ⛔ **the strengthening costs the consumer nothing**, so it is not a weakening of the
    theorem. -/
theorem of_subtype_of_forgetBackR (forgetBack : ForgetBackChainR)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ a b) (hf : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a := by
  have h₀ : SubtypeT D Δ Γ a b := h.nonemptyT.some
  have h₁ : SubtypeT D Δ Γ b b := SubtypeT.refl rfl
  exact (forgetBack hD hwa ((h.wellFormed_iff hD).mp hwa)
      (.cons (.base (.covariant (h₀.stampAt 0)))
        (.single (.base (.covariant (h₁.stampAt h₀.npromo)))))
      (.entry (.covariant (h₀.stampAt 0)) (.covariant (h₁.stampAt h₀.npromo)))
      (GenChain.entry_fresh h₀ h₁)
      (hf.nonemptyT.some.stampAt (h₀.npromo + h₁.npromo))).toProp

/-! ## §3 — ⛔ WHAT REMAINS

⭐ **Established**: the shipped statement's missing side conditions are **recoverable at no cost to
its only consumer** ⇒ the repair is one declaration wide, and *"zero producers"* is **not**
explained by the statement being unprovably strong **in those two conditions**.

⛔ **Not established**: that `ForgetBackChainR` is inhabitable.  Checkpoint 22 stands —
`ForgetBack.forgetBackFuel` takes `gc : FrozenGC D Δ`, and `FrozenGC` carries `ComposeRec`, whose
only producers (`composeFuel`, `composeFuelPlus`) are both `sorryAx`-tainted with the same
fall-through.  ⇒ ⭐ **the two objections were independent, and only one of them is now removed.**

⛔ **Doctrine 21**: `ofForgetBackChain` and `of_subtype_of_forgetBackR` are `sorryAx`-free **and
conditional** on their `ForgetBackChain*` parameter.  Nothing here is inhabited.
-/

end ForgetBackR
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetBackR.ofForgetBackChain
#print axioms BorrowCheck.BC.ForgetBackR.of_subtype_of_forgetBackR
end Audit
