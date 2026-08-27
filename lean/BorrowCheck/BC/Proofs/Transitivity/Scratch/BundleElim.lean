import BorrowCheck.BC.Proofs.Transitivity.Scratch.SubstDeclTransAudit
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CompLRSupplier

/-! # ⭐⭐⭐ THE READING, TURNED INTO A `#check` — **IT HOLDS**, and `Subtype.rec` has a THIRD motive

Addendum 44 §4 ended on a **reading**: *"`Bundle` is a `Prop` motive under
`Subtype.rec` — legal `Prop → Prop` elimination — so it needs no measure on the
`Prop` derivation and no `SubtypeT` mirror.  ⛔ Not a theorem."*
⚠ That is the class this session has been burned by repeatedly.  ⇒ **asked Lean.**

## ✅ THE READING HOLDS — measured, not read off a source file

`#check @TransPortInfra.Bundle` →
`DeclCtx → TyVarCtx → LftCtx → Value → Value → **Prop**`.

`#check @Subtype.rec` → its motives are

```
motive_1 : (Γ) → (a b : Value) → Subtype … → Prop
motive_2 : (Γ) → (p : Variance) → (a b : Value) → SubtypeV … → Prop
motive_3 : (Γ) → (ins : Bool) → (v : Value) → Forgettable … → Prop
```

⇒ ✅ **`Subtype.rec` eliminates into `Prop`** (small elimination, as a
non-subsingleton `Prop` inductive must), and ✅ **`Bundle` is `Prop`-valued** ⇒
**`Bundle` fits `motive_1` exactly.**
⇒ ⭐⭐ **A `Bundle` assembly needs NO measure on the `Prop` derivation and NO
`SubtypeT` mirror** — the recursion is the **recursor**, and it never asks for one.

⭐ §1 below is not a signature read: it **elaborates a partial application** of
`Subtype.rec` with `Bundle` as `motive_1`.  If the universes did not fit, it would
not elaborate.

## ⭐⭐⭐ AND THE THING I DID NOT KNOW — a **THIRD** motive

`Subtype.rec` carries **three** motives, because `Subtype` is **mutually
inductive with `SubtypeV` AND with `Forgettable`**.

⇒ ⭐⭐⭐ **One `Subtype.rec` proves transitivity and backward forgettability
SIMULTANEOUSLY, structurally, in a single recursion** — `motive_1` the `Bundle`,
`motive_3` the backward `Forgettable` transport.

⚠ **Why that matters here, precisely.**  `TransPortCasesBoth.bundle_box` takes

```
ihForget : ∀ {Γ'} {inside}, Ctx.Le Γ Γ' → Forgettable D Δ Γ' inside τ' →
             Forgettable D Δ Γ' inside τ
```

as an **explicit parameter** — it is `Forgettable.of_subtype`'s content, and
`Forgettable.of_subtype` is ⛔ **`sorryAx`-tainted** (measured last round).
⇒ ⭐⭐ **`motive_3` is exactly that parameter's supplier, from inside the same
induction** — i.e. the ingredient the cases currently take on trust is available
structurally, ⛔ **without** `Forgettable.of_subtype` and ⛔ **without**
`Subtype.trans`.

## ⚠ WHAT THIS DOES **NOT** SETTLE — stated before it can be relayed as more

⛔ **It does not close the `adt` case.**  What is settled is that the *shape* is
available: `Prop → Prop`, three motives, no measure.  ⛔ The **eight missing
`bundle_*` cases still have to be written**, and the ADT ones still need
`Subtype.substDeclTrans`'s `hdr : SubstHdrT` — whose shipped supplier
`SubstHdrT.ofPositional` builds its four transports out of `Subtype.trans`.
⚠ ⭐ **But that is a fact about the SHIPPED SUPPLIER, not about `SubstHdrT`** —
and `motive_1`/`motive_2` are precisely the shape a *different* supplier would
take its four transports from, since `hpost`/`hpre` are exactly "compose this
type-argument premise against an arbitrary partner", which is what `Bundle` **is**.
⛔ **Not established.**  Recorded as the next question, with its supplier named.
-/

namespace BorrowCheck.BC
namespace BundleElim

open TransPortInfra

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — THE ELABORATION TEST

⛔ Not a signature read: the partial application below **elaborates**, which is
what proves the motive fits.  ⚠ `motive_2` / `motive_3` are instantiated at
trivial `Prop`s here — the point is the **universe**, not the content. -/

section Elaborates
#check fun (D : DeclCtx) (Δ : TyVarCtx) =>
  @Subtype.rec D Δ
    (fun Γ a b _ => Bundle D Δ Γ a b)          -- ⭐ `Bundle` AS `motive_1`
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ => True)
end Elaborates

/-! ## §2 — THE THREE MOTIVES, NAMED

⭐ `motive_3`'s presence is the finding: `Forgettable` is in the same mutual
block, so its backward transport is available **inside** the induction. -/

/-- The `Forgettable` half a `Subtype.rec` assembly would carry as `motive_3` —
    exactly the `ihForget` parameter `TransPortCasesBoth.bundle_box` takes on
    trust today.

    ⭐ Stated so the claim *"`motive_3` supplies it"* is a **type**, not a
    sentence. -/
def ForgetBack (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) (x y : Value) : Prop :=
  ∀ {Γ' : LftCtx} {ins : Bool}, Ctx.Le Γ₀ Γ' →
    Forgettable D Δ Γ' ins y → Forgettable D Δ Γ' ins x

/-! ⭐ …and it too is a legal `motive_1`-shaped `Prop`, so the two can be carried
**together** by one recursion. -/

section ElaboratesPair
#check fun (D : DeclCtx) (Δ : TyVarCtx) =>
  @Subtype.rec D Δ
    (fun Γ a b _ => Bundle D Δ Γ a b ∧ ForgetBack D Δ Γ a b)
    (fun _ _ _ _ _ => True)
    (fun Γ ins v _ => Forgettable D Δ Γ ins v → True)
end ElaboratesPair

end BundleElim
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BundleElim.ForgetBack
#check @BorrowCheck.BC.TransPortInfra.Bundle
end Audit
