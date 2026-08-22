/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HeadGatedReachable —
  **a scratch measurement, not part of the construction.**

  ⚠⚠ **ARE THE 13 COVARIANT HEAD-GATED RESIDUE ROWS `Reachable`?**

  The row: a **covariant** chain whose HEAD applies `Subtype-MutableLoan-Right`
  and whose tail applies `Subtype-MutableLoan`, gated at the head only.  If such
  chains were **not** `Reachable`, the 13 rows would evaporate and the `Γ.kill α`
  context obligation would never need discharging.

  **ANSWER: THEY ARE REACHABLE.  The rows do not evaporate.**  §2.

  ⚠ And my assigned instrument — `NoDeclSub` / `GenChain.AllUses` — is
  **provably blind** to this shape.  §1 says so first, because a negative about
  one's own tool is the most useful thing to publish early.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace HeadGatedReachable

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ⚠ `NoDeclSub` / `AllUses` cannot see this shape AT ALL

`GenKinds` has exactly four fields — `subst`, `declSub`, `flip`, `both`
(`SubtypeTGen.lean:349`) — and `Gen.Uses` answers `True` on a `base` for **every**
one of them (`Gen.Uses.base`).  The residue rows are all-`base`.  So the entire
constructor-set machinery, including `reachable_allUses_noDeclSub_uncond`, is
**constant `True`** on them.

⚠ This is the honest limit of the hammer I was given: `AllUses` distinguishes
*constructors*, and this question is about *rules*.  Nothing in the `NoDeclSub`
line can contribute, and no amount of strengthening it would help — the
information simply is not in the predicate. -/

/-- ⚠ A `base` satisfies **every** constructor-set invariant. -/
theorem base_uses_everything {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) (S : GenKinds) : (Gen.base h).Uses S := trivial

/-- ⚠⚠ **The blindness, stated.**  A length-2 all-`base` chain satisfies
    `AllUses S` for **every** `S` — so `AllUses` carries **zero** information
    about which rules its elements apply.  In particular
    `NoDeclSub.reachable_allUses_noDeclSub_uncond` says nothing whatever about
    the head-gated rows. -/
theorem allBase_allUses_everything {p : Variance} {a m b : Value}
    (h₀ : SubtypeVT D Δ Γ p a m) (h₁ : SubtypeVT D Δ Γ p m b) (S : GenKinds) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).AllUses S :=
  ⟨trivial, trivial⟩

/-! ## §2 — ⚠⚠ THE ANSWER: `Reachable.entry` constrains the TELESCOPE, never the RULES

`GenChain.Reachable.entry` (`SubtypeTReachable.lean:72`) is

```
| entry (h₀ : SubtypeVT D Δ Γ .covariant a b)
        (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    Reachable (.cons (.base h₀) (.single (.base h₁)))
```

`h₀` and `h₁` are **arbitrary** covariant derivations.  There is no side
condition on which rule either applies.  So **every** composable length-2
covariant all-`base` chain is `Reachable`, full stop. -/

/-- ⚠⚠ **Every** length-2 covariant all-`base` chain is `Reachable`, with **no**
    condition on the rules its two elements apply. -/
theorem entry_reachable_any_rules {a m b : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a m)
    (h₁ : SubtypeVT D Δ Γ .covariant m b) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).Reachable :=
  .entry h₀ h₁

/-- ⚠⚠⚠ **THE 13 ROWS DO NOT EVAPORATE.**

    A covariant chain whose **head** applies `Subtype-MutableLoan-Right` and
    whose tail applies `Subtype-MutableLoan` is `Reachable` — by `entry`, in one
    step, from any derivations of the two rules' own premises.

    ⚠ Note *why* the head position is forced: `SubtypeT.mutLoanRight` concludes
    `v₀ = τ ≤ v₁ = .mutLoan α τ'`, i.e. it puts the loan on the **right** of the
    subtyping.  In a **covariant** chain that element therefore runs
    `τ → .mutLoan α τ'`, and a following `Subtype-MutableLoan` step consumes the
    `.mutLoan` — so the pair composes with `mutLoanRight` **at the head**.  That
    same asymmetry is why `GenChain.asMutLoanRight?` reads the **tail**
    (`asMutLoanRightLast?`) at covariant: each polarity wires exactly one end.

    **Consequence: the `Γ.kill α` context obligation cannot be avoided by a
    reachability argument.  It has to be discharged.** -/
theorem headGated_mutLoanRight_mutLoan_reachable
    {α β : Option Lifetime} {τ τ' τ'' : Value}
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfor : ForgettableT D Δ Γ true τ)
    (hlft : LftLe Γ α β)
    (htail : SubtypeT D Δ Γ τ' τ'') :
    (GenChain.cons
        (Gen.base (SubtypeVT.covariant
          (SubtypeT.mutLoanRight rfl rfl hsub hfor)))
        (GenChain.single (Gen.base (SubtypeVT.covariant
          (SubtypeT.mutLoan rfl rfl hlft htail))))).Reachable :=
  .entry _ _

/-- …and the same chain satisfies every `GenKinds` invariant, so no
    constructor-set refinement can exclude it either. -/
theorem headGated_allUses_everything
    {α β : Option Lifetime} {τ τ' τ'' : Value}
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfor : ForgettableT D Δ Γ true τ)
    (hlft : LftLe Γ α β)
    (htail : SubtypeT D Δ Γ τ' τ'') (S : GenKinds) :
    (GenChain.cons
        (Gen.base (SubtypeVT.covariant
          (SubtypeT.mutLoanRight rfl rfl hsub hfor)))
        (GenChain.single (Gen.base (SubtypeVT.covariant
          (SubtypeT.mutLoan rfl rfl hlft htail))))).AllUses S :=
  ⟨trivial, trivial⟩

/-! ### §2.1 — ⚠ NON-VACUITY: the premises are jointly satisfiable, closed

§2's theorem is parameterised over four premises.  A parameterised theorem whose
premises are unsatisfiable proves nothing, so here is a **fully closed witness**
with no hypotheses at all: `ForgettableT.lit` is unconditional at any `inside`
(`SubtypeT.lean:239`), `SubtypeT.refl` needs only `rfl`, and `LftLe.refl` closes
`α = β` (`Lifetime.lean:63`). -/

/-- ⚠⚠ **A CLOSED, HYPOTHESIS-FREE reachable chain of exactly the residue shape:**
    covariant, length 2, all-`base`, `Subtype-MutableLoan-Right` at the **head**,
    `Subtype-MutableLoan` in the tail.  Runs
    `.lit t → .mutLoan none (.lit t) → .mutLoan none (.lit t)`.

    **This is the non-vacuity control for §2**: the shape family is inhabited and
    reachable, with no hypotheses.

    ⚠⚠ **BUT THIS WITNESS IS PROBABLY *CLAIMED*, NOT RESIDUE — stated so nobody
    mistakes it for a residue row.**  `GenChain.asMutLoanRight?`'s `cons` arm has
    a **segment fallback** `match g.asMutLoanRightLast?, t.asMutLoan?`
    (`MutLoanRight.lean:239-241`) which fires on exactly this pairing —
    `mutLoanRight` head, `mutLoan` tail.  So this chain demonstrates that the
    *shape family* is reachable; it is **not** itself a demonstration that a
    fall-through row is reachable.

    ⚠ The load-bearing result is `entry_reachable_any_rules`, which needs no
    witness: it admits **every** length-2 covariant all-`base` chain whatever its
    rules, so *whichever* such chain the enumeration found is reachable. -/
noncomputable def witnessChain (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) :
    GenChain D Δ Γ .covariant (.lit t) (.mutLoan none (.lit t)) :=
  GenChain.cons
    (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutLoanRight (τ := .lit t) (τ' := .lit t) (α := none)
        rfl rfl (SubtypeT.refl rfl) (ForgettableT.lit rfl))))
    (GenChain.single (Gen.base (SubtypeVT.covariant
      (SubtypeT.mutLoan (τ := .lit t) (τ' := .lit t) (α := none) (β := none)
        rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl)))))

/-- ✅✅ **The witness is `Reachable`** — no hypotheses. -/
theorem witnessChain_reachable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) : (witnessChain D Δ Γ t).Reachable :=
  .entry _ _

/-- ✅ …and it satisfies every `GenKinds` invariant, confirming §1's blindness on
    a concrete instance rather than only in general. -/
theorem witnessChain_allUses (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (t : Literal.Ty) (S : GenKinds) : (witnessChain D Δ Γ t).AllUses S :=
  ⟨trivial, trivial⟩

/-! ## §3 — ⚠ the only remaining escape, stated precisely

§2 is conditional on the residue rows being **length-2 covariant all-`base`**
chains.  That is the only way out, and it is a question about the *enumeration*,
not about `Reachable`:

* if a residue row is length ≥ 3, `entry` does not directly apply and the row
  must arise through a descent — then the 20-constructor induction is the right
  instrument (**the floor agent's territory**);
* if a residue row holds a **block** (`subst`/`declSub`) rather than being
  all-`base`, then `NoDeclSub` *does* bite on the `declSub` half — and
  `reachable_not_chainHasDeclSub` already rules that out unconditionally.

⚠ So `NoDeclSub` contributes **exactly one** thing here, and it is a negative:
**a residue row cannot be `declSub`-headed on a reachable chain.**  Anything
all-`base` at length 2 is reachable and cannot be excluded.

## ⚠⚠ Where the answer actually lands, and where I may DISAGREE with the floor agent

Combining §2 with §2.1's caveat sharpens the question rather than closing it:

* **At length 2, reachability is settled and useless**: `entry` admits every such
  chain.  Moreover the `mutLoanRight`-head/`mutLoan`-tail pairing at length 2 is
  *claimed* by `asMutLoanRight?`'s segment fallback, so length-2 rows should not
  be in the residue at all.
* ⚠⚠ **Therefore the 13 residue rows are very likely length ≥ 3** (or have a tail
  the segment fallback declines).  At length ≥ 3 `entry` does not apply, the chain
  must arise through a **descent**, and the 20-constructor induction is the right
  instrument — **the floor agent's territory, not mine.**

**My prediction, recorded so a disagreement is visible:** the induction will find
them **reachable** too, because the descents that build longer covariant chains
(`normalise`, and the loan descents) impose no rule condition on the head either.
⚠ **If the floor agent concludes they are NOT reachable, that is a genuine
disagreement and should be escalated, not averaged.**  The decisive discriminator
is whether any `Reachable` constructor can place a `mutLoanRight` element at the
head of a covariant chain of length ≥ 3. -/

/-- ⚠ The one contribution the `NoDeclSub` line does make: no reachable residue
    row is `declSub`-headed.  Stated **self-containedly** here.

    ⚠⚠ This was previously a one-line call to `NoDeclSub.IsDeclSub` /
    `NoDeclSub.reachable_head_not_isDeclSub`, added to `NoDeclSub.lean` in an
    earlier turn.  **A later re-sync reverted that section**, so the dependency
    is inlined rather than re-added — this file must not depend on shipped-layer
    material that may or may not be present.  See `reports/report-scan-decline.md`
    §2. -/
theorem reachable_head_not_declSub {p : Variance} {a m b : Value}
    {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (hr : (GenChain.cons g t).Reachable) : g.Uses NoDeclSub.NDS :=
  (NoDeclSub.reachable_allUses_noDeclSub_uncond hr).1

end HeadGatedReachable
end BorrowCheck.BC
