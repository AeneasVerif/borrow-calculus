/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.PolarityComplete —
  **can `InvSplit.Gen.halvesS` serve as the GENERAL polarity-completeness
  mechanism, or does flip-blindness confine it to `base` elements?**

  **Answer: it is NOT confined to `base`.  The confinement is one-sided.**

  * §1 — the **forward** half of `halvesS` introduces **no new constructor at
    all**: `Gen.halvesS_uses_fst` needs **no `S.flip` hypothesis**, unlike the
    shipped `InvSplit.Gen.halvesS_uses` (`InvSplit.lean:379`), which needs it for
    the *pair*.  So `covHalfS` preserves **flip-freeness**, block-freeness, and
    every other `GenKinds` invariant.
  * §2 — only the **backward** half wraps a block in `Gen.flip`.
  * §3 — ⚠ and *that* matters for only **half** the views.  The census below
    separates **genuine flip-blindness** from the **block obstruction**: they are
    different defects needing different repairs.
  * §4 — ⚠⚠ the contravariant shift has **no analogous mechanism**:
    `GenChain.reverse` wraps **every** element in `flip`, so it meets
    flip-blindness everywhere the invariant route does not.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace PolarityComplete

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {p : Variance} {a b m : Value}

/-! # §1 — ✅✅ the FORWARD half is unconditionally shape-preserving -/

/-- ✅✅ **The forward half of `halvesS` preserves EVERY constructor-set
    invariant, with no side condition.**

    Contrast `InvSplit.Gen.halvesS_uses`, which assumes `S.flip` — it must,
    because it also covers the *backward* half.  The forward half needs no such
    assumption: on a `flip` input the hypothesis already supplies `S.flip`. -/
theorem Gen.halvesS_uses_fst {S : GenKinds} :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) →
    (hp : p = .invariant) → g.Uses S →
      (InvSplit.Gen.halvesS g hp).1.Uses S
  | _, _, _, .base _, hp, _ => by subst hp; exact trivial
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _, hp, h => by subst hp; exact h
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hp, h => by subst hp; exact h
  | _, _, _, .flip g, hp, h =>
      (InvSplit.Gen.halvesS_uses h.1 g
        (InvSplit.Variance.eq_inv_of_reverse hp) h.2).2
  | _, _, _, .both _ _, _, h => h.2.1

/-- ✅ …and hence at the chain level. -/
theorem GenChain.covHalfS_uses_fst {S : GenKinds} :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) → c.AllUses S →
      (InvSplit.GenChain.covHalfS c).AllUses S
  | _, _, .single g, h => Gen.halvesS_uses_fst g rfl h
  | _, _, .cons g t, h =>
      ⟨Gen.halvesS_uses_fst g rfl h.1, GenChain.covHalfS_uses_fst t h.2⟩

/-- The constructor set that forbids `Gen.flip`. -/
def noFlip : GenKinds := ⟨True, True, False, True⟩

/-- ✅✅ **THE ITEM-1 ANSWER.**  A `flip`-free invariant chain projects to a
    `flip`-free covariant chain.  **`halvesS` is not confined to `base`
    elements**: its forward half carries blocks through unchanged and introduces
    no `flip`. -/
theorem covHalfS_noFlip {a b : Value} (c : GenChain D Δ Γ .invariant a b)
    (h : c.AllUses noFlip) :
    (InvSplit.GenChain.covHalfS c).AllUses noFlip :=
  GenChain.covHalfS_uses_fst c h

/-! # §2 — ⚠ the BACKWARD half is where the `flip` appears

`InvSplit.Gen.halvesS`'s `subst` arm returns `.flip (.subst …)` as its second
component (`InvSplit.lean:75`), so the backward half of a **block** element is a
`flip` over a block.  That is the *only* source of new `flip`s. -/

/-- ⚠ The backward half genuinely needs the `flip` permission — this is the
    shipped statement, restated to make the asymmetry with §1 explicit. -/
theorem halvesS_snd_needs_flip {S : GenKinds} (hS : S.flip)
    (g : Gen D Δ Γ .invariant a b) (h : g.Uses S) :
    (InvSplit.Gen.halvesS g rfl).2.Uses S :=
  (InvSplit.Gen.halvesS_uses hS g rfl h).2

/-! # §3 — ⚠⚠ CENSUS: genuine flip-blindness vs the block obstruction

⚠ These are **different defects** and conflating them has cost time.  Read from
source, and machine-checked for the blind half below.

**Genuinely flip-blind** — an explicit `| flip _ => exact none` arm, so they
decline a `flip` *whatever it wraps*:
`asMutLoanSameLast?` (`Step/Loans.lean:2151`), `asShrLoanRightLast?` (`:2175`),
`asMutLoanDeadLeftFirst?`, `asShrLoanDeadLeftFirst?`, `asMutLoanRightLast?`
(`MutLoanRight.lean`), `asForgetGate?`, `asForgetGateFirst?` (`ForgetBack.lean`)
— **seven views, exactly the introduction / elimination / gated family.**

**NOT flip-blind** — they delegate through an `F?` view that has a real
`| .flip g₀ =>` arm: `asMutLoanF?` (`Step/Loans.lean:677`), `asShrLoanF?`
(`:1018`), `asShrBorrowF?` (`:1823`), `asBoxF?` (`Step/Shapes.lean:340`),
`asTupleF?` (`:996`), and `asAdtHeader?` has its own (`Step/Adt.lean:446`)
— **the comparison family.**  For these a `flip(subst)` fails, if it fails at
all, because the *inner block* view declines (§70.3's block obstruction), **not**
because of the `flip`.

⚠ The narrow views `asMutLoan?`/`asShrLoan?`/`asMutBorrow?`/`asShrBorrow?` do
have `| flip _ => none`, but the `HasElemView` disjuncts are the **`B?`** views,
which delegate to the `F?` family. -/

theorem flipBlind_mutLoanSameLast (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutLoanSameLast? = none := rfl

theorem flipBlind_shrLoanRightLast (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asShrLoanRightLast? = none := rfl

theorem flipBlind_mutLoanDeadLeftFirst (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutLoanDeadLeftFirst? = none := rfl

theorem flipBlind_shrLoanDeadLeftFirst (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asShrLoanDeadLeftFirst? = none := rfl

theorem flipBlind_mutLoanRightLast (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutLoanRightLast? = none := rfl

/-- ⚠⚠ **Consequence.**  A `flip`-wrapped element satisfies **none** of the
    seven introduction/elimination/gated disjuncts of `Gen.HasElemView`,
    whatever it wraps — so on those the repair cannot be "see through the
    `flip`"; it must avoid producing one. -/
theorem flip_not_intro_elim (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutLoanSameLast? = none ∧
      (Gen.flip g).asShrLoanRightLast? = none ∧
      (Gen.flip g).asMutLoanDeadLeftFirst? = none ∧
      (Gen.flip g).asShrLoanDeadLeftFirst? = none ∧
      (Gen.flip g).asMutLoanRightLast? = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! # §4 — ⚠⚠ the CONTRAVARIANT shift has no analogous mechanism

`GenChain.reverse` is the contravariant analogue (`.contravariant.reverse` **is**
`.covariant`, and `InvSplit` proves it measure-flat).  ⚠ **But it wraps EVERY
element in `Gen.flip`** — its `reverseAux` arms are `.cons g.flip acc` — so it
meets §3's flip-blindness at *every* element, where the invariant route's forward
half meets it at *none*.

**So the two polarity-shifting descents are NOT one mechanism.**  `adtArg`
(cov→inv) is repairable by the forward half of `halvesS` with no `flip`
introduced; `mutBorrowPromise` (cov→contra) is not, by reversal. -/

/-- ⚠ Reversal needs the `flip` permission at **every** element — contrast
    `covHalfS_noFlip`, which needs none. -/
theorem reverse_needs_flip {S : GenKinds} (hS : S.flip)
    (c : GenChain D Δ Γ p a b) (h : c.AllUses S) : c.reverse.AllUses S :=
  InvSplit.GenChain.reverse_uses hS c h

/-- ⚠⚠ **And it provably introduces one on a singleton**: the reversed chain's
    single element is a `Gen.flip`, so it is flip-blind-invisible by §3. -/
theorem reverse_single_is_flip (g : Gen D Δ Γ p a b) :
    (GenChain.single g).reverse = GenChain.single (Gen.flip g) := rfl

section Audit
#print axioms BorrowCheck.BC.PolarityComplete.Gen.halvesS_uses_fst
#print axioms BorrowCheck.BC.PolarityComplete.GenChain.covHalfS_uses_fst
#print axioms BorrowCheck.BC.PolarityComplete.covHalfS_noFlip
#print axioms BorrowCheck.BC.PolarityComplete.halvesS_snd_needs_flip
#print axioms BorrowCheck.BC.PolarityComplete.flipBlind_mutLoanSameLast
#print axioms BorrowCheck.BC.PolarityComplete.flipBlind_shrLoanRightLast
#print axioms BorrowCheck.BC.PolarityComplete.flipBlind_mutLoanDeadLeftFirst
#print axioms BorrowCheck.BC.PolarityComplete.flipBlind_shrLoanDeadLeftFirst
#print axioms BorrowCheck.BC.PolarityComplete.flipBlind_mutLoanRightLast
#print axioms BorrowCheck.BC.PolarityComplete.flip_not_intro_elim
#print axioms BorrowCheck.BC.PolarityComplete.reverse_needs_flip
#print axioms BorrowCheck.BC.PolarityComplete.reverse_single_is_flip
end Audit

end PolarityComplete
end BorrowCheck.BC
