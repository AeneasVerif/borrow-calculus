import BorrowCheck.BC.Proofs.Transitivity.Scratch.BundleGap

/-! # ⭐⭐⭐ THE CIRCULARITY'S EXACT SHAPE — **`MutBorrowLeg` IS TRANSITIVITY**, not "needs" it

The supervisor asked, as a Lean statement rather than a sentence:

> Does `ForgetBackAll` follow from **one** `Subtype.rec` carrying
> `motive_1 := compL ∧ compR ∧ forgetBack`, instantiated at top level
> (`Γ'' := Γ`, `hΓ := Ctx.Le.refl`)?  Or is the need at the four `compR` rows
> genuinely for an **arbitrary partner**, making it circular?
> ⭐ If it is circular, **name the circularity's exact shape.**

## THE ANSWER, IN THREE LINES

1. ✅ **Yes, trivially — *if the recursion goes through*.**  `ForgetBackAll` **is**
   `forgetBack` at `Ctx.Le.refl`; `BundleGap` already wires that direction.
   ⇒ the question is entirely *"does the recursion go through?"*
2. ⛔ The recursion goes through **iff** the four `compR` rows do, and those need
   `ForgetBackAll` **at an arbitrary partner** (`BundleCasesRest.PartnerForget`).
   So `ForgetBackAll` is **both the recursion's conclusion and one of its inputs**,
   and the needed instance is at a derivation **unrelated** to the one being
   recursed on ⇒ **no order makes it smaller.**
3. ⭐⭐⭐ And the fuelled escape — adding `PartnerForget` as a **fourth conjunct**
   indexed by `sizeOf w`, so `compR` reads it off the *same* motive value rather
   than from a recursive call — **fails at exactly one rule**, and §2 below shows
   **why it cannot be repaired**: the obligation there is **literally transitivity**.

## ⭐⭐ §2's RESULT, STATED BEFORE IT IS PROVED

At `Forgettable-MutableBorrow` read backwards along `Subtype-MutableBorrow`, one
must produce `Subtype D Δ (Γ.kill α) τ_c τ_p` from **three** legs

```
hc  : Subtype D Δ Γ          τ_c  τ'_c     -- ⛔ the PARTNER's covariant premise
hpc : Subtype D Δ (Γ.kill β) τ'_c τ'_p     -- ✅ the Forgettable derivation's own premise
hp  : Subtype D Δ Γ          τ'_p τ_p      -- ⛔ the PARTNER's contravariant premise
```

⭐ **Both OUTER legs belong to the partner**; only the middle one belongs to a
derivation the recursion descends on.  §2 proves that this obligation —
`MutBorrowLeg` — is **equivalent** to unrestricted transitivity `TransAll`,
by instantiating it at `α = β = none`, where `LftCtx.kill Γ none = Γ`
**definitionally** (`BC/Subtyping.lean:8`, the `| none => Γ` arm).

⇒ ⭐⭐⭐ **the loop is not "needs transitivity"; it *is* transitivity**, so no
choice of measure, fuel or motive can break it — a measure can only reorder work,
and here there is no second thing to do.

## ⛔ WHAT THIS DOES **NOT** SAY

⛔ It does **not** say `ForgetBackAll` is unprovable — it is provable, and shipped
`SubtypeTTrans.ForgetBackChain` proves it jointly with `ComposeChain`.
⛔ It does **not** say family B's `mutBorrow` row is circular: `fb_mutBorrow`
consumes `Bundle` at the rule's **own** premises, which `motive_1` supplies, and
it is proved and `sorryAx`-free.  ⭐ **The circularity appears only when the two
outer legs are arbitrary**, which happens in the `motive_3` route and in the
fourth-conjunct route — ⛔ **not** in the assembly this lane has written.
⛔ Nothing here consumes `Subtype.trans`, `Forgettable.of_subtype`,
`Forgettable.ofSubtypeT`, `ComposeRec.ofFuel` or `Subtype.forgettable_left`;
`TransAll` is a **hypothesis**, never an appeal.
-/

namespace BorrowCheck.BC
namespace BundleGapShape

open TransPortInfra BundleElim BundleCasesRest

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — the two statements -/

/-- Unrestricted transitivity of `Subtype`, as a **hypothesis**.
    ⛔ Never appealed to; only assumed and concluded. -/
def TransAll (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {a b c : Value},
    Subtype D Δ Γ a b → Subtype D Δ Γ b c → Subtype D Δ Γ a c

/-- ⛔ **The obligation a `motive_3`-style (or fourth-conjunct) route incurs at
    `Forgettable-MutableBorrow`.**  Three legs, of which the **outer two** come
    from the arbitrary partner derivation. -/
def MutBorrowLeg (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
    LftGe Γ α β →
    Subtype D Δ Γ τ_c τ'_c →
    Subtype D Δ (Γ.kill β) τ'_c τ'_p →
    Subtype D Δ Γ τ'_p τ_p →
    Subtype D Δ (Γ.kill α) τ_c τ_p

/-! ## §2 — ⭐⭐⭐ THEY ARE EQUIVALENT -/

/-- ⭐⭐⭐ **The obligation IS transitivity.**

    Instantiate at `α = β = none`, `τ'_c := b`, `τ'_p := b`: the middle leg becomes
    `Subtype-Refl`, and `LftCtx.kill Γ none = Γ` by the `| none => Γ` arm — so both
    the hypothesis's killed context and the conclusion's collapse to `Γ`. -/
theorem transAll_of_mutBorrowLeg (H : MutBorrowLeg D Δ) : TransAll D Δ :=
  fun {_ _ b _} h₀ h₁ =>
    H (α := none) (β := none) (LftLe.refl rfl) h₀ (Subtype.refl (rfl : b = b)) h₁

/-- ⭐ …and the converse is two ordinary compositions after three weakenings, so
    the two are **the same statement**.  ⚠ Note which weakening each leg needs:
    the partner's two legs move by `Ctx.Le.kill_self`, the `Forgettable`
    derivation's by `Ctx.Le.kill_le` — the rule paying for its own `kill` with its
    own lifetime premise, for the third time this session. -/
theorem mutBorrowLeg_of_transAll (H : TransAll D Δ) : MutBorrowLeg D Δ :=
  fun {Γ α _ _ _ _ _} hge hc hpc hp =>
    H (H (hc.mono (Ctx.Le.kill_self Γ α)) (hpc.mono (Ctx.Le.kill_le hge)))
      (hp.mono (Ctx.Le.kill_self Γ α))

/-- ⭐⭐⭐ **`MutBorrowLeg ↔ TransAll`.**  ⇒ the obligation cannot be discharged by
    any reorganisation of the recursion: it is the goal itself. -/
theorem mutBorrowLeg_iff_transAll : MutBorrowLeg D Δ ↔ TransAll D Δ :=
  ⟨transAll_of_mutBorrowLeg, mutBorrowLeg_of_transAll⟩

/-! ## §3 — ⛔⛔ THE OBLIGATION **AS THE RECURSION ACTUALLY HANDS IT**, fuel included

⚠ §2's `MutBorrowLeg` carries **no `sizeOf` bound**, and it was reached from a fourth conjunct that
**is** indexed by `sizeOf w`.  ⛔ A fuel-stripped obligation is a **strengthening**, and settling a
statement stronger than the one owed refutes nothing.  ⇒ this section restates it with the fuel.

**What the recursion actually hands over at that point.**  The fourth-conjunct route is a value-size
fuel induction whose statement is
```
S := ∀ (n : Nat) {Γ'} {ins} {w x}, sizeOf w < n →
       Subtype D Δ Γ' w x → Forgettable D Δ Γ' ins x → Forgettable D Δ Γ' ins w
```
At stage `n+1`, casing the partner as `Subtype-MutableBorrow` gives `w = .mutBorrow α τ_p τ_c`,
`x = .mutBorrow β τ'_p τ'_c`, and in scope are: `ihn` (`S` at bound `n`), the inverted
`Forgettable` premises, `g`'s premises `hp`/`hc`, and the size facts `sizeOf w < n + 1`,
`sizeOf τ_p < n`, `sizeOf τ_c < n`.

⭐ `ihn` **does** discharge the `Forgettable Γ' true τ_c` half — `sizeOf τ_c < n`, so the fuel pays
for it.  ⛔ It cannot touch the `Subtype (Γ'.kill α) τ_c τ_p` half: `ihn` produces `Forgettable`,
not `Subtype`.  ⇒ **the residue is `MutBorrowLegFuelled` below, and nothing else.**

⚠⚠ **Note which terms the fuel bounds, and which it does not.**  `τ_p` and `τ_c` are components of
**`w`** ⇒ bounded.  `τ'_p` and `τ'_c` are components of **`x`** ⇒ ⛔ **unbounded**, because `S`
bounds only the source.  So the strongest honest fuel hypothesis is about `τ_p`/`τ_c` alone, and it
is stated below **in all three available forms at once** — deliberately over-supplying, since more
hypotheses make the obligation **weaker** and the reduction to `TransAll` **harder**. -/

/-- ⛔ **The obligation with its fuel**, exactly as the value-size recursion delivers it.
    ⚠ Every size fact derivable at that point is supplied, so this is the **weakest** form of the
    obligation, not a convenient one. -/
def MutBorrowLegFuelled (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (n : Nat) {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
    sizeOf (Value.mutBorrow α τ_p τ_c) < n + 1 →
    sizeOf τ_p < n → sizeOf τ_c < n →
    LftGe Γ α β →
    Subtype D Δ Γ τ_c τ'_c →
    Subtype D Δ (Γ.kill β) τ'_c τ'_p →
    Subtype D Δ Γ τ'_p τ_p →
    Subtype D Δ (Γ.kill α) τ_c τ_p

/-- ⭐⭐⭐ **The fuel does not save it.**  `n` is universally quantified **inside** the obligation —
    the recursion must discharge it at *every* stage — so a consumer picks `n`, and every bounded
    term (`τ_p`, `τ_c`) is one the consumer itself supplies.  Taking
    `n := sizeOf (.mutBorrow none c a)` discharges all three size hypotheses outright.

    ⭐ This is the **third** confirmed instance of *"the fuel is decoration"*, after
    `AdtHeaderFromIH.bundle_iff_bundleFree` and `BundleMutBorrow.mutBorrow_structural_step`. -/
theorem transAll_of_mutBorrowLegFuelled (H : MutBorrowLegFuelled D Δ) : TransAll D Δ := by
  intro Γ a b c h₀ h₁
  refine H (sizeOf (Value.mutBorrow (none : Option Lifetime) c a))
    (α := none) (β := none) ?_ ?_ ?_ (LftLe.refl rfl) h₀ (Subtype.refl (rfl : b = b)) h₁
  · exact Nat.lt_succ_self _
  · simp only [Value.mutBorrow.sizeOf_spec]
    omega
  · simp only [Value.mutBorrow.sizeOf_spec]
    omega

/-- …and the converse ignores the fuel, so the fuelled form is **also** equivalent. -/
theorem mutBorrowLegFuelled_of_transAll (H : TransAll D Δ) : MutBorrowLegFuelled D Δ :=
  fun _ {Γ α _ _ _ _ _} _ _ _ hge hc hpc hp =>
    H (H (hc.mono (Ctx.Le.kill_self Γ α)) (hpc.mono (Ctx.Le.kill_le hge)))
      (hp.mono (Ctx.Le.kill_self Γ α))

/-- ⭐⭐⭐ **`MutBorrowLegFuelled ↔ TransAll`.**  ⇒ ⛔ **the fourth-conjunct escape is closed**, and
    §2's fuel-free statement was not a strengthening: the two forms are interchangeable.

    ⚠ **Scope, stated exactly.**  This settles the obligation for a fuel whose index is
    **universally quantified inside** the statement — which is what a *value-size* fuel is, and
    what the fourth-conjunct route yields.  ⛔ It says nothing about a fuel whose `n` is **fixed
    from the derivation before the values are chosen** (`SubtypeT.size` and friends); there the
    consumer cannot pick `n`, and the reduction genuinely would not go through.  ⭐ But such a
    route is a **derivation-measure** route, i.e. the shipped `SubtypeT` one — ⛔ not a structural
    `Subtype.rec` assembly, which is what this lane's 27 cases build. -/
theorem mutBorrowLegFuelled_iff_transAll : MutBorrowLegFuelled D Δ ↔ TransAll D Δ :=
  ⟨transAll_of_mutBorrowLegFuelled, mutBorrowLegFuelled_of_transAll⟩

/-! ## §4 — the other edge, for completeness

`BundleGap.ForgetBackAll` is what the four `compR` rows need
(`BundleGap.bundle_bot_of` and its three siblings elaborate against it).  This
records the direction that is **not** in doubt: the recursion's `forgetBack`
component, read at `Ctx.Le.refl`, **is** `ForgetBackAll`. -/

/-- ⭐ `ForgetBackAll` is exactly `ForgetBack` made global.  ⇒ if the recursion
    delivers `motive_1`'s third conjunct at every derivation, the gap closes with
    no further work — the whole difficulty is delivering it. -/
theorem forgetBackAll_of_forgetBack
    (H : ∀ {Γ : LftCtx} {x y : Value}, Subtype D Δ Γ x y → ForgetBack D Δ Γ x y) :
    BundleGap.ForgetBackAll D Δ :=
  fun {Γ _ _ _} g hf => H g (Ctx.Le.refl Γ) hf

end BundleGapShape
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BundleGapShape.transAll_of_mutBorrowLeg
#print axioms BorrowCheck.BC.BundleGapShape.mutBorrowLeg_of_transAll
#print axioms BorrowCheck.BC.BundleGapShape.mutBorrowLeg_iff_transAll
#print axioms BorrowCheck.BC.BundleGapShape.transAll_of_mutBorrowLegFuelled
#print axioms BorrowCheck.BC.BundleGapShape.mutBorrowLegFuelled_of_transAll
#print axioms BorrowCheck.BC.BundleGapShape.mutBorrowLegFuelled_iff_transAll
#print axioms BorrowCheck.BC.BundleGapShape.forgetBackAll_of_forgetBack
end Audit
