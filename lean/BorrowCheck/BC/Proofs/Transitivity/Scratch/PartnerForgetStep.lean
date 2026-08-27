import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetBackChainBridge

/-! # ⭐⭐⭐ §5 EXECUTED — `PartnerForget`'s `mutBorrow` ROW IS A **THIRD** OBLIGATION, AND IT IS THE WORST OF THE THREE

## 0. ✅ laneFR2 IS RIGHT ABOUT THE ORIENTATIONS — and about live

* ✅ **`MutBorrowLeg` is the `motive_3` obligation.**  Its binder list marks the **middle** leg as
  the recursion's own, and `Γ.kill β` occurs only in `Forgettable-MutableBorrow`.  ⇒ *"both outer
  legs belong to the partner"* is right **there**, and my `↔` is right **there**.
* ✅ **`mutBorrowLegM_holds` already exists in live, and has since 12:0x**: it is
  `ForgetBackCases.fb_mutBorrow` (checkpoint 2) — conjunct 3 at `Subtype.mutBorrow`,
  **unconditional, `sorryAx`-free**, closing by `ihc.1` then `ihp.2` at the rule's own two
  premises.  ⭐ Two cones, same theorem, same mechanism, hours apart.  ⛔ It is **not** new.
* ✅ **The diagnosis of live is correct**: `BundleGap.ForgetBackAll` is a standalone `def`
  consumed as an **external hypothesis**, ⛔ not read off the motive.

## 1. ⛔⛔ BUT §5's TASK IS A **THIRD** OBLIGATION, DISTINCT FROM BOTH — and its legs are ALL FOREIGN

⚠ **Resolve the referent.**  Conjunct 3 and `PartnerForget` are **different conjuncts**, and their
`mutBorrow` rows eliminate the **same rule at opposite endpoints**:

| conjunct at `h : Subtype Γ x y`, `x = .mutBorrow α τ_p τ_c` | the partner is | the three legs |
|---|---|---|
| **`ForgetBack D Δ Γ x y`** (`fb_mutBorrow`) — about `h`'s **target** `y` | a `Forgettable` derivation at `y` | ⭐ outer two are **`h`'s OWN premises** `hc`,`hp` ⇒ IHs ⇒ ✅ **closes** |
| **`PartnerForget D Δ Γ x`** — about `h`'s **source** `x` | a `Subtype` derivation `g : w ≤ x` **plus** `hf : Forgettable Γ' ins x` | ⛔ outer two are **`g`'s premises**, middle is from **`hf`** ⇒ **all three foreign** |

⇒ ⭐⭐⭐ **`PartnerForget`@`mutBorrow` is strictly worse than the `motive_3` obligation, not
better**: `motive_3` at least owns the middle leg; here nothing is owned.

## 2. WHAT DOES AND DOES NOT CLOSE — one component each

Casing the partner `g : w ≤ .mutBorrow α τ_p τ_c` at `Subtype-MutableBorrow` gives
`w = .mutBorrow γ σ_p σ_c` with `hp' : τ_p ≤ σ_p`, `hc' : σ_c ≤ τ_c`, `hlft' : LftGe Γ' γ α`;
inverting `hf` gives `hs : τ_c ≤ τ_p` (at `Γ'.kill α`) and `hcur : Forgettable Γ' true τ_c`.

* ✅ **The `Forgettable` component closes** — from the IH `PartnerForget D Δ Γ τ_c` at `h`'s own
  premise `hc`.  §2 below proves it in one line.
* ⛔ **The `Subtype` component does not**: it is `σ_c ≤ τ_c ≤ τ_p ≤ σ_p`, and ⭐ **§1's `iff`
  proves the goal is FORCED through it** — `Forgettable` of a `.mutBorrow` value has exactly two
  constructors and **both** carry a subtyping premise between `σ_c` and `σ_p`.

⭐ And **no IH in the binder list reaches the middle leg**: `Bundle Γ τ'_p τ_p` composes at `τ_p`,
`Bundle Γ τ_c τ'_c` composes at `τ_c`, and both go towards the **primed** (target-side) values —
⛔ neither composes `τ_c → τ_p`.

## 3. ⇒ THE RESIDUE, AND IT IS TRANSITIVITY AGAIN

`MutBorrowLegP` (§3) is the residual subgoal with **its full binder list**.  ⭐⭐ **Its binder list
contains no IH package at all** — which is exactly laneFR2's own criterion, applied here, and it
cuts the other way: `fb_mutBorrow`'s binder list *has* `ihp`/`ihc`, and that is why it closes;
`MutBorrowLegP`'s has none, and that is why it does not.

⇒ ⭐⭐⭐ **`MutBorrowLegP ↔ TransAll`, proved both ways.**  ⛔ The `α = β = none` collapse fires
here **without** the objection that killed it in the motive_1 conjunct-3 orientation, because there
is no IH package to supply.
-/

namespace BorrowCheck.BC
namespace PartnerForgetStep

open TransPortInfra BundleElim BundleCasesRest BundleGapShape

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — THE GOAL IS FORCED THROUGH `σ_c ≤ σ_p` -/

/-- ⭐ **`Forgettable` of a mutable borrow is exactly a subtyping between its two
    components.**  Both of the two applicable constructors carry it, so **any**
    route to the goal passes through it — the three-leg composition is not an
    artefact of the proof attempt. -/
theorem forgettable_mutBorrow_iff {Γ : LftCtx} {ins : Bool} {γ : Option Lifetime}
    {σ_p σ_c : Value} :
    Forgettable D Δ Γ ins (.mutBorrow γ σ_p σ_c) ↔
      ((Subtype D Δ (Γ.kill γ) σ_c σ_p ∧ Forgettable D Δ Γ true σ_c)
        ∨ Subtype D Δ Γ σ_c σ_p) := by
  constructor
  · intro h
    cases h with
    | mutBorrow hv hs hcur =>
        injection hv with hγ hp hc
        subst hγ
        subst hp
        subst hc
        exact Or.inl ⟨hs, hcur⟩
    | mutBorrowEndable hv hs =>
        injection hv with hγ hp hc
        subst hγ
        subst hp
        subst hc
        exact Or.inr hs
    | var hv _ _ => exact nomatch hv
    | box hv _ => exact nomatch hv
    | tuple hv _ => exact nomatch hv
    | lit hv => exact nomatch hv
    | shrBorrow hv => exact nomatch hv
    | mutLoan hv _ _ => exact nomatch hv
    | shrLoan hv _ _ => exact nomatch hv
    | adt hv _ _ _ _ _ _ => exact nomatch hv
    | cons hv _ _ _ _ _ => exact nomatch hv
    | struct hv _ _ _ _ _ => exact nomatch hv
    | bot hv => exact nomatch hv
  · rintro (⟨hs, hcur⟩ | hs)
    · exact .mutBorrow rfl hs hcur
    · exact .mutBorrowEndable rfl hs

/-! ## §2 — THE COMPONENT THAT **DOES** CLOSE -/

/-- ✅ **The `Forgettable` half closes from the IH**, in one line: `PartnerForget`
    at `h`'s own covariant premise `hc` transports `hcur` backwards along the
    partner's own covariant premise `hc'`.
    ⇒ ⛔ **exactly one of the goal's two components is the obstruction.** -/
theorem forgetHalf {Γ Γ' : LftCtx} {τ_c σ_c : Value}
    (ihcP : PartnerForget D Δ Γ τ_c) (hΓ : Ctx.Le Γ Γ')
    (hc' : Subtype D Δ Γ' σ_c τ_c) (hcur : Forgettable D Δ Γ' true τ_c) :
    Forgettable D Δ Γ' true σ_c :=
  ihcP hΓ hc' hcur

/-! ## §3 — ⛔ THE RESIDUE, WITH ITS FULL BINDER LIST -/

/-- ⛔ **The residual subgoal of `PartnerForget`'s `mutBorrow` row.**

    ⚠ **Read the binder list, not the conclusion.**  Every leg is foreign:
    `hc'` and `hp'` are the **partner `g`'s** premises, `hs` comes from the
    **`Forgettable` hypothesis `hf`**.  ⛔ **There is no IH package here** —
    unlike `ForgetBackCases.fb_mutBorrow`, whose binder list carries `ihp` and
    `ihc` and which therefore closes. -/
def MutBorrowLegP (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {γ α : Option Lifetime} {σ_p σ_c τ_p τ_c : Value},
    LftGe Γ γ α →
    Subtype D Δ Γ          σ_c τ_c →     -- ⛔ the PARTNER `g`'s covariant premise
    Subtype D Δ (Γ.kill α) τ_c τ_p →     -- ⛔ from the `Forgettable` hypothesis `hf`
    Subtype D Δ Γ          τ_p σ_p →     -- ⛔ the PARTNER `g`'s contravariant premise
    Subtype D Δ (Γ.kill γ) σ_c σ_p

/-- ⭐⭐⭐ **The residue is transitivity.**  ⛔ And here the `α = γ = none` collapse
    meets no objection: there is **no IH package to supply**, so the instantiation
    is unobstructed. -/
theorem transAll_of_mutBorrowLegP (H : MutBorrowLegP D Δ) : TransAll D Δ :=
  fun {_ _ b _} h₀ h₁ =>
    H (γ := none) (α := none) (LftLe.refl rfl) h₀ (Subtype.refl (rfl : b = b)) h₁

/-- …and the converse is two compositions after three weakenings. -/
theorem mutBorrowLegP_of_transAll (H : TransAll D Δ) : MutBorrowLegP D Δ :=
  fun {Γ γ _ _ _ _ _} hge hc' hs hp' =>
    H (H (hc'.mono (Ctx.Le.kill_self Γ γ)) (hs.mono (Ctx.Le.kill_le hge)))
      (hp'.mono (Ctx.Le.kill_self Γ γ))

/-- ⭐⭐⭐ **`MutBorrowLegP ↔ TransAll`.** -/
theorem mutBorrowLegP_iff_transAll : MutBorrowLegP D Δ ↔ TransAll D Δ :=
  ⟨transAll_of_mutBorrowLegP, mutBorrowLegP_of_transAll⟩

/-! ## §4 — ⭐ THE CONTRAST, AS TWO BINDER LISTS SIDE BY SIDE

```
-- ✅ CLOSES — conjunct 3 at `Subtype.mutBorrow` (`ForgetBackCases.fb_mutBorrow`)
    (hlft : LftGe Γ α β)
    (ihp  : Bundle D Δ Γ τ'_p τ_p)          -- ⭐ IH at h's OWN contravariant premise
    (ihc  : Bundle D Δ Γ τ_c  τ'_c)         -- ⭐ IH at h's OWN covariant premise
    (ihcForget : ForgetBack D Δ Γ τ_c τ'_c) -- ⭐ IH
  ⇒ ForgetBack D Δ Γ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c)

-- ⛔ DOES NOT — `PartnerForget` at `Subtype.mutBorrow` (§3 above)
    (hge : LftGe Γ γ α)
    (hc' : Subtype D Δ Γ          σ_c τ_c)   -- ⛔ the partner's
    (hs  : Subtype D Δ (Γ.kill α) τ_c τ_p)   -- ⛔ the Forgettable hypothesis's
    (hp' : Subtype D Δ Γ          τ_p σ_p)   -- ⛔ the partner's
  ⇒ Subtype D Δ (Γ.kill γ) σ_c σ_p          -- ⭐ ≡ TransAll
```
⭐ **laneFR2's criterion is the right one and it decides this case against the route**: the two
rows differ in exactly the way it says — *the binder list* — and the difference is that one has
IHs at the legs it must compose and the other has none.

## ⛔ SCOPE — what this does and does not settle
* ⛔ It settles **`PartnerForget`'s `mutBorrow` row**, which §5 asked for: it does **not** close
  unconditionally, and its residue is `↔ TransAll`.
* ⛔ It does **not** claim `PartnerForget` fails at the other 18 rules; several plainly close
  (`refl`, `shrBorrow`, the loan rules — `forgetHalf`'s pattern generalises).  ⭐ **One row
  failing is enough**: a `motive_1` conjunct must be supplied at **every** constructor.
* ⛔ It does **not** touch `mutBorrow`'s **compR** row, which laneFR2 correctly flagged as
  unexamined by it — ⭐ but that row is `BundleCasesRest.bundle_mutBorrow`, **proved
  unconditionally in live at checkpoint 3**, and it is **not** one of the four blocked rows.
-/

end PartnerForgetStep
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.PartnerForgetStep.forgettable_mutBorrow_iff
#print axioms BorrowCheck.BC.PartnerForgetStep.forgetHalf
#print axioms BorrowCheck.BC.PartnerForgetStep.transAll_of_mutBorrowLegP
#print axioms BorrowCheck.BC.PartnerForgetStep.mutBorrowLegP_of_transAll
#print axioms BorrowCheck.BC.PartnerForgetStep.mutBorrowLegP_iff_transAll
end Audit
