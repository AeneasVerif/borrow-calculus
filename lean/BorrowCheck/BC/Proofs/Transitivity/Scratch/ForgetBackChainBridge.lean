import BorrowCheck.BC.Proofs.Transitivity.Scratch.BundleGapShape
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTTrans

/-! # ⭐ THE SHIPPED BRIDGE LANDS ON THE GAP — ⛔ **AND IT IS A MOVE, NOT A ROUTE**

`Forgettable.of_subtype_of_forgetBack` (`Transitivity/SubtypeTTrans.lean:94`) is
axiom-clean and its conclusion is `ForgetBackAll` modulo two well-formedness
hypotheses.  §1 wires it all the way to this lane's four conditional cases, so the
bridge is **real and one-directional**: `ForgetBackChain` ⇒ all four `Bundle`s.

⛔ §2 is why that is not progress.

## ⛔⛔ THE CENSUS — `ForgetBackChain` HAS **ZERO** INHABITANTS

Every mention of `ForgetBackChain` in the tree, with no exceptions:

| site | what it is |
|---|---|
| `SubtypeTTrans.lean:57` | the `abbrev` itself |
| `SubtypeTTrans.lean:94` | `of_subtype_of_forgetBack` — takes it as a **parameter** |
| `SubtypeTTrans.lean:134` | a docstring for `ForgetBackFuel` |
| `SubtypeTTrans.lean:151` | `ForgetBackChain.ofFuel` — a **producer from `ForgetBackFuel`** |
| `SubtypeTCompose.lean:14` | a docstring |

⇒ ⛔ **nothing inhabits it, and nothing inhabits `ForgetBackFuel` either** (its only
two mentions are its own `abbrev` and `ofFuel`).

⭐⭐ **The census discriminates — a positive control was run.**  The identical grep
shape, applied to the *sibling* obligation `ComposeChain`, returns **seven**
inhabitants: `composeChain` (`SubtypeTCompose.lean:2143`, the `sorry`-tainted one)
plus five conditional producers in `Scratch/` and `ComposeChain.ofFuel`.
⇒ **the search finds inhabitants when they exist**; for `ForgetBackChain` there
are none to find.

## ⭐⭐⭐ THE VERDICT — the bridge is clean for **exactly the reason this lane's own
cases are clean**

`of_subtype_of_forgetBack` is `[propext, Classical.choice, Quot.sound]` because it
takes the hole **as a parameter** — the identical discipline as
`BundleGap.bundle_bot_of` taking `ForgetBackAll`, and as all nineteen declarations
in `TransPortCasesAudit`.
⇒ ⚠ **conditional cleanliness is not evidence of inhabitability.**  *"Twelve
axiom-clean constants produce it, all conditional"* describes a **scaffold**, and a
scaffold is clean whether or not anything can stand in it.

⛔ **And the move is to a STRICTLY STRONGER obligation, not a lateral rename:**

| | `BundleGap.ForgetBackAll` | `ForgetBackChain` |
|---|---|---|
| sort | `Prop` | **`Type`** |
| stated over | `Subtype`, `Forgettable` | **`GenChain`, `ForgettableT`** — the `Type`-valued machinery |
| well-formedness | none | **two** hypotheses |
| direction proved below | ⟸ implied by the other | ⇒ implies the other |
| converse | needs a `Subtype` from a `GenChain`, i.e. **`ComposeChain`** | — |

⇒ ⭐ `ForgetBackChain ⇒ ForgetBackAll` is proved in §1.  The converse is **not**
available: a `GenChain` is not a `Subtype` until it is *composed*, and composing it
**is `ComposeChain`** — the very thing `composeFuel`'s open arm is blocking.
⇒ ⛔ **the bridge trades an open `Prop` for an open `Type` that implies it and is
stated over more machinery.**  It is a **move to a harder hole**.

## ⚠ WHAT WOULD MAKE IT A ROUTE, NAMED
⭐ Exactly one thing: **an inhabitant of `ForgetBackFuel` that does not consume
`composeFuel`.**  `ForgetBackFuel` is a `RootedForget` recursion whose third fuel
component is `st.chain.mass + st.hf.size`; its `mutBorrow`-shaped step is the same
three-leg obligation `BundleGapShape.MutBorrowLegFuelled` describes, and that is
`↔ TransAll`.  ⛔ **Until such an inhabitant exists, `ForgetBackChain` is the same
hole under a different name and a larger type.**
-/

namespace BorrowCheck.BC
namespace ForgetBackChainBridge

open TransPortInfra BundleElim BundleCasesRest

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — THE BRIDGE, WIRED TO ALL FOUR CONSUMERS

⭐ Each theorem below **elaborates**, so the chain
`ForgetBackChain → PartnerForget → Bundle` is checked, not asserted. -/

/-- ⭐ **The bridge.**  `Forgettable.of_subtype_of_forgetBack` needs the *partner's*
    well-formedness; `Subtype.wellFormed_iff` (an `↔`, measured `sorryAx`-free)
    transports it from the rule's own source.  ⇒ the well-formedness side
    condition is **free**, exactly as reported. -/
theorem partnerForget_of_forgetBackChain (fb : ForgetBackChain) (hD : D.WellFormed)
    {Γ : LftCtx} {x : Value} (hwf : x.WellFormed D Δ) :
    PartnerForget D Δ Γ x :=
  fun _ g hf =>
    Forgettable.of_subtype_of_forgetBack fb hD ((g.wellFormed_iff hD).mpr hwf) g hf

/-- …and therefore `ForgetBackAll`'s job is done wherever a source is well formed. -/
theorem bundle_bot_ofChain (fb : ForgetBackChain) (hD : D.WellFormed)
    {Γ : LftCtx} {v₀ v₁ τ τ_b : Value} (he₀ : v₀ = τ) (he₁ : v₁ = .bot τ_b)
    (hfg : Forgettable D Δ Γ false τ) (hcp : Compat D τ_b τ)
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  exact bundle_bot hD rfl he₁ hfg hcp
    (partnerForget_of_forgetBackChain fb hD hwf) hwf

theorem bundle_mutBorrowDeadRight_ofChain (fb : ForgetBackChain) (hD : D.WellFormed)
    {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ_p τ_c : Value}
    (he₁ : v₁ = .mutBorrow α τ_p τ_c) (hdead : LftDead Γ α)
    (hfg : Forgettable D Δ Γ false v₀) (hpc : Compat D τ_p τ_c)
    (hcp : Compat D v₀ (.mutBorrow α τ_p τ_c))
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ :=
  bundle_mutBorrowDeadRight hD he₁ hdead hfg hpc hcp
    (partnerForget_of_forgetBackChain fb hD hwf) hwf

theorem bundle_shrBorrowDeadRight_ofChain (fb : ForgetBackChain) (hD : D.WellFormed)
    {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ : Value}
    (he₁ : v₁ = .shrBorrow α τ) (hdead : LftDead Γ α)
    (hfg : Forgettable D Δ Γ false v₀) (hcp : Compat D v₀ (.shrBorrow α τ))
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ :=
  bundle_shrBorrowDeadRight hD he₁ hdead hfg hcp
    (partnerForget_of_forgetBackChain fb hD hwf) hwf

theorem bundle_mutLoanRight_ofChain (fb : ForgetBackChain) (hD : D.WellFormed)
    {Γ : LftCtx} {v₀ v₁ τ τ' : Value} {α : Option Lifetime}
    (he₀ : v₀ = τ) (he₁ : v₁ = .mutLoan α τ')
    (hr : Subtype D Δ (Γ.kill α) τ τ')
    (hfg : Forgettable D Δ Γ true τ)
    (ih : Bundle D Δ (Γ.kill α) τ τ')
    (ihInnerForget : ForgetBack D Δ (Γ.kill α) τ τ')
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  exact bundle_mutLoanRight hD rfl he₁ hr hfg ih ihInnerForget
    (partnerForget_of_forgetBackChain fb hD hwf) hwf

/-! ## §2 — ⛔ THE HOLE MOVED, IT DID NOT CLOSE

The four theorems above are **conditional on `fb : ForgetBackChain`**, and §0's
census shows nothing inhabits it.  ⇒ they stand in exactly the relation to the
problem that `BundleGap.bundle_bot_of` and its siblings already did — ⛔ **the
same four cases, a different open parameter.**

⭐ The one honest gain is **information**: the gap is now known to be reachable
from a *shipped* obligation with a *shipped* bridge, so a future inhabitant of
`ForgetBackFuel` closes this lane's four rows with no further work here. -/

end ForgetBackChainBridge
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetBackChainBridge.partnerForget_of_forgetBackChain
#print axioms BorrowCheck.BC.ForgetBackChainBridge.bundle_bot_ofChain
#print axioms BorrowCheck.BC.ForgetBackChainBridge.bundle_mutBorrowDeadRight_ofChain
#print axioms BorrowCheck.BC.ForgetBackChainBridge.bundle_shrBorrowDeadRight_ofChain
#print axioms BorrowCheck.BC.ForgetBackChainBridge.bundle_mutLoanRight_ofChain
-- ⭐ the two objects the bridge consumes, audited in this lane's own cone.
#print axioms BorrowCheck.BC.Forgettable.of_subtype_of_forgetBack
#print axioms BorrowCheck.BC.Subtype.wellFormed_iff
end Audit
