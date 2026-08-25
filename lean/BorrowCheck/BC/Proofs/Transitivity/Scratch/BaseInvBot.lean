/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.BaseInvBot —
  ⭐ **laneQuant — the reachable `bot` invariant element IS `HasElemViewQ`.**

  `BotReach.lean` proves an INVARIANT `Subtype-Bot` element (`BotHole.invBotElem`)
  is **reachable** and fails every `HasElemView` disjunct
  (`reached_head_not_hasElemView`).  That looked like a coverage hole for
  `blockView`.  ⭐ It is NOT: `invBotElem = base(invariant (bot-gate) (bot-gate))`
  — **both** halves are `Subtype-Bot` gates — so it is `IsInvGated` (the
  both-forget-gate marker), hence `HasElemViewQ`.  `blockView` uses `HasElemViewQ`,
  not `HasElemView`, so the element is served.

  ⇒ **The `base`@invariant `bot` gate is NOT a gate-cross** — both halves are `bot`
  gates, so it is `IsInvGated` (clause 1).

  ⚠⚠ **SCOPE CORRECTION (ADDENDUM 5/6): this does NOT generalise to the BORROW
  deadRight gates.**  `IsInvGated` has clauses only for `asForgetGate?` (bot /
  mutBorrowDeadRight / shrBorrowDeadRight) and the LOAN families — **no `mutBorrow`
  / `shrBorrow` congruence clause.**  So `base(invariant (mutBorrowDeadRight)
  (mutBorrow-congruence))` — inhabited (the `mutBorrow` congruence rule needs only
  `LftGe`, not a live lifetime, `SubtypeT.lean:38`) — fires `asForgetGate?` on ONE
  half only ⇒ **NOT `IsInvGated`, a genuine gate-cross**.  `laneGapInv`'s
  `mutBorrowDead_le_imp_dead` forces the neighbour dead but does NOT close this
  (there is no borrow `IsInvGated` clause to reach).  So the `bot` result below is
  gate-specific; the borrow deadRight gate rows are OPEN.  See
  `reports/report-laneQuant-viewed.md` ADDENDUM 6.

  ⛔ Nothing here edits any off-limits module.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BotHole
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Both

namespace BorrowCheck.BC
namespace BaseInvBot

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐⭐ **The reachable invariant `bot` element is invariant-gated.**  Both halves
    of `invBotElem` are `Subtype-Bot` gates, so `asForgetGate?` fires on each
    (`rfl`); `IsInvGated` clause 1. -/
theorem invBotElem_isInvGated {τ_b τ_c : Value} (h : Compat D τ_c τ_b) :
    Gen.IsInvGated (BotHole.invBotElem (D := D) (Δ := Δ) (Γ := Γ) h) :=
  Or.inl ⟨rfl, rfl, rfl⟩

/-- ⭐⭐⭐ **…hence it IS `HasElemViewQ`** — the `BotReach` "hole" is served by the
    invariant marker, not by any of the fifteen shipped views. -/
theorem invBotElem_hasElemViewQ {τ_b τ_c : Value} (h : Compat D τ_c τ_b)
    (hnr : (BotHole.invBotElem (D := D) (Δ := Δ) (Γ := Γ) h).isRefl? = none) :
    Gen.HasElemViewQ (BotHole.invBotElem (D := D) (Δ := Δ) (Γ := Γ) h) hnr :=
  Or.inr (invBotElem_isInvGated h)

end BaseInvBot
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BaseInvBot.invBotElem_isInvGated
#print axioms BorrowCheck.BC.BaseInvBot.invBotElem_hasElemViewQ
end Audit
