/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.NormalResidue —
  ⛔⛔ **`Normal` closes the BLOCK route but NOT the POLARITY route.**

  §407's escape hatch: `hev` is required of the NORMALISED chain `w.1`, and
  `Gen.handOut?` fires on `subst⟨.var⟩` / `subst⟨.lit⟩` / `subst⟨.bot⟩`
  (machine-checked: `ho_lit`/`ho_var`/`ho_bot` below), so the block-over-
  non-viewable counterexample of `ReachableBlockScalar.lean` is NOT `Normal` and
  is excluded from `hev`'s domain.  ✅ That much of the escape hatch is real.

  ⛔ BUT `Gen.handOut?` matches ONLY `subst`/`flip`/`both` — it does NOT touch a
  `base` element (`ho_base_none`).  The §395 polarity route lands on an unread
  **`base`**: an INVARIANT `Subtype-Bot` element, reachable via `Reachable.adtArg`
  (`BotReach.reachable_invariant_of_adtArg`).  A chain of such bases is
  `Reachable`, `Normal`, `NoRefl`, `FlipFree`, `AllUses NDS` — and STILL fails
  `AllElemView`.

  ⇒ **`Reachable ∧ Normal ∧ NoRefl → AllElemView` is FALSE.**  `Normal` is not the
  common exclusion for both routes.  The polarity route needs the view layer
  widened (or a separate `IsGated`-style handle), exactly as §395 recommended.

  Fully machine-checked, no `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BotReach
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace NormalResidue

open BotReach
open GlobalCoverage

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — `handOut?` fires on exactly the non-viewable `subst` unfoldings. -/

variable {D : DeclCtx}

/-- ✅ `handOut?` **fires** on a block over a literal. -/
theorem ho_lit {p : Variance} (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l) αs αs' τs τs'
      hv hwf har hα hτsh hok ps).handOut?.isSome = true := rfl

/-- ✅ `handOut?` **fires** on a block over a type variable. -/
theorem ho_var {p : Variance} (T_d : TypeDecl) (x : String)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.var x) αs αs' τs τs'
      hv hwf har hα hτsh hok ps).handOut?.isSome = true := rfl

/-- ✅ `handOut?` **fires** on a block over `⊥`. -/
theorem ho_bot {p : Variance} (T_d : TypeDecl) (σ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.bot σ) αs αs' τs τs'
      hv hwf har hα hτsh hok ps).handOut?.isSome = true := rfl

/-- ✅ `handOut?` **declines** a block over a mutable loan (a viewable
    unfolding) — so such a block is `Normal`-compatible, and it IS read
    (`GlobalCoverage` §2).  Complementarity, one side. -/
theorem ho_mutLoan_none {p : Variance} (T_d : TypeDecl) (α : Option Lifetime)
    (σ : Value) (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutLoan α σ) αs αs' τs τs'
      hv hwf har hα hτsh hok ps).handOut? = none := rfl

/-- ⛔ `handOut?` **declines EVERY `base` element** — it matches only
    `subst`/`flip`/`both`.  So `Normal` cannot exclude any base, including the
    unread polarity ones. -/
theorem ho_base_none {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    (Gen.base h).handOut? = none := rfl

/-! # §2 — the reachable, `Normal`, unread INVARIANT `⊥` chain. -/

/-- The reachable invariant chain `BotReach` builds: two invariant `Subtype-Bot`
    bases. -/
def botChain (u : Value) : GenChain E Δ Γ .invariant (.bot u) (.bot u) :=
  .cons (Gen.base (invBotVT (Δ := Δ) (Γ := Γ) u))
    (.single (Gen.base (invBotVT (Δ := Δ) (Γ := Γ) u)))

/-- ✅ **Reachable** — via `Reachable.adtArg`, identified with the `BotReach`
    descent. -/
theorem botChain_reachable (u : Value) : (botChain (Δ := Δ) (Γ := Γ) u).Reachable := by
  have hs := entryChain_asAdtArg?_isSome (Δ := Δ) (Γ := Γ) "T" u
  have hr := reachable_invariant_of_adtArg (Δ := Δ) (Γ := Γ) "T" u
    (((entryChain (Δ := Δ) (Γ := Γ) "T" u).asAdtArg?).get hs)
    (Option.get_mem hs) 0 Nat.zero_lt_one Nat.zero_lt_one
  rwa [reached_chain_is_the_bot_chain (Δ := Δ) (Γ := Γ) "T" u hs] at hr

/-- ✅ **`Normal`** — both elements are `base`s, so `handOut? = none` throughout. -/
theorem botChain_normal (u : Value) : (botChain (Δ := Δ) (Γ := Γ) u).Normal :=
  ⟨rfl, rfl⟩

/-- ✅ **`NoRefl`** — a `Subtype-Bot` element is not a reflexivity redex. -/
theorem botChain_noRefl (u : Value) : (botChain (Δ := Δ) (Γ := Γ) u).NoRefl :=
  ⟨rfl, rfl⟩

/-- ⛔⛔ **…yet `AllElemView` FAILS on it** — its head is read by no view
    (`BotReach.reached_head_not_hasElemView`). -/
theorem botChain_not_allElemView (u : Value)
    (hnr : (botChain (Δ := Δ) (Γ := Γ) u).NoRefl) :
    ¬ (botChain (Δ := Δ) (Γ := Γ) u).AllElemView hnr := by
  intro h
  exact reached_head_not_hasElemView (Δ := Δ) (Γ := Γ) u hnr.1 h.1

/-- ⛔⛔⛔ **THE VERDICT.**  `Normal` does NOT rescue `hev`: there is a chain that
    is `Reachable`, `Normal` and `NoRefl` on which `AllElemView` still fails.  So
    `Reachable ∧ Normal ∧ NoRefl → AllElemView` is FALSE — the escape hatch
    closes the block route (`ho_lit`/`ho_var`/`ho_bot`) but leaves the §395
    polarity route (unread `base` elements, untouched by `handOut?`,
    `ho_base_none`) wide open. -/
theorem reachable_normal_noRefl_allElemView_is_false :
    ¬ (∀ {a b : Value} (c : GenChain E Δ Γ .invariant a b),
        c.Reachable → c.Normal → ∀ (hnr : c.NoRefl), c.AllElemView hnr) := by
  intro H
  exact botChain_not_allElemView (Δ := Δ) (Γ := Γ) (.lit .i32)
    (botChain_noRefl _)
    (H _ (botChain_reachable _) (botChain_normal _) (botChain_noRefl _))

#print axioms botChain_reachable
#print axioms reachable_normal_noRefl_allElemView_is_false

end NormalResidue
end BorrowCheck.BC
