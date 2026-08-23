/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvMutLoanRightReach —
  ⛔⛔ **A polarity-only shape with NO claimant arm, and it is REACHABLE.**

  Claimant-arm census (see report): the forget-right trio (invariant
  `bot`/`mutBorrowDeadRight`/`shrBorrowDeadRight`) is served by
  `composeForgetGateInv` (`SubtypeTCompose.lean:1719`) via a CONJUNCTIVE
  both-halves-gate reading (bc-widening's held `IsGated` widening).  ⛔ But
  `invMutLoanRight = .invariant (mutLoanRight) (bot)` is MIXED: its `mutLoanRight`
  half does NOT gate, so `composeForgetGateInv` DECLINES it
  (`InvPolarityProbe.invMutLoanRight_fails_conjunctive_clause`), and
  `composeMutLoanRight`/`Contra` are covariant/contravariant only.  **No shipped
  arm serves it.**

  Here it is REACHABLE — an `adtArg` descent from a covariant entry, landing
  invariant at `DeclCtx.empty` (BotReach's route), with the invariant type
  argument being the `invMutLoanRight` element.

  ⇒ The polarity route is NOT closed by widening the view layer alone: this shape
  needs a NEW ARM (`composeMutLoanRightInv`).

  Fully machine-checked, no `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvPolarityProbe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BotReach

namespace BorrowCheck.BC
namespace InvMutLoanRightReach

open BotReach

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-- The underlying invariant `SubtypeVT` of `InvPolarityProbe.invMutLoanRight`. -/
def invMLRvt (Y : Value) :
    SubtypeVT E Δ Γ .invariant (.bot Y) (.mutLoan none (.bot Y)) :=
  SubtypeVT.invariant
    (SubtypeT.mutLoanRight (v₀ := .bot Y) (v₁ := .mutLoan none (.bot Y))
      rfl rfl (SubtypeT.refl rfl) (ForgettableT.bot rfl))
    (SubtypeT.bot (v₀ := .mutLoan none (.bot Y)) (v₁ := .bot Y) rfl rfl
      (ForgettableT.mutLoan rfl (ForgettableT.bot rfl) (Or.inr LftDead.empty))
      (Compat.symm (Compat.mutLoan rfl (Compat.bot rfl (Compat.refl rfl)))))

/-- A non-refl invariant element at `.mutLoan none (.bot Y)`, the entry's second
    type-argument premise so the chain's endpoints match. -/
def midVt (Y : Value) :
    SubtypeVT E Δ Γ .invariant (.mutLoan none (.bot Y)) (.mutLoan none (.bot Y)) :=
  SubtypeVT.invariant
    (SubtypeT.mutLoan (v₀ := .mutLoan none (.bot Y)) (v₁ := .mutLoan none (.bot Y))
      rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl))
    (SubtypeT.mutLoan (v₀ := .mutLoan none (.bot Y)) (v₁ := .mutLoan none (.bot Y))
      rfl rfl (LftLe.refl rfl) (SubtypeT.refl rfl))

/-- First parent element: `Subtype-Adt` carrying `invMLRvt`. -/
def parent0 (T : String) (Y : Value) :
    SubtypeT E Δ Γ (.adt T [] [.bot Y]) (.adt T [] [.mutLoan none (.bot Y)]) :=
  SubtypeT.adt (T := T) (αs := []) (αs' := [])
    (τs := [.bot Y]) (τs' := [.mutLoan none (.bot Y)])
    rfl rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact invMLRvt (Δ := Δ) (Γ := Γ) Y)

/-- Second parent element: `Subtype-Adt` carrying `midVt`, endpoints matching. -/
def parent1 (T : String) (Y : Value) :
    SubtypeT E Δ Γ (.adt T [] [.mutLoan none (.bot Y)]) (.adt T [] [.mutLoan none (.bot Y)]) :=
  SubtypeT.adt (T := T) (αs := []) (αs' := [])
    (τs := [.mutLoan none (.bot Y)]) (τs' := [.mutLoan none (.bot Y)])
    rfl rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact midVt (Δ := Δ) (Γ := Γ) Y)

/-- The compose entry chain. -/
def entryChainMLR (T : String) (Y : Value) :
    GenChain E Δ Γ .covariant (.adt T [] [.bot Y]) (.adt T [] [.mutLoan none (.bot Y)]) :=
  .cons (Gen.base (SubtypeVT.covariant (parent0 (Δ := Δ) (Γ := Γ) T Y)))
    (.single (Gen.base (SubtypeVT.covariant (parent1 (Δ := Δ) (Γ := Γ) T Y))))

theorem entryChainMLR_reachable (T : String) (Y : Value) :
    (entryChainMLR (Δ := Δ) (Γ := Γ) T Y).Reachable :=
  GenChain.Reachable.entry _ _

theorem entryChainMLR_asAdtArg?_isSome (T : String) (Y : Value) :
    (entryChainMLR (Δ := Δ) (Γ := Γ) T Y).asAdtArg?.isSome = true := rfl

theorem reachable_args0 (T : String) (Y : Value)
    (ar) (ha : ar ∈ (entryChainMLR (Δ := Δ) (Γ := Γ) T Y).asAdtArg?)
    (hj : 0 < ar.2.2.1.length) (hj' : 0 < ar.2.2.2.2.1.length) :
    GenChain.Reachable (ar.2.2.2.2.2.2.2.args 0 hj hj') :=
  GenChain.Reachable.adtArg _ (entryChainMLR_reachable T Y) ar ha 0 hj hj'

/-- ✅✅ **The reached invariant chain has `invMLRvt` at its HEAD**, by `rfl`. -/
theorem reached_chain_head (T : String) (Y : Value)
    (hs : (entryChainMLR (Δ := Δ) (Γ := Γ) T Y).asAdtArg?.isSome = true) :
    (((entryChainMLR (Δ := Δ) (Γ := Γ) T Y).asAdtArg?).get hs).2.2.2.2.2.2.2.args 0
        Nat.zero_lt_one Nat.zero_lt_one
      = .cons (Gen.base (invMLRvt (Δ := Δ) (Γ := Γ) Y))
          (.single (Gen.base (midVt (Δ := Δ) (Γ := Γ) Y))) := rfl

/-- The reached chain, named. -/
def invMLRchain (Y : Value) :
    GenChain E Δ Γ .invariant (.bot Y) (.mutLoan none (.bot Y)) :=
  .cons (Gen.base (invMLRvt (Δ := Δ) (Γ := Γ) Y))
    (.single (Gen.base (midVt (Δ := Δ) (Γ := Γ) Y)))

/-- ⛔⛔ **REACHABLE.** -/
theorem invMLRchain_reachable (Y : Value) :
    (invMLRchain (Δ := Δ) (Γ := Γ) Y).Reachable := by
  have hs := entryChainMLR_asAdtArg?_isSome (Δ := Δ) (Γ := Γ) "T" Y
  have hr := reachable_args0 (Δ := Δ) (Γ := Γ) "T" Y
    (((entryChainMLR (Δ := Δ) (Γ := Γ) "T" Y).asAdtArg?).get hs)
    (Option.get_mem hs) Nat.zero_lt_one Nat.zero_lt_one
  rwa [reached_chain_head (Δ := Δ) (Γ := Γ) "T" Y hs] at hr

/-- ✅ **`Normal`** — both elements are bases. -/
theorem invMLRchain_normal (Y : Value) : (invMLRchain (Δ := Δ) (Γ := Γ) Y).Normal :=
  ⟨rfl, rfl⟩

/-- ✅ **`NoRefl`** — neither element is a refl redex. -/
theorem invMLRchain_noRefl (Y : Value) : (invMLRchain (Δ := Δ) (Γ := Γ) Y).NoRefl :=
  ⟨rfl, rfl⟩

/-- ⛔⛔⛔ **THE VERDICT.**  `invMLRchain` is `Reachable`, `Normal`, `NoRefl`; its
    HEAD is read by NO `HasElemView` disjunct
    (`InvPolarityProbe.invMutLoanRight_not_hasElemView`); and it fails the
    CONJUNCTIVE both-halves-gate clause `composeForgetGateInv` needs
    (`InvPolarityProbe.invMutLoanRight_fails_conjunctive_clause`).  No shipped arm
    serves it — so the view layer alone cannot close the polarity route; this
    shape needs a NEW ARM. -/
theorem invMLRchain_not_allElemView (Y : Value)
    (hnr : (invMLRchain (Δ := Δ) (Γ := Γ) Y).NoRefl) :
    ¬ (invMLRchain (Δ := Δ) (Γ := Γ) Y).AllElemView hnr := by
  intro h
  exact InvPolarityProbe.invMutLoanRight_not_hasElemView (D := E) (Δ := Δ) (Γ := Γ)
    Y hnr.1 h.1

#print axioms invMLRchain_reachable
#print axioms invMLRchain_not_allElemView

end InvMutLoanRightReach
end BorrowCheck.BC
