/-
  Scratch.BotReach — is an INVARIANT `Subtype-Bot` element REACHABLE?

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.  ⛔ None of `Step/Loans.lean`, `MutBorrowBlk*`,
  `MutBorrowFlipRepoint.lean`, `Eleventh*`, `ComposeTable.lean`,
  `HoleCompare.lean`, `SectionBAdjudication.lean` touched.

  `Scratch/BotHole.lean` left one question open, flagged there as not shown:

    [MC] `inv_botElem_not_hasElemView` — at INVARIANT all fifteen `HasElemView`
    disjuncts decline, and `inv_bot_gap_inhabited` is a CLOSED term.
    ⛔ But "inhabited as a `Gen`" is not "reachable in a chain `composeFuel` sees".

  ## The verdict: ⛔ REACHABLE — the gap is real work, not a curiosity

  Two facts, both `rfl`:

  1. `TypeDecl.tyVarVariance` is **total with default `.invariant`**
     (`Declarations.lean:171` — `(T_d.typeVars[j]?.map …).getD .invariant`), and
     `DeclCtx.lookup` is **total with default `TypeDecl.default`**
     (`:143`), whose `typeVars` is `[]` (`:124`).  So at `DeclCtx.empty` **every
     type parameter of every type name is invariant**, definitionally.
  2. `Variance.compose .covariant .invariant = .invariant`
     (`Declarations.lean:41` — `| .covariant, v => v`).

  `Reachable.adtArg` (`SubtypeTReachable.lean:113`) concludes reachability of
  `AdtArgsChain.args j`, whose type is
  `GenChain D Δ Γ (p.compose ((D.lookup T).tyVarVariance j)) …`
  (`Step/Adt.lean:1494`).  ⚠⚠ So **at `DeclCtx.empty` every `adtArg` descent from
  the covariant entry lands at INVARIANT**, and the element it lands on is the
  parent's own type-argument premise — `Gen.baseAdtArgs` is
  `args j := .base (h.descAdt.2.2.2.1 j hj hj')` (`Step/Adt.lean:1075`), i.e. the
  premise is handed through unchanged.

  Choose that premise to be the invariant `Subtype-Bot` element of `BotHole` and
  the chain `composeFuel` recurses into contains an element no view reads.

  ⚠ `Reachable` is an explicit OVER-approximation (`NoDeclSub.lean:15`), which
  cuts the convenient way here: membership is what I need, and membership is the
  easy direction.  I did not have to prove non-membership of anything.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BotHole
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable

namespace BorrowCheck.BC
namespace BotReach

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-- The empty declaration context — every lookup returns `TypeDecl.default`. -/
abbrev E : DeclCtx := DeclCtx.empty

/-! ## §1 — at `DeclCtx.empty` every type parameter is INVARIANT -/

/-- **`tyVarVariance` defaults to `.invariant`.**  Not a quirk of this file: it
    is how the function is *defined* to behave off the declared range. -/
theorem tyVarVariance_empty (T : String) (j : Nat) :
    (E.lookup T).tyVarVariance j = .invariant := rfl

/-- ⚠⚠ **…so every `adtArg` descent from a COVARIANT chain lands at INVARIANT.**
    This is the whole reachability argument in one `rfl`. -/
theorem adtArg_variance_empty (T : String) (j : Nat) :
    Variance.compose .covariant ((E.lookup T).tyVarVariance j) = .invariant := rfl

/-! ## §2 — the parent: a covariant `adt ≤ adt` whose type argument is the
     invariant `Subtype-Bot` element -/

/-- The invariant `Subtype-Bot` comparison, as a `SubtypeVT`.  This is the
    underlying derivation of `BotHole.invBotElem` at `τ_c = τ_b = u`, i.e. of the
    closed term `BotHole.inv_bot_gap_inhabited` is stated at. -/
def invBotVT (u : Value) : SubtypeVT E Δ Γ .invariant (.bot u) (.bot u) :=
  SubtypeVT.invariant
    (SubtypeT.bot (v₀ := .bot u) (v₁ := .bot u) rfl rfl (ForgettableT.bot rfl)
      (BotHole.compat_bot_swap (Compat.refl rfl)))
    (SubtypeT.bot (v₀ := .bot u) (v₁ := .bot u) rfl rfl (ForgettableT.bot rfl)
      (BotHole.compat_bot_swap (Compat.refl rfl)))

/-- **A covariant `Subtype-Adt` element carrying that invariant premise.**  One
    type argument, no lifetimes. -/
def parentAdt (T : String) (u : Value) :
    SubtypeT E Δ Γ (.adt T [] [.bot u]) (.adt T [] [.bot u]) :=
  SubtypeT.adt (T := T) (αs := []) (αs' := []) (τs := [.bot u]) (τs' := [.bot u])
    rfl rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact invBotVT (Δ := Δ) (Γ := Γ) u)

/-- **The compose entry chain**, built exactly as `Reachable.entry` demands:
    `.cons (.base h₀) (.single (.base h₁))`, both covariant `base` elements. -/
def entryChain (T : String) (u : Value) :
    GenChain E Δ Γ .covariant (.adt T [] [.bot u]) (.adt T [] [.bot u]) :=
  .cons (Gen.base (SubtypeVT.covariant (parentAdt (Δ := Δ) (Γ := Γ) T u)))
    (.single (Gen.base (SubtypeVT.covariant (parentAdt (Δ := Δ) (Γ := Γ) T u))))

/-- ✅ …and it is reachable, by the entry constructor itself. -/
theorem entryChain_reachable (T : String) (u : Value) :
    (entryChain (Δ := Δ) (Γ := Γ) T u).Reachable :=
  GenChain.Reachable.entry _ _

/-! ## §3 — ⛔ the verdict -/

/-- ⛔⛔ **AN INVARIANT CHAIN IS REACHABLE.**

    Whatever `asAdtArg?` returns on the reachable entry chain, its `args j` is a
    reachable chain — and by §1 that chain's polarity is `.invariant`, so the
    statement below is *about* an invariant chain, definitionally.

    ⚠ Stated over the `ar` that `asAdtArg?` actually produces, so no membership
    is assumed that the descent does not already provide. -/
theorem reachable_invariant_of_adtArg (T : String) (u : Value)
    (ar) (ha : ar ∈ (entryChain (Δ := Δ) (Γ := Γ) T u).asAdtArg?)
    (j : Nat) (hj : j < ar.2.2.1.length) (hj' : j < ar.2.2.2.2.1.length) :
    GenChain.Reachable (ar.2.2.2.2.2.2.2.args j hj hj') :=
  GenChain.Reachable.adtArg _ (entryChain_reachable T u) ar ha j hj hj'

/-- ✅ **The descent fires** — `asAdtArg?` is `some` on the entry chain, by
    `rfl`.  Without this the theorem above would be vacuous. -/
theorem entryChain_asAdtArg?_isSome (T : String) (u : Value) :
    (entryChain (Δ := Δ) (Γ := Γ) T u).asAdtArg?.isSome = true := rfl

/-- ⛔⛔⛔ **THE VERDICT: an INVARIANT chain is REACHABLE.**  Existential form, so
    there is nothing left to instantiate. -/
theorem exists_reachable_invariant_chain (T : String) (u : Value) :
    ∃ (a b : Value) (c : GenChain E Δ Γ .invariant a b), c.Reachable := by
  have hs := entryChain_asAdtArg?_isSome (Δ := Δ) (Γ := Γ) T u
  refine ⟨_, _, _, reachable_invariant_of_adtArg T u
    (((entryChain (Δ := Δ) (Γ := Γ) T u).asAdtArg?).get hs)
    (Option.get_mem hs) 0 ?_ ?_⟩ <;> exact Nat.zero_lt_one

/-- ✅✅ **…and the element it reaches is EXACTLY the one no view reads.**

    The reached chain is `.cons (.base (invBotVT u)) (.single (.base (invBotVT u)))`
    — by `rfl`, so the identification is definitional, not up to some transport.
    `invBotVT u` is the underlying `SubtypeVT` of `BotHole.invBotElem` at
    `τ_c = τ_b = u`, i.e. of the closed term `BotHole.inv_bot_gap_inhabited`. -/
theorem reached_chain_is_the_bot_chain (T : String) (u : Value)
    (hs : (entryChain (Δ := Δ) (Γ := Γ) T u).asAdtArg?.isSome = true) :
    (((entryChain (Δ := Δ) (Γ := Γ) T u).asAdtArg?).get hs).2.2.2.2.2.2.2.args 0
        Nat.zero_lt_one Nat.zero_lt_one
      = .cons (Gen.base (invBotVT (Δ := Δ) (Γ := Γ) u))
          (.single (Gen.base (invBotVT (Δ := Δ) (Γ := Γ) u))) := rfl

/-- ⛔⛔ **Therefore a chain `composeFuel` recurses into contains an element that
    fails every `HasElemView` disjunct**, and `AllElemView` fails on it.

    `BotHole.inv_botElem_not_hasElemView` is that failure; this is its address. -/
theorem reached_head_not_hasElemView (u : Value)
    (hnr : (Gen.base (invBotVT (Δ := Δ) (Γ := Γ) u)).isRefl? = none) :
    ¬ Gen.HasElemView (Gen.base (invBotVT (Δ := Δ) (Γ := Γ) u)) hnr := by
  intro h
  simp only [Gen.HasElemView] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

end BotReach
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BotReach.tyVarVariance_empty
#print axioms BorrowCheck.BC.BotReach.adtArg_variance_empty
#print axioms BorrowCheck.BC.BotReach.invBotVT
#print axioms BorrowCheck.BC.BotReach.parentAdt
#print axioms BorrowCheck.BC.BotReach.entryChain
#print axioms BorrowCheck.BC.BotReach.entryChain_reachable
#print axioms BorrowCheck.BC.BotReach.reachable_invariant_of_adtArg
#print axioms BorrowCheck.BC.BotReach.entryChain_asAdtArg?_isSome
#print axioms BorrowCheck.BC.BotReach.exists_reachable_invariant_chain
#print axioms BorrowCheck.BC.BotReach.reached_chain_is_the_bot_chain
#print axioms BorrowCheck.BC.BotReach.reached_head_not_hasElemView
end Audit
