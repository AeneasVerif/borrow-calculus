/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvMirrorDispatch —
  **a scratch experiment, not part of the construction.**

  §67 of `reports/report-nodes-gate-agent.md`.  §66.8 item 3 advised, for the one
  residue row §66 left open — the **invariant borrow mirror** — to "settle
  `composeForgetGateInv` first: it is the arm most likely to claim the shape,
  exactly as `composeAdt` turned out to claim `the_wall`".

  This module settles it, and the answer is **negative**: `composeForgetGateInv`
  **declines** the shape, for a reason that is general and needs no witness
  chain.  The arm requires `GenChain.forgetGateBack?` to succeed on *both*
  halves, and `forgetGateBack?` reads the chain's **last** element; the mirror's
  forward half ends in the *congruence*, which is not a gated rule.

  So `composeForgetGateInv` is **not** the `composeAdt` of this row, and the
  §66.5 question — does the shape reach the fallback? — is not answered by it.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`** and
  **no `axiom`**.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace InvMirrorDispatch

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — "the last element is not a gated rule"

`GenChain.forgetGateBack?` (`ForgetBack.lean:880`) walks to the chain's last
element and reads `Gen.asForgetGate?` there; every earlier element is only
*crossed*, by `forgetBack`.  So the whole walk is `none` as soon as the last
element is not one of the three bare-forgettability rules. -/

/-- **The chain's last element is not a forget-back gate.** -/
def GenChain.LastNotGate {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asForgetGate? = none
  | _, _, .cons _ t => GenChain.LastNotGate t

/-- **`forgetGateBack?` declines a chain whose last element is not a gate.**
    Induction on the chain; the `cons` case is `none`-propagation through the
    walk's own recursive call, and the well-formedness argument it manufactures
    is instantiated from the induction hypothesis, which quantifies over it. -/
theorem forgetGateBack?_eq_none_of_lastNotGate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ),
      GenChain.LastNotGate c → GenChain.forgetGateBack? hD gc c hwa = none
  | _, _, .single g, _, h => by
      simp only [GenChain.forgetGateBack?]
      exact h
  | _, _, .cons g t, hwa, h => by
      simp only [GenChain.forgetGateBack?]
      rw [forgetGateBack?_eq_none_of_lastNotGate hD gc t _ h]

/-! ## §2 — the arm declines

`composeForgetGateInv` (`SubtypeTCompose.lean:1660`) asks `forgetGateBack?` of
**both** `w.1.covHalf` and `w.1.reverse.covHalf`, and glues with
`SubtypeVT.invariant`.  One `none` is enough to sink it. -/

/-- **`composeForgetGateInv` declines whenever the forward covariant half's last
    element is not a gated rule.** -/
theorem composeForgetGateInv_eq_none (hD : D.WellFormed) {p : Variance}
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (w : Normalised c) (hp : p = .invariant)
    (h : GenChain.LastNotGate (hp ▸ w.1 : GenChain D Δ Γ .invariant a b).covHalf)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGateInv hD hwa hwb c w rec = none := by
  subst hp
  simp only [composeForgetGateInv]
  rw [forgetGateBack?_eq_none_of_lastNotGate hD _ _ hwa h]

/-! ## §3 — the borrow mirror's forward half ends in a congruence

The invariant borrow mirror is, forwards, *gate ; congruence* (§66.5c): the
`Subtype-MutableBorrow` (or `-SharedBorrow`) congruence is the **last** element.
`SubtypeVT.asForgetGate?` serves only `Subtype-Bot`,
`Subtype-MutableBorrow-Dead-Right` and `Subtype-SharedBorrow-Dead-Right`
(`ForgetBack.lean:160–182`), so a congruence there is `none`, and §1 sinks the
walk.

Both facts below are proved on a `Gen.base` invariant element, which is what
`GenChain.covHalf` projects: `covHalf` builds `.base (.covariant g.denote.out_inv.1)`
and on a `base` element `denote` is the identity. -/

/-- A **mutable-borrow congruence** is not a forget-back gate, at the covariant
    reading `covHalf` produces. -/
theorem asForgetGate?_mutBorrow_none {v₀ v₁ : Value} {α β : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c : Value} (h₀ : v₀ = .mutBorrow α τ_p τ_c)
    (h₁ : v₁ = .mutBorrow β τ'_p τ'_c) (hle : LftGe Γ α β)
    (hp : SubtypeT D Δ Γ τ'_p τ_p) (hc : SubtypeT D Δ Γ τ_c τ'_c) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (SubtypeVT.covariant (SubtypeT.mutBorrow h₀ h₁ hle hp hc))).asForgetGate?
      = none := rfl

/-- A **shared-borrow congruence** is not one either. -/
theorem asForgetGate?_shrBorrow_none {v₀ v₁ : Value} {α β : Option Lifetime}
    {τ τ' : Value} (h₀ : v₀ = .shrBorrow α τ) (h₁ : v₁ = .shrBorrow β τ')
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ') :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (SubtypeVT.covariant (SubtypeT.shrBorrow h₀ h₁ hle hss))).asForgetGate?
      = none := rfl

/-- **On a two-element invariant chain whose second element is a mutable-borrow
    congruence, `covHalf`'s last element is not a gate** — so §2 fires and
    `composeForgetGateInv` declines.  This is the invariant borrow mirror's exact
    shape, with the *gate* first and the congruence last. -/
theorem lastNotGate_of_mutBorrow_second {a m b : Value}
    (g : Gen D Δ Γ .invariant a m)
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (h₀ : m = .mutBorrow α τ_p τ_c) (h₁ : b = .mutBorrow β τ'_p τ'_c)
    (hle : LftGe Γ α β) (hpr : SubtypeT D Δ Γ τ'_p τ_p)
    (hcu : SubtypeT D Δ Γ τ_c τ'_c) (hrev : SubtypeT D Δ Γ b m) :
    GenChain.LastNotGate
      (GenChain.covHalf (GenChain.cons g
        (GenChain.single (Gen.base
          (SubtypeVT.invariant (SubtypeT.mutBorrow h₀ h₁ hle hpr hcu) hrev))))) :=
  rfl

end InvMirrorDispatch
end BorrowCheck.BC
