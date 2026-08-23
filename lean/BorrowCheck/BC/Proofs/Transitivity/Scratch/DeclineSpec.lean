/-
  Scratch.DeclineSpec — the DECLINE SET of `composeFuel`'s dispatch, specified
  precisely, `Fresh`-guarded, and instantiable by a sister lane.

  Owner: lane `laneguard3`.  Report: `reports/report-laneguard-decline-spec.md`.

  ⚠ NEW MODULE — the supervisor must register it in `Scratch.lean`; until then
  `lake build Scratch` does not see it (RULE 55).

  ## What this module is for

  `composeFuel` (`SubtypeTCompose.lean:1963`) dispatches over **nineteen** arms
  and falls through to `sorry` at `:2101`.  The **decline set** is the set of
  states on which every one of the nineteen answers `none`.  The deciding
  question of the endgame is whether that set is inhabited by a state that is
  `Reachable ∧ Fresh ∧ normalised`.

  Three things are supplied here:

  * `AllArmsDecline` — the nineteen `= none` conjuncts, in dispatch order, each
    with the arm's own argument list.  ⛔ Nineteen, not eighteen: an
    eighteen-conjunct version omits `composeMutLoanRightInv` and is therefore
    an UNDER-specification (a witness of it need not be a decline witness).
  * `Decline` — the same thing as a **`Type`-valued structure**, so that every
    field projects.  ⚠ It carries `Normalised c` and `ComposeRec` — both are
    `Type`s — so a `Prop`-valued structure is impossible here: Lean refuses to
    generate a projection for a data field of a `Prop`.  `Reachable` and `Fresh`
    are fields, so RULE 59 is enforced by the type: a witness cannot skip them.
  * `ComposeRec.ofFuel` — ⭐ the recursion parameter is **free**.  A sister lane
    does not have to invent a `ComposeRec`; `composeFuel` itself is one at every
    triple.

  No `sorry`, no `axiom`, no `native_decide` in this module.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace DeclineSpec

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-! ## §1 — ⭐ the recursion parameter is FREE

`ComposeRec D Δ m` (`ForgetBack.lean:302`) is **total**: it returns a
`SubtypeVT`, not an `Option`.  Two consequences, both load-bearing:

* no arm's *decline* can depend on the value of `rec` — `rec` reaches the guards
  only through `FrozenGC.X = (c.comp₁, c.decl, c.mass)`, which is a function of
  `c` alone (`FrozenGC.splice?`'s `dite` mentions `gc.X` and never `gc.gcRec`,
  `ForgetBack.lean:1341-1350`);
* `ComposeRec D Δ m` is **inhabited at every `m`**, by `composeFuel` itself,
  because `composeFuel` accepts `Nat.le_refl _` for all three fuel bounds and
  ignores the caller's `MLt`.  So "produce a `rec`" is never an obstruction to
  instantiating the decline set.
-/

/-- ⭐ **`composeFuel` is a `ComposeRec` at every triple.**  The `MLt` argument
    is discarded: the fuel is re-taken from the child's own measure.

    ⛔⛔ **AXIOM WARNING — read before using this to instantiate anything.**
    `composeFuel` contains the fall-through `sorry` (`SubtypeTCompose.lean:2101`),
    so `#print axioms ComposeRec.ofFuel` reports
    `[propext, sorryAx, Classical.choice, Quot.sound]`.  ⇒ **a "proof" that the
    decline set is inhabited which supplies `rec := ComposeRec.ofFuel` is
    circular**: it assumes the very `sorry` it claims is necessary.  This is why
    `Decline` below quantifies over `rec` **universally** instead of carrying
    one — which is sound because a decline does not depend on `rec` at all. -/
noncomputable def ComposeRec.ofFuel (hD : D.WellFormed) (m : Nat × Nat × Nat) :
    ComposeRec D Δ m :=
  fun c' hr' hf' hwa' hwb' _ =>
    composeFuel c'.comp₁ c'.decl c'.mass hD hwa' hwb' c' hr' hf'
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-! ## §2 — the nineteen arms, in dispatch order

Every conjunct is the arm applied to exactly the arguments `composeFuel` gives
it (`SubtypeTCompose.lean:1973-2095`), read from the `match` chain at source.
-/

/-- **The decline set's defining condition: all nineteen arms answer `none`.**

    Dispatch order, with each arm's own argument list — note that
    `composeShrBorrow` takes neither `hr`, `hf` nor `rec`, and that the three
    `forgetGate*` arms take no `hr`/`hf`. -/
def AllArmsDecline (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Prop :=
  composeBox hwa hwb c hr hf w rec = none ∧
  composeTuple hwa hwb c hr hf w rec = none ∧
  composeAdt hwa hwb c hr hf w rec = none ∧
  composeField hD hwa hwb c hr hf w rec = none ∧
  composeMutLoan hwa hwb c hr hf w rec = none ∧
  composeShrLoan hwa hwb c hr hf w rec = none ∧
  composeMutBorrow hwa hwb c hr hf w rec = none ∧
  composeShrBorrow hD hwa c w = none ∧
  composeMutLoanSame hwa hwb c hr hf w rec = none ∧
  composeShrLoanRight hwa hwb c hr hf w rec = none ∧
  composeMutLoanDeadLeft hwa hwb c hr hf w rec = none ∧
  composeShrLoanDeadLeft hwa hwb c hr hf w rec = none ∧
  composeMutLoanRight hwa hwb c hr hf w rec = none ∧
  composeMutLoanRightContra hwa hwb c hr hf w rec = none ∧
  composeForgetGate hD hwa c w rec = none ∧
  composeForgetGateContra hD hwb c w rec = none ∧
  composeForgetGateInv hD hwa hwb c w rec = none ∧
  composeMutLoanRightInv hD hwa hwb c hr hf w rec = none ∧
  composeLoanCancel hwa hwb c hr hf w rec = none

/-! ## §3 — the decline set, as a case-analysable `Type`

⚠ **Why `Type` and not `Prop`.**  `Normalised c` (`SubtypeTReachable.lean:45`)
is a `Subtype` of `GenChain`, i.e. **data**, and `ComposeRec` is a Π-type into
`SubtypeVT`, also data.  A `Prop`-valued structure carrying either field is
rejected — *"failed to generate projection … for the 'Prop'-valued type, field
must be a proof"*.  So the structure lives in `Type` and inhabitation is taken
with `Nonempty` where a `Prop` is wanted.
-/

/-- ⭐⭐ **A decline witness.**  Every hypothesis of the fall-through is a field,
    so `RULE 59` is enforced by the type: `hr : c.Reachable` and `hf : c.Fresh`
    cannot be skipped, and `hnorm` pins `w` to be *the* chain `composeFuel`
    actually dispatches on rather than an arbitrary `Normalised` witness. -/
structure Decline (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) : Type where
  /-- The declaration context is well formed. -/
  hD : D.WellFormed
  /-- The left endpoint is well formed. -/
  hwa : a.WellFormed D Δ
  /-- The right endpoint is well formed. -/
  hwb : b.WellFormed D Δ
  /-- The chain `composeFuel` was called on. -/
  c : GenChain D Δ Γ p a b
  /-- ⚠ RULE 59 — the chain is one `composeFuel`'s construction reaches. -/
  hr : c.Reachable
  /-- ⚠ RULE 59 — the chain has distinct birth stamps. -/
  hf : c.Fresh
  /-- The normalised chain the dispatch runs on. -/
  w : Normalised c
  /-- ⭐ …and it is the one `composeFuel` itself computes, not an arbitrary
      `Normalised` witness.  Without this a "decline witness" does not show that
      `composeFuel` reaches its fall-through. -/
  hnorm : GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) = .inr w
  /-- All nineteen arms decline, **for every** recursion parameter.
      ⭐ Universally quantified rather than carrying one, because (i) a decline
      never depends on `rec` (`ComposeRec` is total — it returns a `SubtypeVT`,
      not an `Option` — so `rec` reaches the guards only through
      `FrozenGC.X = (c.comp₁, c.decl, c.mass)`), and (ii) the only `ComposeRec`
      supplier in the tree is `composeFuel`, which is `sorry`-tainted; carrying
      one would make every witness depend on `sorryAx`. -/
  decline : ∀ (crec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    AllArmsDecline hD hwa hwb c hr hf w crec

/-- **The deciding question, as a `Prop`.**  `laneep3` proves this (or refutes
    it); an exclusion closing H1/H3 is exactly its negation at the relevant
    polarity. -/
def DeclineInhabited (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∃ (Γ : LftCtx) (p : Variance) (a b : Value), Nonempty (Decline D Δ Γ p a b)

/-- **The weak form**, without the `hnorm` tie and at one recursion parameter —
    what a search over dispatch guards naturally produces.  ⚠ It is strictly
    weaker in two ways: `w` need not be the normalisation `composeFuel`
    computes, and it existentially quantifies a `ComposeRec`, whose only
    supplier in the tree is the `sorry`-tainted `composeFuel`. -/
def DeclineInhabitedWeak (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∃ (Γ : LftCtx) (p : Variance) (a b : Value) (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    AllArmsDecline hD hwa hwb c hr hf w rec

/-- The honest form implies the weak form — ⚠ **only** by paying
    `ComposeRec.ofFuel`, hence `sorryAx`.  That is exactly the circularity the
    universally-quantified `decline` field exists to avoid: prove the honest
    form, never the weak one. -/
theorem declineInhabitedWeak_of_declineInhabited
    (h : DeclineInhabited D Δ) : DeclineInhabitedWeak D Δ := by
  obtain ⟨Γ, p, a, b, ⟨d⟩⟩ := h
  exact ⟨Γ, p, a, b, d.hD, d.hwa, d.hwb, d.c, d.hr, d.hf, d.w,
    ComposeRec.ofFuel d.hD _, d.decline _⟩

/-! ## §4 — ⭐ the twelve polarity-forced declines, each by `rfl`

⛔ Not read off a docstring.  Six of the nineteen arms begin `cases p` and their
off-polarity branches are literally `exact none`
(`SubtypeTCompose.lean:1609`, `:1610`, `:1664`, `:1688`, `:1714`, `:1715`,
`:1734`, `:1740`, `:1761`, `:1762`, `:1798`, `:1799`).  Each of the twelve is
proved here by `rfl` on the **actual** guard, following `Scratch/Row3.lean`.

⇒ At every polarity **four of those six arms are `none` by construction**, so
the decline set never has to be argued for them:

| polarity | of the six polarity-cased arms, the ones that can fire |
|---|---|
| `covariant` | `composeMutLoanRight`, `composeForgetGate` |
| `contravariant` | `composeMutLoanRightContra`, `composeForgetGateContra` |
| `invariant` | `composeForgetGateInv`, `composeMutLoanRightInv` |
-/

section Rfl
variable (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)

theorem composeMutLoanRight_none_contra
    (c : GenChain D Δ Γ .contravariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRight hwa hwb c hr hf w rec = none := rfl

theorem composeMutLoanRight_none_inv
    (c : GenChain D Δ Γ .invariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRight hwa hwb c hr hf w rec = none := rfl

theorem composeMutLoanRightContra_none_cov
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRightContra hwa hwb c hr hf w rec = none := rfl

theorem composeMutLoanRightContra_none_inv
    (c : GenChain D Δ Γ .invariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRightContra hwa hwb c hr hf w rec = none := rfl

theorem composeForgetGate_none_contra
    (c : GenChain D Δ Γ .contravariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGate hD hwa c w rec = none := rfl

theorem composeForgetGate_none_inv
    (c : GenChain D Δ Γ .invariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGate hD hwa c w rec = none := rfl

theorem composeForgetGateContra_none_cov
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGateContra hD hwb c w rec = none := rfl

theorem composeForgetGateContra_none_inv
    (c : GenChain D Δ Γ .invariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGateContra hD hwb c w rec = none := rfl

theorem composeForgetGateInv_none_cov
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGateInv hD hwa hwb c w rec = none := rfl

theorem composeForgetGateInv_none_contra
    (c : GenChain D Δ Γ .contravariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGateInv hD hwa hwb c w rec = none := rfl

theorem composeMutLoanRightInv_none_cov
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRightInv hD hwa hwb c hr hf w rec = none := rfl

theorem composeMutLoanRightInv_none_contra
    (c : GenChain D Δ Γ .contravariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRightInv hD hwa hwb c hr hf w rec = none := rfl

end Rfl

/-! ## §4b — ⭐⭐ THE TWO EMPTINESS LEVERS ARE EXACT COMPLEMENTS

Two levers exist in the corpus and no lane connects them:

* **L1** — `FrozenGC.splice_free_of_decl_lt` (`ForgetBack.lean:1418`): at a gate
  entry with `gc.X.2.1 > 0` the splice's `MLt` is discharged with **no mass
  comparison**;
* **L2** — `Coverage.coveredOrMutLoanRightOrForgetGate` (`Scratch/FrontWalk.lean:515`):
  a covariant coverage trichotomy, whose domain restriction is
  `c.AllUses GenKinds.noSubst`.

They are **complements**: `GenKinds.noSubst = ⟨False, True, True, True⟩`
(`Scratch/CovBaseResidue.lean:260`) forbids only `subst`, and a `subst` element
contributes `sizeOf σ > 0` to `decl` (`SubtypeTMeasure.lean:779`).  So
`c.decl = 0` **gives L2's hypothesis for free**, and `c.decl > 0` is L1's
region.  There is no third case. -/

/-- A `Gen` whose `declSize` is `0` uses **neither** symbolic block: both
    `subst` and `declSub` charge `sizeOf` of a `Value`, which is positive
    (`Value.sizeOf_pos`, `Step/Normalise.lean`).  Stated for an arbitrary
    constructor set that permits `flip` and `both`, so it instantiates to
    `GenKinds.noBlock`, `GenKinds.noDeclSub` **and** `GenKinds.noSubst`
    (the last is defined in `Scratch/CovBaseResidue.lean:260`; this module does
    not import it, to keep its cone at `SubtypeTCompose`). -/
theorem elem_uses_of_declSize_eq_zero {S : GenKinds} (hfS : S.flip) (hbS : S.both) :
    ∀ {p' : Variance} {a b : Value} (g : Gen D Δ Γ p' a b),
      g.declSize = 0 → g.Uses S
  | _, _, _, .base _, _ => trivial
  | _, _, _, .subst _ σ _ _ _ _ _ _ _ _ _ _ _, h => by
      simp only [Gen.declSize] at h
      exact absurd h (Nat.ne_of_gt (Value.sizeOf_pos σ))
  | _, _, _, .declSub _ σ_c _ _ _ _ _ _ _ _ _ _ _, h => by
      simp only [Gen.declSize] at h
      exact absurd h (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Value.sizeOf_pos σ_c)
        (Nat.le_add_right _ _)))
  | _, _, _, .flip g, h => by
      simp only [Gen.declSize] at h
      exact ⟨hfS, elem_uses_of_declSize_eq_zero hfS hbS g h⟩
  | _, _, _, .both g g', h => by
      simp only [Gen.declSize] at h
      exact ⟨hbS,
        elem_uses_of_declSize_eq_zero hfS hbS g (Nat.eq_zero_of_add_eq_zero_right h),
        elem_uses_of_declSize_eq_zero hfS hbS g' (Nat.eq_zero_of_add_eq_zero_left h)⟩

/-- ⭐⭐ **`decl = 0` gives L2's domain restriction for free.**  Hence the two
    published emptiness levers partition the covariant domain: `c.decl = 0` is
    exactly where `Coverage.coveredOrMutLoanRightOrForgetGate` applies (it binds
    `c.AllUses GenKinds.noSubst`, and `noSubst.flip = noSubst.both = True`), and
    `c.decl > 0` is exactly where `FrozenGC.splice_free_of_decl_lt` applies. -/
theorem chain_uses_of_decl_eq_zero {S : GenKinds} (hfS : S.flip) (hbS : S.both) :
    ∀ {p' : Variance} {a b : Value} (c : GenChain D Δ Γ p' a b),
      c.decl = 0 → c.AllUses S
  | _, _, _, .single g, h => elem_uses_of_declSize_eq_zero hfS hbS g h
  | _, _, _, .cons g t, h => by
      simp only [GenChain.decl] at h
      exact ⟨elem_uses_of_declSize_eq_zero hfS hbS g
          (Nat.eq_zero_of_add_eq_zero_right h),
        chain_uses_of_decl_eq_zero hfS hbS t (Nat.eq_zero_of_add_eq_zero_left h)⟩

/-- The `GenKinds.noBlock` instance, spelled out. -/
theorem chain_noBlock_of_decl_eq_zero (c : GenChain D Δ Γ p a b)
    (h : c.decl = 0) : c.AllUses GenKinds.noBlock :=
  chain_uses_of_decl_eq_zero trivial trivial c h

/-- ⛔ **…and the complementary lever is unavailable at the compose entry.**
    `GenChain.Reachable.entry` (`SubtypeTReachable.lean:74`) builds
    `.cons (.base h₀) (.single (.base h₁))`, and `Gen.declSize (.base _) = 0`,
    so **every entry chain has `decl = 0`** — L1's free case can never close the
    top-level question, only a descendant's. -/
theorem entry_decl_eq_zero (h₀ : SubtypeVT D Δ Γ .covariant a b)
    {c₂ : Value} (h₁ : SubtypeVT D Δ Γ .covariant b c₂) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).decl = 0 :=
  rfl

/-- …so L2's domain restriction holds at every compose entry. -/
theorem entry_noBlock (h₀ : SubtypeVT D Δ Γ .covariant a b)
    {c₂ : Value} (h₁ : SubtypeVT D Δ Γ .covariant b c₂) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).AllUses
      GenKinds.noBlock :=
  chain_noBlock_of_decl_eq_zero _ (entry_decl_eq_zero h₀ h₁)

/-! ## §5 — the covariant decline set, with the twelve free conjuncts discharged

At `p = .covariant`, four of the nineteen conjuncts of `AllArmsDecline` are
theorems, so a witness only has to exhibit the other fifteen.  `declineCov`
states those fifteen; `allArmsDecline_of_cov` promotes it. -/

/-- The fifteen conjuncts that are **not** free at `covariant`. -/
def DeclineCov (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Prop :=
  composeBox hwa hwb c hr hf w rec = none ∧
  composeTuple hwa hwb c hr hf w rec = none ∧
  composeAdt hwa hwb c hr hf w rec = none ∧
  composeField hD hwa hwb c hr hf w rec = none ∧
  composeMutLoan hwa hwb c hr hf w rec = none ∧
  composeShrLoan hwa hwb c hr hf w rec = none ∧
  composeMutBorrow hwa hwb c hr hf w rec = none ∧
  composeShrBorrow hD hwa c w = none ∧
  composeMutLoanSame hwa hwb c hr hf w rec = none ∧
  composeShrLoanRight hwa hwb c hr hf w rec = none ∧
  composeMutLoanDeadLeft hwa hwb c hr hf w rec = none ∧
  composeShrLoanDeadLeft hwa hwb c hr hf w rec = none ∧
  composeMutLoanRight hwa hwb c hr hf w rec = none ∧
  composeForgetGate hD hwa c w rec = none ∧
  composeLoanCancel hwa hwb c hr hf w rec = none

/-- ⭐ **The four polarity-forced conjuncts are free at `covariant`.** -/
theorem allArmsDecline_of_cov {hD : D.WellFormed} {hwa : a.WellFormed D Δ}
    {hwb : b.WellFormed D Δ} {c : GenChain D Δ Γ .covariant a b}
    {hr : c.Reachable} {hf : c.Fresh} {w : Normalised c}
    {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (h : DeclineCov hD hwa hwb c hr hf w rec) :
    AllArmsDecline hD hwa hwb c hr hf w rec :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    composeMutLoanRightContra_none_cov hwa hwb c hr hf w rec,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    composeForgetGateContra_none_cov hD hwb c w rec,
    composeForgetGateInv_none_cov hD hwa hwb c w rec,
    composeMutLoanRightInv_none_cov hD hwa hwb c hr hf w rec,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## §5d — ⭐⭐ GAP (b): THE CONSTRUCTOR-INDEX MECHANISM, AND WHY IT IS EMPTY

`composeField`'s view is `GenChain.asAdtField? hD (Value.fieldCtor a b) w.1`
(`SubtypeTCompose.lean:1296`) — **one** constructor index, computed from the
*chain's* endpoints, tested against **every** element.  And each element demands
its **own** index (`Step/Fields.lean:1846-1866`, `:2229-2238`):
`baseAdtFields?` has `if hc : w.ctor = ctor`, the `subst` case has
`if h : m = ctor`, and the `.adt` fallback `adtBlockFields?` (`:1733`) is a
`dite` on `AdtBlockOk D Δ T αs αs' τs τs' ctor`.
⇒ a decline needs an **index mismatch**.  Read at the rule signatures
(`SubtypeT.lean:160-197`), no mismatch is constructible:

* `SubtypeT.cons` : `.cons T n …` ≤ `.cons T n …` — **the same `n` on both sides**;
* `SubtypeT.consAdt` : `.cons T n …` ≤ `.adt T …` — index only on the left, and
  the value is folded from there on;
* `SubtypeT.adtStruct` : `.adt T …` ≤ `.cons T **0** …` **with**
  `(D.lookup T).constructors.length = 1` — the index is the literal `0` *and* the
  declaration is forced to be a struct, so `0` is the only in-range index at all.

⇒ every `cons`-shaped value in a chain carries the **same** index, and
`Value.fieldCtor` (`SubtypeTCompose.lean:259-262`) reads exactly that index off
whichever endpoint is a `cons`.  The `rfl` facts are below. -/

section FieldCtor
variable {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}

/-- `fieldCtor` reads the **left** endpoint's constructor index when it has one. -/
theorem fieldCtor_left (b : Value) :
    Value.fieldCtor (.cons T n αs τs υs) b = n := rfl

/-- …and the right endpoint's when the left is folded. -/
theorem fieldCtor_right_of_adt {T' : String} {βs : List (Option Lifetime)}
    {σs : List Value} :
    Value.fieldCtor (.adt T' βs σs) (.cons T n αs τs υs) = n := rfl

/-- …and `0` when neither endpoint is a constructor value — the all-folded case,
    which is `composeAdt`'s (arm 3), not `composeField`'s. -/
theorem fieldCtor_adt_adt {T' T'' : String} {βs γs : List (Option Lifetime)}
    {σs ρs : List Value} :
    Value.fieldCtor (.adt T' βs σs) (.adt T'' γs ρs) = 0 := rfl

end FieldCtor

/-! ## §5c — ⭐⭐⭐ THE `rec`-DRIVEN DECLINE IS CONFINED TO `decl = 0`

`laneep3` established that the decline is driven by `rec`: the gate walk feeds
`rec`'s **unbounded** output back as an element of the chain the next budget test
measures.  ⚠ That result is about **mass**.  This section shows the confinement
it implies, because `MLt` is **lexicographic** and `decl` is tested *before*
`mass`:

* the splice input is `k = ccw.append (.cons (Gen.base X) pc)`
  (`ForgetBack.lean:1379-1381`, `:1399-1401`), where `X` is the gate output —
  the term `rec` produced, of arbitrary size;
* `X` enters `k` **only** under `Gen.base`, and `Gen.declSize (.base _) = 0`
  **unconditionally** (`SubtypeTMeasure.lean:779`);
* ⇒ `k.decl` does not mention `X` at all (`spliceChain_decl_eq` below);
* ⇒ whenever the gate-entry chain carries a block (`gc.X.2.1 > 0`) and the two
  halves are block-free, `MLt`'s **`decl` disjunct** fires and the splice
  succeeds — **however large `rec`'s output is**
  (`splice_fires_indep_of_gate_output`).

⇒ ⭐ **`c.decl > 0` is immune to the `rec` feedback**, and the whole `rec`-driven
decline lives in `c.decl = 0` — which, by §4b, is exactly the region where the
covariant coverage trichotomy applies.  The partition of §4b therefore *survives*
the re-scoping and **localises** it. -/

section SpliceDecl
variable {Γ' : LftCtx}

/-- `decl` is additive along `GenChain.append`. -/
theorem decl_append :
    ∀ {x m y : Value} (c₁ : GenChain D Δ Γ' .covariant x m)
      (c₂ : GenChain D Δ Γ' .covariant m y),
      (c₁.append c₂).decl = c₁.decl + c₂.decl
  | _, _, _, .single _, _ => by simp only [GenChain.append, GenChain.decl]
  | _, _, _, .cons _ t, c₂ => by
      simp only [GenChain.append, GenChain.decl, decl_append t c₂]
      omega

/-- ⭐⭐ **The gate output cannot raise the splice input's `decl`.**  The right
    side does not mention `X`: whatever `rec` returned, it enters the spliced
    chain under `Gen.base`, which charges `declSize = 0`. -/
theorem spliceChain_decl_eq {x m n y : Value}
    (ccw : GenChain D Δ Γ' .covariant x m) (X : SubtypeVT D Δ Γ' .covariant m n)
    (pc : GenChain D Δ Γ' .covariant n y) :
    (ccw.append (GenChain.cons (Gen.base X) pc)).decl = ccw.decl + pc.decl := by
  rw [decl_append]
  simp only [GenChain.decl, Gen.declSize]
  omega

/-- ⭐⭐⭐ **The splice fires regardless of what `rec` returned**, as soon as the
    gate-entry chain carried a block and the two halves are block-free.  No mass
    comparison occurs, so `laneep3`'s size feedback cannot reach this case. -/
theorem splice_fires_indep_of_gate_output {x m n y : Value} (gc : FrozenGC D Δ)
    (ccw : GenChain D Δ Γ' .covariant x m) (X : SubtypeVT D Δ Γ' .covariant m n)
    (pc : GenChain D Δ Γ' .covariant n y)
    (hccw : ccw.decl = 0) (hpc : pc.decl = 0)
    (hcomp : (ccw.append (GenChain.cons (Gen.base X) pc)).comp₁ ≤ gc.X.1)
    (hpos : 0 < gc.X.2.1)
    (hR : (ccw.append (GenChain.cons (Gen.base X) pc)).Reachable)
    (hF : (ccw.append (GenChain.cons (Gen.base X) pc)).Fresh)
    (hwx : x.WellFormed D Δ) (hwy : y.WellFormed D Δ) :
    (gc.splice? (ccw.append (GenChain.cons (Gen.base X) pc))).isSome = true := by
  refine gc.splice?_isSome _ ⟨hR, hF, hwx, hwy, ?_⟩
  refine gc.splice_free_of_decl_lt _ hcomp ?_
  rw [spliceChain_decl_eq, hccw, hpc]
  exact hpos

/-- ⛔ **The contrapositive — the shape of every `rec`-driven decline.**  If the
    splice declines while its two halves are block-free and its node bound holds,
    then the gate-entry chain carried **no** block: `gc.X.2.1 = 0`. -/
theorem gate_entry_decl_eq_zero_of_splice_none {x m n y : Value}
    (gc : FrozenGC D Δ) (ccw : GenChain D Δ Γ' .covariant x m)
    (X : SubtypeVT D Δ Γ' .covariant m n) (pc : GenChain D Δ Γ' .covariant n y)
    (hccw : ccw.decl = 0) (hpc : pc.decl = 0)
    (hcomp : (ccw.append (GenChain.cons (Gen.base X) pc)).comp₁ ≤ gc.X.1)
    (hR : (ccw.append (GenChain.cons (Gen.base X) pc)).Reachable)
    (hF : (ccw.append (GenChain.cons (Gen.base X) pc)).Fresh)
    (hwx : x.WellFormed D Δ) (hwy : y.WellFormed D Δ)
    (hno : gc.splice? (ccw.append (GenChain.cons (Gen.base X) pc)) = none) :
    gc.X.2.1 = 0 := by
  by_contra hpos
  have := splice_fires_indep_of_gate_output gc ccw X pc hccw hpc hcomp
    (Nat.pos_of_ne_zero hpos) hR hF hwx hwy
  rw [hno] at this
  exact absurd this (by simp)

end SpliceDecl

/-! ## §5b — ⭐⭐ THE THREE "UNSERVED" RULES ARE SERVED, BY `rfl` ON THE ACTUAL GUARD

A supervisory bulletin (2026-08-23 ~20:50) proposes that `SubtypeT.bot`,
`SubtypeT.mutBorrowDeadRight` and `SubtypeT.shrBorrowDeadRight` have **no**
serving arm, since there is no `composeBot`.  ⛔ **They are served**, by arms
15/16/17 — the arm is keyed on the rules' shared *premise shape* (a bare
`ForgettableT` about the left value), not on a rule name.

The whole chain of guards, discharged by `rfl` on the real definitions rather
than argued from the docstrings (`Scratch/Row3.lean`'s standard):
`Gen.asForgetGate?` → `GenChain.forgetGateBack?` → `GenChain.forgetGateBackOr?`
→ **`composeForgetGate`**. -/

section GateServed
variable {τ τ_b τ_p τ_c : Value} {α : Option Lifetime}

/-- ✅ **`Subtype-Bot` IS read by the gate view.** -/
theorem bot_asForgetGate_isSome
    (hb : b = .bot τ_b) (hfb : ForgettableT D Δ Γ false a) (hc : Compat D τ_b a) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.bot rfl hb hfb hc))).asForgetGate?.isSome = true := by
  subst hb; rfl

/-- ✅ **`Subtype-MutableBorrow-Dead-Right` IS read by the gate view.** -/
theorem mutBorrowDeadRight_asForgetGate_isSome
    (hb : b = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α)
    (hfb : ForgettableT D Δ Γ false a) (hpc : Compat D τ_p τ_c)
    (hc : Compat D a (.mutBorrow α τ_p τ_c)) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.mutBorrowDeadRight hb hd hfb hpc hc))).asForgetGate?.isSome
      = true := rfl

/-- ✅ **`Subtype-SharedBorrow-Dead-Right` IS read by the gate view.** -/
theorem shrBorrowDeadRight_asForgetGate_isSome
    (hb : b = .shrBorrow α τ) (hd : LftDead Γ α)
    (hfb : ForgettableT D Δ Γ false a) (hc : Compat D a (.shrBorrow α τ)) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.shrBorrowDeadRight hb hd hfb hc))).asForgetGate?.isSome
      = true := rfl

/-- ✅ …and the chain-level view inherits it at a one-element chain, which is
    `GenChain.forgetGateBack?`'s `.single` equation verbatim. -/
theorem single_forgetGateBack_isSome_of_gate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) (g : Gen D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ) (hg : g.asForgetGate?.isSome = true) :
    (GenChain.forgetGateBack? hD gc (GenChain.single g) hwa).isSome = true := hg

/-- ✅ …and so does the walk fallback, whose `.single` equation is the same. -/
theorem single_forgetGateBackWalk_isSome_of_gate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) (g : Gen D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ) (hg : g.asForgetGate?.isSome = true) :
    (GenChain.forgetGateBackWalk? hD gc (GenChain.single g) hwa).isSome = true := hg

/-- ✅✅ …and so does the **dispatched** view arm 15 actually guards on. -/
theorem single_forgetGateBackOr_isSome_of_gate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) (g : Gen D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ) (hg : g.asForgetGate?.isSome = true) :
    (GenChain.forgetGateBackOr? hD gc (GenChain.single g) hwa).isSome = true := by
  simp only [GenChain.forgetGateBackOr?]
  split
  · rfl
  · exact single_forgetGateBackWalk_isSome_of_gate hD gc g hwa hg

/-- ⛔ **NOT VACUOUS** (RULE 47's companion check): a `Subtype-Box` element is
    read by the gate view at neither end, so the theorems above say something. -/
theorem box_asForgetGate_eq_none :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.box (τ := τ) (τ' := τ) rfl rfl
        (SubtypeT.refl rfl)))).asForgetGate? = none := rfl

end GateServed

/-! ## §6 — the view obligation a serving arm would owe

`composeForgetGate`'s success value is `some (v.1 v.2 (Compat.refl rfl))`
(`SubtypeTCompose.lean:1712`).  The builder `v.1` is handed over by
`Gen.asForgetGate?` at the chain's last element, so it is **already available**
whenever the chain ends in a gate.  The only datum a serving arm has to produce
is `v.2` — the chain's LEFT-endpoint forgettability. -/

/-- ⭐ **The whole obligation of an arm serving a covariant forget-gate
    decline**: the left endpoint's forgettability.  Everything else — the rule,
    the builder, the compatibility — is already in hand. -/
def ServingArmObligation (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (a : Value) :
    Type := ForgettableT D Δ Γ false a

/-- …and it **suffices**: given the gate builder at the chain's last element and
    the left endpoint's forgettability, the composite is the shipped gate rule
    applied at `a` with `Compat.refl`.  No new rule and no new conclusion — so a
    serving arm adds no soundness surface. -/
def servingArm_reduces
    (v : (({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ .covariant x b)) ×' ForgettableT D Δ Γ false a)
    (hfa : ServingArmObligation D Δ Γ a) : SubtypeVT D Δ Γ .covariant a b :=
  v.1 hfa (Compat.refl rfl)

/-! ## §7 — axiom audit

`#print axioms` on every named result, so that `lake env lean … | grep -E
"error|sorryAx"` is a *meaningful* verdict on this file (a `sorryAx` would be
printed here and caught by the grep). -/

#print axioms ComposeRec.ofFuel
#print axioms declineInhabitedWeak_of_declineInhabited
#print axioms composeMutLoanRight_none_contra
#print axioms composeMutLoanRight_none_inv
#print axioms composeMutLoanRightContra_none_cov
#print axioms composeMutLoanRightContra_none_inv
#print axioms composeForgetGate_none_contra
#print axioms composeForgetGate_none_inv
#print axioms composeForgetGateContra_none_cov
#print axioms composeForgetGateContra_none_inv
#print axioms composeForgetGateInv_none_cov
#print axioms composeForgetGateInv_none_contra
#print axioms composeMutLoanRightInv_none_cov
#print axioms composeMutLoanRightInv_none_contra
#print axioms elem_uses_of_declSize_eq_zero
#print axioms chain_uses_of_decl_eq_zero
#print axioms chain_noBlock_of_decl_eq_zero
#print axioms entry_decl_eq_zero
#print axioms entry_noBlock
#print axioms allArmsDecline_of_cov
#print axioms fieldCtor_left
#print axioms fieldCtor_right_of_adt
#print axioms fieldCtor_adt_adt
#print axioms decl_append
#print axioms spliceChain_decl_eq
#print axioms splice_fires_indep_of_gate_output
#print axioms gate_entry_decl_eq_zero_of_splice_none
#print axioms bot_asForgetGate_isSome
#print axioms mutBorrowDeadRight_asForgetGate_isSome
#print axioms shrBorrowDeadRight_asForgetGate_isSome
#print axioms single_forgetGateBack_isSome_of_gate
#print axioms single_forgetGateBackWalk_isSome_of_gate
#print axioms single_forgetGateBackOr_isSome_of_gate
#print axioms box_asForgetGate_eq_none
#print axioms servingArm_reduces

end DeclineSpec
end BorrowCheck.BC
