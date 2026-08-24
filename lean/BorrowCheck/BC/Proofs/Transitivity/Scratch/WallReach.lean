/-
  Scratch.WallReach — is the front-read wall's shape REACHABLE, and is it
  DISPATCHED?

  Additive probe.  Not imported by `BorrowCheck.BC` and not in `Scratch.lean`'s
  closure.  No `sorry`, no `axiom`, no `native_decide`.

  The wall is reported as: endpoints `cons → adt`, **length 2**, **covariant**,
  **gated at the head**, **all-flipped**.  Two separate questions:

  §1  Is a covariant two-element `base` chain with those endpoints `Reachable`?
      ⚠ **Yes, straight from `Reachable.entry`** — so reachability does *not*
      shrink what the wiring has to cover.  Reported as a negative result.

  §2  Is an **all-flipped** chain the chain `composeFuel` dispatches on?
      ⚠⚠ **No, when the flips sit over `base` elements** — `Gen.pushFlip?` has a
      `.flip (.base _)` redex arm, `Normalised` carries `FlipFree`, and
      `composeFuel` dispatches on `w.1`.  A flipped *gate* is a flipped `base`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CovBaseResidue
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace WallReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — Reachability of the wall's shape.  ⚠ It does NOT prune.

`GenChain.Reachable.entry` (`SubtypeTReachable.lean:71`) concludes reachability
of `.cons (.base h₀) (.single (.base h₁))` for **arbitrary** covariant `h₀`, `h₁`
— it constrains neither the endpoints nor the rules applied.  So every
inhabited covariant two-element `base` chain is reachable, whatever its
endpoints and whatever rule sits at its head. -/

/-- ✅ **Any covariant two-element `base` chain is `Reachable`.**  No hypothesis
    on the endpoints, none on the rules. -/
theorem twoBase_cov_reachable {a m b : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a m) (h₁ : SubtypeVT D Δ Γ .covariant m b) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).Reachable :=
  .entry h₀ h₁

/-- ✅ **Specialised to the wall's endpoints** `cons → adt`, with a
    `Subtype-MutableLoan-Right` gate at the head — the one gated-at-head
    `cons → adt` pair the endpoint arithmetic permits.  ⚠ It is `Reachable`.

    So the answer to "are chains of that exact shape reachable?" is **yes**, and
    the wiring gets no relief from this direction. -/
theorem wallShape_reachable
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs : List Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : (Value.cons T n αs τs υs) = τ)
    (hv' : (Value.mutLoan α τ') = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfg : ForgettableT D Δ Γ true τ)
    (hw : (Value.mutLoan α τ') = .mutLoan α τ')
    (hw' : (Value.adt T αs' τs') = (Value.adt T αs' τs'))
    (hd : LftDead Γ α)
    (hsub : SubtypeT D Δ Γ τ' (.adt T αs' τs')) :
    (GenChain.cons
      (Gen.base (SubtypeVT.covariant (SubtypeT.mutLoanRight hv hv' hin hfg)))
      (GenChain.single (Gen.base (SubtypeVT.covariant
        (SubtypeT.mutLoanDeadLeft hw hw' hd hsub))))).Reachable :=
  .entry _ _

/-! # §2 — ⚠⚠ An all-flipped chain is NOT the chain `composeFuel` dispatches on

`composeFuel` runs its eighteen guards on `w.1`, where `w : Normalised c`
(machine-checked in `Scratch/FloorReach.lean`, `dispatch_point`).  `Normalised`
carries **`FlipFree`** as its sixth clause (`SubtypeTReachable.lean:47`), and
`GenChain.FlipFree` is `pushFlip? = none` elementwise (`PushFlip.lean:239-242`).

⛔ RETIRED — "its eighteen guards".  **`composeFuel` runs NINETEEN guards**
(`composeMutLoanRightInv` was added at position 18).  ⭐ The argument of this section
is untouched: it is about the *chain the guards are offered*, not about how many
there are, so it holds for nineteen exactly as it did for eighteen.

`Gen.pushFlip?` (`PushFlip.lean:95`) has an arm

    | .flip (.base h) =>
        match hres : (Gen.base h.reverseVariance).isRefl? with
        | some _ => none
        | none   => some ⟨.base h.reverseVariance, …⟩

so a `flip` over a `base` **is** a redex unless the reversed reading is a
reflexivity.  A *gate* is a `base` at `Subtype-Bot` / `-MutableBorrow-Dead-Right`
/ `-SharedBorrow-Dead-Right` / `-MutableLoan-Right`, none of which is
`SubtypeT.refl` — so `isRefl?` answers `none` and the redex fires.

⚠ `FrontWalk.lean`'s own header states the other half of this: *"a flip over a
substitution block is not a `Gen.pushFlip?` redex"*.  The two together say the
flip survives normalisation **exactly** over blocks, and never over bases. -/

/-- ⚠ **Already in the tree**: `Gen.pushFlip?_flip_base_ne_none`
    (`Scratch/CovBaseResidue.lean:113`) proves a `flip` over a non-reflexive
    `base` is always a `pushFlip?` redex.  Re-exported here under the name this
    module uses, so the dependency is explicit and nothing is re-derived. -/
theorem flipBase_pushFlip_ne_none {p : Variance} {x y : Value}
    {h : SubtypeVT D Δ Γ p x y}
    (hnr : (Gen.base (Γ := Γ) h).isRefl? = none) :
    (Gen.flip (Gen.base (Γ := Γ) h)).pushFlip? ≠ none :=
  Coverage.Gen.pushFlip?_flip_base_ne_none hnr

/-- ✅ **A chain whose head is a flipped `base` is not `FlipFree`.** -/
theorem flipBaseHead_not_flipFree {p : Variance} {x y b : Value}
    {h : SubtypeVT D Δ Γ p x y}
    (hnr : (Gen.base (Γ := Γ) h).isRefl? = none)
    (t : GenChain D Δ Γ p.reverse x b) :
    ¬ (GenChain.cons (Gen.flip (Gen.base (Γ := Γ) h)) t).FlipFree :=
  fun hff => flipBase_pushFlip_ne_none hnr hff.1

/-- ✅ **And a single flipped `base` is not `FlipFree` either.** -/
theorem flipBaseSingle_not_flipFree {p : Variance} {x y : Value}
    {h : SubtypeVT D Δ Γ p x y}
    (hnr : (Gen.base (Γ := Γ) h).isRefl? = none) :
    ¬ (GenChain.single (Gen.flip (Gen.base (Γ := Γ) h))).FlipFree :=
  fun hff => flipBase_pushFlip_ne_none hnr hff

/-- The `Normalised` clause, isolated: the dispatched chain is `FlipFree`. -/
theorem normalised_flipFree {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (w : Normalised c) : w.1.FlipFree :=
  w.2.2.2.2.2.2.1

/-- ✅✅ **THE CONCLUSION.**  No `Normalised` witness's chain has a flipped
    `base` at its head — so `composeFuel` never dispatches on one.  An
    all-flipped chain of gates is not a shape the eighteen guards are ever
    offered, whatever they can or cannot read.

    ⛔ RETIRED — "the eighteen guards": the dispatch is **nineteen**-way.  The
    conclusion is a statement about the chain, not a count, so it is unaffected. -/
theorem dispatched_head_not_flipBase {p : Variance} {b x y : Value}
    {h : SubtypeVT D Δ Γ p x y}
    (hnr : (Gen.base (Γ := Γ) h).isRefl? = none)
    (t : GenChain D Δ Γ p.reverse x b)
    {c : GenChain D Δ Γ p.reverse y b} (w : Normalised c)
    (heq : w.1 = GenChain.cons (Gen.flip (Gen.base (Γ := Γ) h)) t) : False :=
  flipBaseHead_not_flipFree hnr t (heq ▸ normalised_flipFree w)

/-! ## §2.1 The four gates: their reversed readings are not reflexivities

Each is `rfl` — `Gen.isRefl?` (`Step/Normalise.lean:486`) returns `some` only on
`.base (.covariant (.refl _))` and its three siblings, and `none` on every other
rule. -/

theorem mutLoanRight_reverse_not_refl {v₀ v₁ τ τ' : Value} {α : Option Lifetime}
    (hv : v₀ = τ) (hv' : v₁ = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hfg : ForgettableT D Δ Γ true τ) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (SubtypeVT.covariant (SubtypeT.mutLoanRight hv hv' hin hfg))).isRefl?
      = none := rfl

theorem bot_reverse_not_refl {v₀ v₁ τ τ_b : Value}
    (hv : v₀ = τ) (hv' : v₁ = .bot τ_b)
    (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (SubtypeVT.covariant (SubtypeT.bot hv hv' hfg hc))).isRefl? = none := rfl

theorem mutBorrowDeadRight_reverse_not_refl {v₀ v₁ : Value}
    {α : Option Lifetime} {τ_p τ_c : Value}
    (hv' : v₁ = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α)
    (hfg : ForgettableT D Δ Γ false v₀) (hc : Compat D τ_p τ_c)
    (hc' : Compat D v₀ (.mutBorrow α τ_p τ_c)) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (SubtypeVT.covariant
        (SubtypeT.mutBorrowDeadRight hv' hd hfg hc hc'))).isRefl? = none := rfl

theorem shrBorrowDeadRight_reverse_not_refl {v₀ v₁ : Value}
    {α : Option Lifetime} {τ : Value}
    (hv' : v₁ = .shrBorrow α τ) (hd : LftDead Γ α)
    (hfg : ForgettableT D Δ Γ false v₀) (hc : Compat D v₀ (.shrBorrow α τ)) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (SubtypeVT.covariant
        (SubtypeT.shrBorrowDeadRight hv' hd hfg hc))).isRefl? = none := rfl

/-- ✅✅ **A flipped `Subtype-MutableLoan-Right` gate at the head of a chain is
    never dispatched** — the wall's own head rule, fully applied. -/
theorem flippedMutLoanRightGate_not_dispatched
    {v₀ v₁ τ τ' b : Value} {α : Option Lifetime}
    (hv : v₀ = τ) (hv' : v₁ = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hfg : ForgettableT D Δ Γ true τ)
    (t : GenChain D Δ Γ .covariant v₁ b)
    {c : GenChain D Δ Γ .covariant v₀ b} (w : Normalised c)
    (heq : w.1 = GenChain.cons
      (Gen.flip (Gen.base (Γ := Γ) (SubtypeVT.contravariant
        (SubtypeT.mutLoanRight hv hv' hin hfg)))) t) : False :=
  dispatched_head_not_flipBase (Γ := Γ)
    (h := SubtypeVT.contravariant (SubtypeT.mutLoanRight hv hv' hin hfg))
    rfl t w heq

end WallReach
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.WallReach.twoBase_cov_reachable
#print axioms BorrowCheck.BC.WallReach.wallShape_reachable
#print axioms BorrowCheck.BC.WallReach.flipBase_pushFlip_ne_none
#print axioms BorrowCheck.BC.WallReach.flipBaseHead_not_flipFree
#print axioms BorrowCheck.BC.WallReach.flipBaseSingle_not_flipFree
#print axioms BorrowCheck.BC.WallReach.normalised_flipFree
#print axioms BorrowCheck.BC.WallReach.dispatched_head_not_flipBase
#print axioms BorrowCheck.BC.WallReach.mutLoanRight_reverse_not_refl
#print axioms BorrowCheck.BC.WallReach.bot_reverse_not_refl
#print axioms BorrowCheck.BC.WallReach.mutBorrowDeadRight_reverse_not_refl
#print axioms BorrowCheck.BC.WallReach.shrBorrowDeadRight_reverse_not_refl
#print axioms BorrowCheck.BC.WallReach.flippedMutLoanRightGate_not_dispatched
end Audit
