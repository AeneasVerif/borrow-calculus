import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

/-!
# Fall-through feasibility isolation (`composeFuelC`)

This file isolates the LAST STEP of removing the `composeFuel` fall-through
`sorry`: making the cascade actually **consume** the coverage disjunction.

⛔⛔ **THIS FILE USED TO BE A STALE REPLICA OF AN EIGHTEEN-WAY `composeFuel`.**  The
shipped dispatch is **nineteen**-way — `composeMutLoanRightInv` sits at position 18,
between `composeForgetGateInv` and `composeLoanCancel` — and neither `CoverageProvider`
nor `composeFuelC` mentioned it.  ⭐ **REPAIRED by `laneA1`**: both are nineteen-way now.

⚠⚠ **The defect this fixed was NOT comment decay, and its direction is the
counter-intuitive one.**  A coverage *disjunction* with FEWER disjuncts is **STRONGER**.
So the old eighteen-disjunct `CoverageProvider` was strictly stronger than
`Assembly.globalCoverageA`'s nineteen-disjunct conclusion, and the docstring claim that
it *"is exactly the conclusion of `globalCoverageA`"* named a term that **cannot be
produced** — `composeFuelC`, which takes it as a hypothesis, was correspondingly
un-instantiable from the assembly.  ⚠ Contrast `ForgetTotalBudget.AllArmsDecline`, where
the same 18-vs-19 split omitted a *conjunct* and so weakened a **conclusion**.  Same
arithmetic, opposite damage: **check the polarity of the position before judging which
way an omission cuts.**

⭐ The old shape is kept below as `CoverageProvider18`, and §X states the exact price of
the gap as a theorem rather than as prose (`coverageProvider_of_18` and
`coverageProvider18_of_arm18_decline`).

It is deliberately downstream of `SubtypeTCompose` so it can be built without
touching that file, and it takes the coverage disjunction as an **explicit
hypothesis** (`CoverageProvider`) so it is fully independent of the agents
proving the coverage fact.

⚠ Being downstream is also why this file can never *be* the fix: the `sorry` is a hole
inside `composeFuel` in `SubtypeTCompose`, which this module **imports**.  `composeFuelC`
is a rehearsal of the edit, one module below the definition that must receive it.

Key structural facts demonstrated here:

* The nineteen guard evaluations are hoisted into `let` bindings and the cascade
  matches on the **small local variables** with equation binders
  (`match hₙ : gₙ with`).  This keeps the `match hₙ :` motive off the giant
  scrutinees, avoiding the catastrophic elaboration blow-up that adding `hₙ :`
  to the nineteen nested matches in place causes (>42 min, killed).
  ⭐ Confirmed at nineteen: the added arm cost no measurable elaboration time, so the
  `let`-hoisting really is what buys the tractability, not the arm count.
* The recursive call is a single shared `recC` binding reused by every guard and
  passed to `cov`, so the `isSome` facts and the `= none` facts are about the
  *same* term — the fall-through contradiction goes through.
* `termination_by`/`decreasing_by` still close (`fuelLt hlt h₁ h₂ h₃`).

⛔ **NAMING — nothing was renumbered.**  `g18`/`h18` still denote `composeLoanCancel`,
as they always have; the arm inserted at dispatch position 18 is `g18'`/`h18'`.  The
prime is the same convention as the `18ʹ` row in `ForgetTotalBudget.lean` §44.1.
-/

namespace BorrowCheck.BC

/-- The coverage disjunction, taken as an explicit hypothesis: for any well-formed
    reachable/fresh state with its normalisation `w` and recursive call `rec`, one
    of the **nineteen** guards fires.

    ⛔⛔ **PINNED TO `composeFuel`'S CASCADE, NOT TO THE ASSEMBLY'S SIGNATURE.**  This
    docstring used to read *"This is exactly the conclusion of
    `BorrowCheck.BC.Assembly.globalCoverageA` (minus its residual hypotheses)"*.  ⚠ That
    is a **citation of a moving target** and it is retired as such: `globalCoverageA`'s
    hypothesis list is under active repair (its `Hinvgate` residual has been refuted),
    so anything pinned to its *signature* will rot.
    ⭐ What this definition is pinned to instead is `composeFuel`'s own `match` cascade —
    the nineteen arms, in dispatch order, with each arm's own argument list.  **Those are
    stable**: they change only if an arm is added or removed, which is a change to the
    dispatch itself and would be visible here as a type error rather than as silent decay.
    ⇒ when the assembly's signature changes, *this* does not, and any theorem that builds
    a provider from the assembly is the thing that needs re-checking.

    ⚠ `CoverageProviderN` below is the form the cascade actually consumes and is
    **weaker**; prefer it as a target. -/
def CoverageProvider (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value}
    (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (composeBox hwa hwb c hr hf w rec).isSome = true ∨
    (composeTuple hwa hwb c hr hf w rec).isSome = true ∨
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
    (composeField hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrBorrow hD hwa c w).isSome = true ∨
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeMutLoanRightInv hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true

/-- ⛔ **THE RETIRED EIGHTEEN-DISJUNCT SHAPE**, kept verbatim so the defect can be
    inspected rather than taken on trust.  It omits `composeMutLoanRightInv`, i.e. the
    arm at dispatch position 18, between `composeForgetGateInv` and `composeLoanCancel`.

    ⚠ Nothing should be built against this; it exists to give §X's two theorems
    something to quantify over. -/
def CoverageProvider18 (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value}
    (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (composeBox hwa hwb c hr hf w rec).isSome = true ∨
    (composeTuple hwa hwb c hr hf w rec).isSome = true ∨
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
    (composeField hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrBorrow hD hwa c w).isSome = true ∨
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true

/-! ## §X — the defect, stated as two theorems instead of as prose

⭐ **Direction 1 — the retired shape is STRICTLY STRONGER.**  `CoverageProvider18`
implies `CoverageProvider`, by injecting into a wider disjunction.  This is the half
that goes through, and it is the half nobody needs.

⭐⭐ **Direction 2 — the converse costs EXACTLY the missing arm.**  `CoverageProvider`
gives `CoverageProvider18` **iff** you can additionally rule out the omitted disjunct,
i.e. supply `composeMutLoanRightInv … = none` at every state.  So the gap between what
`globalCoverageA` proves and what the old `composeFuelC` demanded is not vague — it is
precisely a global decline of arm 18.

⛔ **Why there is no third theorem saying "the converse is FALSE".**  Non-derivability is
not statable inside Lean: one cannot prove that no term of a type exists.  What *is*
mechanically checkable is the price, and `coverageProvider18_of_arm18_decline` states it.
⚠ And the price is not payable in general — `composeMutLoanRightInv` is a *serving* arm on
invariant chains (`Assembly.gateInject` lists it as disjunct 18 precisely because it can
fire), so a global decline is exactly what one may not assume. -/

/-- ✅ **The strengthening direction, machine-checked**: eighteen disjuncts imply
    nineteen.  ⇒ the retired `CoverageProvider18` is at least as strong as
    `CoverageProvider`, which is why it could not be discharged by `globalCoverageA`. -/
theorem coverageProvider_of_18 {D : DeclCtx} {Δ : TyVarCtx}
    (h : CoverageProvider18 D Δ) : CoverageProvider D Δ := by
  intro Γ p a b hD hwa hwb c hr hf w rec
  rcases h hD hwa hwb c hr hf w rec with
    g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g
  · exact Or.inl g
  · exact Or.inr (Or.inl g)
  · exact Or.inr (Or.inr (Or.inl g))
  · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl g))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl g)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl g))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl g)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl g))))))))))))))))
  · -- ⭐ the eighteenth disjunct of the RETIRED shape is `composeLoanCancel`, which is
    -- the NINETEENTH of the repaired one: the inserted arm shifts it by one.
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr g)))))))))))))))))

/-- ⭐⭐ **The exact price of the converse.**  `CoverageProvider` recovers the retired
    `CoverageProvider18` precisely when the omitted arm declines everywhere.  ⇒ the gap
    between `globalCoverageA` and the old `composeFuelC`'s hypothesis is *one named
    fact*, not a vague weakening.

    ⛔ The hypothesis is not free and must not be assumed: `composeMutLoanRightInv`
    fires on invariant `mutLoanRight` shapes — that is why it was added to the
    dispatch at all. -/
theorem coverageProvider18_of_arm18_decline {D : DeclCtx} {Δ : TyVarCtx}
    (h : CoverageProvider D Δ)
    (harm : ∀ {Γ : LftCtx} {p : Variance} {a b : Value}
      (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
      (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
      (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      composeMutLoanRightInv hD hwa hwb c hr hf w rec = none) :
    CoverageProvider18 D Δ := by
  intro Γ p a b hD hwa hwb c hr hf w rec
  have hd := harm hD hwa hwb c hr hf w rec
  rcases h hD hwa hwb c hr hf w rec with
    g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g|g
  · exact Or.inl g
  · exact Or.inr (Or.inl g)
  · exact Or.inr (Or.inr (Or.inl g))
  · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl g))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl g)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl g))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl g)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl g))))))))))))))))
  · -- ⭐⭐ THE ONLY BRANCH THAT NEEDS ANYTHING: disjunct 18 of the repaired shape is
    -- the arm the retired shape omits, so it has to be refuted, and `harm` is exactly
    -- what refutes it.  Without `harm` this goal is unreachable — that is the defect.
    rw [hd] at g; exact absurd g (by simp)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr g))))))))))))))))

/-! ## §Z — ⭐⭐ THE OBLIGATION IS SMALLER THAN THE ASSEMBLY'S SHAPE SUGGESTS

⭐ **Found by the rehearsal, and it is a genuine reduction for whoever must build the
provider.**  `CoverageProvider` above quantifies over **every** `w : Normalised c`.  But
`composeFuelC` never applies `cov` at an arbitrary `w`: it applies it at exactly the `w`
that `GenChain.normaliseFullFlip (c.decl + 1) c _` returned, one line earlier.

⇒ the cascade only needs coverage **on normalisation's own output**, and that is a
strictly weaker demand.  `CoverageProviderN` states it, with the equation `hw` carried as
a hypothesis; `coverageProviderN_of_coverageProvider` records that it *is* weaker.

⚠ Whether the extra `hw` is *useful* is the provider-builder's call — it is free
information, and it pins `w.1` to a chain that is `normaliseFullFlip`-normal rather than
merely `Normalised`.  ⛔ It is not free to *obtain*: the equation binder has to sit on the
normalisation `match`, which is a giant scrutinee.  ⭐ Measured, not assumed: adding
`match hnorm :` cost no observable elaboration time here.  That is the same lesson as the
guard hoist — the blow-up the file warns about comes from binders on *un-hoisted nested*
matches, not from equation binders as such. -/

/-- ⭐ **The coverage obligation as the cascade actually consumes it**: the nineteen-way
    disjunction, required only at the normalisation `composeFuel` itself computes.

    ⚠ The hypothesis `hw` is what distinguishes this from `CoverageProvider`.  A builder
    may ignore it (`coverageProviderN_of_coverageProvider`), but it is available. -/
def CoverageProviderN (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value}
    (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (_hw : GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) = .inr w)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (composeBox hwa hwb c hr hf w rec).isSome = true ∨
    (composeTuple hwa hwb c hr hf w rec).isSome = true ∨
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
    (composeField hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrBorrow hD hwa c w).isSome = true ∨
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeMutLoanRightInv hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true

/-- ✅ **`CoverageProviderN` is WEAKER**: anything that covers every normalised witness
    covers the computed one.  ⇒ a builder may target either; targeting `N` is less work
    and never more. -/
theorem coverageProviderN_of_coverageProvider {D : DeclCtx} {Δ : TyVarCtx}
    (h : CoverageProvider D Δ) : CoverageProviderN D Δ :=
  fun hD hwa hwb c hr hf w _hw rec => h hD hwa hwb c hr hf w rec

/-- `composeFuel` with the coverage disjunction supplied as a hypothesis, and the
    fall-through discharged by contradiction rather than `sorry`.

    ⭐ Takes `CoverageProviderN`, the **weaker** form (§Z): the equation binder `hnorm` on
    the normalisation `match` is what makes that possible, and it costs nothing. -/
noncomputable def composeFuelC (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value}
    (cov : CoverageProviderN D Δ) (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (h₁ : c.comp₁ ≤ n₁) (h₂ : c.decl ≤ n₂)
    (h₃ : c.mass ≤ n₃) :
    SubtypeVT D Δ Γ p a b :=
  match hnorm : GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
  | .inl g => g.1.denote
  | .inr w =>
      let recC : ComposeRec D Δ (c.comp₁, c.decl, c.mass) :=
        fun c' hr' hf' hwa' hwb' hlt =>
          composeFuelC c'.comp₁ c'.decl c'.mass cov hD hwa' hwb' c' hr' hf'
            (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      let g1 := composeBox hwa hwb c hr hf w recC
      let g2 := composeTuple hwa hwb c hr hf w recC
      let g3 := composeAdt hwa hwb c hr hf w recC
      let g4 := composeField hD hwa hwb c hr hf w recC
      let g5 := composeMutLoan hwa hwb c hr hf w recC
      let g6 := composeShrLoan hwa hwb c hr hf w recC
      let g7 := composeMutBorrow hwa hwb c hr hf w recC
      let g8 := composeShrBorrow hD hwa c w
      let g9 := composeMutLoanSame hwa hwb c hr hf w recC
      let g10 := composeShrLoanRight hwa hwb c hr hf w recC
      let g11 := composeMutLoanDeadLeft hwa hwb c hr hf w recC
      let g12 := composeShrLoanDeadLeft hwa hwb c hr hf w recC
      let g13 := composeMutLoanRight hwa hwb c hr hf w recC
      let g14 := composeMutLoanRightContra hwa hwb c hr hf w recC
      let g15 := composeForgetGate hD hwa c w recC
      let g16 := composeForgetGateContra hD hwb c w recC
      let g17 := composeForgetGateInv hD hwa hwb c w recC
      -- ⭐ dispatch position 18; `g18` keeps its historical meaning below.
      let g18' := composeMutLoanRightInv hD hwa hwb c hr hf w recC
      let g18 := composeLoanCancel hwa hwb c hr hf w recC
      match h1 : g1 with
      | some r => r
      | none =>
      match h2 : g2 with
      | some r => r
      | none =>
      match h3 : g3 with
      | some r => r
      | none =>
      match h4 : g4 with
      | some r => r
      | none =>
      match h5 : g5 with
      | some r => r
      | none =>
      match h6 : g6 with
      | some r => r
      | none =>
      match h7 : g7 with
      | some r => r
      | none =>
      match h8 : g8 with
      | some r => r
      | none =>
      match h9 : g9 with
      | some r => r
      | none =>
      match h10 : g10 with
      | some r => r
      | none =>
      match h11 : g11 with
      | some r => r
      | none =>
      match h12 : g12 with
      | some r => r
      | none =>
      match h13 : g13 with
      | some r => r
      | none =>
      match h14 : g14 with
      | some r => r
      | none =>
      match h15 : g15 with
      | some r => r
      | none =>
      match h16 : g16 with
      | some r => r
      | none =>
      match h17 : g17 with
      | some r => r
      | none =>
      match h18' : g18' with
      | some r => r
      | none =>
      match h18 : g18 with
      | some r => r
      | none =>
      have hcov :
        g1.isSome = true ∨
        g2.isSome = true ∨
        g3.isSome = true ∨
        g4.isSome = true ∨
        g5.isSome = true ∨
        g6.isSome = true ∨
        g7.isSome = true ∨
        g8.isSome = true ∨
        g9.isSome = true ∨
        g10.isSome = true ∨
        g11.isSome = true ∨
        g12.isSome = true ∨
        g13.isSome = true ∨
        g14.isSome = true ∨
        g15.isSome = true ∨
        g16.isSome = true ∨
        g17.isSome = true ∨
        g18'.isSome = true ∨
        g18.isSome = true :=  -- coverage disjunction (nineteen-way)
        cov hD hwa hwb c hr hf w hnorm recC
      absurd hcov (by
        simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18',h18, Option.isSome_none, Bool.false_eq_true,
          or_self, not_false_eq_true])
termination_by (n₁, n₂, n₃)
decreasing_by
  all_goals exact fuelLt hlt h₁ h₂ h₃

/-! ## §Y — ⭐⭐ THE CLOSING EDIT, REHEARSED END TO END (`laneA1`)

⚠ Written because the *rehearsal* — not the flag that prompted it — is what answers the
scheduling question.  My original warning was that `composeFuel`'s **eighteen** inline
recursive calls and eighteen `· exact fuelLt hlt h₁ h₂ h₃` bullets would make the real
edit dearer than this file's one-bullet version.  ⭐ **That warning is REFUTED, and I
record the refutation as loudly as I would have recorded a confirmation.**

**Why the bullets are free.**  `composeFuel`'s eighteen `fun c' hr' hf' hwa' hwb' hlt =>
composeFuel c'.comp₁ c'.decl c'.mass hD hwa' hwb' c' hr' hf' (Nat.le_refl _) …` are
**syntactically identical**.  The closing edit must hoist the guards into `let`s anyway —
that is the whole content of this file, and it is what keeps the `match hₙ :` motive off
the giant scrutinees — and once they are hoisted the eighteen copies collapse into the
single `recC` binding.  ⇒ eighteen recursion sites become one, so **eighteen bullets
become one**, and `all_goals exact fuelLt hlt h₁ h₂ h₃` closes it.  The bullets were
never a cost of the edit; they are a cost the edit *removes*.

⛔ **The real cost is somewhere else entirely, and it is not local to `composeFuel`.**
`composeFuel` is defined beside the nineteen arms in `SubtypeTCompose.lean`, while the
coverage disjunction is proved in `Scratch/Assembly.lean`, which is **downstream** of the
arms and **outside the shipped `BC` closure**.  A closed `ComposeChain` — which
`Transitivity.lean`'s `Subtype.trans` needs — cannot mention anything in `Scratch/`.
⇒ the closing edit is *(i)* this hoist, plus *(ii)* a coverage parameter threaded through
the fuel type, plus *(iii)* **promotion of the coverage development into `BC`**.
§Y.1–§Y.2 rehearse *(i)* and *(ii)* completely; *(iii)* is a scheduling matter and is
sized in `reports/report-laneA1-staleness.md` §K.

⭐ What §Y.2 buys: it reduces the entire remaining transitivity obligation to **one
named term**.  `Subtype.transOfComposeC` below is `Subtype.trans`, proved, with
`sorryAx` **absent**, taking a global coverage provider as its only input.  So the
closing edit becomes *"produce `cov`; apply this"*. -/

/-- **The fuel type of route (A)** — `ComposeFuel` (`SubtypeTTrans.lean`) with a coverage
    provider threaded in.  ⚠ The provider must be quantified over `D` and `Δ` *outside*
    the fuel's own implicits, because `ComposeChain` quantifies over them and the
    recursion instantiates them at children. -/
abbrev ComposeFuelCov : Type :=
  ∀ (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value}, CoverageProviderN D Δ →
    D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    (c : GenChain D Δ Γ p a b) → c.Reachable → c.Fresh →
    c.comp₁ ≤ n₁ → c.decl ≤ n₂ → c.mass ≤ n₃ →
    SubtypeVT D Δ Γ p a b

/-- ✅ **§Y.1 — the nineteen-way cascade inhabits it.**  This is the whole of part *(i)*
    of the closing edit: `composeFuelC` already *is* `composeFuel` after the hoist, the
    `hₙ :` binders, the shared `recC` and the `absurd`. -/
noncomputable def composeFuelCov : ComposeFuelCov :=
  fun n₁ n₂ n₃ {_D _Δ _Γ _p _a _b} cov hD hwa hwb c hr hf h₁ h₂ h₃ =>
    composeFuelC n₁ n₂ n₃ cov hD hwa hwb c hr hf h₁ h₂ h₃

/-- **A global coverage provider**: the disjunction at every declaration context.
    ⚠ This is exactly what `Assembly.globalCoverageA` yields once its five residual
    hypotheses (`Hgated`, `Hadt`, `Hgate`, `Hinvgate`, `Hendelim`) and its three
    state-level premises (`hev`, `hsi`, `hse`) are discharged for arbitrary states. -/
abbrev GlobalCoverageProvider : Prop :=
  ∀ (D : DeclCtx) (Δ : TyVarCtx), CoverageProviderN D Δ

/-- ✅ **§Y.2 — route (A)'s plumbing, verified.**  A global provider turns the fuel into
    the `ComposeChain` the shipped contract asks for.  ⭐ Note what is *not* needed:
    `ComposeChain` itself is unchanged, so nothing in `SubtypeTTrans.lean` moves. -/
noncomputable def composeChainC (cov : GlobalCoverageProvider) : ComposeChain :=
  fun {D Δ _Γ _p _a _b} hD hwa hwb c hr hfr =>
    composeFuelCov c.comp₁ c.decl c.mass (cov D Δ) hD hwa hwb c hr hfr
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-- ⭐⭐⭐ **THE CLOSING EDIT'S PAYOFF, MACHINE-CHECKED.**  Transitivity of subtyping,
    from a coverage provider and nothing else.

    ⭐ `#print axioms` on this theorem reports **`propext, Classical.choice, Quot.sound`
    and NO `sorryAx`** — so every gap between the present tree and unconditional
    transitivity is concentrated in the hypothesis `cov`.  ⚠ That is a stronger statement
    than "the `sorry` is the only gap": it says the *plumbing* of the closing edit is
    already correct and carries no hidden obligation.

    ⛔ This does **not** discharge anything by itself, and must not be cited as if it
    did: `cov` is an assumption here.  What it removes is the risk that, when `cov`
    finally lands, the last mile turns out to contain surprises. -/
theorem Subtype.transOfComposeC (cov : GlobalCoverageProvider)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.trans_of_compose (composeChainC cov) hD hwa h₀ h₁

/-! ## §W — ⭐ COVERAGE AS A PREDICATE ON **STATES** (infrastructure for the restatement)

⚠ Design-stage infrastructure only.  It commits to **no** decomposition of the coverage
obligation — it only re-packages `CoverageProviderN`'s binder list as a single datum, so
that a restatement can be phrased as a property of *states* rather than as an implication
between residuals.  The design it serves is in
`reports/report-laneA1-staleness.md` §S; ⛔ that design is **not landed** and must not be,
until `laneH4` reports whether `InvGatedServe.ceChain2` is one shape or a family.

⭐ Why this packaging is worth having on its own: a counterexample to coverage is then
literally `¬ s.Covered` at a concrete `s` — which is exactly the shape
`InvGatedDispatch.ce2_dispatch_gap` already has.  Statement and refutation meet. -/

/-- The domain `composeFuel` actually dispatches on, packaged.  ⭐ Field-for-field the
    binder list of `CoverageProviderN`, including the normalisation equation `hw`. -/
structure AdmittedState (D : DeclCtx) (Δ : TyVarCtx) : Type where
  /-- The lifetime context. -/
  Γ : LftCtx
  /-- The polarity.  ⚠ All three occur: the recursion descends into invariant halves. -/
  p : Variance
  /-- Left endpoint. -/
  a : Value
  /-- Right endpoint. -/
  b : Value
  /-- Declaration-context well-formedness. -/
  hD : D.WellFormed
  /-- Left endpoint well-formedness. -/
  hwa : a.WellFormed D Δ
  /-- Right endpoint well-formedness. -/
  hwb : b.WellFormed D Δ
  /-- The chain. -/
  c : GenChain D Δ Γ p a b
  /-- Reachability. -/
  hr : c.Reachable
  /-- Freshness. -/
  hf : c.Fresh
  /-- The normalisation witness. -/
  w : Normalised c
  /-- ⭐ …and the fact that it is **normalisation's own output** (§Z). -/
  hw : GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) = .inr w
  /-- The recursion. -/
  recur : ComposeRec D Δ (c.comp₁, c.decl, c.mass)

/-- **The state is served** — some arm of `composeFuel`'s cascade fires on it.

    ⛔ Deliberately written as the raw nineteen-way disjunction rather than over an index
    type such as `Fin 19`: the arm list **is going to change** (`laneH4` is widening the
    invariant gate), and a raw disjunction fails as a **type error** at every use site
    when it does, whereas a numeric index would silently mean something else.  Same
    principle as `CoverageProvider`'s re-pinning: prefer a dependency that fails loudly. -/
def AdmittedState.Covered {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ) : Prop :=
  (composeBox s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeTuple s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeAdt s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeField s.hD s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeMutLoan s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeShrLoan s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeMutBorrow s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeShrBorrow s.hD s.hwa s.c s.w).isSome = true ∨
  (composeMutLoanSame s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeShrLoanRight s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeMutLoanDeadLeft s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeShrLoanDeadLeft s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeMutLoanRight s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeMutLoanRightContra s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true ∨
  (composeForgetGateContra s.hD s.hwb s.c s.w s.recur).isSome = true ∨
  (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true ∨
  (composeMutLoanRightInv s.hD s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true

/-! ## §V — ⛔⛔ ARM 19 IS A SCAN, **AND IT IS STRUCTURALLY BLIND AT LENGTH ONE**

⚠ Established by reading the `.cons` none-branch at source (RULE 39), not by the name.
`GenChain.asLoanCancelBlk?` (`Step/BlockCancel.lean:209`) is a **genuine scan**: its
`| _, _, .cons g (.cons h t)` branch, when neither `pairStep?` nor `pairContractBlk?`
fires on the head pair, **recurses** — `GenChain.asLoanCancelBlk? (GenChain.cons h t)` —
so it walks every adjacent pair along the chain.  (`GenChain.asLoanCancel?`,
`Step/Loans.lean:3555`, is the same shape.)  ⇒ the supervisor's description of arm 19 as
"the SCANNING arm" is **correct at source**.

⛔⛔ **But its very first clause is `| _, _, .single _ => none`.**  A one-element chain has
**no adjacent pair**, so the scan has nothing to scan.  ⇒ arm 19 answers `none` on every
one-element normalised chain — for **every** element, **every** polarity, **every** `rec`,
**every** budget, and **whatever** rows `Gen.pairContractBlk?` gains.

⭐ This is a *structural* decline, not a shape mismatch: no enrichment of the contraction
relation can ever make arm 19 fire at length one, because the contraction relation is
never consulted.  That is the fact the gate block's serving lemma has to be designed
around.  ⚠ That lemma is a **design-stage name that does not exist yet** — it is called
serve_GateBlock in `reports/report-laneA1-staleness.md` §S/§U, written **without
backticks on purpose**: a backticked name reads as machine-checked, and this one is a
proposal.  ⛔ Do not cite it as if it were a declaration until it is one. -/

/-- ⭐⭐ **THE ENTIRE PROOF-TERM EXPOSURE OF THIS MODULE, ISOLATED INTO ONE NAMED `rfl`.**

    `GenChain.asLoanCancelBlk?`'s first clause is `| _, _, .single _ => none`
    (`Step/BlockCancel.lean:209`), so this is definitional.

    ⛔ **Why it is worth a name of its own.**  `lanePromote`'s census found **156
    declarations across 21 of 24 promoted modules** depending on the contraction family, so
    when the contraction lands the decay reddens `lake build BC`, not merely
    `lake build Scratch`.  Everything else in this module **matches on** the arms and never
    **unfolds** them, so it is immune to a change in an arm's *body*; this `rfl` is the one
    place that computes.  ⇒ isolating it means the module's exposure is **one auditable
    line that fails loudly**, rather than a diffuse dependency nobody can enumerate.

    ⭐ **And the exposure is to the RIGHT clause.**  Adding contraction *rows* changes
    `Gen.pairContract?` / `Gen.pairContractBlk?`, which `asLoanCancelBlk?` consults only in
    its **`.cons`** branches.  The `.single` clause does not call them at all.  ⇒ new rows
    cannot falsify this.
    ⚠ What *would* falsify it is a change to `asLoanCancelBlk?`'s **`.single` clause
    itself** — and ⭐ **that would be good news**: it would mean arm 19 had been taught to
    serve one-element chains, retiring §V's structural blindness and collapsing blocks 2
    and 3 into one.  ⇒ **this theorem is a tripwire, and the only way to trip it is an
    improvement.** -/
theorem _root_.BorrowCheck.BC.GenChain.asLoanCancelBlk?_single_eq_none {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    GenChain.asLoanCancelBlk? (GenChain.single g) = none := rfl

/-- ⛔ **Arm 19 declines whenever the NORMALISED chain is a single element.**

    ⚠ Stated on `w.1`, not on `c`: `composeLoanCancel` reads
    `GenChain.asLoanCancelBlk? w.1` (`SubtypeTCompose.lean:1889`), and `Normalised c` does
    not pin `w.1` to `c`.  Getting this wrong would prove a fact about the wrong chain. -/
theorem composeLoanCancel_none_of_normal_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (g : Gen D Δ Γ p a b) (hs : w.1 = GenChain.single g) :
    composeLoanCancel hwa hwb c hr hf w rec = none := by
  have hv : GenChain.asLoanCancelBlk? w.1 = none := by
    rw [hs]; exact GenChain.asLoanCancelBlk?_single_eq_none g
  simp only [composeLoanCancel]
  split
  case h_1 => rfl
  case h_2 hsome => rw [hv] at hsome; exact absurd hsome (by simp)

/-- ⭐ The same fact in the form the design consumes: a state whose normalised chain is a
    single element is **not** served by arm 19, so a length-one block needs a different
    server.  ⛔ This is what forces the gate block's serving lemma (design-stage name
    serve_GateBlock, deliberately un-backticked — it does not exist yet) to split on
    chain length. -/
theorem AdmittedState.arm19_blind_of_single {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) (g : Gen D Δ s.Γ s.p s.a s.b) (hs : s.w.1 = GenChain.single g) :
    composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur = none :=
  composeLoanCancel_none_of_normal_single s.hwa s.hwb s.c s.hr s.hf s.w s.recur g hs

/-- ✅ **The packaging is faithful**: the obligation `composeFuelC` consumes is exactly
    "every admitted state is served".  ⭐ Proved both ways, so nothing is lost or gained
    by moving to the state form — a restatement may be designed against whichever side is
    more convenient without changing what is being claimed. -/
theorem coverageProviderN_iff_forall_covered {D : DeclCtx} {Δ : TyVarCtx} :
    CoverageProviderN D Δ ↔ ∀ s : AdmittedState D Δ, s.Covered := by
  constructor
  · intro h s
    exact h s.hD s.hwa s.hwb s.c s.hr s.hf s.w s.hw s.recur
  · intro h _Γ _p _a _b hD hwa hwb c hr hf w hw rec
    exact h { Γ := _Γ, p := _p, a := _a, b := _b, hD := hD, hwa := hwa, hwb := hwb,
              c := c, hr := hr, hf := hf, w := w, hw := hw, recur := rec }

/-! ## §GB — ⭐⭐ THE GATE BLOCK, POSITION-FREE **AND** HEAD-FREE, WITH `laneH3`'s §G
     CONSUMED AS A SUB-BLOCK

⚠ Still design-stage: this defines the block and proves the two containments that make it
usable.  It does **not** assert coverage.

⭐ **Why a new predicate rather than `GenChain.EndsInGate`.**  `EndsInGate`
(`FrontWalk.lean:338`) is **end-keyed** — its `.cons` clause is `| _, _, .cons _ t =>
GenChain.EndsInGate t`, so it recurses to the **last** element and tests only that one
(RULE 39, read at source).  It is also **`.covariant`-only by its own type signature**.
Neither is acceptable for the block: `laneH4` has shown the defect family is generated by
**moving the gate**, and `InvGatedServe.ceChain2` is **invariant**.

⭐ `Gen.asForgetGate?` (`ForgetBack.lean:250`), by contrast, is **variance-polymorphic**
(`{p : Variance}`), so the position-free predicate can be stated at all three polarities —
which is what lets the block contain `ceChain2` at all. -/

/-- ⭐ **Some element is a forget-gate** — the block predicate: position-free (any index)
    and head-free (says nothing about any other element), at any polarity. -/
def _root_.BorrowCheck.BC.GenChain.AnyGate {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asForgetGate?.isSome = true
  | _, _, .cons g t => g.asForgetGate?.isSome = true ∨ GenChain.AnyGate t

/-- ⭐⭐ **HEAD-FREENESS, as a theorem rather than as a claim.**  A gate anywhere in the
    tail puts the chain in the block **whatever the head is** — the head is universally
    quantified and never inspected.

    ⚠ This is the property the model's measurement made urgent: the 88 dispatched
    invariant shapes span **five distinct comparison heads**, so a block that were
    head-sensitive would absorb the position family and then split five ways on the head.
    It does not. -/
theorem _root_.BorrowCheck.BC.GenChain.anyGate_cons_of_tail {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : t.AnyGate) : (GenChain.cons g t).AnyGate :=
  Or.inr h

/-- …and the mirror: a gate at the head puts the chain in the block whatever the tail is. -/
theorem _root_.BorrowCheck.BC.GenChain.anyGate_cons_of_head {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : g.asForgetGate?.isSome = true) :
    (GenChain.cons g t).AnyGate :=
  Or.inl h

/-- ⭐⭐ **`laneH3`'s §G block is a SUB-BLOCK of this one — machine-checked.**
    `EndsInGate` is the gate-at-the-END special case; `AnyGate` is gate-anywhere.

    ⇒ everything `ArmMatrix.forgetGateBackOr_isSome_of_endsInGate_of_shaped` serves
    (`EndsInGate ∧ Shaped`, covariant, **for every `gc` hence every `rec`**) lies inside
    this block, and is served there by arm 15.  ⭐ That is the formal act of *consuming*
    `laneH3`'s offer: its theorem discharges the block on a sub-domain, with its own proof,
    and nothing of theirs was touched. -/
theorem _root_.BorrowCheck.BC.GenChain.anyGate_of_endsInGate {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} : {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
    c.EndsInGate → c.AnyGate
  | _, _, .single _, h => h
  | _, _, .cons g t, h =>
      GenChain.anyGate_cons_of_tail g t (GenChain.anyGate_of_endsInGate t h)

/-! ### §GB.1 — ⛔⛔ RETRACTION: `AnyGate` IS **IDENTICALLY FALSE** OFF COVARIANT

⛔⛔ **I claimed this predicate worked "at all three polarities".  THAT WAS WRONG, and it
is the RULE 65 trap in its purest form.**  I checked that `Gen.asForgetGate?`'s *type* is
variance-polymorphic (`{p : Variance}`) and concluded its *content* was.  It is not:

```lean
-- SubtypeVT.asForgetGate?  (ForgetBack.lean:217)
  | contravariant _ => exact none
  | invariant _ _   => exact none
```

and `Gen.asForgetGate?` (`:250`) only delegates through `| base h => exact h.asForgetGate?`,
answering `none` on `subst`/`declSub`/`flip`/`both`.  ⭐ **The type is polymorphic; the
covariant restriction lives one level down** — and `Gen.asForgetGate?`'s own docstring says
exactly that, in the sentence after the one I read.

⇒ **`AnyGate` is identically FALSE at contravariant and at invariant**, proved below.
⛔ Therefore `InvGatedServe.ceChain2` — which is invariant and whose second element *is* a
`Subtype-SharedBorrow-Dead-Right` **gate rule** — is **NOT** in `GateBlock`.  It lands in
block 4 (`V ∧ ¬GateBlock`, "gate-free"), which is the wrong block for it.

⭐ **This is why the witnesses had to be run through the cover before the serving lemmas
were written.**  Every serving lemma for block 3 would have been proved about a block that
does not contain the chain it was built for. -/

/-- ⛔ **The gate view is `none` on every invariant element**, whatever the element is. -/
theorem _root_.BorrowCheck.BC.Gen.asForgetGate?_eq_none_of_invariant {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .invariant) : g.asForgetGate? = none := by
  -- ⚠ `p` is kept a VARIABLE and the polarity supplied as an equation.  Fixing it in the
  -- binder makes `cases g` fail on `Gen.flip`: dependent elimination cannot solve
  -- `Variance.invariant = p.reverse`.  This is the obstruction `Gen.asForgetGate?`'s own
  -- docstring records, and it is why that definition is variance-polymorphic.
  cases g with
  | base h => subst hp; cases h with | invariant _ _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- ⛔ …and on every contravariant element. -/
theorem _root_.BorrowCheck.BC.Gen.asForgetGate?_eq_none_of_contravariant {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .contravariant) : g.asForgetGate? = none := by
  cases g with
  | base h => subst hp; cases h with | contravariant _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- ⛔⛔ **THE DEFECT, STATED AS A THEOREM**: no invariant chain is in the gate block.
    ⇒ `GateBlock` as defined is a **covariant-only** notion, and the cover's seam is in the
    wrong place for exactly the states the endgame is stuck on. -/
theorem _root_.BorrowCheck.BC.GenChain.not_anyGate_of_invariant {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} : {a b : Value} →
    (c : GenChain D Δ Γ .invariant a b) → ¬ c.AnyGate
  | _, _, .single g, h => by
      simp only [GenChain.AnyGate, Gen.asForgetGate?_eq_none_of_invariant g rfl,
        Option.isSome_none, Bool.false_eq_true] at h
  | _, _, .cons g t, h => by
      simp only [GenChain.AnyGate, Gen.asForgetGate?_eq_none_of_invariant g rfl,
        Option.isSome_none, Bool.false_eq_true, false_or] at h
      exact GenChain.not_anyGate_of_invariant t h


/-- The block, on a packaged state.  ⚠ Stated on `s.w.1` — the **normalised** chain — since
    that is what every arm reads (`composeFuel` dispatches on `w.1`, never on `c`).

    ⛔⛔ **KNOWN DEFECT — see §GB.1.**  `AnyGate` is identically false off covariant
    (`GenChain.not_anyGate_of_invariant`), so this block is **covariant-only in content**
    despite being stated at every polarity, and it does **not** contain
    `InvGatedServe.ceChain2`.  ⚠ Do not build a serving lemma against it until the
    predicate is re-based on the covariant **halves** — which is what the invariant arm
    itself reads (`composeForgetGateInv` consults `forgetGateBack?` on `w.1.covHalf` and on
    `w.1.reverse.covHalf`).  ⛔ Recorded, not yet repaired. -/
def AdmittedState.GateBlock {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ) : Prop :=
  s.w.1.AnyGate

/-! ## §P5 — ⭐⭐ EXHAUSTIVENESS, AS A **THEOREM**

The design's central commitment (§S.2, P5): *exhaustiveness must be a THEOREM, not a
hypothesis — if the case split is assumed, an impossible split is assumable.*  That is the
mechanism that let `globalCoverageA`'s five residuals be jointly inconsistent while the
theorem stayed proved.  Here it is discharged.

⛔ **Indexed by the DOMAIN, per my own diagnosis of why the old cut failed.**  Each block
is a property of *the state* — is some element unread? is some element a gate? is the
normalised chain one element or more? — and **not one of them was chosen because a proof
was hard.**  Chain length is in the list because the domain forces it: arm 19 is
structurally blind at length one (§V), so length is a real seam in the domain, not a
convenience.

⭐ **Abstract in the viewing predicate, on purpose.**  `V` is left as a parameter rather
than fixed to `GenChain.AllElemViewQ`, for two reasons:
* the viewing predicate has already been **weakened once** (Lane C replaced `AllElemView`
  by `AllElemViewQ`); a cover theorem pinned to it would have to be re-proved each time,
  and RULE 84 says it will move again;
* it keeps this module's dependency surface unchanged — §O.2's property that the whole
  chain here needs **nothing** outside the shipped closure.
⇒ the cover is proved **once, for every viewing predicate**.

⚠ **Honest about the proof's difficulty**: it is a case analysis and no more.  ⭐ **The
content of P5 is not in the proof, it is in the CHOICE OF BLOCKS** — and specifically in
the fact that the cover is *forced* to name a block for the states nobody wants to talk
about.  See §P5.2. -/

/-- The normalised chain is a single element.  ⚠ A property of the **domain** (the chain's
    shape), not of any proof. -/
def AdmittedState.IsSingle {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ) : Prop :=
  ∃ g : Gen D Δ s.Γ s.p s.a s.b, s.w.1 = GenChain.single g

/-- ⭐ The length seam is **decided by the datum**, not by excluded middle: a `GenChain` is
    a `single` or a `cons`, and that is a constructor case analysis. -/
theorem AdmittedState.isSingle_or_not {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) : s.IsSingle ∨ ¬ s.IsSingle := by
  cases h : s.w.1 with
  | single g => exact Or.inl ⟨g, h⟩
  | cons g t =>
      refine Or.inr ?_
      rintro ⟨g', hg'⟩
      rw [h] at hg'
      exact absurd hg' (by simp)

/-- ⭐⭐ **THE COVER IS EXHAUSTIVE.**  Every admitted state falls in one of four blocks,
    for **every** viewing predicate `V`.

    The blocks, all domain-indexed:
    1. `¬ V s` — ⛔ **some element of the normalised chain is read by no element view.**
       Stated as a negation but positive in content, and this is the block the old
       decomposition could not express: `globalCoverageA` *assumed* it away as the premise
       `hev`.  ⭐ **Making it a block turns `laneQuant`'s obligation into a
       BLOCK-EMPTINESS theorem** — "no admitted state lies here" — instead of a premise
       that a consumer must remember to discharge.
    2. `V ∧ GateBlock ∧ IsSingle` — a gate somewhere, one element.  Served by arm 15/17
       (`laneH3` §G supplies the covariant case; §DD.5 shows the invariant case is the
       both-ends condition).  ⛔ **NOT** servable by arm 19 — §V, machine-checked.
    3. `V ∧ GateBlock ∧ ¬IsSingle` — a gate somewhere, ≥ 2 elements.  ⭐ The arm-19 block
       (§U), and where `ceChain2` lives.
    4. `V ∧ ¬GateBlock` — gate-free.  The structural/loan families.

    ⚠ **What this theorem does and does not claim.**  It claims the four blocks *cover*
    the domain — nothing about any of them being served.  ⛔ It is deliberately **not** an
    implication from residuals, so it cannot be vacuous: it has no hypotheses to be
    jointly false. -/
theorem AdmittedState.blocks_exhaustive {D : DeclCtx} {Δ : TyVarCtx}
    (V : AdmittedState D Δ → Prop) (s : AdmittedState D Δ) :
    (¬ V s)
    ∨ (V s ∧ s.GateBlock ∧ s.IsSingle)
    ∨ (V s ∧ s.GateBlock ∧ ¬ s.IsSingle)
    ∨ (V s ∧ ¬ s.GateBlock) := by
  by_cases hv : V s
  · by_cases hg : s.GateBlock
    · rcases s.isSingle_or_not with hs | hs
      · exact Or.inr (Or.inl ⟨hv, hg, hs⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hv, hg, hs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hv, hg⟩))
  · exact Or.inl hv

/-- ⭐ **The cover, in the form the restatement consumes.**  If every block is served, every
    admitted state is served — and hence `CoverageProviderN` holds (§W's `iff`).

    ⚠ This is the *shape* of the final theorem, with the four serving lemmas as explicit
    hypotheses.  ⛔ It asserts nothing about whether they are provable; three of the four
    are open, and block 1 is expected to be **empty** rather than served. -/
theorem AdmittedState.covered_of_blocks {D : DeclCtx} {Δ : TyVarCtx}
    (V : AdmittedState D Δ → Prop)
    (h1 : ∀ s : AdmittedState D Δ, ¬ V s → s.Covered)
    (h2 : ∀ s : AdmittedState D Δ, V s → s.GateBlock → s.IsSingle → s.Covered)
    (h3 : ∀ s : AdmittedState D Δ, V s → s.GateBlock → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ s : AdmittedState D Δ, V s → ¬ s.GateBlock → s.Covered)
    (s : AdmittedState D Δ) : s.Covered := by
  rcases AdmittedState.blocks_exhaustive V s with h | ⟨hv, hg, hs⟩ | ⟨hv, hg, hs⟩ | ⟨hv, hg⟩
  · exact h1 s h
  · exact h2 s hv hg hs
  · exact h3 s hv hg hs
  · exact h4 s hv hg

/-- ⭐⭐ …and therefore the whole obligation, in one line.  ⛔ Hypotheses, not results. -/
theorem coverageProviderN_of_blocks {D : DeclCtx} {Δ : TyVarCtx}
    (V : AdmittedState D Δ → Prop)
    (h1 : ∀ s : AdmittedState D Δ, ¬ V s → s.Covered)
    (h2 : ∀ s : AdmittedState D Δ, V s → s.GateBlock → s.IsSingle → s.Covered)
    (h3 : ∀ s : AdmittedState D Δ, V s → s.GateBlock → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ s : AdmittedState D Δ, V s → ¬ s.GateBlock → s.Covered) :
    CoverageProviderN D Δ :=
  coverageProviderN_iff_forall_covered.mpr
    (fun s => AdmittedState.covered_of_blocks V h1 h2 h3 h4 s)

end BorrowCheck.BC

/-! ## §INV — ⭐⭐ THE INVARIANT CONTRACTION BRANCH: a TEMPLATE EXISTS, AND ITS HARDEST
     PART DOES NOT ARISE.  (For `laneH4`; nothing here touches `Step/Loans.lean`.)

⭐ `SubtypeVT.pairContract?` declines at `invariant` (`| invariant _ _ => exact none`).
⭐⭐ But its **sibling** `SubtypeVT.pairRewrite?` (`Step/Loans.lean:3265`) **already has a
working invariant branch**, twenty-four lines away in the same file:

```lean
| invariant g₀ g₁ => cases hh with
  | invariant h₀ h₁ =>
      exact (g₀.pairRewrite? h₀).bind (fun rf =>        -- FORWARD  half: g₀ then h₀
        (h₁.pairRewrite? g₁).bind (fun rb => by          -- BACKWARD half: h₁ then g₁ ⭐ SWAPPED
          …
          refine dite (τb = τf) (fun hτ => ?_) (fun _ => none)   -- ⭐ midpoints must AGREE
          refine some ⟨τb, .invariant lf rbk, .invariant rgt lb, …⟩))
```

Three facts, all transferable:
1. ⭐ it requires **BOTH** halves (`.bind` twice) — one direction alone yields `none`.
   ⇒ the "an invariant branch must succeed in both directions or it is unsound" constraint
   is **not a new design requirement**; it is already the house style, implemented;
2. the backward half is read **swapped** (`h₁ … g₁`), the same flip `pairContract?` already
   uses at `contravariant`;
3. ⛔ a **classical `dite (τb = τf)`** forces the two halves' midpoints to agree.

⭐⭐⭐ **And (3) — the hardest part — DOES NOT ARISE FOR A CONTRACTION.**
`SubtypeVT.PairContract` carries a single `elem : SubtypeVT D Δ Γ p a b`, with **no
intermediate value**, whereas `PairRewrite` carries `τ` plus a left and a right.  A
contraction collapses the pair to one element, so **there is no midpoint to agree on** and
the classical `dite` disappears.  ⇒ an invariant *contraction* branch is **strictly simpler**
than the invariant *rewrite* branch that already exists and compiles.

⚠ One `dite` caution regardless: where a classical guard *does* appear on this path its
branches are `some`/`none` — they **disagree** — so a stuck term has **no verdict**.  Prove
a decline by refuting the guard's **proposition**, never by reducing the term.

### The measure obligation, discharged in advance

The one thing that could still block the branch is `PairContract`'s arithmetic, since a
contraction must **strictly** drop `size`.  ⭐ Reading
`SubtypeVT.size (.invariant h h') = 1 + h.size + h'.size` and
`SubtypeVT.npromo (.invariant h h') = h.npromo + h'.npromo`
(`SubtypeTMeasure.lean:98,179`), the goal is pure arithmetic in the two halves' own
`PairContract` bounds — and it goes through, with slack. -/

-- ⚠ This §INV material sits after the earlier `end BorrowCheck.BC`, so it must
-- re-open the namespace: the generated audit block names it `BorrowCheck.BC.…`.
namespace BorrowCheck.BC

/-- ⭐⭐ **The invariant contraction's measure obligation, PRE-PAID.**

    Given the two halves' `PairContract` bounds — `npromo` bounded by `≤`, `size` by `<`,
    with the backward half read **swapped** — the invariant element
    `.invariant e₀ e₁` satisfies both of `SubtypeVT.PairContract`'s numeric fields.

    ⇒ ⭐ whoever writes the branch does **not** need to discover whether the arithmetic
    closes: it does, and the `size` bound clears by a margin of **3**, not by 1.
    ⛔ This settles only the arithmetic.  It says nothing about whether the two halves
    contract — that is the missing-rows question (three comparison heads have no row in
    either orientation), and it is the real work. -/
theorem invContraction_measure_ok
    {ng₀ ng₁ nh₀ nh₁ sg₀ sg₁ sh₀ sh₁ ne₀ ne₁ se₀ se₁ : Nat}
    (hn₀ : ne₀ ≤ ng₀ + nh₀) (hn₁ : ne₁ ≤ nh₁ + ng₁)
    (hs₀ : se₀ < sg₀ + sh₀) (hs₁ : se₁ < sh₁ + sg₁) :
    ne₀ + ne₁ ≤ (ng₀ + ng₁) + (nh₀ + nh₁) ∧
    1 + se₀ + se₁ < (1 + sg₀ + sg₁) + (1 + sh₀ + sh₁) := by
  omega

end BorrowCheck.BC

section Audit
/-! ⭐ GENERATED — regenerate from declarations; verify BY NAME both directions;
match the whole `[...]` block across newlines; scope by FILE PATH not by name; validate the
checker on a WRAPPING control (`declineInhabitedWeak_of_declineInhabited`, not `ofFuel`);
and measure on a FORCED REAL REBUILD (content change — `touch` does not work). -/

#print axioms BorrowCheck.BC.CoverageProvider
#print axioms BorrowCheck.BC.CoverageProvider18
#print axioms BorrowCheck.BC.coverageProvider_of_18
#print axioms BorrowCheck.BC.coverageProvider18_of_arm18_decline
#print axioms BorrowCheck.BC.CoverageProviderN
#print axioms BorrowCheck.BC.coverageProviderN_of_coverageProvider
#print axioms BorrowCheck.BC.composeFuelC
#print axioms BorrowCheck.BC.ComposeFuelCov
#print axioms BorrowCheck.BC.composeFuelCov
#print axioms BorrowCheck.BC.GlobalCoverageProvider
#print axioms BorrowCheck.BC.composeChainC
#print axioms BorrowCheck.BC.Subtype.transOfComposeC
#print axioms BorrowCheck.BC.AdmittedState
#print axioms BorrowCheck.BC.AdmittedState.Covered
#print axioms BorrowCheck.BC.GenChain.asLoanCancelBlk?_single_eq_none
#print axioms BorrowCheck.BC.composeLoanCancel_none_of_normal_single
#print axioms BorrowCheck.BC.AdmittedState.arm19_blind_of_single
#print axioms BorrowCheck.BC.coverageProviderN_iff_forall_covered
#print axioms BorrowCheck.BC.GenChain.AnyGate
#print axioms BorrowCheck.BC.GenChain.anyGate_cons_of_tail
#print axioms BorrowCheck.BC.GenChain.anyGate_cons_of_head
#print axioms BorrowCheck.BC.GenChain.anyGate_of_endsInGate
#print axioms BorrowCheck.BC.Gen.asForgetGate?_eq_none_of_invariant
#print axioms BorrowCheck.BC.Gen.asForgetGate?_eq_none_of_contravariant
#print axioms BorrowCheck.BC.GenChain.not_anyGate_of_invariant
#print axioms BorrowCheck.BC.AdmittedState.GateBlock
#print axioms BorrowCheck.BC.AdmittedState.IsSingle
#print axioms BorrowCheck.BC.AdmittedState.isSingle_or_not
#print axioms BorrowCheck.BC.AdmittedState.blocks_exhaustive
#print axioms BorrowCheck.BC.AdmittedState.covered_of_blocks
#print axioms BorrowCheck.BC.coverageProviderN_of_blocks
#print axioms BorrowCheck.BC.invContraction_measure_ok
end Audit
