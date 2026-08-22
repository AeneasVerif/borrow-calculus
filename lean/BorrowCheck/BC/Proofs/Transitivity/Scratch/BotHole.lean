/-
  Scratch.BotHole — HOLE 18 (`Subtype-Bot`), adjudicated by CONSTRUCTION.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited — `Step/Loans.lean` and `ForgetBack.lean` untouched.

  ## What this file settles

  **[2] Is `[introduction, bot]` composable?**  YES, and the 18 do **not**
  evaporate the way the 24 did — but the reason is worth stating precisely.

  `Subtype-Bot` (`SubtypeT.lean:85-90`) is

      | bot : v₀ = τ → v₁ = .bot τ_b →
             ForgettableT D Δ Γ false τ → Compat D τ_b τ → SubtypeT D Δ Γ v₀ v₁

  ⚠⚠ Its **left endpoint `τ` is unconstrained in SHAPE**.  That is the whole
  difference from the cell that evaporated: there, composability failed because
  the neighbour's left endpoint had to *be* a `.mutLoan`/`.shrLoan` and was not.
  Here there is no shape obligation at all — a `bot` element can follow
  **anything** whose value is forgettable.  So the endpoint test that killed the
  24 does not fire, and §1 below builds the chain to prove it.

  ⚠ What replaces it is a *side condition*, not a shape condition: the
  introduction's right endpoint must be **forgettable at `inside = false`**, and
  for a `.mutLoan α τ'` that needs `LftDead Γ α` (`ForgettableT.mutLoan`,
  `SubtypeT.lean:266-271`, whose third premise is `inside = true ∨ LftDead Γ β`
  and `inside` is `false` here).  The Rust census counts adjacency, so it cannot
  see this; §1.3 is the exact obligation it is missing.

  **[1]/[3] Does any element view read a `bot`?**  ⚠⚠ **It depends on the
  polarity, and the skeleton's answer is right at covariant and wrong off it.**

  `Gen.asForgetGate?` (`ForgetBack.lean:250`) delegates to
  `SubtypeVT.asForgetGate?` (`:217`), which reads

      | covariant h₀ => cases h₀ with | bot … | mutBorrowDeadRight …
                                      | shrBorrowDeadRight … | _ => none
      | contravariant _ => exact none          -- ⚠ ForgetBack.lean:238
      | invariant _ _   => exact none          -- ⚠ ForgetBack.lean:239

  So the gate view is **covariant-only**, exactly like `descMutLoanRight?`.
  `HOLE 18`'s resolution — "`Subtype-Bot` is gated, not viewless" — is therefore
  **true at covariant and false at contravariant/invariant**, and §2 proves both
  halves.  This is the same shape as the already-recorded
  `SectionB.contra_mutLoanRight_not_hasElemView`, and the same shape as the
  contravariant swap that has moved the answer repeatedly.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.InvSplit

namespace BorrowCheck.BC
namespace BotHole

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — [introduction, bot] IS composable

Composability is a *typing* question: `GenChain.cons g t` type-checks only when
`g`'s right endpoint is `t`'s left endpoint.  So a chain that elaborates **is**
the proof, and nothing weaker is needed. -/

/-- **The forgettability side condition, constructed.**

    A `.mutLoan α τ'` — the right endpoint of `Subtype-MutableLoan-Same` — is
    forgettable at `inside = false` exactly when its lifetime is dead.  ⚠ This
    is the obligation the adjacency census cannot see. -/
def mutLoanForgettable {τ' : Value} {α : Option Lifetime}
    (hf' : ForgettableT D Δ Γ false τ') (hd : LftDead Γ α) :
    ForgettableT D Δ Γ false (.mutLoan α τ') :=
  ForgettableT.mutLoan rfl hf' (Or.inr hd)

/-- **A `Subtype-Bot` element beginning at an arbitrary forgettable value.**

    Note the parameter `τ` is completely general: *this* is why the endpoint
    test that retired the other cell does not fire here. -/
def botElem {τ : Value}
    (hfg : ForgettableT D Δ Γ false τ) :
    Gen D Δ Γ .covariant τ (.bot τ) :=
  Gen.base (SubtypeVT.covariant
    (SubtypeT.bot (v₀ := τ) (v₁ := .bot τ) rfl rfl hfg (Compat.refl rfl)))

/-- **A `Subtype-MutableLoan-Same` introduction.**  Right endpoint `.mutLoan α τ'`
    (`SubtypeT.lean:132-138`). -/
def mutLoanSameElem {τ τ' : Value} {α : Option Lifetime}
    (hs : SubtypeT D Δ Γ τ τ') :
    Gen D Δ Γ .covariant τ (.mutLoan α τ') :=
  Gen.base (SubtypeVT.covariant
    (SubtypeT.mutLoanSame (v₀ := τ) (v₁ := .mutLoan α τ') rfl rfl hs))

/-- ⚠⚠ **THE CENSUS CELL, BUILT.**  `[mutLoanSame, bot]` as a two-element
    `GenChain`.  It elaborates, therefore the pair is composable, therefore the
    18 do **not** retire the way the 24 did.

    The only thing the census was missing is `hd : LftDead Γ α`. -/
def introBotChain {τ τ' : Value} {α : Option Lifetime}
    (hs : SubtypeT D Δ Γ τ τ')
    (hf' : ForgettableT D Δ Γ false τ')
    (hd : LftDead Γ α) :
    GenChain D Δ Γ .covariant τ (.bot (.mutLoan α τ')) :=
  .cons (mutLoanSameElem (α := α) hs)
    (.single (botElem (mutLoanForgettable hf' hd)))

/-- The same for `Subtype-SharedLoan-Right`'s right endpoint `.shrLoan α τ'`
    (`SubtypeT.lean:139-145`), so the finding is not special to one rule. -/
def shrLoanForgettable {τ' : Value} {α : Option Lifetime}
    (hf' : ForgettableT D Δ Γ false τ') (hd : LftDead Γ α) :
    ForgettableT D Δ Γ false (.shrLoan α τ') :=
  ForgettableT.shrLoan rfl hf' (Or.inr hd)

/-! ### §1.4 ⚠⚠ CONTRADICTION CHECK — `[introduction, bot]` DOES typecheck

I am told a merged result states *"`Subtype-Bot` begins at a `.bot`, so
`[introduction, bot]` DOES NOT TYPECHECK"*.  `Scratch/ComposeTable.lean` is not
in my clone, so I cannot read its proof — but the claim is refuted by the
constructor and by the term below, and I would rather flag the conflict than
quietly work around it.

`SubtypeT.bot` (`SubtypeT.lean:85-90`) is

    v₀ = τ  →  v₁ = .bot τ_b  →  ForgettableT D Δ Γ false τ  →  Compat D τ_b τ

⚠ The `.bot` is on `v₁`, the **RIGHT** endpoint.  `v₀` is the bare variable `τ`.
So at **covariant** a `Subtype-Bot` element ENDS at a `.bot` and BEGINS wherever
it likes.

⚠⚠ **Both statements can be true at once, and I suspect that is what happened —
it is the contravariant swap again.**  `SubtypeVT.contravariant`
(`SubtypeT.lean:206`) takes `SubtypeT D Δ Γ τ' τ` to
`SubtypeVT D Δ Γ .contravariant τ τ'`, i.e. it **exchanges the endpoints**.  So:

  * covariant  `bot` element : `Gen … .covariant τ (.bot τ_b)`  — begins anywhere
  * contravariant `bot` element : `Gen … .contravariant (.bot τ_b) τ` — **begins at a `.bot`**

`contraBotElem` in §2.2 below is literally the second one, and its type shows the
`.bot` in left position.  A composability table read at one polarity and applied
at the other is exactly the failure the standing cautions describe.

⛔ **Consequence for the census:** if the 18 `bot` cells are covariant, they are
*not* retired by non-composability, because the chain below exists. -/

/-- ⚠⚠ **A CLOSED covariant `[mutLoanSame, bot]` chain — no hypotheses at all.**

    `α := none` (`LftDead.empty`, `Lifetime.lean:87`), `τ := τ' := .bot X`
    (`ForgettableT.bot`), `hs := SubtypeT.refl rfl`.  Nothing is assumed, so this
    cannot be dismissed as an unsatisfiable premise.

    If `[introduction, bot]` did not typecheck, this declaration would not
    elaborate. -/
def introBotChainClosed (X : Value) :
    GenChain D Δ Γ .covariant (.bot X) (.bot (.mutLoan none (.bot X))) :=
  introBotChain (α := none) (SubtypeT.refl rfl) (ForgettableT.bot rfl)
    LftDead.empty

/-- ⛔ …and the **contravariant** reading, which is the one that genuinely
    cannot follow a loan-ending introduction: `.bot τ_b` is not a `.mutLoan`. -/
theorem bot_ne_mutLoan {τ_b τ' : Value} {α : Option Lifetime} :
    (Value.bot τ_b) ≠ .mutLoan α τ' := fun h => Value.noConfusion h

/-! ## §2 — the polarity split, and ⚠ a correction to my own first reading

⚠⚠ **I got this wrong on the first attempt, and `lake env lean` caught it.**
Reading only `SubtypeVT.asForgetGate?` (`ForgetBack.lean:238-239`,
`| contravariant _ => exact none`) I concluded that a contravariant `bot` is
viewless.  It is not: `SubtypeVT.asForgetGateFirst?` (`ForgetBack.lean:1696`) is
its **exact mirror** —

    asForgetGate?      | covariant h₀ => cases h₀ … | contravariant _ => none | invariant _ _ => none
    asForgetGateFirst? | covariant _ => none | contravariant h₀ => cases h₀ … | invariant _ _ => none

— and `bot` is one of the three rules each reads.  `HasElemView` carries **both**
(disjuncts 13 and 14), so covariant and contravariant are each covered, by a
*different* disjunct.  This is the contravariant swap again, and the pair is
already correctly wired.

⛔ **But `invariant` is covered by NEITHER**, and §4 is that case.

⚠ A control is only a control once its premise is shown satisfiable, so every
theorem below is stated at a term this file **constructs**. -/

/-! ### §2.1 covariant — read by disjunct 13 -/

/-- ✅ **CONTROL.**  A **covariant** `Subtype-Bot` element is gated, re-derived
    at a constructed witness rather than an assumed one. -/
theorem cov_botElem_isGated {τ : Value} (hfg : ForgettableT D Δ Γ false τ) :
    Gen.IsGated (botElem (D := D) (Δ := Δ) (Γ := Γ) hfg) :=
  Or.inr (Or.inl rfl)

/-- …and it has an element view — **disjunct 13**, `asForgetGate?`. -/
theorem cov_botElem_hasElemView {τ : Value} (hfg : ForgettableT D Δ Γ false τ)
    (hnr : (botElem (D := D) (Δ := Δ) (Γ := Γ) hfg).isRefl? = none) :
    Gen.HasElemView (botElem (D := D) (Δ := Δ) (Γ := Γ) hfg) hnr :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))

/-! ### §2.2 contravariant — read by disjunct 14, NOT 13 -/

/-- **A CONTRAVARIANT `Subtype-Bot` element**, built rather than assumed. -/
def contraBotElem {τ τ_b : Value}
    (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    Gen D Δ Γ .contravariant (.bot τ_b) τ :=
  Gen.base (SubtypeVT.contravariant
    (SubtypeT.bot (v₀ := τ) (v₁ := .bot τ_b) rfl rfl hfg hc))

/-- ⛔ **Disjunct 13 declines at contravariant**, by `rfl`
    (`ForgetBack.lean:238`).  This is the fact I mistook for the whole story. -/
theorem contra_botElem_asForgetGate?_none {τ τ_b : Value}
    (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    (contraBotElem hfg hc).asForgetGate? = none := rfl

/-- ✅ **…but disjunct 14 FIRES**, by `rfl` (`ForgetBack.lean:1704`).  So a
    contravariant `Subtype-Bot` element **is** gated, and `HOLE 18` holds here
    too — via the mirror view. -/
theorem contra_botElem_isGated {τ τ_b : Value}
    (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    Gen.IsGated (contraBotElem hfg hc) :=
  Or.inr (Or.inr (Or.inl rfl))

/-- …and it has an element view — **disjunct 14**, `asForgetGateFirst?`. -/
theorem contra_botElem_hasElemView {τ τ_b : Value}
    (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ)
    (hnr : (contraBotElem hfg hc).isRefl? = none) :
    Gen.HasElemView (contraBotElem hfg hc) hnr :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))

/-! ## §3 — ⛔⛔ INVARIANT: neither gate view reads it

Both gate views answer `none` at `invariant` (`ForgetBack.lean:239`, `:1720`).
The question is whether a **non-reflexive** invariant `Subtype-Bot` element
exists at all — if it does not, the gap is vacuous and `HOLE 18` is complete.

⚠ `cases` getting stuck would prove nothing, so the witness is CONSTRUCTED.
Endpoints `.bot τ_c` and `.bot τ_b` are syntactically distinct for distinct
`τ_c`, `τ_b`, so this is not a disguised reflexivity. -/

/-- `Compat D τ_b (.bot τ_c)` from `Compat D τ_c τ_b`, via `Compat-Bot`
    (`Compatibility.lean:65`) and `Compat-Symm`. -/
theorem compat_bot_swap {τ_b τ_c : Value} (h : Compat D τ_c τ_b) :
    Compat D τ_b (.bot τ_c) :=
  Compat.symm (Compat.bot rfl h)

/-- **A non-reflexive INVARIANT element both of whose halves are `Subtype-Bot`.**
    Built, so its existence is not in doubt. -/
def invBotElem {τ_b τ_c : Value} (h : Compat D τ_c τ_b) :
    Gen D Δ Γ .invariant (.bot τ_c) (.bot τ_b) :=
  Gen.base (SubtypeVT.invariant
    (SubtypeT.bot (v₀ := .bot τ_c) (v₁ := .bot τ_b) rfl rfl
      (ForgettableT.bot rfl) (compat_bot_swap h))
    (SubtypeT.bot (v₀ := .bot τ_b) (v₁ := .bot τ_c) rfl rfl
      (ForgettableT.bot rfl) (compat_bot_swap (Compat.symm h))))

/-- ⛔ Disjunct 13 declines at invariant (`ForgetBack.lean:239`). -/
theorem inv_botElem_asForgetGate?_none {τ_b τ_c : Value} (h : Compat D τ_c τ_b) :
    (invBotElem (D := D) (Δ := Δ) (Γ := Γ) h).asForgetGate? = none := rfl

/-- ⛔ Disjunct 14 declines at invariant (`ForgetBack.lean:1720`). -/
theorem inv_botElem_asForgetGateFirst?_none {τ_b τ_c : Value}
    (h : Compat D τ_c τ_b) :
    (invBotElem (D := D) (Δ := Δ) (Γ := Γ) h).asForgetGateFirst? = none := rfl

/-- ⛔⛔ **An invariant `Subtype-Bot` element is NOT gated.** -/
theorem inv_botElem_not_isGated {τ_b τ_c : Value} (h : Compat D τ_c τ_b) :
    ¬ Gen.IsGated (invBotElem (D := D) (Δ := Δ) (Γ := Γ) h) := by
  intro hg
  simp only [Gen.IsGated] at hg
  rcases hg with hg | hg | hg | hg <;> exact Bool.noConfusion hg

/-- ⛔⛔⛔ **An invariant `Subtype-Bot` element has NO element view at all.**

    All fifteen disjuncts of `Gen.HasElemView` decline, so `AllElemView`
    **fails** on any chain containing one.

    ⚠ `HOLE 18` is therefore **closed at covariant and contravariant, and open
    at invariant** — it is not closed as stated. -/
theorem inv_botElem_not_hasElemView {τ_b τ_c : Value} (h : Compat D τ_c τ_b)
    (hnr : (invBotElem (D := D) (Δ := Δ) (Γ := Γ) h).isRefl? = none) :
    ¬ Gen.HasElemView (invBotElem (D := D) (Δ := Δ) (Γ := Γ) h) hnr := by
  intro hv
  simp only [Gen.HasElemView] at hv
  rcases hv with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv |
    hv | hv | hv <;> exact Bool.noConfusion hv

/-- ✅ **The `NoRefl` premise is satisfiable** — so the gap above is not
    vacuous.  `Gen.isRefl?` on this element reduces to `none` by `rfl`. -/
theorem inv_botElem_isRefl?_none {τ_b τ_c : Value} (h : Compat D τ_c τ_b) :
    (invBotElem (D := D) (Δ := Δ) (Γ := Γ) h).isRefl? = none := rfl

/-- ✅✅ **THE GAP IS INHABITED BY A CLOSED TERM.**  No hypotheses at all: take
    `τ_c := τ_b` and `Compat.refl`.  So `inv_botElem_not_hasElemView` is not
    vacuous on a technicality — there is an actual element, in an actual
    context, that `AllElemView` rejects.

    ⚠ This shows the *element* exists.  It does **not** show such an element is
    REACHABLE in a chain `composeFuel` can be called on; that is the next
    question and I have not answered it. -/
theorem inv_bot_gap_inhabited (τ_b : Value) :
    ¬ Gen.HasElemView
        (invBotElem (D := D) (Δ := Δ) (Γ := Γ) (τ_c := τ_b) (Compat.refl rfl))
        (inv_botElem_isRefl?_none _) :=
  inv_botElem_not_hasElemView _ _

/-! ## §4 — ✅ the PROPOSED repair, and a proof it discharges

⛔ **PROPOSAL ONLY — deliberately not landed.**  `Gen.HasElemView` and
`Gen.IsGated` live in `Scratch/GlobalCoverage.lean`, and `Step/Loans.lean` is
being edited by the skeleton owner.

⚠⚠ **No new view is needed, and that is the point.**  `composeForgetGateInv`
(`SubtypeTCompose.lean:1719-1737`) does **not** guard on an invariant element
view.  At `| invariant =>` it splits the chain into its two **covariant halves**
(`w.1.covHalf`, `w.1.reverse.covHalf`) and runs `GenChain.forgetGateBack?` on
each.  So the arm already reads invariant `bot`s — through the split.  What is
missing is only that `Gen.IsGated`/`HasElemView` do not perform the same split,
so the *predicate* rejects an element the *arm* would happily consume.

**Proposed sixteenth disjunct**, routed through `Gen.IsGated` (never through
`HasElemView` alone — a `HasElemView` disjunct with no `ViewFires` target is
what `HOLE 3`'s own notes record as having made `HOLE 3` false):

    ∨ ∃ hp : p = .invariant,
        (InvSplit.Gen.halvesS g hp).1.asForgetGate?.isSome = true ∨
        (InvSplit.Gen.halvesS g hp).2.asForgetGate?.isSome = true

⚠ `Gen.halvesS` lives in `namespace InvSplit`, so its real name is
`BorrowCheck.BC.InvSplit.Gen.halvesS` and dot-notation `g.halvesS` does **not**
resolve — check the namespace, never infer it from the declaration line.

`InvSplit.Gen.halvesS` (`InvSplit.lean:65`) is the right splitter rather than
`GenChain.covHalf`: it is elementwise, and — per its own note — **"Nothing here
calls `Gen.denote`"**, so it adds no measure obligation, whereas `covHalf` goes
through `denote` and is explicitly flagged *"Do not use it on a chain that is
about to be `rec`'d"*.

The lemma below is the discharge: on the very witness that fails all fifteen
disjuncts, the proposed one **holds by `rfl`**. -/

/-- ✅ **The proposed disjunct discharges on the counterexample.**  The covariant
    left half of an invariant `Subtype-Bot` element is gated by `asForgetGate?`
    — so the repair costs no new view and no new arm. -/
theorem inv_botElem_leftHalf_isGated {τ_b τ_c : Value} (h : Compat D τ_c τ_b) :
    Gen.IsGated (InvSplit.Gen.halvesS (invBotElem (D := D) (Δ := Δ) (Γ := Γ) h) rfl).1 :=
  Or.inr (Or.inl rfl)

/-- …and so is the right half, so the disjunct holds in either orientation. -/
theorem inv_botElem_rightHalf_isGated {τ_b τ_c : Value} (h : Compat D τ_c τ_b) :
    Gen.IsGated (InvSplit.Gen.halvesS (invBotElem (D := D) (Δ := Δ) (Γ := Γ) h) rfl).2 :=
  Or.inr (Or.inl rfl)

end BotHole
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BotHole.mutLoanForgettable
#print axioms BorrowCheck.BC.BotHole.botElem
#print axioms BorrowCheck.BC.BotHole.mutLoanSameElem
#print axioms BorrowCheck.BC.BotHole.introBotChain
#print axioms BorrowCheck.BC.BotHole.shrLoanForgettable
#print axioms BorrowCheck.BC.BotHole.introBotChainClosed
#print axioms BorrowCheck.BC.BotHole.bot_ne_mutLoan
#print axioms BorrowCheck.BC.BotHole.cov_botElem_isGated
#print axioms BorrowCheck.BC.BotHole.cov_botElem_hasElemView
#print axioms BorrowCheck.BC.BotHole.contraBotElem
#print axioms BorrowCheck.BC.BotHole.contra_botElem_asForgetGate?_none
#print axioms BorrowCheck.BC.BotHole.contra_botElem_isGated
#print axioms BorrowCheck.BC.BotHole.contra_botElem_hasElemView
#print axioms BorrowCheck.BC.BotHole.compat_bot_swap
#print axioms BorrowCheck.BC.BotHole.invBotElem
#print axioms BorrowCheck.BC.BotHole.inv_botElem_asForgetGate?_none
#print axioms BorrowCheck.BC.BotHole.inv_botElem_asForgetGateFirst?_none
#print axioms BorrowCheck.BC.BotHole.inv_botElem_not_isGated
#print axioms BorrowCheck.BC.BotHole.inv_botElem_not_hasElemView
#print axioms BorrowCheck.BC.BotHole.inv_botElem_isRefl?_none
#print axioms BorrowCheck.BC.BotHole.inv_bot_gap_inhabited
#print axioms BorrowCheck.BC.BotHole.inv_botElem_leftHalf_isGated
#print axioms BorrowCheck.BC.BotHole.inv_botElem_rightHalf_isGated
end Audit
