/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantHevResidue —
  ⭐ **laneQuant's WORKING module (UNREGISTERED).**

  ⛔ `QuantProvider`, `QuantRecProbe` and `QuantRemeasureStranded` are REGISTERED
  and therefore FROZEN.  All new work goes here.

  ⭐⭐ **THE `hev` RESIDUE, NAMED — re-derived at `…QuantN` strength.**

  `hsi`/`hse` are folded into the contraction work: both reduce to `PairMoves`,
  i.e. to `Gen.pairStep?` / `Gen.pairContract?`
  (`QuantRemeasureStranded.HsiCell` / `.HseCell`).  ⭐ **`hev` does NOT reduce to
  `PairMoves`** — it is *elementwise* — so it stays with this lane.

  The single target that gives `hev` is

      Gen.HasElemViewQ g hnr   for every g with g.handOut? = none, g.isRefl? = none

  (`QuantRemeasure.normal_noRefl_hasElemViewQ`), because `GenChain.Normal` is
  `handOut? = none` **pointwise**, so a two-line structural recursion lifts it to
  `AllElemViewQ` on every `Normal`, `NoRefl` chain — with **no reachability**.

  ⛔ **No `Reachable`-only negative is ported.**  In particular the
  `adtField → scalar field` refutation is NOT used: it was measured against
  `Reachable` alone and does not survive the addition of `Normal`
  (`QuantHev.substLit_handOut_isSome`).

  ------------------------------------------------------------------
  ⭐ **STATUS OF THE FIVE ELEMENTWISE CASES**

  | case | status |
  |---|---|
  | `subst` | ✅ **10 of 11 `Value` head tags closed** — 3 vacuously via `handOut?` (`.lit`, `.var`, `.bot`), 7 by one `rfl` injection (`.tuple`, `.box`, `.mutLoan`, `.shrLoan`, `.shrBorrow`, `.adt`, `.cons`).  ⚠ 1 open: `.mutBorrow` — `HevSubstMutBorrow` below |
  | `base` | ⚠ open — `HevBase` below |
  | `declSub` | ⚠ open, partially decided — `HevDeclSub` below |
  | `flip` | ⚠ open — `HevFlip` below |
  | `both` | ⚠ open — `HevBoth` below |

  Each is stated as a named `Prop` so a lane can discharge it in isolation and
  `exact` it, exactly as `HsiCell`/`HseCell` are used.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
-- ⭐ laneH2's structural answer to defect (5): the WORKING module carries a
-- consolidated audit block for the FROZEN ones, so one forced rebuild here
-- re-emits their reports WITHOUT unfreezing them.  `#print axioms` reaches
-- across an import.
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantHev
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantProvider
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRecProbe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasure
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureStranded

namespace BorrowCheck.BC
namespace QuantHevResidue

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — the five named targets -/

/-- ⚠ **RESIDUE 1 — `base`.**  `handOut?` contributes **nothing** here: its `base`
    arm is the catch-all `| _ => none`, so `hno` is vacuous and the case is
    decided entirely by whether every non-`refl` `SubtypeVT` rule is read by one
    of the fifteen element views.  ⭐ This is the largest of the five and the only
    one that is a question about the *rule set* rather than about plumbing. -/
def HevBase (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) : Prop :=
  ∀ {a b : Value} (h : SubtypeVT D Δ Γ p a b)
    (hnr : (Gen.base h).isRefl? = none), Gen.HasElemViewQ (Gen.base h) hnr

/-- ⚠ **RESIDUE 2 — `declSub`.**  ⭐ PARTIALLY DECIDED at source: `Gen.asBox?`,
    `Gen.asTuple?` and `Gen.asAdtHeader?` all carry **real `.declSub` arms**, so a
    `declSub` at a box/tuple/adt-shaped declared type IS read.  ⛔ The four
    loan/borrow readers (`asMutLoanBlk?`, `asShrLoanBlk?`, `asMutBorrow?`,
    `asShrBorrowBlk?`) all answer `| declSub _ … => exact none`.

    ⇒ the residue is exactly a `declSub` at a **loan/borrow-shaped** declared
    type — ⭐ **the same one-of-four-families asymmetry as RESIDUE 5, one level
    up.**  `handOut?` does not fire on `declSub`, and `NoRefl` only rules out
    `σ_c = σ_p`. -/
def HevDeclSub (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) : Prop :=
  ∀ (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
    (αs : List (Option Lifetime)) (τs : List Value) (hD hsub hok har_c har_p
      hwf_c hwf_p)
    (hnr : (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ_c σ_p Γ_d αs τs
      hD hsub hok har_c har_p hwf_c hwf_p).isRefl? = none),
    Gen.HasElemViewQ (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ_c σ_p
      Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p) hnr

/-- ⚠ **RESIDUE 3 — `flip`.**  Recursive: needs the fifteen views' `flip`
    behaviour.  ⚠ Measured, not assumed: a uniform `simp` over all fifteen view
    unfoldings does **not** close it, so this is a genuine per-view obligation and
    not bookkeeping.  ⛔ Note `Gen.asForgetGate?` answers `| flip _ => exact none`
    outright, so the gate disjuncts cannot serve a flipped gate. -/
def HevFlip (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Prop :=
  ∀ {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr' : g.isRefl? = none) (hnr : (Gen.flip g).isRefl? = none),
    Gen.HasElemViewQ g hnr' → Gen.HasElemViewQ (Gen.flip g) hnr

/-- ⚠ **RESIDUE 4 — `both`, and this one has real content.**

    ⭐⭐ `Gen.both` is the **only** constructor that builds an `.invariant`
    element (`SubtypeTGen.lean`, `| both … : Gen D Δ Γ .invariant a b`), and every
    `B`-level reader demands **the same view on both halves**: e.g.
    `Gen.asBoxB? (.both g₀ g₁)` is
    `match g₀.asBoxF?, g₁.asBoxLeF? with | some w, some v => … | _, _ => none`
    (`Step/Shapes.lean`).

    ⇒ an induction hypothesis giving each half readable by *some* view is **not
    enough**: the two halves must be readable by the *same* one.  ⭐ **That is
    precisely why `Gen.HasElemViewQ` has the `Gen.IsInvGated` escape at all**, and
    why the escape is guarded by `∃ hp : p = .invariant` — `both` is the only
    place it can ever fire (`QuantHev.not_isInvGated_of_ne_invariant`). -/
def HevBoth (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Prop :=
  ∀ {a b : Value} (g : Gen D Δ Γ .covariant a b) (g' : Gen D Δ Γ .covariant b a)
    (hnr : (Gen.both g g').isRefl? = none),
    (Gen.both g g').handOut? = none → Gen.HasElemViewQ (Gen.both g g') hnr

/-- ⚠ **RESIDUE 5 — `subst` at `.mutBorrow`, and it is a WIRING defect.**

    `Gen.HasElemView`'s sixth disjunct is `Gen.asMutBorrowB?`, which routes
    `asMutBorrowB? → asMutBorrowF? → Gen.asMutBorrow?`, and `Gen.asMutBorrow?`
    ends `| subst … => exact none`.  ⛔ The other three families do **not** have
    this hole: `Gen.asMutLoanF?` delegates to `Gen.asMutLoanBlk?`, and likewise
    `asShrLoanBlk?` / `asShrBorrowBlk?`.

    ⭐ **The missing reader already exists** — `Gen.asMutBorrowBlk?`, with a real
    `subst` arm, in `Scratch/MutBorrowBlkChain.lean` — it is simply **not wired
    in**.  Precedent for the repoint: Lane D's "D14 REPOINT"
    (`asLoanCancel? → asLoanCancelBlk?`), recorded in `Scratch/Assembly.lean` §4.

    ⛔ The edit is in `Step/Loans.lean` under `laneDecl`'s `asMutBorrow*`
    write-hold, and the reader needs promoting out of `Scratch/` first. -/
def HevSubstMutBorrow (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Variance) : Prop :=
  ∀ (T_d : TypeDecl) (α : Option Lifetime) (τp τc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow α τp τc) αs αs' τs τs' hv hwf har hα hτsh hok ps).isRefl?
        = none),
    Gen.HasElemViewQ (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow α τp τc) αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr

/-! # §2 — ⭐ the hand-off: the five targets ARE `hev`

⚠ Not proved here — this is the statement of the assembly, so that a lane
discharging the five knows exactly what it buys.  The `subst` case's other ten
head tags are already closed inside
`QuantRemeasure.normal_noRefl_hasElemViewQ`. -/

/-- ⭐ **`hev`'s elementwise target, as the conjunction of the five residues.**
    Discharging all five gives `QuantRemeasure.normal_noRefl_hasElemViewQ`, and
    that gives `AllElemViewQ` on every `Normal`, `NoRefl` chain by structural
    recursion — i.e. `hev` at `…QuantN` strength. -/
def HevResidue (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) : Prop :=
  HevBase D Δ Γ p ∧ HevDeclSub D Δ Γ p ∧ HevFlip D Δ Γ ∧ HevBoth D Δ Γ ∧
    HevSubstMutBorrow D Δ Γ p


/-! # §3 — ⚠ MEASUREMENT of `HevBase` at **covariant** polarity

`SubtypeT` has **19** constructors; `refl` is excluded by `NoRefl`, leaving **18**
to measure.  ⛔ Fallback deliberately absent while measuring, so Lean names the
survivors itself. -/

theorem base_cov_hasElemViewQ {a b : Value} (h : SubtypeT D Δ Γ a b)
    (hnr : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.covariant h)).isRefl?
      = none) :
    Gen.HasElemViewQ (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (SubtypeVT.covariant h)) hnr := by
  cases h <;>
    first
      | (exact Or.inl (Or.inl rfl))
      | (exact Or.inl (Or.inr (Or.inl rfl)))
      | (exact Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      -- ⚠⚠ MEASUREMENT FALLBACK.  ⛔ **A case reaching here has NOT been shown to
      -- decline** — see §4.  `rfl` cannot reduce a view whose `desc…?` is defined
      -- by tactic with a `subst` on a variable equation, so a failure here is a
      -- statement about REDUCIBILITY, not about semantics.
      | sorry


/-! # §4 — ⛔⛔ **THE MEASUREMENT'S OWN FALSE RESIDUE — READ THIS BEFORE USING §3**

§3 reports **7 of 19** `SubtypeT` rules reaching the fallback at covariant
polarity: `refl`, `bot`, `mutLoanDeadLeft`, `shrLoanDeadLeft`, `mutLoanRight`,
`mutLoanSame`, `shrLoanRight`.  ⇒ **11 of the 18 non-`refl` rules close by a
single `rfl` injection**, and `refl` is excluded by `NoRefl` anyway.

⛔⛔ **BUT THE OTHER SIX ARE *NOT* SHOWN TO DECLINE, AND MUST NOT BE QUOTED AS
OBLIGATIONS.**  Checked at source rather than inferred:

`Gen.asMutLoanSameLast?`'s `base` arm is `h.descMutLoanSame?.map …`, and
`SubtypeVT.descMutLoanSame?` (`Step/Loans.lean`) is defined **by tactic**:

```lean
  cases h with
  | covariant h₀ => cases h₀ with
    | mutLoanSame hv hv' hin => subst hv; exact some ⟨…⟩
```

⭐ It **does** return `some` — but only after `subst hv`, and in §3's measurement
`hv` is a *variable*, so the term is **stuck**: `rfl` cannot reduce past a
substitution on a variable equation.  ⇒ ⛔ **a failure at those six is a statement
about REDUCIBILITY, not about semantics** — *"a stuck term is not a verdict"*.

⚠ **The six are exactly the position-keyed views** (`…Last?` / `…First?`) plus
`bot`, i.e. precisely the family whose `desc…?` helpers are tactic-defined with
endpoint substitutions.  That is a property of how they are *written*, not of what
they *read*.

⇒ ⭐ **The honest residue of `HevBase` at covariant is: 11 of 18 CLOSED, 6
UNMEASURED (not open, not closed), 1 vacuous.**  Discharging the six needs the
equations substituted before the injection; ⛔ I did not land that tactic, and I
will not report a number I cannot warrant.

⚠ **Had I reported §3's raw output, I would have shipped a residue list of six
obligations that may not exist** — the same class of error as the audit artefacts,
now inside a *proof* measurement rather than a checker. -/

end QuantHevResidue
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantHevResidue.HevBase
#print axioms BorrowCheck.BC.QuantHevResidue.HevDeclSub
#print axioms BorrowCheck.BC.QuantHevResidue.HevFlip
#print axioms BorrowCheck.BC.QuantHevResidue.HevBoth
#print axioms BorrowCheck.BC.QuantHevResidue.HevSubstMutBorrow
#print axioms BorrowCheck.BC.QuantHevResidue.HevResidue
#print axioms BorrowCheck.BC.QuantHevResidue.base_cov_hasElemViewQ
end Audit

section ConsolidatedAudit
-- ⭐ GENERATED from the five modules' own audit blocks (point 3: both sides
-- generated; the hand-maintained side is the one that lies).
#print axioms BorrowCheck.BC.QuantHev.not_isInvGated_of_ne_invariant
#print axioms BorrowCheck.BC.QuantHev.hasElemViewQ_iff_of_ne_invariant
#print axioms BorrowCheck.BC.QuantHev.allElemViewQ_iff_of_ne_invariant
#print axioms BorrowCheck.BC.QuantHev.substLit_not_isInvGated
#print axioms BorrowCheck.BC.QuantHev.substLit_not_hasElemViewQ
#print axioms BorrowCheck.BC.QuantHev.substLit_handOut_isSome
#print axioms BorrowCheck.BC.QuantHev.substLit_not_normal
#print axioms BorrowCheck.BC.QuantHev.head_handOut_none_of_normal
#print axioms BorrowCheck.BC.QuantHev.tail_normal_of_normal
#print axioms BorrowCheck.BC.QuantProvider.HevQuant
#print axioms BorrowCheck.BC.QuantProvider.HsiQuant
#print axioms BorrowCheck.BC.QuantProvider.HseQuant
#print axioms BorrowCheck.BC.QuantProvider.coverageProvider_of_quant
#print axioms BorrowCheck.BC.QuantProvider.HevQuantN
#print axioms BorrowCheck.BC.QuantProvider.HsiQuantN
#print axioms BorrowCheck.BC.QuantProvider.HseQuantN
#print axioms BorrowCheck.BC.QuantProvider.coverageProviderN_of_quantN
#print axioms BorrowCheck.BC.QuantProvider.hevQuantN_of_hevQuant
#print axioms BorrowCheck.BC.QuantProvider.hsiQuantN_of_hsiQuant
#print axioms BorrowCheck.BC.QuantProvider.hseQuantN_of_hseQuant
#print axioms BorrowCheck.BC.QuantRecProbe.ceChain2_comp₁
#print axioms BorrowCheck.BC.QuantRecProbe.ceChain2_decl
#print axioms BorrowCheck.BC.QuantRecProbe.ceChain2_mass_ne_zero
#print axioms BorrowCheck.BC.QuantRecProbe.mlt_below_ceChain2_satisfiable
#print axioms BorrowCheck.BC.QuantRecProbe.composeRec_of_coverageProvider
#print axioms BorrowCheck.BC.QuantRecProbe.coverageProvider_empty_false
#print axioms BorrowCheck.BC.QuantRecProbe.empty_wellFormed
#print axioms BorrowCheck.BC.QuantRecProbe.shrBorrowLit_wellFormed
#print axioms BorrowCheck.BC.QuantRecProbe.coverageProvider_empty_false_uncond
#print axioms BorrowCheck.BC.QuantRecProbe.ce2_normaliseFullFlip_self
#print axioms BorrowCheck.BC.QuantRecProbe.composeRec_of_coverageProviderN
#print axioms BorrowCheck.BC.QuantRecProbe.coverageProviderN_empty_false
#print axioms BorrowCheck.BC.QuantRecProbe.coverageProviderN_empty_false_uncond
#print axioms BorrowCheck.BC.QuantRecProbe.globalCoverageProvider_false
#print axioms BorrowCheck.BC.QuantRecProbe.rescoped_programme_unsatisfiable
#print axioms BorrowCheck.BC.QuantRemeasure.elim_handOut
#print axioms BorrowCheck.BC.QuantRemeasure.normal_noRefl_hasElemViewQ
#print axioms BorrowCheck.BC.QuantRemeasureStranded.HsiCell
#print axioms BorrowCheck.BC.QuantRemeasureStranded.HseCell
#print axioms BorrowCheck.BC.QuantRemeasureStranded.noStrandedIntro_of_cell
#print axioms BorrowCheck.BC.QuantRemeasureStranded.noStrandedElim_of_cell
end ConsolidatedAudit
