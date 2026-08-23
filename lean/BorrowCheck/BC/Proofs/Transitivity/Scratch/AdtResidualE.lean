/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.AdtResidualE —
  **Residual E (`AdtResidual`, HOLE 15): verdict and the named gap.**

  The assembly's residual E (consumed by `guardsOfViewFires` at `ViewFires`
  disjuncts 3 and 4) is

  ```
  ((GenChain.asAdtHeader? w.1).isSome ∨ (w.1.asAdtField? hD ctor).isSome) →
    (composeAdt …).isSome ∨ (composeField …).isSome
  ```

  ⚠⚠ **VERDICT SUPERSEDED — read the RETIRED note below before quoting anything
  from this header.**  The module was written to conclude: *"FALSE as stated, and
  — unlike residuals C and D — the missing hypothesis
  (`harg : (asAdtArg? w.1).isSome`) is NOT suppliable at the caller; a real
  coverage gap, to be NAMED not patched."*
  ⛔ That verdict rested on `GlobalCoverage.hole15_false_on_wall`, **which is
  retired** (`HoleGuards`, §RETIRED), and on `composeHeader` running
  `GenChain.asAdtArg?` against `hd.hdr`.  On `son/adt4-measure` it runs it against
  the **normalised** chain — `GenChain.normaliseFullFlip`'s `.inr` payload — on
  which the refl-induced `cons → adt` wall does not arise.
  ⭐ **What died is the WARRANT, not the claim.**  E has *not* been proved and
  `harg` has *not* been shown suppliable; the wall counterexample simply no longer
  demonstrates falsity.  Treat E as **open and unwarranted**, ⛔ and do not cite
  this file for "E is FALSE".

  Fixed at source:
  * `composeAdt` and `composeField` (both `SubtypeTCompose.lean`) BOTH
    open with the same `match composeHeader … | none => none`, so when the
    `composeHeader` gate declines, both conclusion disjuncts are `none`
    simultaneously (`GlobalCoverage.hole15_conclusion_false_of_composeHeader`,
    in `HoleGuards`).
  * `GlobalCoverage.hole15_conclusion_imp_composeHeader`: the conclusion of E
    **implies** `(composeHeader …).isSome`.  So E is no weaker than the gate.
  * The gate `composeHeader.isSome` holds when the header chain COLLAPSES
    under `normaliseFull` or when `asAdtArg?` fires
    (`GlobalCoverage.composeHeader_isSome_of_collapse` /
    `composeHeader_isSome_of_asAdtArg_some`).  ⛔ RETIRED — the converse half was
    cited here as `_eq_none_of_asAdtArg`; `composeHeader_eq_none_of_asAdtArg` is
    **retired** and no longer states an "iff".  A one-element header chain always
    collapses (`GenChain.dropRefls` on `.single`), so the residue is length ≥ 2 by
    construction.
  * `asAdtHeader?` carries `Value.HasAdtArgs` (folded **or not**, via
    `SubtypeT.adtHeader?` in `Step/Adt.lean`), while `asAdtArg?` carries
    `PLift (a = .adt …)` — folded only.  So a **`cons → adt`** chain (§36.2's
    wall) fires the header view, does NOT collapse, and fails `asAdtArg? hd.hdr`.
    ⛔ RETIRED — *"At such a `w.1` the gate declines and E is FALSE
    (`GlobalCoverage.hole15_false_on_wall`)."*  That inference is dead twice over:
    `hole15_false_on_wall` is retired, and `composeHeader` tests `asAdtArg?` on
    the normalised chain rather than on `hd.hdr`, so failing it at `hd.hdr` does
    not make the gate decline.

  The caller `guardsOfViewFires` supplies only the `ViewFires` disjunct
  (`asAdtHeader?` at position 3, `asAdtField?` at 4) — **not** `harg`.  ⚠ **Both**
  disjuncts admit the wall: `asAdtHeader?` via `Value.HasAdtArgs` and
  `asAdtField?` via `Value.HasAdtFields` (`Step/Fields.lean:36`,
  `(v = .adt …) ∨ (∃ υs, v = .cons …)`) — both "folded or not".  So `harg` cannot
  be recovered from either.  The two theorems below make this precise and
  machine-checked.

  What IS suppliable (so the gap is exactly the wall, nothing more): a
  **one-element** header chain always collapses (`GenChain.dropRefls` on
  `.single` → `.inl`), so `composeHeader` succeeds and E holds there; the residue
  is length ≥ 2 `cons`-left chains.  Whether that residue is *reachable*
  (§36.2's `BUILT 65 · refused 65 · UNCLAIMED 65`) is the open obstruction — this
  file does not resolve it, it names it.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGuards

namespace BorrowCheck.BC
namespace AdtResidualE

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- Residual E, restated verbatim from `Assembly.lean` (kept local so this file
    does not depend on the `sorryAx`-carrying assembly). -/
abbrev AdtResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (hD : D.WellFormed) : Prop :=
  ∀ {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (ctor : Nat),
    ((GenChain.asAdtHeader? w.1).isSome = true ∨
      (w.1.asAdtField? hD ctor).isSome = true) →
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
      (composeField hD hwa hwb c hr hf w rec).isSome = true

/-- ✅ **E is no weaker than the `composeHeader` gate.**  Any proof of E, applied
    at the header disjunct, forces `(composeHeader …).isSome` — so the gate is a
    *necessary* consequence of E, and E cannot be established without it.  This
    is `Hole15b`, the residue the original 2-way statement hid. -/
theorem adtResidual_needs_composeHeader (hD : D.WellFormed)
    (Hadt : AdtResidual D Δ Γ p hD)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (ctor : Nat) (hv : (GenChain.asAdtHeader? w.1).isSome = true) :
    (composeHeader hwa hwb c hr hf w rec).isSome = true :=
  GlobalCoverage.hole15_conclusion_imp_composeHeader hD hwa hwb c hr hf w rec
    (Hadt hwa hwb c hr hf w rec ctor (Or.inl hv))

/-! ⚠ **RETIRED (option 2, `son/adt4-measure`).**  `adtResidual_false_of_wall`
    depended on `GlobalCoverage.hole15_false_on_wall`, which is retired: option 2
    makes `composeHeader` read `asAdtArg?` off the *normalised* `wn.1`, on which
    the refl-induced `cons → adt` wall does not arise, so a non-collapsing header
    whose `asAdtArg? hd.hdr` declines no longer forces the gate to decline. The
    "E is FALSE on the wall" verdict is therefore superseded. -/

/-! ## ⚠⚠ `Normal` does NOT exclude the wall — the wall element is a `.base` rule

  The supervisor's `Normal` escape (which excludes `subst`-over-`.var`/`.lit`/`.bot`
  blocks manufactured by the field descent) does **not** reach this wall.  The
  `cons → adt` header element is a **base** `Subtype-ConsAdt` rule (and
  `cons → cons` is `Subtype-Cons`): `SubtypeT.adtHeader?` (`Step/Adt.lean:99`)
  fires on `.consAdt` and `.cons`, returning `ha = Or.inr ⟨_, _, hv⟩` — i.e.
  `a = .cons` (unfolded) — while `GenChain.asAdtArg?` requires `PLift (a = .adt …)`.
  And `Gen.handOut?` (`Step/Normalise.lean:200`) fires only on `subst` over
  `.var`/`.lit`/`.bot`, on `flip`, and on `both`; **every `.base` element falls
  through to `none`**, so it is `Normal`.

  ⇒ A `Normal` chain may begin with a base `Subtype-ConsAdt`/`Subtype-Cons`
  element, presenting the `cons`-left wall.  `Normal` therefore does NOT rescue
  residual E, and the reachability of the wall remains the genuine open
  obstruction (§36.2). -/

/-- ✅ **Every `.base` element is `Normal`.**  `handOut? (.base _) = none` by
    `rfl`, so `Normal` (elementwise `handOut? = none`) imposes no constraint on
    base rules — including the base `Subtype-ConsAdt` that presents the wall. -/
theorem handOut?_base_none (h : SubtypeVT D Δ Γ p a b) :
    Gen.handOut? (Gen.base h) = none := rfl

/-! ## Axiom audit -/

#print axioms adtResidual_needs_composeHeader
#print axioms handOut?_base_none

end AdtResidualE
end BorrowCheck.BC
