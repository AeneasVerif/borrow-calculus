/-
  Scratch.HoleGuards — discharging `GlobalCoverage`'s HOLE 14, and the piece of
  HOLE 15 that was open as a *question* rather than as a proof.

  ⚠ Written in a separate file on purpose: `GlobalCoverage.lean` belongs to
  another agent, who will wire in the references.  Every statement below carries
  **exactly** the signature it has there, so wiring is a one-line substitution.

  Provenance of each claim is marked: **[MC]** machine-checked here,
  **[SRC]** read from source, **[INF]** inferred.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {p : Variance} {a b m : Value}

/-! ## HOLE 14 — view ⇒ guard, for the twelve guards that are pure views

Each of the twelve is literally `match view with | none => none | some v => some …`,
so `isSome` transfers by `split`.  **[SRC]** verified at `composeBox`
(`SubtypeTCompose.lean:158-161`): the scrutinee is the view and the `some` branch
is unconditionally `some`.

⚠ The proof deliberately does **not** unfold the `some` branch — it never needs
to know what is built, only that a `some` is. That is what makes the same script
serve all twelve, and what keeps it robust if any of their bodies change. -/

/-- **HOLE 14, discharged.**  `composeBox`'s guard fires whenever its view does.

    ⚠ Stated with `GlobalCoverage.lean:737`'s signature verbatim. **[MC]** -/
theorem guard_isSome_of_view (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asBox? w.1 w.2.2.2.1).isSome = true) :
    (composeBox hwa hwb c hr hf w rec).isSome = true := by
  unfold composeBox
  split
  · rename_i hbox
    rw [hbox] at hv
    exact absurd hv (by simp)
  · rfl

/-! ## HOLE 15 — the sub-question that was open, answered

HOLE 15 records, of §78's wall:

> `GenChain.shape_eq` gives shape agreement, but `Value.shape` identifies a
> constructor value with its folded ADT, so it does **not** say "folded".
> **finding what does say it is part of this hole.**

⚠ **`Value.headTag` says it.**  It is F8's addition
(`BC/Proofs/SubstDecl.lean:2150`), and unlike `Value.shape` it keeps `.adt` and
`.cons` apart:

* **[SRC]** `Value.shape | .adt T _ τs => .adt T (τs.map …)` and
  `| .cons T _ _ τs _ => .adt T (τs.map …)` (`BC/Proofs/Subtyping.lean:140-141`)
  — the two collapse to the *same* shape;
* **[SRC]** `Value.HeadTag` has **both** `.adt` and `.cons` as constructors
  (`SubstDecl.lean:2151-2152`), and `Value.headTag` maps each to its own.

So `v.headTag = .adt` is a predicate that says *folded* and that `Value.shape`
cannot express. The two lemmas below make that usable and machine-check the
separation. -/

/-- **`headTag` says "folded", and `shape` cannot.**  The two values that
    `Value.shape` identifies are separated by `Value.headTag`. **[MC]** -/
theorem headTag_separates_cons_adt {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value} :
    (Value.adt T αs τs).shape = (Value.cons T n αs τs υs).shape ∧
      (Value.adt T αs τs).headTag ≠ (Value.cons T n αs τs υs).headTag := by
  refine ⟨by simp only [Value.shape], ?_⟩
  simp only [Value.headTag]
  exact fun h => Value.HeadTag.noConfusion h

/-- **The folded predicate, as `headTag`.**  A value is a folded ADT exactly when
    its head tag is `.adt`. **[MC]** -/
theorem headTag_eq_adt_iff {v : Value} :
    v.headTag = .adt ↔ ∃ T αs τs, v = .adt T αs τs := by
  constructor
  · intro h
    cases v <;> simp only [Value.headTag] at h <;>
      first
        | exact absurd h (by exact fun h' => Value.HeadTag.noConfusion h')
        | exact ⟨_, _, _, rfl⟩
  · rintro ⟨T, αs, τs, rfl⟩
    rfl

/-! ## ⚠ What remains of HOLE 15, stated honestly

The `AdtBlockOk` half is already closed by existing work (`GlobalCoverage`'s own
note: `Gen.asAdtField?_isSome_of_adt_wf` plus `GenChain.wellFormed_iff`, since
`AdtBlockOk` *is* endpoint well-formedness plus an in-range constructor index).
The "what says folded" sub-question is answered above.

⚠ **Not** closed here: factoring `composeHeader`'s success into a `rec`-free
predicate so that `composeAdt_isSome_of_view`'s statement can mention the side
condition without mentioning `rec`. That is §63.10.1's "step 0", and it is the
remaining conceptual content of HOLE 15 — the rest is now bookkeeping. -/

/-! ## ⚠⚠ HOLE 14's promissory note, discharged — and one member of it is FALSE

`GlobalCoverage.lean:744` says of the twelve pure-view guards:

> Stated for `composeBox`; **the other eleven are identical.**

⚠ That sentence conceals eleven statements, and it is **wrong about one of
them**.  Read at source (not grepped), the twelve split 11 + 1:

* **eleven** really are `match view with | none => none | some _ => some …`,
  with no `cases p` and no gate before the view — machine-checked below, one
  theorem each, all by the same five-line script;
* ⚠⚠ **`composeMutLoanRightContra` is NOT one of them.**  At
  `SubtypeTCompose.lean:1622-1653` it (i) `cases p` and returns `none` at
  **covariant and invariant regardless of the view**, and (ii) at contravariant
  matches `GenChain.mutLoanRightForgetFrontWalk?` **before**
  `GenChain.asMutLoanRightFirst?`.  Both facts are **[MC]** below.

  ⚠ `Gen.asMutLoanRightFirst?` is *variance-polymorphic* (`MutLoanRight.lean:598`
  takes `g : Gen D Δ Γ p a b` and never cases on `p`), so the view is not
  syntactically confined to contravariant — the guard is.  Hence HOLE 14's
  statement, instantiated at `composeMutLoanRightContra`, is **not provable by
  `split`** as the docstring asserts.

  ⚠⚠ **It is a gated guard and belongs to `HOLE 16`**, whose text lists
  `composeMutLoanRight` and the three `composeForgetGate*` but **not** this one.
  So the eighteen-guard partition has a **misfiled member**: over-claimed in
  HOLE 14, missing from HOLE 16.  The repaired statement — contravariant, with
  the walk as a hypothesis — is proved below, so nothing is lost. -/

section HOLE14

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

/-- **HOLE 14 / 2 — `composeTuple`.** **[MC]** -/
theorem guard_isSome_of_view_tuple {p : Variance} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asTuple? w.1 w.2.2.2.1).isSome = true) :
    (composeTuple hwa hwb c hr hf w rec).isSome = true := by
  unfold composeTuple
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-- **HOLE 14 / 3 — `composeMutLoan`.** **[MC]** -/
theorem guard_isSome_of_view_mutLoan {p : Variance} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asMutLoan? w.1).isSome = true) :
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true := by
  unfold composeMutLoan
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-- **HOLE 14 / 4 — `composeShrLoan`.** **[MC]** -/
theorem guard_isSome_of_view_shrLoan {p : Variance} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asShrLoan? w.1).isSome = true) :
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true := by
  unfold composeShrLoan
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-- **HOLE 14 / 5 — `composeMutBorrow`.** **[MC]** -/
theorem guard_isSome_of_view_mutBorrow {p : Variance} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asMutBorrow? w.1).isSome = true) :
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true := by
  unfold composeMutBorrow
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-- **HOLE 14 / 6 — `composeShrBorrow`.**

    ⚠ A second, harmless deviation from "identical": this guard's *signature*
    differs from the other eleven — it takes `hD` and `hwa` and neither `hwb`,
    `hr`, `hf` nor `rec` (`SubtypeTCompose.lean:1427-1430`).  The proof script is
    unchanged, but a wiring pass that assumed a uniform argument list would not
    typecheck. **[MC]** -/
theorem guard_isSome_of_view_shrBorrow {p : Variance} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (w : Normalised c)
    (hv : (GenChain.asShrBorrow? w.1).isSome = true) :
    (composeShrBorrow hD hwa c w).isSome = true := by
  unfold composeShrBorrow
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-- **HOLE 14 / 7 — `composeMutLoanSame`.** **[MC]** -/
theorem guard_isSome_of_view_mutLoanSame {p : Variance} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asMutLoanSame? w.1).isSome = true) :
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true := by
  unfold composeMutLoanSame
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-- **HOLE 14 / 8 — `composeShrLoanRight`.** **[MC]** -/
theorem guard_isSome_of_view_shrLoanRight {p : Variance} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asShrLoanRight? w.1).isSome = true) :
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true := by
  unfold composeShrLoanRight
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-- **HOLE 14 / 9 — `composeMutLoanDeadLeft`.** **[MC]** -/
theorem guard_isSome_of_view_mutLoanDeadLeft {p : Variance}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asMutLoanDeadLeft? w.1).isSome = true) :
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true := by
  unfold composeMutLoanDeadLeft
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-- **HOLE 14 / 10 — `composeShrLoanDeadLeft`.** **[MC]** -/
theorem guard_isSome_of_view_shrLoanDeadLeft {p : Variance}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asShrLoanDeadLeft? w.1).isSome = true) :
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true := by
  unfold composeShrLoanDeadLeft
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-- **HOLE 14 / 11 — `composeLoanCancel`.**

    ⚠ Note the view is `GenChain.asLoanCancelBlk?`, **not** the
    `GenChain.asLoanCancel?` that `GenChain.ViewFires` lists
    (`GlobalCoverage.lean:267`).  Whoever wires HOLE 14 into the main theorem
    needs a bridge between the two at this one member; the other ten match
    `ViewFires` on the nose. **[MC]** -/
theorem guard_isSome_of_view_loanCancel {p : Variance} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asLoanCancelBlk? w.1).isSome = true) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true := by
  unfold composeLoanCancel
  split
  · rename_i h; rw [h] at hv; exact absurd hv (by simp)
  · rfl

/-! ### ⚠⚠ The twelfth is not a pure view -/

/-- **`composeMutLoanRightContra` is `none` at covariant, whatever the view
    says.**  ⚠ This is what refutes HOLE 14's claim that it is "literally
    `match view with`": no hypothesis about `GenChain.asMutLoanRightFirst?`
    appears, and the conclusion is `none`. **[MC]** -/
theorem composeMutLoanRightContra_covariant_eq_none (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRightContra hwa hwb c hr hf w rec = none := rfl

/-- **And `none` at invariant.** **[MC]** -/
theorem composeMutLoanRightContra_invariant_eq_none (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ .invariant a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRightContra hwa hwb c hr hf w rec = none := rfl

/-- **HOLE 14 / 12, repaired.**  The correct statement for the twelfth guard:
    at **contravariant**, and with the pre-view walk succeeding, the view does
    imply the guard.

    ⚠ The extra hypothesis `hw` is exactly `HOLE 16`'s obligation — the
    `forgetBack` transport crossing the chain — which is why this guard belongs
    there and not here. **[MC]** -/
theorem composeMutLoanRightContra_isSome_of_view_of_walk
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .contravariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hw : (GenChain.mutLoanRightForgetFrontScanWalk?
            ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1).isSome = true)
    (hv : (GenChain.asMutLoanRightFirstScan? w.1).isSome = true) :
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true := by
  show (match GenChain.mutLoanRightForgetFrontScanWalk?
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 with
    | none => none
    | some hfb =>
      match hmlr : GenChain.asMutLoanRightFirstScan? w.1 with
      | none => none
      | some v => _).isSome = true
  split
  · rename_i h; rw [h] at hw; exact absurd hw (by simp)
  · split
    · rename_i h; rw [h] at hv; exact absurd hv (by simp)
    · rename_i v h
      obtain ⟨α, τ', build, ha, c', hdesc, hnodes⟩ := v
      rfl

end HOLE14

/-! ## ⚠⚠ HOLE 15 is FALSE as stated — and the counterexample class is §36.2's wall

HOLE 15 (`GlobalCoverage.lean:780`) asks, from `asAdtHeader?` firing alone:

> `(composeAdt …).isSome = true ∨ (composeField …).isSome = true`

⚠ **The disjunction is not a hedge.**  Read at source, **both** guards open with
the *same* line — `match composeHeader hwa hwb c hr hf w rec with | none => none`
(`SubtypeTCompose.lean:399` and `:1284`).  So they share one gate, and when that
gate declines **both disjuncts are `none` simultaneously**.  Both facts are
**[MC]** below.

Hence **HOLE 15 ⟺ `composeHeader` succeeds**; the "or" buys nothing.

⚠⚠ And `composeHeader` *can* decline while `asAdtHeader?` fires.  At
`SubtypeTCompose.lean:309-321` it is

```
match GenChain.asAdtHeader? w.1 with
| none   => none
| some hd =>
  match GenChain.normaliseFull (hd.hdr.decl + 1) hd.hdr … with
  | .inl g => some …                     -- the header chain COLLAPSED to one element
  | .inr _ =>
    match GenChain.asAdtArg? hd.hdr with
    | none   => none                     -- ⚠⚠ HERE
    | some ar => some …
```

so a header chain that does **not** collapse must be read by `asAdtArg?`.  And:

* **[SRC]** `asAdtHeader?`'s endpoint payload is `Value.HasAdtArgs`, which is
  `v = .adt T αs τs ∨ ∃ n υs, v = .cons T n αs τs υs` — the docstring says it
  outright, *"folded or not"* (`Step/Adt.lean:27-29`).  So the header view
  **admits an unfolded endpoint**;
* **[MC]** `GenChain.asAdtArg?` does not: it carries `PLift (a = .adt …)`, and
  `GenChain.asAdtArg?_eq_none_of_cons_left` (`ForgetBlock.lean`, mine) proves it
  returns `none` on a `.cons` left endpoint.

⚠⚠ **Therefore, on a header chain that (i) fires `asAdtHeader?`, (ii) does not
collapse under `normaliseFull`, and (iii) has an unfolded endpoint, HOLE 15's
conclusion is `none ∨ none` — FALSE, not hard.**

⚠ That class is **exactly §36.2's wall** — length ≥ 2, `cons → adt` — the
population `cgate 600 4 4` reported as `BUILT 65 · refused 65`.  The coverage
skeleton and the F1 workstream have been describing *the same obstruction* from
two directions. -/

section HOLE15

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- **`composeAdt` declines whenever `composeHeader` does.** **[MC]** -/
theorem composeAdt_eq_none_of_composeHeader (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : composeHeader hwa hwb c hr hf w rec = none) :
    composeAdt hwa hwb c hr hf w rec = none := by
  unfold composeAdt; rw [h]

/-- **`composeField` declines whenever `composeHeader` does** — the *same* gate,
    which is why HOLE 15's disjunction cannot be discharged by playing one guard
    against the other. **[MC]** -/
theorem composeField_eq_none_of_composeHeader (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : composeHeader hwa hwb c hr hf w rec = none) :
    composeField hD hwa hwb c hr hf w rec = none := by
  unfold composeField; rw [h]

/-- ⚠⚠ **HOLE 15's conclusion is FALSE on the wall class.**  Whenever
    `composeHeader` declines, *both* disjuncts are `none` at once — so no
    instance of the hole's statement holds there.

    This is the reduction that matters: **HOLE 15 is equivalent to
    `composeHeader` succeeding**, and the `∨` is decoration. **[MC]** -/
theorem hole15_conclusion_false_of_composeHeader (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : composeHeader hwa hwb c hr hf w rec = none) :
    ¬ ((composeAdt hwa hwb c hr hf w rec).isSome = true ∨
        (composeField hD hwa hwb c hr hf w rec).isSome = true) := by
  rintro (hx | hx)
  · rw [composeAdt_eq_none_of_composeHeader hwa hwb c hr hf w rec h] at hx
    exact absurd hx (by simp)
  · rw [composeField_eq_none_of_composeHeader hD hwa hwb c hr hf w rec h] at hx
    exact absurd hx (by simp)

/-! ### ⚠ RETIRED (option 2, `son/adt4-measure`)

`composeHeader_eq_none_of_asAdtArg` and `hole15_false_on_wall` are retired.
`composeHeader` no longer reads `asAdtArg?` off the un-normalised `hd.hdr`; it
reads the normalised `wn.1` (`normaliseFullFlip`), on which the refl-induced
`cons → adt` wall does not arise.  So `asAdtArg? hd.hdr = none` no longer forces
`composeHeader = none`, and the two lemmas — whose whole point was that wall's
existence — no longer hold.  The `= none` direction of the gate now keys on
`asAdtArg? wn.1`; see `composeHeader_isSome_of_asAdtArg_some` for the `some`
direction on `wn.1`. -/

/-! ### HOLE 15, restated

⚠ The repair is **not** "prove it harder".  Three facts fix the correct shape:

* **[MC]** `hole15_conclusion_imp_composeHeader` below — the hole's own
  conclusion **implies** `composeHeader` succeeds.  So `composeHeader`'s success
  is a *necessary* condition, and any correct statement must either assume it or
  prove it first.  It is logically prior, not an implementation detail.
* **[MC]** `composeHeader_isSome_of_collapse`,
  `composeHeader_isSome_of_asAdtArg_some` and `composeHeader_eq_none_of_asAdtArg`
  together characterise the gate exactly: `composeHeader` succeeds **iff** the
  header chain **collapses** under `normaliseFull` **or** `asAdtArg?` fires on
  it.
* **[SRC]** `GenChain.dropRefls` sends `.single g` to `.inl` (`Step/Normalise.lean:671`),
  so a one-element header chain always collapses.  ⚠ **The residual case is
  therefore length ≥ 2 by construction, not by hypothesis** — which is why no
  hypothesis about length appears below.

So HOLE 15 splits into a **true-shaped** part and the **real** residue. -/

/-- **HOLE 15a — the part that is true-shaped**, and the drop-in replacement for
    `GlobalCoverage.lean:780`.  Identical to the original except for `hhdr`.

    ⚠ This `def` elaborates, so the restatement is at least well-formed; it is
    stated as a `Prop` rather than proved because proving it is the remaining
    work, and this file admits no `sorry`. -/
def Hole15a (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Prop :=
  (GenChain.asAdtHeader? w.1).isSome = true →
    (composeHeader hwa hwb c hr hf w rec).isSome = true →
      (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
        (composeField hD hwa hwb c hr hf w rec).isSome = true

/-- **HOLE 15b — the actual residue**, which the original statement hid.

    ⚠⚠ By the three `composeHeader_*` lemmas in this section this is
    *equivalent* to:
    a non-collapsing ADT-header chain is read by `GenChain.asAdtArg?`.  And it is
    **false** as an unconditional claim — `asAdtArg?` carries
    `PLift (a = .adt …)` while the header view's own payload `Value.HasAdtArgs`
    is *"folded or not"*.  So HOLE 15b is where a **construction** is owed, not
    a proof. -/
def Hole15b (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Prop :=
  (GenChain.asAdtHeader? w.1).isSome = true →
    (composeHeader hwa hwb c hr hf w rec).isSome = true

/-- **HOLE 15's conclusion implies `composeHeader` succeeds.**  ⚠ This is what
    makes `Hole15b` logically prior to `Hole15a`: no route to the hole's
    conclusion can avoid the gate. **[MC]** -/
theorem hole15_conclusion_imp_composeHeader (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
        (composeField hD hwa hwb c hr hf w rec).isSome = true) :
    (composeHeader hwa hwb c hr hf w rec).isSome = true := by
  cases hc : composeHeader hwa hwb c hr hf w rec with
  | none =>
      exact absurd h
        (hole15_conclusion_false_of_composeHeader hD hwa hwb c hr hf w rec hc)
  | some _ => rfl

/-- **`composeHeader` succeeds when the header chain collapses.** **[MC]** -/
theorem composeHeader_isSome_of_collapse (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) {hd} {g}
    (hhdr : GenChain.asAdtHeader? w.1 = some hd)
    (hnf : GenChain.normaliseFullFlip (hd.hdr.decl + 1) hd.hdr
            (Nat.lt_succ_self _) = .inl g) :
    (composeHeader hwa hwb c hr hf w rec).isSome = true := by
  unfold composeHeader
  split
  · rename_i h; rw [hhdr] at h; exact absurd h (by simp)
  · rename_i hd' h
    have he : hd' = hd := by rw [hhdr] at h; exact (Option.some.inj h).symm
    subst he
    split
    · rfl
    · rename_i wn hg; rw [hnf] at hg; exact absurd hg (by simp)

/-- **And when `asAdtArg?` reads the *normalised* header chain.** **[MC]**  Option 2:
    the arg view reads `wn.1` (`normaliseFullFlip` output), not `hd.hdr`. -/
theorem composeHeader_isSome_of_asAdtArg_some (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) {hd} {wn} {ar}
    (hhdr : GenChain.asAdtHeader? w.1 = some hd)
    (hnf : GenChain.normaliseFullFlip (hd.hdr.decl + 1) hd.hdr
            (Nat.lt_succ_self _) = .inr wn)
    (harg : GenChain.asAdtArg? wn.1 = some ar) :
    (composeHeader hwa hwb c hr hf w rec).isSome = true := by
  unfold composeHeader
  split
  · rename_i h; rw [hhdr] at h; exact absurd h (by simp)
  · rename_i hd' h
    have he : hd' = hd := by rw [hhdr] at h; exact (Option.some.inj h).symm
    subst he
    split
    · rename_i g hg; rw [hnf] at hg; exact absurd hg (by simp)
    · rename_i wn' hg
      have hwn : wn' = wn := by rw [hnf] at hg; injection hg with h'; exact h'.symm
      subst hwn
      split
      · rename_i h2; rw [harg] at h2; exact absurd h2 (by simp)
      · rename_i ar' h2
        obtain ⟨T, αs, τs, αs', τs', hLp, hRp, ac⟩ := ar'
        obtain ⟨hL⟩ := hLp
        obtain ⟨hR⟩ := hRp
        injection hL with hT hαs hτs
        injection hR with _ hαs' hτs'
        subst hT; subst hαs; subst hτs; subst hαs'; subst hτs'
        rfl

end HOLE15

/-! ## ⚠⚠ Does `forgetGateFrontBlockOr?` discharge HOLE 15?  **No — and I should
say so plainly.**

It was suggested that the additive entry point I built last phase is already
what HOLE 15's correct statement needs.  Reading it back
(`ForgetBlock.lean:2045-2073`), **it is not**, and the mismatch is structural,
not a matter of missing glue:

* it produces a **`ForgettableT D Δ Γ false b`** and a builder closure — HOLE 15
  needs an **`adt ≤ adt` header derivation** (`SubtypeVT D Δ Γ p (.adt …) (.adt …)`)
  to feed `AdtHeaderOut.atFields`.  Different objects;
* it is **`.contravariant` only** (its `GenChain` index is literally
  `.contravariant`) — `composeAdt`/`composeField` are variance-polymorphic;
* it heads on **`g.asForgetGateFirst?`**, i.e. it requires a *forget gate* at the
  head — HOLE 15's chains are *ADT-header* chains.

⚠ **What is genuinely shared is narrower, and real:** both obstructions are the
*same guard declining for the same reason* — `GenChain.asAdtArg?`'s
`PLift (a = .adt …)` refusing an **unfolded** endpoint on a chain that did not
collapse.  The **shape class coincides**; the **repair does not**.

⚠⚠ What *does* carry over is the **design**, not the code: the fix for HOLE 15b
has the shape of an additive `composeHeaderOr?` — ⚠ **a proposed name that
does not exist and never has** — in the house `…Or?` pattern: try a
field-view-based header route, fall back to `composeHeader`, monotone by
construction, with `GenChain.asAdtField?` (which has **neither** the length nor
the foldedness restriction) supplying the endpoints.

⛔ **That would add a definition to `SubtypeTCompose.lean`**, which is the
compose cascade another agent is wiring.  **Not started, and flagged rather than
begun.** -/

/-! ## The `composeLoanCancel` wiring hazard — already discharged by shipped work

⚠ Reported last phase as a hazard; on reading `Step/BlockCancel.lean` it is
**not** one.  `GenChain.asLoanCancelBlk?` is `GenChain.asLoanCancel?` with
`pairContract?` replaced by `pairContractBlk?`, which *tries the shipped
`pairContract?` first* (`BlockCancel.lean:125-133`) — so it is a widening, and
the chain-level bridge **already exists**:
`GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel?` (`BlockCancel.lean:248`).

The composed form the skeleton actually needs is one line. -/

/-- **HOLE 14 / 11, in `ViewFires`' vocabulary.**  Stated with the
    `GenChain.asLoanCancel?` that `GenChain.ViewFires` lists, rather than the
    `asLoanCancelBlk?` the guard matches on — so it can be used positionally
    from the `ViewFires` disjunction with no bridge at the call site. **[MC]** -/
theorem guard_isSome_of_view_loanCancel' {p : Variance} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asLoanCancel? w.1).isSome = true) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true :=
  guard_isSome_of_view_loanCancel hwa hwb c hr hf w rec
    (GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? w.1 hv)

/-! # HOLE 10 — the comparison-then-elimination pair

⚠⚠ **HOLE 10 is far smaller than its docstring, than its rating, and than my own
audit priced it.**  I priced it at *12 remaining proof cases* (`Gen.IsCmp`'s 7
disjuncts × `Gen.IsElim`'s 2, minus the 2 covered).  **That was wrong, and
attempting the proof is what showed it.**

Every comparison view carries a `PLift` equation on its **right** endpoint and
every elimination view carries one on its **left** — and for the adjacent pair
`g : Gen … a m`, `h : Gen … m b` those are *the same value* `m`:

| view | pins `m` to | **[SRC]** |
| --- | --- | --- |
| `asBoxB?`        | `.box τ'`                | `Step/Shapes.lean:532` |
| `asTupleB?`      | `.tuple σs'`             | `Step/Shapes.lean:1247` |
| `asAdtHeader?`   | `.adt` or `.cons`        | `Step/Adt.lean:378` via `HasAdtArgs` |
| `asMutLoanB?`    | `.mutLoan β τ'`          | `Step/Loans.lean:746` |
| `asShrLoanB?`    | `.shrLoan β τ'`          | `Step/Loans.lean:1045` |
| `asMutBorrowB?`  | `.mutBorrow β τ'_p τ'_c` | `Step/Loans.lean:1311` |
| `asShrBorrowB?`  | `.shrBorrow β τ_b`       | `Step/Loans.lean:1857` |
| `asMutLoanDeadLeftFirst?` | `.mutLoan α τ`  | `Step/Loans.lean:2391` |
| `asShrLoanDeadLeftFirst?` | `.shrLoan α τ`  | `Step/Loans.lean:2415` |

⚠⚠ So **12 of the 14 cases are VACUOUS** — the two views demand incompatible
head constructors for `m`.  Only the two *diagonal* pairs survive.  This is the
same collapse HOLE 6 performs on its 7 × 7 matrix, by the same mechanism — the
head constructor read off each view's endpoint `PLift`, which the HOLE 6
docstring already calls *"strictly finer than `shape`"*.

## Design note — positional-collision immunity

⚠ The nine extraction lemmas below each mention **one** view and no disjunction,
so they are immune to `Gen.IsCmp`/`Gen.IsElim` being restated.  All arity
dependence is confined to the single assembly theorem `cmpElim_collapse`, so a
shape change in `GlobalCoverage.lean` costs exactly one edit here. -/

section HOLE10

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m b : Value}

/-- **[MC]** -/
theorem mid_box_of_asBoxB (g : Gen D Δ Γ p a m) (hnr : g.isRefl? = none)
    (hx : (g.asBoxB? hnr).isSome = true) : ∃ τ', m = .box τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨_, τ', _, ⟨he⟩, _⟩ := w
  exact ⟨τ', he⟩

/-- **[MC]** -/
theorem mid_tuple_of_asTupleB (g : Gen D Δ Γ p a m) (hnr : g.isRefl? = none)
    (hx : (g.asTupleB? hnr).isSome = true) : ∃ σs', m = .tuple σs' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨_, σs', _, ⟨he⟩, _, _⟩ := w
  exact ⟨σs', he⟩

/-- **[MC]** -/
theorem mid_adtArgs_of_asAdtHeader (g : Gen D Δ Γ p a m)
    (hx : g.asAdtHeader?.isSome = true) : ∃ T αs τs, m.HasAdtArgs T αs τs := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  exact ⟨w.T, w.αs', w.τs', w.hb⟩

/-- **[MC]** -/
theorem mid_mutLoan_of_asMutLoanB (g : Gen D Δ Γ p a m)
    (hx : g.asMutLoanB?.isSome = true) : ∃ β τ', m = .mutLoan β τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨_, _, β, τ', _, ⟨he⟩, _, _⟩ := w
  exact ⟨β, τ', he⟩

/-- **[MC]** -/
theorem mid_shrLoan_of_asShrLoanB (g : Gen D Δ Γ p a m)
    (hx : g.asShrLoanB?.isSome = true) : ∃ β τ', m = .shrLoan β τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨_, _, β, τ', _, ⟨he⟩, _, _⟩ := w
  exact ⟨β, τ', he⟩

/-- **[MC]** -/
theorem mid_mutBorrow_of_asMutBorrowB (g : Gen D Δ Γ p a m)
    (hx : g.asMutBorrowB?.isSome = true) :
    ∃ β τ'p τ'c, m = .mutBorrow β τ'p τ'c := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨_, _, _, β, τ'p, τ'c, _, ⟨he⟩, _, _, _⟩ := w
  exact ⟨β, τ'p, τ'c, he⟩

/-- **[MC]** -/
theorem mid_shrBorrow_of_asShrBorrowB (g : Gen D Δ Γ p a m)
    (hx : g.asShrBorrowB?.isSome = true) : ∃ β τb, m = .shrBorrow β τb := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨_, _, β, τb, _, ⟨he⟩, _, _⟩ := w
  exact ⟨β, τb, he⟩

/-- **[MC]** -/
theorem mid_mutLoan_of_elim (h : Gen D Δ Γ p m b)
    (hx : h.asMutLoanDeadLeftFirst?.isSome = true) :
    ∃ α τ, m = .mutLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ, _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ, he⟩

/-- **[MC]** -/
theorem mid_shrLoan_of_elim (h : Gen D Δ Γ p m b)
    (hx : h.asShrLoanDeadLeftFirst?.isSome = true) :
    ∃ α τ, m = .shrLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ, _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ, he⟩

/-- ⚠⚠ **HOLE 10's collapse: 14 cases become 2.**  A comparison element meeting
    an elimination element forces the shared value `m` to be a loan, and forces
    the two views onto the **diagonal**.  The other **twelve** combinations are
    vacuous.

    ⚠ Stated with `Gen.IsCmp` and `Gen.IsElim` **unfolded**, so this file need
    not import `GlobalCoverage.lean` (which is another agent's, and which
    declares `guard_isSome_of_view` under the same name this file already uses).
    Both are plain `def … : Prop`, so the hypotheses accept an `IsCmp`/`IsElim`
    argument definitionally.

    ⚠ This is the **only** arity-dependent declaration in this file. **[MC]** -/
theorem cmpElim_collapse (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hnr : g.isRefl? = none)
    (hg : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (hh : h.asMutLoanDeadLeftFirst?.isSome = true ∨
      h.asShrLoanDeadLeftFirst?.isSome = true) :
    (g.asMutLoanB?.isSome = true ∧
        h.asMutLoanDeadLeftFirst?.isSome = true) ∨
      (g.asShrLoanB?.isSome = true ∧
        h.asShrLoanDeadLeftFirst?.isSome = true) := by
  rcases hh with he | he
  · obtain ⟨α, τ, hm⟩ := mid_mutLoan_of_elim h he
    subst hm
    rcases hg with hx | hx | hx | hx | hx | hx | hx
    · obtain ⟨_, hc⟩ := mid_box_of_asBoxB g hnr hx
      exact absurd hc (by simp)
    · obtain ⟨_, hc⟩ := mid_tuple_of_asTupleB g hnr hx
      exact absurd hc (by simp)
    · obtain ⟨_, _, _, hc⟩ := mid_adtArgs_of_asAdtHeader g hx
      unfold Value.HasAdtArgs at hc
      rcases hc with hc | ⟨_, _, hc⟩ <;> exact absurd hc (by simp)
    · exact Or.inl ⟨hx, he⟩
    · obtain ⟨_, _, hc⟩ := mid_shrLoan_of_asShrLoanB g hx
      exact absurd hc (by simp)
    · obtain ⟨_, _, _, hc⟩ := mid_mutBorrow_of_asMutBorrowB g hx
      exact absurd hc (by simp)
    · obtain ⟨_, _, hc⟩ := mid_shrBorrow_of_asShrBorrowB g hx
      exact absurd hc (by simp)
  · obtain ⟨α, τ, hm⟩ := mid_shrLoan_of_elim h he
    subst hm
    rcases hg with hx | hx | hx | hx | hx | hx | hx
    · obtain ⟨_, hc⟩ := mid_box_of_asBoxB g hnr hx
      exact absurd hc (by simp)
    · obtain ⟨_, hc⟩ := mid_tuple_of_asTupleB g hnr hx
      exact absurd hc (by simp)
    · obtain ⟨_, _, _, hc⟩ := mid_adtArgs_of_asAdtHeader g hx
      unfold Value.HasAdtArgs at hc
      rcases hc with hc | ⟨_, _, hc⟩ <;> exact absurd hc (by simp)
    · obtain ⟨_, _, hc⟩ := mid_mutLoan_of_asMutLoanB g hx
      exact absurd hc (by simp)
    · exact Or.inr ⟨hx, he⟩
    · obtain ⟨_, _, _, hc⟩ := mid_mutBorrow_of_asMutBorrowB g hx
      exact absurd hc (by simp)
    · obtain ⟨_, _, hc⟩ := mid_shrBorrow_of_asShrBorrowB g hx
      exact absurd hc (by simp)

end HOLE10

/-! ## ⚠⚠ HOLE 10's last mile is a VARIANCE mismatch, not a copy

Chasing the two survivors to their end changes the picture again, and **my own
"two wrappers" estimate was also too high**: both wrappers are *already shipped* —

* `Gen.pairStep?_isSome_of_elimRight`    (`Step/Loans.lean:3782`), and
* `Gen.pairStep?_isSome_of_shrElimRight` (`Step/Loans.lean:4390`).

The exclusivity that supplies their awkward middle hypothesis is shipped too:
`Gen.mutLoanRule_view` (`:3901`) and `Gen.shrLoanRule_view` (`:4503`) each give a
three-way split in which the other two views are `none`.  ✅ **"Does the
surrounding construction already discharge it?" came back YES.**  And the
wide/narrow bridge `Gen.asMutLoan?_isSome_of_blk` (`:3412`) converts `IsCmp`'s
`asMutLoanB?` to the `asMutLoan?` those views speak about.

⚠⚠ **But the wrappers cannot be applied, and the reason is variance.**

* **[MC]** `isMutLoanRule_imp_covariant` / `isShrLoanRule_imp_covariant` below:
  `Gen.IsMutLoanRule g` forces `p = .covariant`.  The definitions are
  `| .covariant h => h.Is…Rule | _ => False` (`Step/Loans.lean:3399-3402`,
  `:4101-4104`), so **both wrappers are covariant-only**.
* **[SRC]** `SubtypeVT.descMutLoanDeadLeft?` — which is what
  `Gen.asMutLoanDeadLeftFirst?` calls — has **firing arms at all three
  variances**: `covariant` via `mutLoanDeadLeft`, ⚠ **`contravariant` via
  `mutLoanSame`**, and `invariant` via `mutLoanDeadLeft`
  (`Step/Loans.lean:2263`, `:2278`, `:2293`).

⚠⚠ **So `Gen.IsElim h` is satisfiable at contravariant and invariant, where
`Gen.IsMutLoanRule h` is definitionally `False`.**  The bridge
`asMutLoanDeadLeftFirst?.isSome → IsMutLoanRule` that HOLE 10 needs is therefore
**false**, and the shipped wrappers are unreachable at two variances out of
three.

⚠ **This is the third variance mismatch of the same shape in this skeleton** —
after `composeMutLoanRightContra` (a contravariant-only *guard* filed under
HOLE 14 against a variance-polymorphic *view*).  **The pattern is: the
predicates assume covariant, the views do not.**  HOLE 10 is closed at
covariant by shipped work plus the bridges named above; **at contravariant and
invariant it is open, and may well be false.**  ⚠ I have **not** proved it false
— that needs an inhabitant of `IsCmp` at those variances — so this is reported as
an obstruction, not a refutation. -/

section HOLE10Variance

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- **`Gen.IsMutLoanRule` forces covariance.** **[MC]** -/
theorem isMutLoanRule_imp_covariant (g : Gen D Δ Γ p a b)
    (h : g.IsMutLoanRule) : p = .covariant := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim h
  | flip _ => exact False.elim h
  | both _ _ => exact False.elim h
  | base hg =>
      cases hg with
      | covariant _ => rfl
      | contravariant _ => exact False.elim h
      | invariant _ _ => exact False.elim h

/-- **`Gen.IsShrLoanRule` forces covariance.** **[MC]** -/
theorem isShrLoanRule_imp_covariant (g : Gen D Δ Γ p a b)
    (h : g.IsShrLoanRule) : p = .covariant := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim h
  | flip _ => exact False.elim h
  | both _ _ => exact False.elim h
  | base hg =>
      cases hg with
      | covariant _ => rfl
      | contravariant _ => exact False.elim h
      | invariant _ _ => exact False.elim h

end HOLE10Variance

/-! # The 65-row caveat — the negative direction, by the `cmpElim_collapse` technique

⚠ My §36.2 audit of the 65 refused rows had **three guards `rfl`-proved, one read
at source, and ten merely *reasoned* from their guards**.  That softness is what
this section removes, and the instrument is the one `cmpElim_collapse` used: the
views' **left**-endpoint `PLift` equations.

⚠ **Why it applies here at all**: `forgetDispatch` (`ForgetBack.lean:1472`) reads
the *same* `GenChain.as…?` views the compose-side guards read — `asBox?`,
`asMutLoan?`, `asShrLoan?`, `asMutBorrow?`, `asTuple?` — so one family of
left-endpoint lemmas serves **both** sides.  ✅ **[SRC]** confirmed by reading
each arm's scrutinee, not by name.

The 65 rows all have left endpoint `a = .cons T n αs τs υs`.  Every view below
demands a *different* head constructor there, so each declines **vacuously** —
no reasoning about the arm's body required.

⚠ Note the direction: `forgetDispatch`'s own type fixes `.covariant`
(`ForgetBack.lean:1474`), but the lemmas below are stated at **arbitrary `p`**,
which is strictly stronger and makes them reusable on the compose side. -/

section ConsLeft

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- **[MC]** -/
theorem left_box_of_asBox (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl)
    (hx : (GenChain.asBox? c hnr).isSome = true) : ∃ τ, a = .box τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨τ, _, ⟨he⟩, _, _⟩ := w
  exact ⟨τ, he⟩

/-- **[MC]** -/
theorem left_tuple_of_asTuple (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl)
    (hx : (GenChain.asTuple? c hnr).isSome = true) : ∃ σs, a = .tuple σs := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨σs, _, ⟨he⟩, _, _, _⟩ := w
  exact ⟨σs, he⟩

/-- **[MC]** -/
theorem left_mutLoan_of_asMutLoan (c : GenChain D Δ Γ p a b)
    (hx : c.asMutLoan?.isSome = true) : ∃ α τ, a = .mutLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ, _, _, ⟨he⟩, _, _, _⟩ := w
  exact ⟨α, τ, he⟩

/-- **[MC]** -/
theorem left_shrLoan_of_asShrLoan (c : GenChain D Δ Γ p a b)
    (hx : c.asShrLoan?.isSome = true) : ∃ α τ, a = .shrLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ, _, _, ⟨he⟩, _, _, _⟩ := w
  exact ⟨α, τ, he⟩

/-- **[MC]** -/
theorem left_mutBorrow_of_asMutBorrow (c : GenChain D Δ Γ p a b)
    (hx : c.asMutBorrow?.isSome = true) :
    ∃ α τp τc, a = .mutBorrow α τp τc := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τp, τc, _, _, _, ⟨he⟩, _, _, _, _⟩ := w
  exact ⟨α, τp, τc, he⟩

variable {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}

/-- ⚠⚠ **The 65 rows' left endpoint kills five views outright.**  A chain whose
    left endpoint is an *unfolded* constructor value is refused by `asBox?`,
    `asTuple?`, `asMutLoan?`, `asShrLoan?` and `asMutBorrow?` — **vacuously**,
    because each demands a different head constructor there.

    ⚠ Together with `GenChain.asAdtArg?_eq_none_of_cons_left` (already proved in
    `ForgetBlock.lean`) this converts **six** of the arms I previously only
    *reasoned* about into machine-checked declines. **[MC]** -/
theorem cons_left_refuses (c : GenChain D Δ Γ p (.cons T n αs τs υs) b)
    (hnr : c.NoRefl) :
    GenChain.asBox? c hnr = none ∧ GenChain.asTuple? c hnr = none ∧
      c.asMutLoan? = none ∧ c.asShrLoan? = none ∧ c.asMutBorrow? = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases h : GenChain.asBox? c hnr with
    | none => rfl
    | some _ =>
        obtain ⟨_, hc⟩ := left_box_of_asBox c hnr (by rw [h]; rfl)
        exact absurd hc (by simp)
  · cases h : GenChain.asTuple? c hnr with
    | none => rfl
    | some _ =>
        obtain ⟨_, hc⟩ := left_tuple_of_asTuple c hnr (by rw [h]; rfl)
        exact absurd hc (by simp)
  · cases h : c.asMutLoan? with
    | none => rfl
    | some _ =>
        obtain ⟨_, _, hc⟩ := left_mutLoan_of_asMutLoan c (by rw [h]; rfl)
        exact absurd hc (by simp)
  · cases h : c.asShrLoan? with
    | none => rfl
    | some _ =>
        obtain ⟨_, _, hc⟩ := left_shrLoan_of_asShrLoan c (by rw [h]; rfl)
        exact absurd hc (by simp)
  · cases h : c.asMutBorrow? with
    | none => rfl
    | some _ =>
        obtain ⟨_, _, _, hc⟩ := left_mutBorrow_of_asMutBorrow c (by rw [h]; rfl)
        exact absurd hc (by simp)

end ConsLeft

/-! ## The remaining four arms — and they need the ENDPOINT argument, not a variance one

⚠ I was asked to watch whether the negative-direction protection still holds for
the four loan/borrow arms, where the covariance mismatch bites hardest
(`descMutLoanDeadLeft?` fires at all three variances via `mutLoanSame` while
`IsMutLoanRule` is `False` off-covariant).

⚠⚠ **It does not arise.**  All four views carry an **endpoint `PLift`**, so they
are refused on head constructors alone and **variance never enters the argument**
— the lemmas below are stated at arbitrary `p` and mention no variance at all.
That is a cleaner outcome than the direction argument: the covariance mismatch is
simply *irrelevant* to these four, rather than being harmless-but-present.

⚠ Note the split: two views pin the chain's **left** endpoint and two pin its
**right**, so the wall shape — `a = .cons …` **and** `b = .adt …` — is needed to
kill all four.  **[SRC]** `Step/Loans.lean:2186`, `:2211`, `:2441`, `:2467`. -/

section WallRefuses

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- **[MC]** -/
theorem left_shrBorrow_of_asShrBorrow (c : GenChain D Δ Γ p a b)
    (hx : c.asShrBorrow?.isSome = true) : ∃ α τa, a = .shrBorrow α τa := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τa, _, _, ⟨he⟩, _, _, _⟩ := w
  exact ⟨α, τa, he⟩

/-- **[MC]** -/
theorem left_mutLoan_of_asMutLoanDeadLeft (c : GenChain D Δ Γ p a b)
    (hx : c.asMutLoanDeadLeft?.isSome = true) : ∃ α τ, a = .mutLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ, _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ, he⟩

/-- **[MC]** -/
theorem left_shrLoan_of_asShrLoanDeadLeft (c : GenChain D Δ Γ p a b)
    (hx : c.asShrLoanDeadLeft?.isSome = true) : ∃ α τ, a = .shrLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ, _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ, he⟩

/-- ⚠ A **right**-endpoint lemma: `asMutLoanSame?` is an end-read view. **[MC]** -/
theorem right_mutLoan_of_asMutLoanSame (c : GenChain D Δ Γ p a b)
    (hx : c.asMutLoanSame?.isSome = true) : ∃ α τ', b = .mutLoan α τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ', _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ', he⟩

/-- ⚠ Likewise **right**-endpoint. **[MC]** -/
theorem right_shrLoan_of_asShrLoanRight (c : GenChain D Δ Γ p a b)
    (hx : c.asShrLoanRight?.isSome = true) : ∃ α τ', b = .shrLoan α τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ', _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ', he⟩

variable {T T' : String} {n : Nat} {αs αs' : List (Option Lifetime)}
variable {τs τs' υs : List Value}

/-- ⚠⚠ **§36.2's wall shape refuses ten views outright, on head constructors
    alone.**  A chain from an *unfolded* constructor value to a *folded* ADT is
    declined by every endpoint-carrying view in the development — four by its
    left endpoint being `.cons`, two by its right endpoint being `.adt`, and the
    borrow/box/tuple family by either.

    ⚠ With `GenChain.asAdtArg?_eq_none_of_cons_left` (`ForgetBlock.lean`) that is
    **eleven** views, and it closes the negative direction of the §36.2 audit for
    every arm of `forgetDispatch` whose scrutinee is one of them. **[MC]** -/
theorem wall_refuses
    (c : GenChain D Δ Γ p (.cons T n αs τs υs) (.adt T' αs' τs'))
    (hnr : c.NoRefl) :
    GenChain.asBox? c hnr = none ∧ GenChain.asTuple? c hnr = none ∧
      c.asMutLoan? = none ∧ c.asShrLoan? = none ∧ c.asMutBorrow? = none ∧
      c.asShrBorrow? = none ∧
      c.asMutLoanDeadLeft? = none ∧ c.asShrLoanDeadLeft? = none ∧
      c.asMutLoanSame? = none ∧ c.asShrLoanRight? = none := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cons_left_refuses c hnr
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · cases h : c.asShrBorrow? with
    | none => rfl
    | some _ =>
        obtain ⟨_, _, hc⟩ := left_shrBorrow_of_asShrBorrow c (by rw [h]; rfl)
        exact absurd hc (by simp)
  · cases h : c.asMutLoanDeadLeft? with
    | none => rfl
    | some _ =>
        obtain ⟨_, _, hc⟩ := left_mutLoan_of_asMutLoanDeadLeft c (by rw [h]; rfl)
        exact absurd hc (by simp)
  · cases h : c.asShrLoanDeadLeft? with
    | none => rfl
    | some _ =>
        obtain ⟨_, _, hc⟩ := left_shrLoan_of_asShrLoanDeadLeft c (by rw [h]; rfl)
        exact absurd hc (by simp)
  · cases h : c.asMutLoanSame? with
    | none => rfl
    | some _ =>
        obtain ⟨_, _, hc⟩ := right_mutLoan_of_asMutLoanSame c (by rw [h]; rfl)
        exact absurd hc (by simp)
  · cases h : c.asShrLoanRight? with
    | none => rfl
    | some _ =>
        obtain ⟨_, _, hc⟩ := right_shrLoan_of_asShrLoanRight c (by rw [h]; rfl)
        exact absurd hc (by simp)

end WallRefuses

/-! ## ⚠⚠ The §36.2 65-row caveat, CLOSED

The tenth and last arm I had only *reasoned* about is `forgetMutLoanRightFront`
(`ForgetBack.lean:1276`).  Its scrutinee is `GenChain.asMutLoanRightFront?`,
which carries `PLift (b = .mutLoan α τ')` (`ForgetBack.lean:1263`) — a **right**
endpoint constraint, refuted by the wall's `b = .adt …`.

⚠ It is refused twice over and independently: its own docstring notes it matches
`| .single g` only, *"refusing a `cons`"*, so the length argument kills it too.

**Tally for `forgetDispatch`'s fourteen arms on the wall shape:**

| arm | why it declines |
| --- | --- |
| `forgetFront` | `asForgetGate?` fires only on `bot`/`mutBorrowDeadRight`/`shrBorrowDeadRight` — **[SRC]**, read at source |
| `forgetBox`, `forgetTuple`, `forgetMutLoan`, `forgetShrLoan`, `forgetMutBorrow` | **[MC]** `cons_left_refuses` |
| `forgetMutLoanSame`, `forgetShrLoanRight`, `forgetMutLoanDeadLeft`, `forgetShrLoanDeadLeft` | **[MC]** `wall_refuses` |
| `forgetMutLoanRightFront` | **[MC]** `wall_refuses_mutLoanRightFront` below |
| `forgetAdt` | **[MC]** `GenChain.asAdtArg?_eq_none_of_cons_left` (`ForgetBlock.lean`) |
| `forgetStructFront`, `forgetUnfoldFront` | **[MC]** length: both match `| .cons _ _ => none` on the **`GenChain`** constructor |

⚠⚠ **Ten arms that were "merely reasoned" are now machine-checked, and none of
the fourteen rests on reasoning about an arm's body.**  The audit's remaining
softness, which I flagged when I first reported the 65 rows, is **retired on
evidence.** -/

section CaveatClosed

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- **[MC]** -/
theorem right_mutLoan_of_asMutLoanRightFront (c : GenChain D Δ Γ p a b)
    (hx : c.asMutLoanRightFront?.isSome = true) :
    ∃ α τ', b = .mutLoan α τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ', ⟨he⟩, _, _⟩ := w
  exact ⟨α, τ', he⟩

variable {T T' : String} {n : Nat} {αs αs' : List (Option Lifetime)}
variable {τs τs' υs : List Value}

/-- **The tenth arm, machine-checked.** **[MC]** -/
theorem wall_refuses_mutLoanRightFront
    (c : GenChain D Δ Γ p (.cons T n αs τs υs) (.adt T' αs' τs')) :
    c.asMutLoanRightFront? = none := by
  cases h : c.asMutLoanRightFront? with
  | none => rfl
  | some _ =>
      obtain ⟨_, _, hc⟩ := right_mutLoan_of_asMutLoanRightFront c (by rw [h]; rfl)
      exact absurd hc (by simp)

end CaveatClosed

/-! # The wall against the compose cascade

⚠⚠ **Stated as a claim, not a count.**  The result below is *not* "13 of 18
guards decline".  It is:

> **On §36.2's wall shape — a chain from an unfolded constructor value to a
> folded ADT — nothing in `composeFuel`'s cascade claims the chain except
> possibly `composeLoanCancel` or a forget-gate transport.**

Everything else is refuted here, mechanically, on head constructors alone.

⚠ **Why only those two survive**, and it is structural rather than accidental:

* **`composeLoanCancel`** reads `GenChain.asLoanCancelBlk?`, which is a **scan**
  for a rewritable adjacent pair — it constrains **neither** endpoint, so no
  endpoint argument can touch it;
* **the three `composeForgetGate*`** are gated on `GenChain.forgetGateBack?` /
  `forgetGateFront?` succeeding.  That is **transport, not shape** — and it is
  exactly **HOLE 16**, which belongs to the skeleton owner.

⚠⚠ **So the eighteen-guard question is not independent work**: it is this
section, plus `composeLoanCancel`, plus HOLE 16.  ⛔ The `composeForgetGate*`
family is deliberately **not** touched here.

⚠ Endpoints survive normalisation by typing: `w.1 : GenChain D Δ Γ p a b` carries
the *same* `a` and `b` as `c`, so the wall hypothesis transfers to the
normalised chain with no lemma. -/

section ComposeWall

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
variable {T T' : String} {n : Nat} {αs αs' : List (Option Lifetime)}
variable {τs τs' υs : List Value}

/-- **[MC]** -/
theorem left_mutLoan_of_asMutLoanRightFirst {a b : Value}
    (c : GenChain D Δ Γ p a b) (hx : c.asMutLoanRightFirst?.isSome = true) :
    ∃ α τ', a = .mutLoan α τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ', _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ', he⟩

/-- **[MC]** -/
theorem wall_refuses_mutLoanRightFirst
    (c : GenChain D Δ Γ p (.cons T n αs τs υs) (.adt T' αs' τs')) :
    c.asMutLoanRightFirst? = none := by
  cases h : c.asMutLoanRightFirst? with
  | none => rfl
  | some _ =>
      obtain ⟨_, _, hc⟩ := left_mutLoan_of_asMutLoanRightFirst c (by rw [h]; rfl)
      exact absurd hc (by simp)

variable (hwa : (Value.cons T n αs τs υs).WellFormed D Δ)
variable (hwb : (Value.adt T' αs' τs').WellFormed D Δ)
variable (c : GenChain D Δ Γ p (.cons T n αs τs υs) (.adt T' αs' τs'))
variable (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
variable (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))

/-- **[MC]** -/
theorem composeBox_eq_none_on_wall :
    composeBox hwa hwb c hr hf w rec = none := by
  unfold composeBox
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).1] at h
    exact absurd h (by simp)

/-- **[MC]** -/
theorem composeTuple_eq_none_on_wall :
    composeTuple hwa hwb c hr hf w rec = none := by
  unfold composeTuple
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).2.1] at h
    exact absurd h (by simp)

/-- **[MC]** -/
theorem composeMutLoan_eq_none_on_wall :
    composeMutLoan hwa hwb c hr hf w rec = none := by
  unfold composeMutLoan
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).2.2.1] at h
    exact absurd h (by simp)

/-- **[MC]** -/
theorem composeShrLoan_eq_none_on_wall :
    composeShrLoan hwa hwb c hr hf w rec = none := by
  unfold composeShrLoan
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).2.2.2.1] at h
    exact absurd h (by simp)

/-- **[MC]** -/
theorem composeMutBorrow_eq_none_on_wall :
    composeMutBorrow hwa hwb c hr hf w rec = none := by
  unfold composeMutBorrow
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).2.2.2.2.1] at h
    exact absurd h (by simp)

/-- **[MC]** -/
theorem composeMutLoanSame_eq_none_on_wall :
    composeMutLoanSame hwa hwb c hr hf w rec = none := by
  unfold composeMutLoanSame
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).2.2.2.2.2.2.2.2.1] at h
    exact absurd h (by simp)

/-- **[MC]** -/
theorem composeShrLoanRight_eq_none_on_wall :
    composeShrLoanRight hwa hwb c hr hf w rec = none := by
  unfold composeShrLoanRight
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).2.2.2.2.2.2.2.2.2] at h
    exact absurd h (by simp)

/-- **[MC]** -/
theorem composeMutLoanDeadLeft_eq_none_on_wall :
    composeMutLoanDeadLeft hwa hwb c hr hf w rec = none := by
  unfold composeMutLoanDeadLeft
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).2.2.2.2.2.2.1] at h
    exact absurd h (by simp)

/-- **[MC]** -/
theorem composeShrLoanDeadLeft_eq_none_on_wall :
    composeShrLoanDeadLeft hwa hwb c hr hf w rec = none := by
  unfold composeShrLoanDeadLeft
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).2.2.2.2.2.2.2.1] at h
    exact absurd h (by simp)

end ComposeWall

section ComposeWall2

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
variable {T T' : String} {n : Nat} {αs αs' : List (Option Lifetime)}
variable {τs τs' υs : List Value}

/-- ⚠ A **right**-endpoint lemma: `asMutLoanRight?` is an end-read view. **[MC]** -/
theorem right_mutLoan_of_asMutLoanRight {a b : Value}
    (c : GenChain D Δ Γ p a b) (hx : c.asMutLoanRight?.isSome = true) :
    ∃ α τ', b = .mutLoan α τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ', _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ', he⟩

/-- **[MC]** -/
theorem wall_refuses_mutLoanRight
    (c : GenChain D Δ Γ p (.cons T n αs τs υs) (.adt T' αs' τs')) :
    c.asMutLoanRight? = none := by
  cases h : c.asMutLoanRight? with
  | none => rfl
  | some _ =>
      obtain ⟨_, _, hc⟩ := right_mutLoan_of_asMutLoanRight c (by rw [h]; rfl)
      exact absurd hc (by simp)

variable (hD : D.WellFormed)
variable (hwa : (Value.cons T n αs τs υs).WellFormed D Δ)
variable (c : GenChain D Δ Γ p (.cons T n αs τs υs) (.adt T' αs' τs'))
variable (w : Normalised c)

/-- ⚠ Note the deviant signature — `hD, hwa, c, w` only. **[MC]** -/
theorem composeShrBorrow_eq_none_on_wall :
    composeShrBorrow hD hwa c w = none := by
  unfold composeShrBorrow
  split
  · rfl
  · rename_i h
    rw [(wall_refuses w.1 w.2.2.2.1).2.2.2.2.2.1] at h
    exact absurd h (by simp)

end ComposeWall2

/-! ## ⚠⚠ The claim, stated as a claim

Collecting the above with `GenChain.asAdtArg?_eq_none_of_cons_left`
(`ForgetBlock.lean`), on §36.2's wall shape the following **[MC]** decline:

* by guard — `composeBox`, `composeTuple`, `composeMutLoan`, `composeShrLoan`,
  `composeMutBorrow`, `composeShrBorrow`, `composeMutLoanSame`,
  `composeShrLoanRight`, `composeMutLoanDeadLeft`, `composeShrLoanDeadLeft`;
* by view — `asMutLoanRight?` and `asMutLoanRightFirst?`, the scrutinees of
  `composeMutLoanRight` and `composeMutLoanRightContra`, both refuted on the
  chain's **right** endpoint being `.adt`;
* `composeAdt` / `composeField` are the *target* of the wall, not a refutation of
  it.  ⛔ **THEIR DECLINE IS NOW AN OPEN QUESTION, NOT A FACT.**  This bullet used
  to read *"`hole15_false_on_wall` shows they decline too, which is what makes the
  wall a wall"*.  ⚠ **`hole15_false_on_wall` is RETIRED** — by this very file, at
  the `⚠ RETIRED (option 2, son/adt4-measure)` note ~890 lines above — so the
  citation was a phantom and this file contradicted itself.  The evidence is gone;
  ⚠ **that is not the same as the conclusion being false**, and I have not
  asserted its negation.

  ⚠ Re-derivation was attempted and is **not** available from anything live:
  - **not** via `asAdtHeader?`: `composeHeader`'s first gate is
    `GenChain.asAdtHeader? w.1`, and `CascadeDecline.composeAdt_eq_none_of_view` /
    `…composeField_eq_none_of_view` **[MC]** would close both arms from
    `asAdtHeader? w.1 = none` — but `asAdtHeader?` pins its endpoint only to
    `.adt` **or** `.cons` (via `Value.HasAdtArgs`; see the `[SRC]` table above and
    `Step/Adt.lean:378`), so it does **not** decline on the wall's `.cons` left
    endpoint.  Indeed this file already records that `composeHeader` *can* decline
    while `asAdtHeader?` fires;
  - **not** via `GenChain.asAdtArg?_eq_none_of_cons_left` (`ForgetBlock.lean`,
    live): `composeHeader`'s second gate now reads `GenChain.asAdtArg? wn.1`,
    where `wn.1` is the **normalised header** `hd.hdr`, whose endpoints are
    `.adt → .adt` — the wall's `cons → adt` shape does not arise there.  That is
    exactly the retirement's reason.

  ⇒ Closing this needs a decline for `composeAdt`/`composeField` on the wall shape
  keyed on the **`wn.1` gate**, or a demonstration that they legitimately fire.
  `composeHeader_isSome_of_asAdtArg_some` (`:507`) and
  `hole15_conclusion_imp_composeHeader` are the live `some`-direction lemmas to
  build from.

> ⚠⚠ **Therefore: on the wall shape, nothing in `composeFuel`'s cascade is known
> to claim the chain except possibly `composeLoanCancel`, a forget-gate
> transport, or — ⛔ newly, since the evidence above was retracted —
> `composeAdt` / `composeField` themselves.**
>
> ⚠ The first formulation of this box said "nothing … except possibly
> `composeLoanCancel` or a forget-gate transport", counting `composeAdt` /
> `composeField` as settled.  They are not.  **Sixteen of the eighteen guards are
> `[MC]`-declined here; two are open.**

⚠ Those residues are named, not counted, and they are structural:

1. **`composeLoanCancel`** — `asLoanCancelBlk?` is a *scan* over adjacent pairs
   and constrains neither endpoint, so no endpoint argument reaches it.
2. **`composeForgetGate*`** — gated on transport, which **is HOLE 16**, and
   HOLE 16 is the skeleton owner's. ⛔ Untouched here by instruction.
3. ⛔ **`composeAdt` / `composeField`** — reinstated as a residue by the
   retirement of `hole15_false_on_wall`; see the third bullet above for why
   neither live route re-derives their decline.

⚠⚠ **Consequence worth stating plainly: the all-guards-decline condition blocking
`composeHeaderOr?` — ⚠ a proposed name that does not exist — and the hole the
owner is already closing are the SAME obstruction.**
⛔ RETIRED — this sentence said *"the eighteen-guard condition"*.  **The dispatch
is 19-way**; count against `Assembly.globalCoverageA`'s disjunct list, not against
the historical 18. -/

end GlobalCoverage
end BorrowCheck.BC
