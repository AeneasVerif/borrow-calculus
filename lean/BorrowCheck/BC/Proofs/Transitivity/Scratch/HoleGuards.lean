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

end GlobalCoverage
end BorrowCheck.BC
