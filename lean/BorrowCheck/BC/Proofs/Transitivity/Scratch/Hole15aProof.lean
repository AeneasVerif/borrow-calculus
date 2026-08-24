import BorrowCheck.BC.Proofs.Transitivity.Scratch.HadtAttack
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGuards

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole15aProof —
  attack on `HoleGuards`'s `GlobalCoverage.Hole15a` (`Scratch/HoleGuards.lean:490`).

  See `reports/report-lanefa-hadt.md` for the full account. Summary:

  `Hole15a` takes `composeHeader`'s success as a hypothesis and asks for
  `composeAdt.isSome ∨ composeField.isSome`. It splits on the endpoints
  (`hd.ha`/`hd.hb : _.HasAdtArgs`, each `= .adt` or `= .cons`):

  * **both `.adt` (folded)** ⇒ `composeAdt` fires — its `dite (a=.adt ∧ b=.adt)`
    is discharged by `hasAdtArgs_eq_adt`. This half is **PROVED** below
    (`hole15a_bothFolded`), fully independent of reachability.

  * **some `.cons` (unfolded)** ⇒ `composeAdt`'s `dite` is `False`, so
    `composeField` must fire. `composeField` (`SubtypeTCompose.lean:1278`) has two
    further gates past `composeHeader`: `asAdtField? hD (fieldCtor a b) w.1` must
    fire, and the `hsp` `dite` must hold. Its own docstring records
    `composeField = none` "when the descent consumes no occurrence AND some
    element is a block" — i.e. `hsp` genuinely FAILS on §78's block chains. So the
    unfolded case is NOT hypothesis-free: it is exactly the §78 measure wall.

  `hole15a_reduce` below makes the reduction precise: `Hole15a` follows from
  `composeField.isSome` in the not-both-folded case.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace Hole15aProof

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- A `HasAdtArgs` value that is known to be a folded ADT is that folded ADT. -/
theorem hasAdtArgs_eq_adt {v : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    {T₀ : String} {αs₀ : List (Option Lifetime)} {τs₀ : List Value}
    (h : v.HasAdtArgs T αs τs) (hv : v = .adt T₀ αs₀ τs₀) :
    v = .adt T αs τs := by
  rcases h with h | ⟨n, υs, h⟩
  · exact h
  · rw [hv] at h; exact absurd h (by simp)

/-- ✅ **Hole15a, both-folded case: `composeAdt` fires.**  When both endpoints are
    folded ADTs, `composeHeader`'s success is enough — the `dite (a=.adt ∧ b=.adt)`
    is `dif_pos`. Fully independent of reachability. -/
theorem hole15a_bothFolded (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    {Ta Tb : String} {αa αb : List (Option Lifetime)} {τa τb : List Value}
    (hfa : a = .adt Ta αa τa) (hfb : b = .adt Tb αb τb)
    (hch : (composeHeader hwa hwb c hr hf w rec).isSome = true) :
    (composeAdt hwa hwb c hr hf w rec).isSome = true := by
  unfold composeAdt
  split
  · next hn => rw [hn] at hch; simp at hch
  · next hdo _ =>
      rw [dif_pos (show a = Value.adt hdo.T hdo.αs hdo.τs ∧
          b = Value.adt hdo.T hdo.αs' hdo.τs' from
        ⟨hasAdtArgs_eq_adt hdo.ha hfa, hasAdtArgs_eq_adt hdo.hb hfb⟩)]
      rfl

/-- ✅ **Hole15a, reduced.**  The whole obligation follows once the unfolded case
    is served by `composeField`.  `Hunf` is the exact residue: when at least one
    endpoint is unfolded (`¬ both `.adt``), `composeField` succeeds.  The
    both-folded case is discharged by `hole15a_bothFolded`.

    This isolates the residue to a single precise statement about `composeField`
    on unfolded endpoints — which is the §78 `hsp` measure wall. -/
theorem hole15a_reduce (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (Hunf : (GenChain.asAdtHeader? w.1).isSome = true →
      (composeHeader hwa hwb c hr hf w rec).isSome = true →
      (¬ ((∃ T αs τs, a = .adt T αs τs) ∧ (∃ T αs τs, b = .adt T αs τs))) →
      (composeField hD hwa hwb c hr hf w rec).isSome = true) :
    GlobalCoverage.Hole15a hD hwa hwb c hr hf w rec := by
  intro hhdr hch
  by_cases hfold : (∃ T αs τs, a = .adt T αs τs) ∧ (∃ T αs τs, b = .adt T αs τs)
  · obtain ⟨⟨Ta, αa, τa, hfa⟩, ⟨Tb, αb, τb, hfb⟩⟩ := hfold
    exact Or.inl (hole15a_bothFolded hwa hwb c hr hf w rec hfa hfb hch)
  · exact Or.inr (Hunf hhdr hch hfold)

/-- ⚠ **The polarity gate inside `composeField`.**  Past `composeHeader`,
    `asAdtField?` and `hsp`, `composeField` still calls `SubtypeVT.mkAdtFields`,
    which is itself an `Option`.  On an `a = .cons` / `b = .adt` field pair whose
    ADT is **multi-constructor** it routes through `SubtypeVT.consAdtCov`, and
    that returns `none` at every non-covariant polarity — a calculus fact
    (`adt ≤ cons` is `Subtype-Adt-Struct`, single-constructor only).  So
    `composeField` can decline even with every earlier gate passed.  This `rfl`
    exhibits the gate.

    ⚰ **OBITUARY — the WARRANT for the sentence above has NARROWED.  The `rfl`
    is untouched and the claim is NOT retracted.**

    ✅ **Still true, and still this theorem's content**: `SubtypeVT.consAdtCov`
    really is `none` off `covariant`, and `SubtypeVT.mkAdtFields` really is a
    genuine `Option` — so `composeField` is not a literal `some` and
    `composeField` *can* decline past every earlier gate.  Nothing below changes.

    ⚠ **What narrowed**: the *witness shape* the sentence gestures at is
    **unreachable in one important fragment**.
    `UnfGate4.struct_of_cons_to_adt_contra` (`Scratch/UnfGate4.lean`) proves that
    on an **all-`base` `contravariant`** chain whose **header view fires**, a
    `cons`-left / `adt`-right pair forces `(D.lookup T).constructors.length = 1`
    — i.e. the pair is a **struct**, and `mkAdtFields` then takes its `hstruct`
    branch, which is an outright `some`.  ⇒ on that fragment this particular
    decline **cannot occur**, and `UnfGate4.composeField_isSome_of_entry_allBase_contra`
    proves `composeField` does not decline there at all.

    ⭐ **The claim survives outside that fragment** — at `invariant`
    (`UnfGate4.consAdtCov_none_inv`, `UnfGate4.adtStructContra_none_inv`: both
    reconstruction helpers answer `none` there, so **both** dangerous pairs are
    live at once), and on chains carrying blocks, which the all-`base`
    hypothesis excludes.  ⛔ **Do not read this note as "the gate is closed."**
    It is closed at `covariant` and at `contravariant` on all-`base` chains, and
    open elsewhere. -/
theorem consAdtCov_none_contra {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value} (s : Nat)
    (hadt : SubtypeVT D Δ Γ .contravariant (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hfld : (D.lookup T).fieldTypes n αs' τs' = τf) (hlen : υs.length = τf.length)
    (h : ∀ k (hk : k < υs.length),
      SubtypeVT D Δ Γ .contravariant υs[k] τf[k]) :
    SubtypeVT.consAdtCov (D := D) (Δ := Δ) (Γ := Γ) (τs := τs) (τs' := τs')
      (υs := υs) s hadt hn hfld hlen h = none := rfl

/-- ⚠ **Gate 3, the tractable (some) case.**  When both endpoints are the *same*
    constructor value, `SubtypeVT.mkAdtFields` fires through its first `dite`
    branch (`Subtype-Cons`), so `composeField`'s innermost payload is `some`.
    Together with `consAdtCov_none_contra` this pins gate 3: `mkAdtFields` is a
    genuine `Option` whose success is decided by the endpoint shapes and the
    polarity — which is why `composeField`'s body is NOT a literal `some` and the
    `And.rec`/`show`-`split` technique (which closes the loan arms whose body IS a
    literal `some`) does not by itself close `composeField`. -/
theorem mkAdtFields_isSome_bothCons {T : String} {ctor : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' left right : List Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (ha : a.HasAdtFields D T αs τs ctor left)
    (hb : b.HasAdtFields D T αs' τs' ctor right)
    (hlen : left.length = right.length)
    (hadt : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs'))
    (hfs : ∀ k (hk : k < left.length) (hk' : k < right.length),
      SubtypeVT D Δ Γ p left[k] right[k])
    (hac : a = Value.cons T ctor αs τs left)
    (hbc : b = Value.cons T ctor αs' τs' right) :
    (SubtypeVT.mkAdtFields hwa hwb ha hb hlen hadt hfs).isSome = true := by
  unfold SubtypeVT.mkAdtFields
  rw [dif_pos hac, dif_pos hbc]
  rfl

section Audit
#print axioms hole15a_bothFolded
#print axioms hole15a_reduce
#print axioms consAdtCov_none_contra
#print axioms mkAdtFields_isSome_bothCons
end Audit
