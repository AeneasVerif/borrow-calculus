import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.AndRecWall —
  **the `And.rec` reduction wall on dispatch arm 12 — BROKEN.**

  `CascadeDecline.lean:337-372` reported `composeMutLoanRight_isSome_of_view_of_walk`
  as blocked by an `And.rec` reduction wall, and claimed it *arm-specific* (arm 12's
  payload carries `Descends ∧ Sublist` where arm 13's carries `Descends ∧ Subperm`).

  ⭐ **This module proves the lemma** with clean axioms
  (`[propext, Classical.choice, Quot.sound]`, no `sorryAx`). The wall turns out to
  be an artefact of PROOF STYLE, not of the arm: the `unfold`-then-destructure
  style hits it, but presenting the goal as the already-reduced `match` via `show`
  and `split`ting never creates the stuck `And.rec`. It is byte-for-byte the same
  script that proves the arm-13 mirror in `HoleGuards.lean`. See the theorem
  docstring below for the full diagnosis.

  This module exists so the repair is developed **without editing
  `CascadeDecline.lean`**, which sits inside the spine lane's blast radius. It
  imports `SubtypeTCompose` directly (arm 12's body is unchanged vs HEAD) rather
  than the transiently-broken `CascadeDecline`/`HoleGuards`.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace AndRecWall

/-
  ⚠ IMPORT NOTE: the supervisor's skeleton imported `Scratch.CascadeDecline` and
  `Scratch.HoleGuards`.  Both are TRANSIENTLY BROKEN by the spine lane's in-flight
  repoint of `composeMutLoanRightContra` (arm 13) to the scanning view
  (`CascadeDecline.lean:200` fails `rw`; `HoleGuards.lean` is mid-edit).  Arm 12,
  `composeMutLoanRight` (covariant), is UNCHANGED and `SubtypeTCompose` builds
  clean, so this module imports `SubtypeTCompose` directly to make progress.  The
  proved lemma can be folded back into `CascadeDecline` by the supervisor later.
-/

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

/-- **Arm 12 positive — the `And.rec` wall, BROKEN.**  Covariant + the `forgetOr?`
    walk succeeding + `asMutLoanRight?` firing ⇒ `composeMutLoanRight` fires.

    ⭐ **Resolution of the wall.**  `CascadeDecline.lean:337-372` reported this as
    blocked and *arm-specific* (claiming arm 13's mirror script does not transfer
    to arm 12 because arm 12's payload carries `Descends ∧ Sublist` not
    `Descends ∧ Subperm`).  That diagnosis is a **red herring**: the wall is an
    artefact of the PROOF STYLE, not of the arm.

    * The `unfold composeMutLoanRight; dsimp; split; …; obtain …; rfl` style — the
      one the `_eq_none_of_view` necessity proofs use — DOES hit the wall: after
      `unfold` the terminal `rfl` faces
      `And.rec (motive := …) … = …` and fails "not definitionally equal", because
      `And` is a `Prop` whose recursor cannot iota-reduce on the opaque payload
      proof.  (Reproduced during development; error at the terminal `rfl`.)
    * The **`show`-the-reduced-match** style used below does NOT.  Presenting the
      goal as the already-reduced `match … with | none => none | some hfa => …`
      lets `split` reduce the scrutinees STRUCTURALLY without unfolding the def's
      tactic-block elaboration, so no `And.rec` is ever created; the payload `And`
      is destructured only in the terminal `some` branch, where the value is
      literally `some (build …)` and `.isSome = rfl`.

    This is byte-for-byte the same script that proves the arm-13 mirror
    `HoleGuards.composeMutLoanRightContra_isSome_of_view_of_walk`.  So the wall is
    **not arm-specific** and needs **no** payload-specific `And`-handling lemma —
    the general lesson is methodological: `show` the reduced match and `split`,
    never `unfold` then destructure.  (Corresponds to route 1 of
    `CascadeDecline.lean:369`, "generalise the payload before `split` so no
    `And.rec` is created", achieved here by not unfolding.) -/
theorem composeMutLoanRight_isSome_of_view_of_walk
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hw : (GenChain.mutLoanRightForgetOr?
            ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1).isSome = true)
    (hv : (GenChain.asMutLoanRight? w.1).isSome = true) :
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true := by
  show (match GenChain.mutLoanRightForgetOr?
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 with
    | none => none
    | some hfa =>
      match hmlr : GenChain.asMutLoanRight? w.1 with
      | none => none
      | some v => _).isSome = true
  split
  · rename_i h; rw [h] at hw; exact absurd hw (by simp)
  · split
    · rename_i h; rw [h] at hv; exact absurd hv (by simp)
    · rename_i v h
      obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v
      rfl

section Audit
#check @composeMutLoanRight_isSome_of_view_of_walk
#print axioms composeMutLoanRight_isSome_of_view_of_walk
end Audit

end AndRecWall
end BorrowCheck.BC
