/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.LoanEndReadFacts — laneThird.

  ⭐⭐ **The dependency-light END-READ interface for laneBoth's joint
  `HasContractiblePair` descent.**

  This is the *minimal-import* export surface of the loan end-read facts that
  laneBoth consumes for the gate-free loan family.  It re-states, **purely on the
  `GenChain` views** (no dependency on `Block1GateFreeLeg` or the block-1
  assembly stack), the two things a descent uses:

    * **HEAD-read (loan ELIM) decline** — `asMutLoanDeadLeft?` / `asShrLoanDeadLeft?`
      are HEAD-reads, so they fire **iff** the head is the corresponding loan-elim;
      hence `¬(head elim) ⟹ the view declines`.
    * **LAST-read (loan INTRO) decline** — `asMutLoanSame?` / `asShrLoanRight?` /
      `asMutLoanRight?` fire when the chain's LAST element is the corresponding
      loan-intro, front-independently; hence `the view declines ⟹ the last element
      is NOT that intro`.

  It imports only `HoleWalk` (which transitively supplies the `Step/Loans`
  views, `MutLoanRight`, and the `single`/`cons` bridges) — NOT `Block1GateFreeLeg`.
  This keeps the surface stable under laneThird's ongoing assembly edits and
  light at merge time.

  ⚠⚠ **KEYING DISCIPLINE (the two-keying-functions trap).**  Each decline fact
  below is keyed on **its own** view.  In particular the loan-INTRO decline facts
  are keyed on the intro views themselves (`asMutLoanSame?`/`asShrLoanRight?` =
  arms 9/10, `asMutLoanRight?` = arm 13), NOT on `composeMut*` arm results.  Do
  **NOT** try to obtain a `mutLoanSame`/`shrLoanRight` intro-decline from
  `composeMutLoanRight = none`: those read different rules.  Obtain each
  view-decline from your own domain premises (e.g. via the shipped
  `HoleGuards.guard_isSome_of_view_*` contrapositives) and feed it here.

  ⚠ **`asMutLoanRight?` is NOT a pure last-read.**  Its `.cons` alternative has a
  second firing route (a `mutLoanRight` HEAD over a uniform `mutLoan` tail, via
  `mutLoanRightShift?`), so the *converse* (`isSome → lastMutRight`) is FALSE.
  Only the FORWARD direction (`lastMutRight → isSome`) holds — which is all the
  contrapositive below needs, and it is exactly as strong as the other two.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleWalk

namespace BorrowCheck.BC
namespace LoanEndReadFacts

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! # §1 — the end-read predicates, stated on `GenChain` views only -/

/-- **The head fires the mutable loan-ELIM (dead-left) element view.** -/
def GenChain.headMutDeadLeft : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asMutLoanDeadLeftFirst?.isSome = true
  | _, _, .cons g _ => g.asMutLoanDeadLeftFirst?.isSome = true

/-- **The head fires the shared loan-ELIM (dead-left) element view.** -/
def GenChain.headShrDeadLeft : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asShrLoanDeadLeftFirst?.isSome = true
  | _, _, .cons g _ => g.asShrLoanDeadLeftFirst?.isSome = true

/-- **The chain's LAST element fires the mutable loan-INTRO (same) element view.** -/
def GenChain.lastMutSame : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asMutLoanSameLast?.isSome = true
  | _, _, .cons _ t => GenChain.lastMutSame t

/-- **The chain's LAST element fires the shared loan-INTRO (right) element view.** -/
def GenChain.lastShrRight : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asShrLoanRightLast?.isSome = true
  | _, _, .cons _ t => GenChain.lastShrRight t

/-- **The chain's LAST element fires the mutable loan-INTRO (right) element view.** -/
def GenChain.lastMutRight : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asMutLoanRightLast?.isSome = true
  | _, _, .cons _ t => GenChain.lastMutRight t

/-! # §2 — HEAD-read (loan ELIM): fires iff head is the elim, so `¬elim ⟹ declines` -/

/-- ✅ **`asMutLoanDeadLeft?` HEAD-read `cons` bridge** (reads only the head). -/
theorem asMutLoanDeadLeft?_cons {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (GenChain.cons g t).asMutLoanDeadLeft?.isSome = true := by
  simp only [GenChain.asMutLoanDeadLeft?]
  cases hw : g.asMutLoanDeadLeftFirst? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some _ => rfl

/-- ✅ **`asShrLoanDeadLeft?` HEAD-read `cons` bridge.** -/
theorem asShrLoanDeadLeft?_cons {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (GenChain.cons g t).asShrLoanDeadLeft?.isSome = true := by
  simp only [GenChain.asShrLoanDeadLeft?]
  cases hw : g.asShrLoanDeadLeftFirst? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some _ => rfl

/-- ✅ **HEAD-read exactness (mut elim):** `asMutLoanDeadLeft?` fires **iff** the head
    fires the loan-elim element view. -/
theorem asMutLoanDeadLeft?_isSome_iff_headMutDeadLeft :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      ((GenChain.asMutLoanDeadLeft? c).isSome = true ↔ GenChain.headMutDeadLeft c)
  | _, _, .single g => by
      show (GenChain.asMutLoanDeadLeft? (GenChain.single g)).isSome = true ↔
        g.asMutLoanDeadLeftFirst?.isSome = true
      cases hg : g.asMutLoanDeadLeftFirst? with
      | none => simp only [GenChain.asMutLoanDeadLeft?, hg, Option.isSome_none]
      | some _ => simp only [GenChain.asMutLoanDeadLeft?, hg, Option.isSome_some]
  | _, _, .cons g t => by
      show (GenChain.asMutLoanDeadLeft? (GenChain.cons g t)).isSome = true ↔
        g.asMutLoanDeadLeftFirst?.isSome = true
      cases hg : g.asMutLoanDeadLeftFirst? with
      | none => simp only [GenChain.asMutLoanDeadLeft?, hg, Option.isSome_none]
      | some _ => simp only [GenChain.asMutLoanDeadLeft?, hg, Option.isSome_some]

/-- ✅ **HEAD-read exactness (shr elim):** `asShrLoanDeadLeft?` fires **iff** the head
    fires the shared loan-elim element view. -/
theorem asShrLoanDeadLeft?_isSome_iff_headShrDeadLeft :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      ((GenChain.asShrLoanDeadLeft? c).isSome = true ↔ GenChain.headShrDeadLeft c)
  | _, _, .single g => by
      show (GenChain.asShrLoanDeadLeft? (GenChain.single g)).isSome = true ↔
        g.asShrLoanDeadLeftFirst?.isSome = true
      cases hg : g.asShrLoanDeadLeftFirst? with
      | none => simp only [GenChain.asShrLoanDeadLeft?, hg, Option.isSome_none]
      | some _ => simp only [GenChain.asShrLoanDeadLeft?, hg, Option.isSome_some]
  | _, _, .cons g t => by
      show (GenChain.asShrLoanDeadLeft? (GenChain.cons g t)).isSome = true ↔
        g.asShrLoanDeadLeftFirst?.isSome = true
      cases hg : g.asShrLoanDeadLeftFirst? with
      | none => simp only [GenChain.asShrLoanDeadLeft?, hg, Option.isSome_none]
      | some _ => simp only [GenChain.asShrLoanDeadLeft?, hg, Option.isSome_some]

/-- ⭐ **The loan-ELIM decline fact, packaged** — `¬(head loan-elim) ⟹ both dead-left
    chain views decline.**  Keyed on the dead-left views themselves. -/
theorem deadLeft_views_decline_of_not_headElim
    {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : ¬ (GenChain.headMutDeadLeft c ∨ GenChain.headShrDeadLeft c)) :
    (GenChain.asMutLoanDeadLeft? c).isSome = false ∧
      (GenChain.asShrLoanDeadLeft? c).isSome = false := by
  refine ⟨?_, ?_⟩
  · rw [Bool.eq_false_iff, Ne, asMutLoanDeadLeft?_isSome_iff_headMutDeadLeft c]
    exact fun hh => h (Or.inl hh)
  · rw [Bool.eq_false_iff, Ne, asShrLoanDeadLeft?_isSome_iff_headShrDeadLeft c]
    exact fun hh => h (Or.inr hh)

/-! # §3 — LAST-read (loan INTRO): fires when last is the intro, so decline ⟹ ¬last -/

/-- ✅ **A mutable loan-INTRO (same) last element fires `asMutLoanSame?`.** -/
theorem asMutLoanSame?_isSome_of_lastMutSame :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → GenChain.lastMutSame c →
      (GenChain.asMutLoanSame? c).isSome = true
  | _, _, .single g, h => HoleWalk.asMutLoanSame?_single g h
  | _, _, .cons g t, h =>
      GenChain.asMutLoanSame?_isSome_cons g t (asMutLoanSame?_isSome_of_lastMutSame t h)

/-- ✅ **A shared loan-INTRO (right) last element fires `asShrLoanRight?`.** -/
theorem asShrLoanRight?_isSome_of_lastShrRight :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → GenChain.lastShrRight c →
      (GenChain.asShrLoanRight? c).isSome = true
  | _, _, .single g, h => HoleWalk.asShrLoanRight?_single g h
  | _, _, .cons g t, h =>
      GenChain.asShrLoanRight?_isSome_cons g t (asShrLoanRight?_isSome_of_lastShrRight t h)

/-- ✅ **A mutable loan-INTRO (right) last element fires `asMutLoanRight?`.**
    ⚠ FORWARD only: the `.cons` view also fires via the head+uniform-tail
    `mutLoanRightShift?` route, so the converse is FALSE — but this direction (all
    the contrapositive needs) holds exactly as for the same/shr intros, using the
    unconditional `asMutLoanRight?_isSome_cons` lift. -/
theorem asMutLoanRight?_isSome_of_lastMutRight :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → GenChain.lastMutRight c →
      (GenChain.asMutLoanRight? c).isSome = true
  | _, _, .single g, h => HoleWalk.asMutLoanRight?_single g h
  | _, _, .cons g t, h =>
      GenChain.asMutLoanRight?_isSome_cons g t (asMutLoanRight?_isSome_of_lastMutRight t h)

/-- ✅ **Intro-decline (mut same):** `asMutLoanSame? = none ⟹` last is not a same-intro. -/
theorem not_lastMutSame_of_asMutLoanSame?_none {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : (GenChain.asMutLoanSame? c).isSome = false) : ¬ GenChain.lastMutSame c := fun hl => by
  rw [asMutLoanSame?_isSome_of_lastMutSame c hl] at h; exact Bool.noConfusion h

/-- ✅ **Intro-decline (shr right):** `asShrLoanRight? = none ⟹` last is not a right-intro. -/
theorem not_lastShrRight_of_asShrLoanRight?_none {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : (GenChain.asShrLoanRight? c).isSome = false) : ¬ GenChain.lastShrRight c := fun hl => by
  rw [asShrLoanRight?_isSome_of_lastShrRight c hl] at h; exact Bool.noConfusion h

/-- ⭐⭐ **GAP 2 — Intro-decline (mut right):** `asMutLoanRight? = none ⟹` the chain's
    last element is NOT a `MutableLoan-Right` intro.  This is the arm-13 view keyed on
    **its own** view (`asMutLoanRight?`), the exact complement fact laneBoth's
    `MutBorrowSucc`/`ShrBorrowSucc` dispatch consumes for the `mutLoanRight` successor.
    Stated on the view, so laneBoth obtains the `= none` premise from its own domain. -/
theorem not_lastMutRight_of_asMutLoanRight?_none {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : (GenChain.asMutLoanRight? c).isSome = false) : ¬ GenChain.lastMutRight c := fun hl => by
  rw [asMutLoanRight?_isSome_of_lastMutRight c hl] at h; exact Bool.noConfusion h

/-- ⭐⭐ **The packaged intro-decline for laneBoth** — if ALL THREE loan-intro chain views
    decline (arms 9/10/13), then the chain's last element is NONE of the three loan
    intros.  Keyed on the intro views, NOT on `composeMut*` arm results. -/
theorem no_last_intro_of_intro_views_decline {a b : Value} (c : GenChain D Δ Γ p a b)
    (hm : (GenChain.asMutLoanSame? c).isSome = false)
    (hs : (GenChain.asShrLoanRight? c).isSome = false)
    (hr : (GenChain.asMutLoanRight? c).isSome = false) :
    ¬ (GenChain.lastMutSame c ∨ GenChain.lastShrRight c ∨ GenChain.lastMutRight c) := by
  rintro (hl | hl | hl)
  · exact not_lastMutSame_of_asMutLoanSame?_none c hm hl
  · exact not_lastShrRight_of_asShrLoanRight?_none c hs hl
  · exact not_lastMutRight_of_asMutLoanRight?_none c hr hl

end LoanEndReadFacts
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.LoanEndReadFacts.deadLeft_views_decline_of_not_headElim
#print axioms BorrowCheck.BC.LoanEndReadFacts.no_last_intro_of_intro_views_decline
#print axioms BorrowCheck.BC.LoanEndReadFacts.not_lastMutRight_of_asMutLoanRight?_none
end Audit
