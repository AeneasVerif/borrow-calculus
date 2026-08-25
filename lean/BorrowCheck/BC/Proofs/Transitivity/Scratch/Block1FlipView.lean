/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipView — laneH1.

  ⭐⭐ **Path 2, step 1: the flip-aware block RECOGNITION view (Scratch-side, no core edit).**

  §A = `flip(subst@mutBorrow)` is reachable (round 13) and served by **no** current arm,
  because both `Gen.asMutBorrowBlk?` and the core `Gen.asMutBorrowBlkF?`
  (`Step/Loans.lean:1690`) have `| flip _ => none` — the "MISSING composition" the source
  comment (`:1700`) already names.  This module supplies the missing recognition **on the
  Scratch side**, exactly as `Gen.asMutBorrowBlk?` itself was built Scratch-side: it sees a
  block through **zero or one** `Gen.flip`.

  ⭐ Confirms the **view half** of the 21st-arm playbook needs **no `Step/Loans` edit**.  The
  remaining pieces (a serving 21st arm + its reachability provider + cascade termination)
  are tracked in `reports/report-laneH1-route.md` round 14, with two identified risks:
  (a) whether the mixed spliced chain `current ++ base ++ reverse(promise)` is *uniformly*
  recognised (the `base` element's shape), and (b) whether the flipped block's children are
  reachable via existing `Reachable` constructors or need a new (core) one.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Split

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐ **Flip-aware block recognition**: a block directly, or under one `Gen.flip`.  This is
    the recognition the two shipped views miss on `flip(subst@mutBorrow)`. -/
noncomputable def Gen.isBlkFlip {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) : Bool :=
  match g with
  | .flip g₀ => g₀.asMutBorrowBlk?.isSome
  | _ => g.asMutBorrowBlk?.isSome

/-- ✅ **Recognises the §A element** `flip(subst@mutBorrow)` — the gap both shipped views
    miss. -/
theorem Gen.isBlkFlip_flip_subst_mutBorrow {p : Variance} (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps)).isBlkFlip = true := by
  simp only [Gen.isBlkFlip]
  exact (Gen.asMutBorrowBlk?_fires_on_block T_d β₀ σp σc αs αs' τs τs'
    hv hwf har hα hτsh hok ps).2

/-- ✅ **Still recognises a bare block** `subst@mutBorrow` (the current-half element of the
    splice) — so `isBlkFlip` extends, not replaces, `asMutBorrowBlk?`. -/
theorem Gen.isBlkFlip_subst_mutBorrow {p : Variance} (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).isBlkFlip = true := by
  simp only [Gen.isBlkFlip]
  exact (Gen.asMutBorrowBlk?_fires_on_block T_d β₀ σp σc αs αs' τs τs'
    hv hwf har hα hτsh hok ps).2

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Gen.isBlkFlip
#print axioms BorrowCheck.BC.Gen.isBlkFlip_flip_subst_mutBorrow
#print axioms BorrowCheck.BC.Gen.isBlkFlip_subst_mutBorrow
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
