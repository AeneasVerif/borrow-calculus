/-
  Scratch.DropReflsCons — making the `cons`-ness of normalisation's output `[MC]`.

  Additive.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  The fact under test, previously `[D]` only:

  > `GenChain.dropRefls`' `.inr` branch always carries a `cons` chain — so the
  > chain `composeFuel` dispatches on is never a one-element chain.

  ⚠ Route 2 as requested: no induction over the *function*, only `cases`/`split`
  on its result, plus induction on the **fuel**, which is an ordinary `Nat`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace DropReflsCons

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- The chain has at least two elements. -/
def _root_.BorrowCheck.BC.GenChain.IsCons :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single _ => False
  | _, _, .cons _ _ => True

@[simp] theorem isCons_cons {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) : (GenChain.cons g t).IsCons := trivial

@[simp] theorem not_isCons_single {a b : Value} (g : Gen D Δ Γ p a b) :
    ¬ (GenChain.single g).IsCons := id

/-- ⚠⚠ **THE FACT, machine-checked.**

    Stated as an *implication* rather than as a `match` on the result: a `match`
    in the goal makes `split` pick the outermost one, which is the statement's
    own, not the definition's.  As an implication the equation lands in a
    hypothesis and `split at` reaches the definition's matches.

    ⚠ Route 2 as asked: **no induction over the function.**  Induction is on the
    fuel `n`, an ordinary `Nat`; `GenChain.dropRefls` is only ever `split at`. -/
theorem dropRefls_inr_isCons :
    ∀ (n : Nat) {a b : Value} (c : GenChain D Δ Γ p a b)
      (hnorm : c.Normal) (h : c.decl + c.mass < n) (w : _),
      GenChain.dropRefls n c hnorm h = .inr w → w.1.IsCons
  | 0, _, _, _, _, h, _, _ => absurd h (by omega)
  | n + 1, _, _, c, hnorm, h, w, hw => by
      cases c with
      | single g =>
          simp only [GenChain.dropRefls] at hw
          exact absurd hw (by simp)
      | cons g c' =>
          simp only [GenChain.dropRefls] at hw
          split at hw
          · cases hw; exact trivial
          · rename_i w' hdc
            split at hw
            · simp at hw
            · rename_i r hrec
              cases hw
              exact dropRefls_inr_isCons n w'.1 _ _ r hrec

/-- ✅ **The dispatched chain is never a one-element chain** — the form the
    coverage assembly needs.  Follows from the above plus the fact that
    `GenChain.normaliseFull`'s and `normaliseFullFlip`'s `.inr` payloads are
    `dropRefls`' own (they thread it through unchanged).  ⚠ Stated here only for
    `dropRefls`; the transport through `normalize`/`pushFlips` is length-neutral
    but is **not** proved here — see the report. -/
theorem dropRefls_isCons_of_mem {a b : Value} (n : Nat)
    (c : GenChain D Δ Γ p a b) (hnorm : c.Normal) (h : c.decl + c.mass < n)
    (w : _) (hw : GenChain.dropRefls n c hnorm h = .inr w) :
    ¬ ∃ g : Gen D Δ Γ p a b, w.1 = GenChain.single g := by
  rintro ⟨g, hg⟩
  have := dropRefls_inr_isCons n c hnorm h w hw
  rw [hg] at this
  exact this

end DropReflsCons
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.DropReflsCons.dropRefls_inr_isCons
end Audit
