/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdSplit — laneThird.

  ⭐⭐⭐ **The RESTRUCTURED third leg (laneFire's polarity/coverage spec), and the
  transitivity payoff — factored so a further `∨ <new-arm>` disjunct is one line.**

  ⚠ `ViewedOrAllBlock` is FALSE at covariant (`[base(mutBorrowDeadRight), subst@mutBorrow]`
  is `Covered` but neither `blockView` nor `AllElemBlkFlip`).  So the honest third leg is a
  **polarity/coverage split** (`hfire_imp_third_invariant`: the mirror arm is `none`
  off-invariant):
    * **invariant `Third`** → the mirror arm (`GateInvMirrorFires`);
    * **non-invariant `Third`** → `s.Covered` (the block-cancel scan on the `[gate, block]` pair).

  ⛔ **"∨ Covered" is NOT known to suffice**: laneFire showed `[base(covariant Subtype-Bot),
  subst@mutBorrow]` is served by NO arm (no covariant FRONT-gate arm; only covariant END #15
  and contravariant FRONT #16) and is NOT `Covered` — a candidate covariant gap needing a NEW
  arm, reachability pending.  ⇒ the split hypothesis `ThirdSplit` is stated as a **disjunction
  in a shape that a further `∨ NewArmFires` disjunct extends trivially** (`third_leg_of_split`
  case-splits it; adding a served disjunct adds one case).

  Fully additive: `Block1LegsCloseGB` (the `Hfire`-form assembly) is left byte-identical.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LegsCloseGB
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdServe

namespace BorrowCheck.BC
namespace Block1ThirdSplit

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **The restructured third-leg discharge.**  From the polarity/coverage dichotomy
    (`Hsplit`) plus the invariant-slice firing (`Hinv`), every `Third` state is
    `coveredPlusGB`: invariant → mirror arm, non-invariant → `Covered`. -/
theorem third_leg_of_split
    (Hinv : ∀ s : AdmittedState D Δ, Block1Split3.Third s → s.p = .invariant →
      Block1Third.GateInvMirrorFires s)
    (Hsplit : ∀ s : AdmittedState D Δ, Block1Split3.Third s →
      (s.p = .invariant ∨ s.Covered)) :
    ∀ s : AdmittedState D Δ, Block1Split3.Third s →
      Block1CoveredPlus.coveredPlusGB s :=
  fun s ht => (Hsplit s ht).elim
    (fun hp => Block1CoveredPlus.coveredPlusGB_of_coveredPlusG s
      (Block1Third.coveredPlusG_of_gateInvMirror_isSome s (Hinv s ht hp)))
    (fun hcov => Block1CoveredPlus.coveredPlusGB_of_covered s hcov)

/-- ⭐⭐ **The three-leg assembly with a FULLY ABSTRACT third leg.**  Any third-leg
    discharge (`Hthird`) plugs in — the `em` split is unchanged, so a later polarity
    re-shape or a new arm touches only `Hthird`. -/
theorem forall_coveredPlusGB_of_legs'
    (Hbv : ∀ s : AdmittedState D Δ,
      Block1Empty.blockView s → Block1CoveredPlus.coveredPlusGB s)
    (Hthird : ∀ s : AdmittedState D Δ,
      Block1Split3.Third s → Block1CoveredPlus.coveredPlusGB s) :
    ∀ s : AdmittedState D Δ, Block1CoveredPlus.coveredPlusGB s := by
  intro s
  by_cases hbv : Block1Empty.blockView s
  · exact Hbv s hbv
  · by_cases hab : s.w.1.AllElemBlkFlip
    · exact Block1LegsCloseGB.allElemBlkFlip_leg_GB s hab
    · exact Hthird s ⟨hbv, hab⟩

/-- ⭐⭐⭐ **TRANSITIVITY with the restructured (polarity/coverage) third leg, `sorry`-free.**
    Conditional on: `Hgate` (gate case), `Hgf` (gate-free), and the restructured
    third-leg pair `Hinv` (invariant → mirror) + `Hsplit` (Third → invariant ∨ Covered).
    ⭐ `hboth` eliminated (T30) — the `.both` arms discharge reachability internally. -/
theorem Subtype.transOfThirdSplit
    (Hgate : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlockR → s.Covered)
    (Hgf : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → ¬ s.GateBlockR →
      Block1CoveredPlus.coveredPlusGB s)
    (Hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → s.p = .invariant → Block1Third.GateInvMirrorFires s)
    (Hsplit : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → (s.p = .invariant ∨ s.Covered))
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfForallCoveredPlusGB
    (fun {D Δ} s =>
      forall_coveredPlusGB_of_legs'
        (fun s => Block1LegsCloseGB.blockView_leg_GB
          (fun s => Hgate s) (fun s => Hgf s) s)
        (fun s => third_leg_of_split (fun s => Hinv s) (fun s => Hsplit s) s) s)
    hD hwa h₀ h₁

end Block1ThirdSplit
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1ThirdSplit.third_leg_of_split
#print axioms BorrowCheck.BC.Block1ThirdSplit.Subtype.transOfThirdSplit
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
