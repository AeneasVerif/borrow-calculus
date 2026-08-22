/-
  Scratch.BackReadGateArm — the §B-11 back-read arm: fire/decline pair.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited — the shipped views are only *observed* declining.

  The gap (`EleventhViews.not_viewFires`, merged): on the contravariant chain
  `[mutLoan, mutLoanRight]` all fifteen `ViewFires` disjuncts decline, while the
  chain is `Reachable ∧ Fresh` and satisfies `AllElemView`/`NoStranded*`.

  This module pairs, **on the same term**:
    * `shipped declines`  — both `mutLoanRight` chain views answer `none`;
    * `repointed fires`   — a back-read payload EXISTS, exhibited concretely,
                            together with the builder that rebuilds the rule.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace BackReadArm

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

section Arm
variable {x y z : Value} {α β : Option Lifetime}
variable (hle : LftLe Γ α β) (hinL : SubtypeT D Δ Γ y z)
variable (hinR : SubtypeT D Δ (Γ.kill α) x y) (hfR : ForgettableT D Δ Γ true x)

/-- Head: the contravariant `Subtype-MutableLoan` comparison. -/
noncomputable abbrev e0 : Gen D Δ Γ .contravariant (.mutLoan β z) (.mutLoan α y) :=
  Gen.base (SubtypeVT.contravariant (SubtypeT.mutLoan rfl rfl hle hinL))

/-- Tail: the contravariant `Subtype-MutableLoan-Right` **gate**. -/
noncomputable abbrev e1 : Gen D Δ Γ .contravariant (.mutLoan α y) x :=
  Gen.base (SubtypeVT.contravariant (SubtypeT.mutLoanRight rfl rfl hinR hfR))

/-- The §B-11 chain. -/
noncomputable abbrev ch : GenChain D Δ Γ .contravariant (.mutLoan β z) x :=
  GenChain.cons (e0 (Γ := Γ) hle hinL) (GenChain.single (e1 (Γ := Γ) hinR hfR))

/-! ## 1. ⛔ SHIPPED DECLINES — both `mutLoanRight` chain views, on this term -/

/-- ⛔ The **covariant** chain view declines: `descMutLoanRight?` is
    covariant-only, so it is `none` at `contravariant`. -/
theorem shipped_asMutLoanRight_declines :
    (ch (Γ := Γ) hle hinL hinR hfR).asMutLoanRight? = none := rfl

/-- ⛔ The **contravariant** chain view declines too: it is **front**-read, and
    the chain's first element is the comparison, not the gate.  **This is the
    gap.** -/
theorem shipped_asMutLoanRightFirst_declines :
    (ch (Γ := Γ) hle hinL hinR hfR).asMutLoanRightFirst? = none := rfl

/-! ## 2. ✅ REPOINTED FIRES — the back-read payload, exhibited

⚠ The payload's two transports, and their **directions**, are the part a
specification can get wrong:

* `Ctx.Le.kill_le : LftLe Γ β α → Ctx.Le (Γ.kill β) (Γ.kill α)`
  (`Proofs/Subtyping.lean:1288`), applied to `hle : LftLe Γ α β`, gives
  `Ctx.Le (Γ.kill α) (Γ.kill β)` — the gate's premise moves **up** to the
  composite's context;
* `Ctx.Le.kill_self Γ β : Ctx.Le Γ (Γ.kill β)` moves the comparison's there too.
-/

/-- The gate's own premise, transported from `Γ.kill α` to `Γ.kill β`. -/
noncomputable def contentLeft : SubtypeT D Δ (Γ.kill β) x y :=
  hinR.mono (Ctx.Le.kill_le hle)

/-- The comparison's content premise, transported from `Γ` to `Γ.kill β`. -/
noncomputable def contentRight : SubtypeT D Δ (Γ.kill β) y z :=
  hinL.mono (Ctx.Le.kill_self Γ β)

/-- ✅ **The content chain the arm hands to `rec`** — `x → z` at `Γ.kill β`,
    the same shape `asMutLoanRight?`'s covariant payload has at `Γ.kill α`. -/
noncomputable def contentChain : GenChain D Δ (Γ.kill β) .covariant x z :=
  GenChain.cons
    (Gen.base (SubtypeVT.covariant (contentLeft (Γ := Γ) hle hinR)))
    (GenChain.single (Gen.base (SubtypeVT.covariant (contentRight (Γ := Γ) hinL))))

/-- ✅✅ **The builder.**  Given what one `rec` call on `contentChain` returns,
    it produces the chain's own denotation — and the rule it applies is
    `Subtype-MutableLoan-Right` itself, at the composite's endpoints. -/
noncomputable def build (hcontent : SubtypeT D Δ (Γ.kill β) x z) :
    SubtypeVT D Δ Γ .contravariant (.mutLoan β z) x :=
  SubtypeVT.contravariant (SubtypeT.mutLoanRight rfl rfl hcontent hfR)

/-- ✅✅✅ **THE FIRE.**  A back-read payload exists on the very term the shipped
    views decline: the loan `(β, z)` read off the chain's **left** endpoint, the
    content chain at `Γ.kill β`, and the builder. -/
theorem repointed_fires
    (hle' : LftLe Γ α β) (hinL' : SubtypeT D Δ Γ y z)
    (hinR' : SubtypeT D Δ (Γ.kill α) x y) (hfR' : ForgettableT D Δ Γ true x) :
    ∃ (b' : Option Lifetime) (z' : Value)
      (_ha : (Value.mutLoan β z) = .mutLoan b' z')
      (_c : GenChain D Δ (Γ.kill b') .covariant x z')
      (_bld : SubtypeT D Δ (Γ.kill b') x z' →
        SubtypeVT D Δ Γ .contravariant (.mutLoan β z) x), True :=
  ⟨β, z, rfl, contentChain (Γ := Γ) hle' hinL' hinR', build (Γ := Γ) hfR', trivial⟩

end Arm
end BackReadArm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BackReadArm.shipped_asMutLoanRight_declines
#print axioms BorrowCheck.BC.BackReadArm.shipped_asMutLoanRightFirst_declines
#print axioms BorrowCheck.BC.BackReadArm.contentLeft
#print axioms BorrowCheck.BC.BackReadArm.contentRight
#print axioms BorrowCheck.BC.BackReadArm.contentChain
#print axioms BorrowCheck.BC.BackReadArm.build
#print axioms BorrowCheck.BC.BackReadArm.repointed_fires
end Audit
