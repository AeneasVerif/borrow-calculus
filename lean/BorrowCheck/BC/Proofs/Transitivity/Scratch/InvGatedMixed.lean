import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedFamily

/-!
  Scratch.InvGatedMixed — laneH4, **WORKING PROTOTYPE. CONTAINS `sorry`.**
  ⛔ DELIBERATELY UNREGISTERED. Do not register.

  The cross-family invariant contraction (ENTRY 44/46/57 of
  `reports/report-laneH4-invgate.md`): the body that `SubtypeVT.pairContract?`'s
  `| invariant _ _ => exact none` arm would carry.

  * forward  (`a → b`) : **TRANSPORT** — `GenChain.forgetGateBack?` at `zeroGC`
  * backward (`b → a`) : **CONTRACTION** — `SubtypeT.pairContract?`, swapped

  Stated as a standalone declaration with the result type `SubtypeVT.pairContract?`
  would have to produce, exactly as `WallDispatch.pairContractInv` was — so that
  nothing shipped is touched while the obligations are measured.
-/

namespace BorrowCheck.BC
namespace InvGatedMixed

open InvGatedServe BotReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- The forward pair, as the covariant chain the transport reads. -/
noncomputable def fwdChain {a m b : Value}
    (g₀ : SubtypeT D Δ Γ a m) (h₀ : SubtypeT D Δ Γ m b) :
    GenChain D Δ Γ .covariant a b :=
  .cons (Gen.base (SubtypeVT.covariant g₀)) (.single (Gen.base (SubtypeVT.covariant h₀)))

/-- ⭐ **THE CROSS-FAMILY INVARIANT CONTRACTION — prototype.**

    ⛔ Three `sorry`s, one per `PairContract` obligation.  Their goals are the
    deliverable: each is a measure bound on the TRANSPORT-built element. -/
noncomputable def pairContractInvMixed {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g₀ : SubtypeT D Δ Γ a m) (g₁ : SubtypeT D Δ Γ m a)
    (h₀ : SubtypeT D Δ Γ m b) (h₁ : SubtypeT D Δ Γ b m) :
    Option (SubtypeVT.PairContract D Δ Γ .invariant a b
      (SubtypeVT.invariant g₀ g₁).npromo (SubtypeVT.invariant h₀ h₁).npromo
      (SubtypeVT.invariant g₀ g₁).size (SubtypeVT.invariant h₀ h₁).size
      (SubtypeVT.invariant g₀ g₁).nodes (SubtypeVT.invariant h₀ h₁).nodes) :=
  match GenChain.forgetGateBack? hD ForgetTotalProbe.zeroGC (fwdChain g₀ h₀) hwa,
      SubtypeT.pairContract? hD
        ((Subtype.wellFormed_iff hD h₀.toProp).mp
          ((Subtype.wellFormed_iff hD g₀.toProp).mp hwa)) h₁ g₁ with
  | some v, some r₁ =>
      some ⟨.invariant (v.1 v.2 (Compat.refl rfl)).out_cov r₁.elem,
        by sorry,
        by sorry,
        by sorry⟩
  | _, _ => none

end InvGatedMixed
end BorrowCheck.BC
