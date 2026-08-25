/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdServe — laneThird.

  ⭐⭐⭐ **The `Block1Split3.Third` leg, discharged CONDITIONALLY on the arm firing.**

  With `coveredPlusG` (`Block1CoveredPlusG`) now admitting the two one-sided
  gate/congruence invariant arms, serving `Third` reduces to a single **firing**
  obligation: that `composeMutBorrowGateInvMirror` (the order laneQuant built for
  the `Third` witness) is `isSome` on every `Third` state.

  This module states that firing obligation in its cleanest form and proves — the
  construction being done — that it is the *only* thing between `Third` and
  `coveredPlusG`.  ⛔ The firing obligation itself (`GateInvMirrorFires` on every
  `Third` state) is **OPEN** and is laneFire's target.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusG
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Third

namespace BorrowCheck.BC
namespace Block1Third

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **The firing condition for the `Third`-serving arm at a state** — the mirror
    one-sided gate/congruence arm `composeMutBorrowGateInvMirror` returns `some` on
    `s`.  ⚠ Stated as the arm's own `isSome` (rather than the composition
    succeeding).  A finer *view*-level decomposition
    (`gateInvMirror_isSome_of_views` below) further reduces this to two view
    `isSome`s, which is the cleaner target for laneFire. -/
def GateInvMirrorFires (s : AdmittedState D Δ) : Prop :=
  (@MutBorrowGateArm.composeMutBorrowGateInvMirror D Δ s.Γ s.p s.a s.b s.hD s.hwa s.hwb
    s.c s.hr s.hf s.w s.recur).isSome = true

/-- ✅ **Any state on which the mirror arm fires is `coveredPlusG`.**  (No `Third`
    needed — arm firing alone suffices; this is the 23rd disjunct.) -/
theorem coveredPlusG_of_gateInvMirror_isSome (s : AdmittedState D Δ)
    (hfire : GateInvMirrorFires s) : Block1CoveredPlus.coveredPlusG s :=
  Or.inr (Or.inr (Or.inr (Or.inr hfire)))

/-- ⭐⭐⭐ **THE `Third` LEG, REDUCED TO THE FIRING OBLIGATION, `sorry`-free.**  Given
    that the mirror arm fires on every `Third` state, every `Third` state is
    `coveredPlusG`.  ⛔ The hypothesis `Hfire` is the entire remaining critical path
    for this leg (OPEN — laneFire). -/
theorem third_leg_of_firing
    (Hfire : ∀ s : AdmittedState D Δ, Block1Split3.Third s → GateInvMirrorFires s) :
    ∀ s : AdmittedState D Δ, Block1Split3.Third s → Block1CoveredPlus.coveredPlusG s :=
  fun s ht => coveredPlusG_of_gateInvMirror_isSome s (Hfire s ht)

/-! # §2 — ⭐ the finer VIEW-level firing target for laneFire

  The mirror arm fires exactly when, at `.invariant` polarity, its two halves
  are `isSome`: the gate half `forgetGateBack? … w.1.covHalf` and the congruence
  half `asMutBorrow? (conHalfS w.1)`.  This lemma reduces `GateInvMirrorFires` to
  those two view `isSome`s — the cleanest laneFire target (no reasoning about the
  composition, only about the views firing on the `Third` witness). -/

/-- ⭐⭐ **VIEW ⟹ ARM firing** (at fixed `.invariant`).  Given the gate half and the
    mutBorrow-congruence half both `isSome`, the mirror arm is `isSome`. -/
theorem gateInvMirror_isSome_of_views {Γ : LftCtx} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hg : (GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
            w.1.covHalf hwa).isSome = true)
    (hm : (GenChain.asMutBorrow? (InvSplit.GenChain.conHalfS w.1)).isSome = true) :
    (MutBorrowGateArm.composeMutBorrowGateInvMirror hD hwa hwb c hr hf w rec).isSome = true := by
  obtain ⟨vg, hvg⟩ := Option.isSome_iff_exists.mp hg
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
  unfold MutBorrowGateArm.composeMutBorrowGateInvMirror
  simp only [hvg]
  split
  · rename_i hnone
    rw [hnone] at hv
    exact absurd hv (by simp)
  · simp

end Block1Third
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Third.GateInvMirrorFires
#print axioms BorrowCheck.BC.Block1Third.coveredPlusG_of_gateInvMirror_isSome
#print axioms BorrowCheck.BC.Block1Third.third_leg_of_firing
#print axioms BorrowCheck.BC.Block1Third.gateInvMirror_isSome_of_views
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
