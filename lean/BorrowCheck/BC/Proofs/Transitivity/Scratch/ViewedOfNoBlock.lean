/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ViewedOfNoBlock —
  ⭐ **laneQuant's half of block 1: `Block1Split.ViewedOfNoBlock`.**

  `ViewedOfNoBlock : ∀ s, s.w.1.NoBlock → blockView s` — a chain with no
  `subst`@`.mutBorrow` block (`Gen.IsSubstMutBorrowBlock`) is fully viewed.  This
  is `HevQuantN` minus the one case that made it false.

  This module lifts element viewability to the chain, threading the four
  `Normalised` certificates plus the per-element `¬ IsSubstMutBorrowBlock` from
  `NoBlock`.  The `subst`@`.mutBorrow` element is excluded by `NoBlock`; `declSub`
  by `AllUses NDS`.  Residue (measured, see report): `base`@invariant / `both`
  gate-cross (off-`Reachable`) and `flip(subst`@`.mutBorrow)` (the routing gap one
  `flip` up, which `NoBlock` does NOT catch — `asMutBorrowBlk?` is flip-blind).

  ⚠⚠ **KNOWN-FALSE — DO NOT BUILD ON `viewedOfNoBlock_proved` (ADDENDUM 9–10).**
  The `base`@invariant residue is NOT off-`Reachable` and NOT saved by any
  certificate.  The concrete counter-shape is
  `base(invariant (mutBorrowDeadRight)(mutBorrow-congruence))`:
    • `¬ HasElemViewQ`: `descMutBorrow?`'s invariant arm requires `h₀` to be a
      mutBorrow *congruence* (`Step/Loans.lean:1186`, `cases h₀ with | mutBorrow`),
      but here `h₀ = mutBorrowDeadRight` ⇒ falls to `| _ => none`; and
      `IsInvGated` has NO mutBorrow clause (`GlobalCoverage.lean:1228`, only
      forgetGate / mutLoan / shrLoan).  ⭐ **Machine-checked** for a concrete
      witness in `Scratch/MixedBorrowReach.lean`:
      `mixed_head_not_hasElemViewQ` (both `¬ HasElemView` and `¬ IsInvGated`).
    • satisfies `NoBlock`: it is a `.base`, not `IsSubstMutBorrowBlock` (which
      matches only `.subst`@`.mutBorrow` / `.flip(.subst`@`.mutBorrow)`).
      Machine-checked: `MixedBorrowReach.reachedChain_noBlock`.
    • passes every `Normalised` certificate: `handOut? = none`, `isRefl? = none`
      (`mixed_head_isRefl_none`), `pushFlip? = none` (a `.base` is no flip/both
      redex ⇒ `FlipFree`), `Uses NDS` (no `declSub`).
  ⭐⭐⭐ **SERVING ARM BUILT — BOTH ORDERS (ADDENDUM 18–20).**
  `MutBorrowGateArm.composeMutBorrowGateInv` (congruence a→b, gate b→a) and
  `composeMutBorrowGateInvMirror` (gate a→b, congruence b→a — THIS element's order,
  i.e. the `Third` witness) both elaborate axiom-clean, recursive, with arm-18-style
  child recursion via the new core `Reachable.{covHalf,conHalf}MutBorrow{Promise,Current}`
  constructors (+36 core, additive).  ⭐ The two orders are NOT interchangeable
  (no `c.Reachable → c.reverse.Reachable`), so each has its own reachability path and
  its own independently-discharged termination.  The `sorry` below stays until the arms
  are wired into the block-1 cascade and the third disjunct lands.

  ⛔ Nothing here edits any off-limits module (`Block1Split` cited, not edited).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureChain
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Split
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace ViewedNoBlk

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — element viewability with `NoBlock` (narrow `HasElemViewQ`) -/

/-- ⭐ **Element target (narrow) with `NoBlock` + `NDS`.**  `subst`@`.mutBorrow` is
    excluded by `¬ IsSubstMutBorrowBlock` (it satisfies `⟨rfl, rfl⟩`); `declSub` by
    `Uses NDS`.  Residual `sorry`s: `base`@invariant, `flip`, `both`. -/
theorem elem_hasElemViewQ_of_noBlock : {p : Variance} → {a b : Value} →
    (g : Gen D Δ Γ p a b) → (hno : g.handOut? = none) → (hnr : g.isRefl? = none) →
    (hnds : g.Uses NoDeclSub.NDS) → (hnb : ¬ g.IsSubstMutBorrowBlock) →
    Gen.HasElemViewQ g hnr := by
  intro p a b g
  induction g with
  | base h =>
      intro hno hnr hnds hnb
      cases h with
      | covariant h₀ =>
          exact ViewFiresBridge.hasElemViewQ_of_viewFires15 _ hnr
            (Coverage.viewFires15_base_covariant h₀ hnr)
      | contravariant h₀ =>
          exact ViewFiresBridge.hasElemViewQ_of_viewFires15 _ hnr
            (Coverage.viewFires15_base_contravariant h₀ hnr)
      | invariant h₀ h₁ =>
          -- ⚠⚠ KNOWN-FALSE (ADDENDUM 9–10): UNCLOSEABLE for the mixed element
          -- `base(invariant (mutBorrowDeadRight)(mutBorrow-congruence))`, which is
          -- `¬ HasElemViewQ` (descMutBorrow? needs h₀ a congruence; no mutBorrow
          -- IsInvGated clause) yet passes NoBlock + all four certs — AND is
          -- REACHABLE (machine-checked: MixedBorrowReach.reached_chain_is_the_mixed_chain).
          -- Do not attempt to close this by widening the pin — see the docstring.
          sorry
  | subst T_d σ =>
      intro hno hnr hnds hnb
      cases σ <;>
        first
        | (exact (QuantRemeasure.elim_handOut hno rfl).elim)
        | (exact absurd True.intro hnb)
        | (exact Or.inl (Or.inl rfl))
        | (exact Or.inl (Or.inr (Or.inl rfl)))
        | (exact Or.inl (Or.inr (Or.inr (Or.inl rfl))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
        | (exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
  | declSub T_d σ_c σ_p =>
      intro hno hnr hnds hnb
      exact absurd hnds (by simp [Gen.Uses, NoDeclSub.NDS, GenKinds.noDeclSub])
  | flip g ih =>
      intro hno hnr hnds hnb
      -- residue: `flip(subst`@`.mutBorrow)` — `NoBlock` is flip-blind (see report).
      sorry
  | both g g' ih ih' =>
      intro hno hnr hnds hnb
      -- residue: gate-cross (off-`Reachable`).
      sorry

/-! # §2 — the chain lift and `ViewedOfNoBlock` -/

/-- Chain lift: `AllElemViewQ` from `NoRefl ∧ Normal ∧ AllUses NDS ∧ NoBlock`. -/
theorem allElemViewQ_of_certs_noBlock {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
      c.Normal → c.AllUses NoDeclSub.NDS → c.NoBlock → c.AllElemViewQ hnr
  | _, _, .single g, hnr, hno, hnds, hnb =>
      elem_hasElemViewQ_of_noBlock g hno hnr hnds hnb
  | _, _, .cons g t, hnr, hno, hnds, hnb =>
      ⟨elem_hasElemViewQ_of_noBlock g hno.1 hnr.1 hnds.1 hnb.1,
        allElemViewQ_of_certs_noBlock t hnr.2 hno.2 hnds.2 hnb.2⟩

/-- ⛔⛔ **KNOWN-FALSE — `sorry`-carrying, DO NOT BUILD ON THIS.**  This was meant to
    prove `Block1Split.ViewedOfNoBlock` on `s.w.1`'s own certificates, but it retains
    three `sorry`s (`base`@invariant / `flip` / `both`) and the `base`@invariant one is
    **UNCLOSEABLE**: `MixedBorrowReach.reachedChain` is a `Reachable`, `NoBlock` chain
    that is `¬ AllElemViewQ` (machine-checked), so `ViewedOfNoBlock` is false as stated.
    The `subst`@`.mutBorrow` case that makes `HevQuantN` false is excluded by `NoBlock`;
    `declSub` by the normalised chain's `AllUses NDS`; but the blind non-block residue
    survives.  ⭐ SUPERSEDED by `Block1Split3.Third` (positively characterised in
    `Block1Third.third_iff`); its serving arm is `MutBorrowGateArm.composeMutBorrowGateInvMirror`. -/
theorem viewedOfNoBlock_proved {D : DeclCtx} {Δ : TyVarCtx} :
    ViewedOfNoBlock D Δ :=
  fun (s : AdmittedState D Δ) hnb =>
    allElemViewQ_of_certs_noBlock s.w.1 s.w.2.2.2.1 s.w.2.2.1
      (s.w.2.2.2.2.2.2.2 NoDeclSub.NDS
        (NoDeclSub.reachable_allUses_noDeclSub_uncond s.hr)) hnb

end ViewedNoBlk
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ViewedNoBlk.elem_hasElemViewQ_of_noBlock
#print axioms BorrowCheck.BC.ViewedNoBlk.allElemViewQ_of_certs_noBlock
#print axioms BorrowCheck.BC.ViewedNoBlk.viewedOfNoBlock_proved
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
