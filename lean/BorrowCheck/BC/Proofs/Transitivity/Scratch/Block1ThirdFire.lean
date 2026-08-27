import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdServe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AdmittedWitness

namespace BorrowCheck.BC
namespace Block1ThirdFire

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- The mirror arm can fire only at invariant variance. -/
theorem gateInvMirrorFires_invariant (s : AdmittedState D Δ)
    (h : Block1Third.GateInvMirrorFires s) : s.p = .invariant := by
  rcases s with ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  cases p with
  | covariant =>
      unfold Block1Third.GateInvMirrorFires at h
      simp [MutBorrowGateArm.composeMutBorrowGateInvMirror] at h
  | contravariant =>
      unfold Block1Third.GateInvMirrorFires at h
      simp [MutBorrowGateArm.composeMutBorrowGateInvMirror] at h
  | invariant => rfl

/-- The exact remaining proposition after exposing the mirror arm's variance
    guard. -/
def HfireResidue : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Split3.Third s → Block1Third.GateInvMirrorFires s

/-- Any solution of the requested residue would force every `Third` state to
    have invariant variance. -/
theorem third_invariant_of_HfireResidue (H : HfireResidue)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (h : Block1Split3.Third s) : s.p = .invariant :=
  gateInvMirrorFires_invariant s (H s h)

/-- A covariant `Third` state is a pointwise refutation of the requested
    residue, because the mirror arm returns `none` before inspecting either
    half-view. -/
theorem not_HfireResidue_of_covariant_third
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (ht : Block1Split3.Third s) (hp : s.p = .covariant) :
    ¬ HfireResidue := by
  intro H
  have hi := third_invariant_of_HfireResidue H s ht
  rw [hp] at hi
  exact Variance.noConfusion hi

theorem Hfire_proof_of_residue {D : DeclCtx} {Δ : TyVarCtx}
    (H : HfireResidue) (s : AdmittedState D Δ)
    (h : Block1Split3.Third s) : Block1Third.GateInvMirrorFires s :=
  H s h

/-! ## A concrete state family reaching `Third` -/

/-- The concrete mixed chain is reachable by the ADT-argument descent used to
    construct it. -/
theorem mixedReachedChain_reachable {Δ : TyVarCtx} {Γ : LftCtx}
    (T : String) (P : Value) :
    (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).Reachable := by
  have hs := MixedBorrowReach.entryChain_asAdtArg?_isSome
    (Δ := Δ) (Γ := Γ) T P
  have hr := MixedBorrowReach.reachable_invariant_of_adtArg
    (Δ := Δ) (Γ := Γ) T P
    (((MixedBorrowReach.entryChain (Δ := Δ) (Γ := Γ) T P).asAdtArg?).get hs)
    (Option.get_mem hs) 0 Nat.zero_lt_one Nat.zero_lt_one
  rw [MixedBorrowReach.reached_chain_is_the_mixed_chain T P hs] at hr
  exact hr

/-- Sanity check for the invariant firing target: the mixed witness's
    contravariant half is uniformly a mutable-borrow congruence. -/
theorem mixedReachedChain_conHalf_asMutBorrow_isSome
    {Δ : TyVarCtx} {Γ : LftCtx} (P : Value) :
    (GenChain.asMutBorrow?
      (InvSplit.GenChain.conHalfS
        (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P))).isSome = true :=
  rfl

/-- The reachable mixed gate/congruence chain packaged as an admitted state.
    `recur` is explicit because it is part of the definition of every
    `AdmittedState`. -/
noncomputable def mixedThirdState {Δ : TyVarCtx} {Γ : LftCtx} (P : Value)
    (hD : MixedBorrowReach.E.WellFormed)
    (hwf : (Value.mutBorrow none P P).WellFormed MixedBorrowReach.E Δ)
    (hr : (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).Reachable)
    (hf : (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).Fresh)
    (rec : ComposeRec MixedBorrowReach.E Δ
      ((MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).comp₁,
       (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).decl,
       (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).mass)) :
    AdmittedState MixedBorrowReach.E Δ :=
  AdmittedState.ofSelfNormal hD hwf hwf
    (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P))
    (GenChain.single (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P)))
    hr hf ⟨rfl, rfl⟩ (Block1Third.reachedChain_noRefl P) ⟨rfl, rfl⟩ rec

/-- The concrete mixed state family lies in `Third`. -/
theorem mixedThirdState_third {Δ : TyVarCtx} {Γ : LftCtx} (P : Value)
    (hD : MixedBorrowReach.E.WellFormed)
    (hwf : (Value.mutBorrow none P P).WellFormed MixedBorrowReach.E Δ)
    (hr : (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).Reachable)
    (hf : (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).Fresh)
    (rec : ComposeRec MixedBorrowReach.E Δ
      ((MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).comp₁,
       (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).decl,
       (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).mass)) :
    Block1Split3.Third (mixedThirdState P hD hwf hr hf rec) := by
  rw [Block1Third.third_iff]
  unfold mixedThirdState
  simp only [AdmittedWitness.admittedState_ofSelfNormal_w1]
  refine ⟨Or.inl ?_, Or.inl (Block1Third.mixed_head_isBlkFlip_false P)⟩
  exact MixedBorrowReach.mixed_head_not_hasElemViewQ P _

/-- The concrete `Third` state used as the invariant-slice sanity check really
    has invariant variance. -/
theorem mixedThirdState_invariant {Δ : TyVarCtx} {Γ : LftCtx} (P : Value)
    (hD : MixedBorrowReach.E.WellFormed)
    (hwf : (Value.mutBorrow none P P).WellFormed MixedBorrowReach.E Δ)
    (hr : (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).Reachable)
    (hf : (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).Fresh)
    (rec : ComposeRec MixedBorrowReach.E Δ
      ((MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).comp₁,
       (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).decl,
       (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).mass)) :
    (mixedThirdState P hD hwf hr hf rec).p = .invariant :=
  rfl

/-! ## Corrected third-leg residues -/

/-- The exact invariant-slice firing proposition consumed by
    `Block1ThirdSplit.Subtype.transOfThirdSplit`. -/
def InvariantThirdFiring : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Split3.Third s → s.p = .invariant →
      Block1Third.GateInvMirrorFires s

/-- The exact non-invariant shipped-coverage proposition. This is equivalent
    to the corrected assembly's `Hsplit`. -/
def NonInvariantThirdCovered : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Split3.Third s → s.p ≠ .invariant → s.Covered

/-- `NonInvariantThirdCovered` supplies the corrected assembly's `Hsplit`. -/
theorem Hsplit_of_nonInvariantThirdCovered
    (H : NonInvariantThirdCovered)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (ht : Block1Split3.Third s) :
    s.p = .invariant ∨ s.Covered := by
  by_cases hp : s.p = .invariant
  · exact Or.inl hp
  · exact Or.inr (H s ht hp)

/-- Conversely, the corrected assembly's `Hsplit` contains exactly
    `NonInvariantThirdCovered` on its non-invariant slice. -/
theorem nonInvariantThirdCovered_of_Hsplit
    (Hsplit : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → (s.p = .invariant ∨ s.Covered)) :
    NonInvariantThirdCovered := by
  intro D Δ s ht hp
  rcases Hsplit s ht with hi | hcov
  · exact absurd hi hp
  · exact hcov

end Block1ThirdFire
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Third.gateInvMirror_isSome_of_views
#print axioms BorrowCheck.BC.AdmittedState.ofSelfNormal
#print axioms BorrowCheck.BC.AdmittedWitness.admittedState_ofSelfNormal_w1
#print axioms BorrowCheck.BC.Block1Third.third_iff
#print axioms BorrowCheck.BC.Block1Third.reachedChain_third_witnesses
#print axioms BorrowCheck.BC.MixedBorrowReach.entryChain_asAdtArg?_isSome
#print axioms BorrowCheck.BC.MixedBorrowReach.reachable_invariant_of_adtArg
#print axioms BorrowCheck.BC.MixedBorrowReach.reached_chain_is_the_mixed_chain
#print axioms BorrowCheck.BC.Block1ThirdFire.gateInvMirrorFires_invariant
#print axioms BorrowCheck.BC.Block1ThirdFire.HfireResidue
#print axioms BorrowCheck.BC.Block1ThirdFire.third_invariant_of_HfireResidue
#print axioms BorrowCheck.BC.Block1ThirdFire.not_HfireResidue_of_covariant_third
#print axioms BorrowCheck.BC.Block1ThirdFire.Hfire_proof_of_residue
#print axioms BorrowCheck.BC.Block1ThirdFire.mixedReachedChain_reachable
#print axioms BorrowCheck.BC.Block1ThirdFire.mixedReachedChain_conHalf_asMutBorrow_isSome
#print axioms BorrowCheck.BC.Block1ThirdFire.mixedThirdState
#print axioms BorrowCheck.BC.Block1ThirdFire.mixedThirdState_third
#print axioms BorrowCheck.BC.Block1ThirdFire.mixedThirdState_invariant
#print axioms BorrowCheck.BC.Block1ThirdFire.InvariantThirdFiring
#print axioms BorrowCheck.BC.Block1ThirdFire.NonInvariantThirdCovered
#print axioms BorrowCheck.BC.Block1ThirdFire.Hsplit_of_nonInvariantThirdCovered
#print axioms BorrowCheck.BC.Block1ThirdFire.nonInvariantThirdCovered_of_Hsplit
end Audit
