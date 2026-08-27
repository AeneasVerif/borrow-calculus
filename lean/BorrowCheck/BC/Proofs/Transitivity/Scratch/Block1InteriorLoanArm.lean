import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose
import BorrowCheck.BC.Proofs.Transitivity.InteriorSplit
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AppendMeasure
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanReachable

/-! # Interior mutable-loan-block composition

The extended arm-9 reader is applied to an interior prefix and the structural
mutable-loan reader to the suffix. Their content children are appended and
composed once; `Subtype-MutableLoan-Same` replays the final loan.
-/

namespace BorrowCheck.BC
namespace Block1InteriorLoanArm

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
open Block1HloanClose

theorem append_npromoAt {p : Variance} {a b d : Value}
    (s : GenChain D Δ Γ p a b) (t : GenChain D Δ Γ p b d) :
    (s.append t).npromoAt = s.npromoAt + t.npromoAt := by
  induction s with
  | single g =>
    simp only [GenChain.append, GenChain.npromoAt]
  | cons g s ih =>
    simp only [GenChain.append, GenChain.npromoAt, ih, Nat.add_assoc]

theorem append_measure {p : Variance} {a b d : Value}
    (s : GenChain D Δ Γ p a b) (t : GenChain D Δ Γ p b d) :
    (s.append t).measure =
      (s.measure.1 + t.measure.1,
        s.measure.2.1 + t.measure.2.1,
        s.measure.2.2 + t.measure.2.2) := by
  simp only [GenChain.measure, append_npromoAt,
    Coverage.GenChain.append_decl, Coverage.GenChain.append_mass]

theorem child_descends
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.MutLoanSameInteriorData) :
    Descends d.child.measure c.measure := by
  unfold GenChain.MutLoanSameInteriorData.child
  rw [append_measure]
  rw [(GenChain.castLeft d.content_eq
    d.rightPayload.2.2.2.2.2.2.2.1).2.1]
  have hwhole := congrArg GenChain.measure d.split.whole
  rw [append_measure] at hwhole
  rw [← hwhole]
  exact Descends.add
    d.leftPayload.2.2.2.2.2.1
    d.rightPayload.2.2.2.2.2.2.2.2.1

theorem child_nodes_sublist
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.MutLoanSameInteriorData) :
    d.child.nodes.Sublist c.nodes := by
  unfold GenChain.MutLoanSameInteriorData.child
  rw [Coverage.GenChain.append_nodes]
  rw [(GenChain.castLeft d.content_eq
    d.rightPayload.2.2.2.2.2.2.2.1).2.2]
  have hwhole := congrArg GenChain.nodes d.split.whole
  rw [Coverage.GenChain.append_nodes] at hwhole
  rw [← hwhole]
  exact append_sublist_append
    d.leftPayload.2.2.2.2.2.2
    d.rightPayload.2.2.2.2.2.2.2.2.2

theorem child_nodes_subperm_parent
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (w : Normalised c) (d : w.1.MutLoanSameInteriorData) :
    d.child.nodes.Subperm c.nodes :=
  List.Subperm.trans (child_nodes_sublist d).subperm w.2.2.2.2.2.1

theorem child_MLt
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (w : Normalised c) (d : w.1.MutLoanSameInteriorData) :
    MLt (d.child.comp₁, d.child.decl, d.child.mass)
      (c.comp₁, c.decl, c.mass) := by
  have hcomp : d.child.comp₁ ≤ w.1.comp₁ := by
    rw [GenChain.comp₁, GenChain.comp₁]
    exact DerivSkel.card_le_card_of_subset (child_nodes_sublist d).subset
  exact MLt.of_card_le_of_descends_normalised
    (Nat.le_trans hcomp (GenChain.comp₁_le_of_nodes_subperm
      w.2.2.2.2.2.1))
    (child_descends d) w.2.1

theorem child_reachable
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (hr : c.Reachable) (w : Normalised c)
    (d : w.1.MutLoanSameInteriorData) :
    d.child.Reachable :=
  GenChain.Reachable.mutLoanSameInterior w.1
    (.normalise c hr w) d

/-- The splice-free interior mutable-loan-block arm. -/
noncomputable def composeInteriorMutLoanBlock
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (d : w.1.MutLoanSameInteriorData) :
    Option (SubtypeVT D Δ Γ .covariant a b) :=
  have hwbLoan :
      (Value.mutLoan d.rightPayload.2.2.1
        d.rightPayload.2.2.2.1).WellFormed D Δ := by
    rw [← d.rightPayload.2.2.2.2.2.1.down]
    exact hwb
  let hsub := (rec d.child
    (child_reachable hr w d)
    (GenChain.Fresh.of_subperm (child_nodes_subperm_parent w d) hf)
    hwa
    (Value.WellFormed.mutLoan_iff.mp hwbLoan)
    (child_MLt w d)).out_cov
  some (SubtypeVT.castEnds rfl
    d.rightPayload.2.2.2.2.2.1.down.symm
    (.covariant (.mutLoanSame rfl rfl hsub))).1

theorem composeInteriorMutLoanBlock_isSome
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (d : w.1.MutLoanSameInteriorData) :
    (composeInteriorMutLoanBlock hwa hwb c hr hf w rec d).isSome = true :=
  rfl

theorem ReachConcreteBlock_loanView :
    ReachConcreteBlock.asMutLoanBlk?.isSome = true := by
  unfold ReachConcreteBlock
  have hraw : ReachConcreteBlockRaw.asMutLoanBlk?.isSome = true := rfl
  have hcast :
      ∀ {x x' y y' : Value} (hx : x = x') (hy : y = y')
        (g : Gen ReachD ReachΔ ReachΓ .covariant x y),
        g.asMutLoanBlk?.isSome = true →
          (Gen.castParts hx hy g).1.asMutLoanBlk?.isSome = true := by
    intro x x' y y' hx hy g h
    subst hx
    subst hy
    exact h
  exact hcast ReachσConcrete_subst ReachσConcrete_subst
    ReachConcreteBlockRaw hraw

noncomputable def ReachInteriorSplit :
    ReachInteriorChain.MutLoanSameInteriorSplit where
  mid := ReachLoan
  left := .cons ReachHeadElem (.single ReachConcreteBlock)
  right := .single (.base (.covariant ReachCmpDeriv))
  whole := rfl
  left_read := by
    have hhead :=
      Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase
        ReachHeadElem ReachHeadElem_intro
    exact GenChain.asMutLoanSame?_cons_single_isSome_of_arm _ _
      (GenChain.endReadArm?_isSome _ _ hhead ReachConcreteBlock_loanView)

noncomputable def ReachInteriorData :
    ReachInteriorChain.MutLoanSameInteriorData where
  split := ReachInteriorSplit
  right_read := rfl

end Block1InteriorLoanArm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.Reachable.mutLoanSameInterior
#print axioms BorrowCheck.BC.Block1InteriorLoanArm.append_measure
#print axioms BorrowCheck.BC.Block1InteriorLoanArm.child_descends
#print axioms BorrowCheck.BC.Block1InteriorLoanArm.child_nodes_sublist
#print axioms BorrowCheck.BC.Block1InteriorLoanArm.child_MLt
#print axioms BorrowCheck.BC.Block1InteriorLoanArm.child_reachable
#print axioms BorrowCheck.BC.Block1InteriorLoanArm.composeInteriorMutLoanBlock
#print axioms BorrowCheck.BC.Block1InteriorLoanArm.composeInteriorMutLoanBlock_isSome
#print axioms BorrowCheck.BC.Block1InteriorLoanArm.ReachInteriorData
#print axioms BorrowCheck.BC.Block1NoSubstLift.not_tailSingleNotMutLoanBlock_of_normal
#print axioms BorrowCheck.BC.GapInvLoanFamily.subtypeT_pairContract_bot_left_none
#print axioms BorrowCheck.BC.Block1NoSubstLift.not_hasContractiblePair_of_tailBlockAfterLoanIntro
#print axioms BorrowCheck.BC.Block1HloanClose.ReachInterior_refutes_GateFreeLoanDichotomyW2
end Audit
