import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose
import BorrowCheck.BC.Proofs.Transitivity.InteriorSplit
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AppendMeasure

/-! # Interior mutable-loan-block composition

The extended arm-9 reader is applied to an interior prefix and the structural
mutable-loan reader to the suffix. Their content children are appended and
composed once; `Subtype-MutableLoan-Same` replays the final loan.
-/

namespace BorrowCheck.BC
namespace Block1InteriorShrLoanArm

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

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
    (d : c.ShrLoanRightInteriorData) :
    Descends d.child.measure c.measure := by
  unfold GenChain.ShrLoanRightInteriorData.child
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
    (d : c.ShrLoanRightInteriorData) :
    d.child.nodes.Sublist c.nodes := by
  unfold GenChain.ShrLoanRightInteriorData.child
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
    (w : Normalised c) (d : w.1.ShrLoanRightInteriorData) :
    d.child.nodes.Subperm c.nodes :=
  List.Subperm.trans (child_nodes_sublist d).subperm w.2.2.2.2.2.1

theorem child_MLt
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (w : Normalised c) (d : w.1.ShrLoanRightInteriorData) :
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
    (d : w.1.ShrLoanRightInteriorData) :
    d.child.Reachable :=
  GenChain.Reachable.shrLoanRightInterior w.1
    (.normalise c hr w) d

/-- The splice-free interior mutable-loan-block arm. -/
noncomputable def composeInteriorShrLoanBlock
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (d : w.1.ShrLoanRightInteriorData) :
    Option (SubtypeVT D Δ Γ .covariant a b) :=
  have hwbLoan :
      (Value.shrLoan d.rightPayload.2.2.1
        d.rightPayload.2.2.2.1).WellFormed D Δ := by
    rw [← d.rightPayload.2.2.2.2.2.1.down]
    exact hwb
  let hsub := (rec d.child
    (child_reachable hr w d)
    (GenChain.Fresh.of_subperm (child_nodes_subperm_parent w d) hf)
    hwa
    (Value.WellFormed.shrLoan_iff.mp hwbLoan)
    (child_MLt w d)).out_cov
  some (SubtypeVT.castEnds rfl
    d.rightPayload.2.2.2.2.2.1.down.symm
    (.covariant (.shrLoanRight rfl rfl hsub))).1

theorem composeInteriorShrLoanBlock_isSome
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (d : w.1.ShrLoanRightInteriorData) :
    (composeInteriorShrLoanBlock hwa hwb c hr hf w rec d).isSome = true :=
  rfl

end Block1InteriorShrLoanArm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.Reachable.shrLoanRightInterior
#print axioms BorrowCheck.BC.Block1InteriorShrLoanArm.append_measure
#print axioms BorrowCheck.BC.Block1InteriorShrLoanArm.child_descends
#print axioms BorrowCheck.BC.Block1InteriorShrLoanArm.child_nodes_sublist
#print axioms BorrowCheck.BC.Block1InteriorShrLoanArm.child_MLt
#print axioms BorrowCheck.BC.Block1InteriorShrLoanArm.child_reachable
#print axioms BorrowCheck.BC.Block1InteriorShrLoanArm.composeInteriorShrLoanBlock
#print axioms BorrowCheck.BC.Block1InteriorShrLoanArm.composeInteriorShrLoanBlock_isSome
end Audit
