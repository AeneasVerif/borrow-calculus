import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose
import BorrowCheck.BC.Proofs.Transitivity.InteriorSplit
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AppendMeasure
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1InteriorLoanArm

/-! # Interior loan-CANCELLATION composition

The extended loan end reader is applied to an interior prefix and the loan-run
dead-left reader to the suffix.  Their content children meet at the loan's
content and append to a chain with the **parent's own endpoints**, so a single
recursive call *is* the answer — nothing is replayed on top of it.

This is the arm that serves `Block1HloanClose.ReachCancelChain`, the reachable
family that refutes `Block1HloanRepaired.LoanPrefixScanW4` (the witness and the
refutation live downstream, in `Block1HloanW5.lean`, because the refuter names
the cascade this arm feeds).  It is splice-free: no
`FrozenGC.splice?`, no `gcRec`, no `Forgettable.ofSubtypeT`, no
`Forgettable.of_subtype`, no `ComposeRec.ofFuel`.
-/

namespace BorrowCheck.BC
namespace Block1InteriorLoanCancelArm

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
open Block1InteriorLoanArm (append_measure)

/-! ## §1 — the two component certificates -/

theorem mut_child_descends
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.MutLoanCancelInteriorData) :
    Descends d.child.measure c.measure := by
  unfold GenChain.MutLoanCancelInteriorData.child
  rw [append_measure]
  rw [(GenChain.castLeft d.content_eq d.rightPayload.2.2.2.1).2.1]
  have hwhole := congrArg GenChain.measure d.split.whole
  rw [append_measure] at hwhole
  rw [← hwhole]
  exact Descends.add
    d.leftPayload.2.2.2.2.2.1
    d.rightPayload.2.2.2.2.1

theorem mut_child_nodes_sublist
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.MutLoanCancelInteriorData) :
    d.child.nodes.Sublist c.nodes := by
  unfold GenChain.MutLoanCancelInteriorData.child
  rw [Coverage.GenChain.append_nodes]
  rw [(GenChain.castLeft d.content_eq d.rightPayload.2.2.2.1).2.2]
  have hwhole := congrArg GenChain.nodes d.split.whole
  rw [Coverage.GenChain.append_nodes] at hwhole
  rw [← hwhole]
  exact append_sublist_append
    d.leftPayload.2.2.2.2.2.2
    d.rightPayload.2.2.2.2.2

theorem shr_child_descends
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.ShrLoanCancelInteriorData) :
    Descends d.child.measure c.measure := by
  unfold GenChain.ShrLoanCancelInteriorData.child
  rw [append_measure]
  rw [(GenChain.castLeft d.content_eq d.rightPayload.2.2.2.1).2.1]
  have hwhole := congrArg GenChain.measure d.split.whole
  rw [append_measure] at hwhole
  rw [← hwhole]
  exact Descends.add
    d.leftPayload.2.2.2.2.2.1
    d.rightPayload.2.2.2.2.1

theorem shr_child_nodes_sublist
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.ShrLoanCancelInteriorData) :
    d.child.nodes.Sublist c.nodes := by
  unfold GenChain.ShrLoanCancelInteriorData.child
  rw [Coverage.GenChain.append_nodes]
  rw [(GenChain.castLeft d.content_eq d.rightPayload.2.2.2.1).2.2]
  have hwhole := congrArg GenChain.nodes d.split.whole
  rw [Coverage.GenChain.append_nodes] at hwhole
  rw [← hwhole]
  exact append_sublist_append
    d.leftPayload.2.2.2.2.2.2
    d.rightPayload.2.2.2.2.2

theorem mutRight_child_descends
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.MutLoanRightCancelInteriorData) :
    Descends d.child.measure c.measure := by
  unfold GenChain.MutLoanRightCancelInteriorData.child
  rw [append_measure]
  rw [GenChain.measure_mono]
  rw [(GenChain.castLeft d.content_eq d.rightPayload.2.2.2.1).2.1]
  have hwhole := congrArg GenChain.measure d.split.whole
  rw [append_measure] at hwhole
  rw [← hwhole]
  exact Descends.add
    d.leftPayload.2.2.2.2.2.1
    d.rightPayload.2.2.2.2.1

theorem mutRight_child_nodes_sublist
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.MutLoanRightCancelInteriorData) :
    d.child.nodes.Sublist c.nodes := by
  unfold GenChain.MutLoanRightCancelInteriorData.child
  rw [Coverage.GenChain.append_nodes]
  rw [GenChain.nodes_mono]
  rw [(GenChain.castLeft d.content_eq d.rightPayload.2.2.2.1).2.2]
  have hwhole := congrArg GenChain.nodes d.split.whole
  rw [Coverage.GenChain.append_nodes] at hwhole
  rw [← hwhole]
  exact append_sublist_append
    d.leftPayload.2.2.2.2.2.2
    d.rightPayload.2.2.2.2.2

/-! ## §2 — the combined certificate -/

theorem child_descends
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.LoanCancelInteriorData) :
    Descends d.child.measure c.measure := by
  cases d with
  | mutable d => exact mut_child_descends d
  | shared d => exact shr_child_descends d
  | mutRight d => exact mutRight_child_descends d

theorem child_nodes_sublist
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (d : c.LoanCancelInteriorData) :
    d.child.nodes.Sublist c.nodes := by
  cases d with
  | mutable d => exact mut_child_nodes_sublist d
  | shared d => exact shr_child_nodes_sublist d
  | mutRight d => exact mutRight_child_nodes_sublist d

theorem child_nodes_subperm_parent
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (w : Normalised c) (d : w.1.LoanCancelInteriorData) :
    d.child.nodes.Subperm c.nodes :=
  List.Subperm.trans (child_nodes_sublist d).subperm w.2.2.2.2.2.1

theorem child_MLt
    {a b : Value} {c : GenChain D Δ Γ .covariant a b}
    (w : Normalised c) (d : w.1.LoanCancelInteriorData) :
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
    (d : w.1.LoanCancelInteriorData) :
    d.child.Reachable :=
  GenChain.Reachable.loanCancelInterior w.1 (.normalise c hr w) d

/-! ## §3 — the arm -/

/-- The splice-free interior loan-cancellation arm.  The recursive child already
has the parent's endpoints, so the arm returns the recursive result unchanged. -/
noncomputable def composeInteriorLoanCancel
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (d : w.1.LoanCancelInteriorData) :
    Option (SubtypeVT D Δ Γ .covariant a b) :=
  some (rec d.child
    (child_reachable hr w d)
    (GenChain.Fresh.of_subperm (child_nodes_subperm_parent w d) hf)
    hwa hwb
    (child_MLt w d))

theorem composeInteriorLoanCancel_isSome
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (d : w.1.LoanCancelInteriorData) :
    (composeInteriorLoanCancel hwa hwb c hr hf w rec d).isSome = true :=
  rfl

end Block1InteriorLoanCancelArm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.Reachable.loanCancelInterior
#print axioms BorrowCheck.BC.Block1InteriorLoanCancelArm.child_descends
#print axioms BorrowCheck.BC.Block1InteriorLoanCancelArm.child_nodes_sublist
#print axioms BorrowCheck.BC.Block1InteriorLoanCancelArm.child_MLt
#print axioms BorrowCheck.BC.Block1InteriorLoanCancelArm.child_reachable
#print axioms BorrowCheck.BC.Block1InteriorLoanCancelArm.composeInteriorLoanCancel
#print axioms BorrowCheck.BC.Block1InteriorLoanCancelArm.composeInteriorLoanCancel_isSome
end Audit
