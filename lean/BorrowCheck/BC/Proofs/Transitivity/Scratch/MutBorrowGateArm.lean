/-
  Scratch.MutBorrowGateArm — laneQuant's recursive `composeMutBorrowGateInv`.

  ⭐⭐⭐ The invariant one-sided-gate arm: gate half via the free `forgetGateBack?`,
  congruence half via `composeMutBorrow`'s promise/content child recursion (now on
  `covHalfS w.1`, through the new core `Reachable.covHalfMutBorrow{Promise,Current}`
  constructors), glued at `.invariant`.  Termination discharges by the arm-18 manual
  `comp₁`-omega (`covHalfS_{nodes,decl,mass}` + child `Descends` + normalised `MLe`),
  NOT `composeMutBorrow`'s `npromoAt` helper (`covHalfS` has no `npromoAt` bound).

  Axiom-clean (`[propext, Classical.choice, Quot.sound]`), no `sorry`.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace MutBorrowGateArm

/-- ⭐ Arm-18-mirror order: congruence on the a→b half (`covHalfS w.1`, composed via
    `composeMutBorrow`'s promise/content child recursion with the new
    `covHalfMutBorrow{Promise,Current}` constructors), gate on the b→a half
    (`forgetGateBack?`, free). -/
noncomputable def composeMutBorrowGateInv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant => exact none
  | invariant =>
      exact match GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
          w.1.reverse.covHalf hwb with
        | none => none
        | some vg =>
          match hmb : GenChain.asMutBorrow? (InvSplit.GenChain.covHalfS w.1) with
          | none => none
          | some v =>
              some (.invariant
                ((SubtypeVT.castEnds v.2.2.2.2.2.2.1.down.symm
                  v.2.2.2.2.2.2.2.1.down.symm
                  (SubtypeVT.mutBorrowV v.2.2.2.2.2.2.2.2.1.down
                    (rec v.2.2.2.2.2.2.2.2.2.1.1
                      (GenChain.Reachable.covHalfMutBorrowPromise w.1 (.normalise c hr w) v
                        (Option.mem_def.mpr hmb))
                      (GenChain.Fresh.of_subperm v.2.2.2.2.2.2.2.2.2.1.2.2
                        (InvSplit.GenChain.covHalfS_fresh w.1 (Normalised.fresh w hf)))
                      (Value.WellFormed.mutBorrow_iff.mp
                        (v.2.2.2.2.2.2.1.down ▸ hwa)).2.1
                      (Value.WellFormed.mutBorrow_iff.mp
                        (v.2.2.2.2.2.2.2.1.down ▸ hwb)).2.1
                      (by
                        have hcard : (v.2.2.2.2.2.2.2.2.2.1.1).comp₁ ≤ c.comp₁ :=
                          Nat.le_trans (DerivSkel.card_le_card_of_subset
                            (v.2.2.2.2.2.2.2.2.2.1.2.2.subset.trans
                              (InvSplit.GenChain.covHalfS_nodes w.1).subset))
                            (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1)
                        have hdecl := InvSplit.GenChain.covHalfS_decl w.1
                        have hmass := InvSplit.GenChain.covHalfS_mass w.1
                        have hmle := w.2.1
                        have hdesc := v.2.2.2.2.2.2.2.2.2.1.2.1
                        simp only [Descends, GenChain.measure] at hdesc
                        simp only [MLe, GenChain.measure] at hmle
                        simp only [MLt]
                        omega))
                    (rec v.2.2.2.2.2.2.2.2.2.2.1
                      (GenChain.Reachable.covHalfMutBorrowCurrent w.1 (.normalise c hr w) v
                        (Option.mem_def.mpr hmb))
                      (GenChain.Fresh.of_sublist v.2.2.2.2.2.2.2.2.2.2.2.2
                        (InvSplit.GenChain.covHalfS_fresh w.1 (Normalised.fresh w hf)))
                      (Value.WellFormed.mutBorrow_iff.mp
                        (v.2.2.2.2.2.2.1.down ▸ hwa)).2.2
                      (Value.WellFormed.mutBorrow_iff.mp
                        (v.2.2.2.2.2.2.2.1.down ▸ hwb)).2.2
                      (by
                        have hcard : (v.2.2.2.2.2.2.2.2.2.2.1).comp₁ ≤ c.comp₁ :=
                          Nat.le_trans (DerivSkel.card_le_card_of_subset
                            (v.2.2.2.2.2.2.2.2.2.2.2.2.subset.trans
                              (InvSplit.GenChain.covHalfS_nodes w.1).subset))
                            (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1)
                        have hdecl := InvSplit.GenChain.covHalfS_decl w.1
                        have hmass := InvSplit.GenChain.covHalfS_mass w.1
                        have hmle := w.2.1
                        have hdesc := v.2.2.2.2.2.2.2.2.2.2.2.1
                        simp only [Descends, GenChain.measure] at hdesc
                        simp only [MLe, GenChain.measure] at hmle
                        simp only [MLt]
                        omega)))).1).out_cov
                (vg.1 vg.2 (Compat.refl rfl)).out_cov)

/-- ⭐ **The MIRROR order (serves the `Third` witness): gate on a→b (`w.1.covHalf`,
    free), congruence on the b→a half (`conHalfS w.1`, via the new
    `conHalfMutBorrow{Promise,Current}` constructors).**  NOT a free swap of the arm
    above — `conHalfS` reachability is irreducible (no `c.Reachable → c.reverse.Reachable`
    theorem).  Termination discharged independently by the same arm-18 `comp₁`-omega,
    now with the `conHalfS_{nodes_subperm,decl,mass,fresh}` bounds. -/
noncomputable def composeMutBorrowGateInvMirror {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant => exact none
  | invariant =>
      exact match GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
          w.1.covHalf hwa with
        | none => none
        | some vg =>
          match hmb : GenChain.asMutBorrow? (InvSplit.GenChain.conHalfS w.1) with
          | none => none
          | some v =>
              some (.invariant
                (vg.1 vg.2 (Compat.refl rfl)).out_cov
                ((SubtypeVT.castEnds v.2.2.2.2.2.2.1.down.symm
                  v.2.2.2.2.2.2.2.1.down.symm
                  (SubtypeVT.mutBorrowV v.2.2.2.2.2.2.2.2.1.down
                    (rec v.2.2.2.2.2.2.2.2.2.1.1
                      (GenChain.Reachable.conHalfMutBorrowPromise w.1 (.normalise c hr w) v
                        (Option.mem_def.mpr hmb))
                      (GenChain.Fresh.of_subperm v.2.2.2.2.2.2.2.2.2.1.2.2
                        (InvSplit.GenChain.conHalfS_fresh w.1 (Normalised.fresh w hf)))
                      (Value.WellFormed.mutBorrow_iff.mp
                        (v.2.2.2.2.2.2.1.down ▸ hwb)).2.1
                      (Value.WellFormed.mutBorrow_iff.mp
                        (v.2.2.2.2.2.2.2.1.down ▸ hwa)).2.1
                      (by
                        have hcard : (v.2.2.2.2.2.2.2.2.2.1.1).comp₁ ≤ c.comp₁ :=
                          Nat.le_trans (DerivSkel.card_le_card_of_subset
                            (v.2.2.2.2.2.2.2.2.2.1.2.2.subset.trans
                              (InvSplit.GenChain.conHalfS_nodes_subperm w.1).subset))
                            (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1)
                        have hdecl := InvSplit.GenChain.conHalfS_decl w.1
                        have hmass := InvSplit.GenChain.conHalfS_mass w.1
                        have hmle := w.2.1
                        have hdesc := v.2.2.2.2.2.2.2.2.2.1.2.1
                        simp only [Descends, GenChain.measure] at hdesc
                        simp only [MLe, GenChain.measure] at hmle
                        simp only [MLt]
                        omega))
                    (rec v.2.2.2.2.2.2.2.2.2.2.1
                      (GenChain.Reachable.conHalfMutBorrowCurrent w.1 (.normalise c hr w) v
                        (Option.mem_def.mpr hmb))
                      (GenChain.Fresh.of_sublist v.2.2.2.2.2.2.2.2.2.2.2.2
                        (InvSplit.GenChain.conHalfS_fresh w.1 (Normalised.fresh w hf)))
                      (Value.WellFormed.mutBorrow_iff.mp
                        (v.2.2.2.2.2.2.1.down ▸ hwb)).2.2
                      (Value.WellFormed.mutBorrow_iff.mp
                        (v.2.2.2.2.2.2.2.1.down ▸ hwa)).2.2
                      (by
                        have hcard : (v.2.2.2.2.2.2.2.2.2.2.1).comp₁ ≤ c.comp₁ :=
                          Nat.le_trans (DerivSkel.card_le_card_of_subset
                            (v.2.2.2.2.2.2.2.2.2.2.2.2.subset.trans
                              (InvSplit.GenChain.conHalfS_nodes_subperm w.1).subset))
                            (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1)
                        have hdecl := InvSplit.GenChain.conHalfS_decl w.1
                        have hmass := InvSplit.GenChain.conHalfS_mass w.1
                        have hmle := w.2.1
                        have hdesc := v.2.2.2.2.2.2.2.2.2.2.2.1
                        simp only [Descends, GenChain.measure] at hdesc
                        simp only [MLe, GenChain.measure] at hmle
                        simp only [MLt]
                        omega)))).1).out_cov)

end MutBorrowGateArm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.MutBorrowGateArm.composeMutBorrowGateInv
#print axioms BorrowCheck.BC.MutBorrowGateArm.composeMutBorrowGateInvMirror
end Audit
