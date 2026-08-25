/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.BothBlkArm — laneBoth's `.both`
  block arm (the last unbuilt compose arm).

  ⭐⭐⭐ **THE `.both`-KEYED INVARIANT LOAN-PAIR ARM — arm-18 mirror via `halvesS`.**

  The gap: the shipped loan/dead-left reader family is `base`-keyed
  (`| both _ _ => none`, `Step/Loans.lean:3316`), so it is BLIND to an invariant
  `.both` head whose two covariant halves are loans — e.g. the D3 pair
  `both(mutLoanRight, mutLoanDeadLeft)` (`IsInvGated` clause 3).  No shipped arm
  serves it: arm 18 (`composeMutLoanRightInv`) and the mut-borrow gate arms all
  read `forgetGateBack?` on the *companion* half, which is `none` when that half
  is a loan rather than a gate.

  The bridge is `InvSplit.Gen.halvesS`: on a genuine `.both g₀ g₁`,
  `covHalfS = g₀` and `conHalfS = g₁` **definitionally**
  (`GapInvLoanFamily.halvesS_both`), so the SHIPPED `base`-keyed readers fire on
  each half.  The arm therefore reads BOTH halves as loans and glues at
  `.invariant`, exactly the shape of arm 18 applied to each half:

  * the `a→b` half (`covHalfS w.1`) reads `asMutLoanRight?` + `mutLoanRightForgetOr?`
    and **recurses into the loan child**; its `Reachable` obligation is the
    SHIPPED constructor `GenChain.Reachable.covHalfMutLoanRight` (no hypothesis);
  * the `b→a` half (`conHalfS w.1`) reads `asMutLoanDeadLeft?` and **recurses into
    the dead-left content child**; its `Reachable` obligation is laneBoth's
    additive constructor `GenChain.Reachable.conHalfMutLoanDeadLeft` (landed in
    `SubtypeTReachable.lean`, negative-reachability re-audited).

  Termination is by ELABORATION: each recursive call is passed a genuine
  `MLt (child.comp₁, child.decl, child.mass) (c.comp₁, c.decl, c.mass)` built from
  the `covHalfS`/`conHalfS` measure bounds + the child's `Descends` + the
  normalisation's `MLe`, via `omega` — the arm-18 discharge, `npromoAt`-free.
  A whole-half recursion is impossible (`covHalfS`/`conHalfS` bounds are all `≤`);
  the strict decrease comes solely from the loan child's `Descends`.

  Axiom-clean (`[propext, Classical.choice, Quot.sound]`), no `sorry`, no
  dependency on any `sorry`-carrying Scratch module.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace BothBlkArm

/-- ⭐⭐⭐ **The `.both` block arm, order 1.**  Serves an invariant `.both`-headed
    loan pair whose `a→b` half ends in `Subtype-MutableLoan-Right` and whose
    `b→a` half begins with `Subtype-MutableLoan-Dead-Left`, i.e.
    `both(mutLoanRight, mutLoanDeadLeft)` on a common `mutLoan` value `b`.

    * `a→b` (`covHalfS w.1`): `asMutLoanRight?`, recurse into the loan child —
      reachability from the SHIPPED `covHalfMutLoanRight` constructor;
    * `b→a` (`conHalfS w.1`): `asMutLoanDeadLeft?`, recurse into the content child
      — reachability from laneBoth's additive `conHalfMutLoanDeadLeft` constructor.

    `invariant` only. -/
noncomputable def composeBothLoanInv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant => exact none
  | invariant =>
      -- b→a dead-left half first (so the shared `some/some` glue is symmetric)
      exact match hmldl : GenChain.asMutLoanDeadLeft? (InvSplit.GenChain.conHalfS w.1) with
        | none => none
        | some vdl =>
          match GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩
              (InvSplit.GenChain.covHalfS w.1) with
          | none => none
          | some hfa =>
            match hmlr : GenChain.asMutLoanRight? (InvSplit.GenChain.covHalfS w.1) with
            | none => none
            | some vmlr => by
                -- a→b half: mutLoanRight on covHalfS (reachability from own `hr`)
                have hrcR : (vmlr.2.2.2.2.1).Reachable :=
                  GenChain.Reachable.covHalfMutLoanRight w.1 (.normalise c hr w) vmlr
                    (Option.mem_def.mpr hmlr)
                -- b→a half: dead-left on conHalfS (reachability from own `hr`)
                have hrcD : (vdl.2.2.2.2.1).Reachable :=
                  GenChain.Reachable.conHalfMutLoanDeadLeft w.1 (.normalise c hr w) vdl
                    (Option.mem_def.mpr hmldl)
                have hmle := w.2.1
                have hcardR : (vmlr.2.2.2.2.1).comp₁ ≤ c.comp₁ :=
                  Nat.le_trans (DerivSkel.card_le_card_of_subset
                      (vmlr.2.2.2.2.2.2.subset.trans
                        (InvSplit.GenChain.covHalfS_nodes w.1).subset))
                    (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1)
                have hdeclR := InvSplit.GenChain.covHalfS_decl w.1
                have hmassR := InvSplit.GenChain.covHalfS_mass w.1
                have hcardD : (vdl.2.2.2.2.1).comp₁ ≤ c.comp₁ :=
                  Nat.le_trans (DerivSkel.card_le_card_of_subset
                      (vdl.2.2.2.2.2.2.subset.trans
                        (InvSplit.GenChain.conHalfS_nodes_subperm w.1).subset))
                    (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1)
                have hdeclD := InvSplit.GenChain.conHalfS_decl w.1
                have hmassD := InvSplit.GenChain.conHalfS_mass w.1
                have hmltR : MLt ((vmlr.2.2.2.2.1).comp₁, (vmlr.2.2.2.2.1).decl,
                    (vmlr.2.2.2.2.1).mass) (c.comp₁, c.decl, c.mass) := by
                  have hdescR := vmlr.2.2.2.2.2.1
                  simp only [Descends, GenChain.measure] at hdescR
                  simp only [MLe, GenChain.measure] at hmle
                  simp only [MLt]
                  omega
                have hmltD : MLt ((vdl.2.2.2.2.1).comp₁, (vdl.2.2.2.2.1).decl,
                    (vdl.2.2.2.2.1).mass) (c.comp₁, c.decl, c.mass) := by
                  have hdescD := vdl.2.2.2.2.2.1
                  simp only [Descends, GenChain.measure] at hdescD
                  simp only [MLe, GenChain.measure] at hmle
                  simp only [MLt]
                  omega
                exact some (.invariant
                  -- h₀ : a→b, mutLoanRight on covHalfS
                  (vmlr.2.2.1 (rec vmlr.2.2.2.2.1 hrcR
                    (GenChain.Fresh.of_sublist
                      (vmlr.2.2.2.2.2.2.trans (InvSplit.GenChain.covHalfS_nodes w.1))
                      (Normalised.fresh w hf))
                    hwa
                    (Value.WellFormed.mutLoan_iff.mp (vmlr.2.2.2.1.down ▸ hwb))
                    hmltR) hfa).out_cov
                  -- h₁ : b→a, dead-left on conHalfS
                  (vdl.2.2.1 (rec vdl.2.2.2.2.1 hrcD
                    (GenChain.Fresh.of_sublist vdl.2.2.2.2.2.2
                      (InvSplit.GenChain.conHalfS_fresh w.1 (Normalised.fresh w hf)))
                    (Value.WellFormed.mutLoan_iff.mp (vdl.2.2.2.1.down ▸ hwb))
                    hwa
                    hmltD)).out_cov)

/-- ⭐⭐⭐ **The `.both` block arm, order 2 — the §17 D3 pair.**  Serves an
    invariant `.both`-headed loan pair `both(mutLoanDeadLeft, mutLoanRight)` on a
    common `mutLoan` value: the `a→b` half BEGINS with
    `Subtype-MutableLoan-Dead-Left`, the `b→a` half ENDS in
    `Subtype-MutableLoan-Right`.  This is the exact shape
    `GapInvLoanFamily.halvesS_both` was banked for (`g₀.asMutLoanDeadLeftFirst?`
    and `g₁.asMutLoanRightLast?` fire).

    * `a→b` (`covHalfS w.1`): `asMutLoanDeadLeft?`, recurse into the content child
      — reachability from laneBoth's additive `covHalfMutLoanDeadLeft` constructor;
    * `b→a` (`conHalfS w.1`): `asMutLoanRight?` + `mutLoanRightForgetOr?`, recurse
      into the loan child — reachability from laneBoth's additive
      `conHalfMutLoanRight` constructor.

    Both descents use laneBoth's additive `SubtypeTReachable` constructors
    (negative-reachability re-audited).  `invariant` only. -/
noncomputable def composeBothLoanInvFlip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant => exact none
  | invariant =>
      exact match hmldl : GenChain.asMutLoanDeadLeft? (InvSplit.GenChain.covHalfS w.1) with
        | none => none
        | some vdl =>
          match GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩
              (InvSplit.GenChain.conHalfS w.1) with
          | none => none
          | some hfa =>
            match hmlr : GenChain.asMutLoanRight? (InvSplit.GenChain.conHalfS w.1) with
            | none => none
            | some vmlr => by
                -- a→b half: dead-left on covHalfS (reachability from own `hr`)
                have hrcD : (vdl.2.2.2.2.1).Reachable :=
                  GenChain.Reachable.covHalfMutLoanDeadLeft w.1 (.normalise c hr w) vdl
                    (Option.mem_def.mpr hmldl)
                -- b→a half: mutLoanRight on conHalfS (reachability from own `hr`)
                have hrcR : (vmlr.2.2.2.2.1).Reachable :=
                  GenChain.Reachable.conHalfMutLoanRight w.1 (.normalise c hr w) vmlr
                    (Option.mem_def.mpr hmlr)
                have hmle := w.2.1
                have hcardD : (vdl.2.2.2.2.1).comp₁ ≤ c.comp₁ :=
                  Nat.le_trans (DerivSkel.card_le_card_of_subset
                      (vdl.2.2.2.2.2.2.subset.trans
                        (InvSplit.GenChain.covHalfS_nodes w.1).subset))
                    (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1)
                have hdeclD := InvSplit.GenChain.covHalfS_decl w.1
                have hmassD := InvSplit.GenChain.covHalfS_mass w.1
                have hcardR : (vmlr.2.2.2.2.1).comp₁ ≤ c.comp₁ :=
                  Nat.le_trans (DerivSkel.card_le_card_of_subset
                      (vmlr.2.2.2.2.2.2.subset.trans
                        (InvSplit.GenChain.conHalfS_nodes_subperm w.1).subset))
                    (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1)
                have hdeclR := InvSplit.GenChain.conHalfS_decl w.1
                have hmassR := InvSplit.GenChain.conHalfS_mass w.1
                have hmltD : MLt ((vdl.2.2.2.2.1).comp₁, (vdl.2.2.2.2.1).decl,
                    (vdl.2.2.2.2.1).mass) (c.comp₁, c.decl, c.mass) := by
                  have hdescD := vdl.2.2.2.2.2.1
                  simp only [Descends, GenChain.measure] at hdescD
                  simp only [MLe, GenChain.measure] at hmle
                  simp only [MLt]
                  omega
                have hmltR : MLt ((vmlr.2.2.2.2.1).comp₁, (vmlr.2.2.2.2.1).decl,
                    (vmlr.2.2.2.2.1).mass) (c.comp₁, c.decl, c.mass) := by
                  have hdescR := vmlr.2.2.2.2.2.1
                  simp only [Descends, GenChain.measure] at hdescR
                  simp only [MLe, GenChain.measure] at hmle
                  simp only [MLt]
                  omega
                exact some (.invariant
                  -- h₀ : a→b, dead-left on covHalfS
                  (vdl.2.2.1 (rec vdl.2.2.2.2.1 hrcD
                    (GenChain.Fresh.of_sublist vdl.2.2.2.2.2.2
                      (InvSplit.GenChain.covHalfS_fresh w.1 (Normalised.fresh w hf)))
                    (Value.WellFormed.mutLoan_iff.mp (vdl.2.2.2.1.down ▸ hwa))
                    hwb
                    hmltD)).out_cov
                  -- h₁ : b→a, mutLoanRight on conHalfS
                  (vmlr.2.2.1 (rec vmlr.2.2.2.2.1 hrcR
                    (GenChain.Fresh.of_sublist vmlr.2.2.2.2.2.2
                      (InvSplit.GenChain.conHalfS_fresh w.1 (Normalised.fresh w hf)))
                    hwb
                    (Value.WellFormed.mutLoan_iff.mp (vmlr.2.2.2.1.down ▸ hwa))
                    hmltR) hfa).out_cov)

/-! ## §2 — VIEW ⟹ ARM firing lemmas (non-vacuity, `laneThird` technique)

Each arm's `isSome` reduces to the three view-level `isSome` facts a coverage
argument consumes — the dead-left reader, the `mutLoanRightForgetOr?` transport,
and the mutLoanRight reader, each on the appropriate half.  Proved WITHOUT
touching the arm definitions (`unfold` + `split` cascade; the dependent
`match h :` matchers are discharged by `split`, not `simp`). -/

/-- ✅ **Order-1 firing.**  At fixed `invariant`, if the dead-left reader fires on
    `conHalfS`, the `mutLoanRightForgetOr?` transport fires on `covHalfS`, and the
    mutLoanRight reader fires on `covHalfS`, then `composeBothLoanInv` is `some`. -/
theorem composeBothLoanInv_isSome_of_views {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hdl : (GenChain.asMutLoanDeadLeft? (InvSplit.GenChain.conHalfS w.1)).isSome = true)
    (hfg : (GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩
              (InvSplit.GenChain.covHalfS w.1)).isSome = true)
    (hmr : (GenChain.asMutLoanRight? (InvSplit.GenChain.covHalfS w.1)).isSome = true) :
    (composeBothLoanInv hwa hwb c hr hf w rec).isSome = true := by
  unfold composeBothLoanInv
  dsimp only
  split
  · rename_i h; rw [h] at hdl; exact absurd hdl (by simp)
  · split
    · rename_i h; rw [h] at hfg; exact absurd hfg (by simp)
    · split
      · rename_i h; rw [h] at hmr; exact absurd hmr (by simp)
      · rfl

/-- ✅ **Order-2 firing (the §17 D3 pair).**  At fixed `invariant`, if the
    dead-left reader fires on `covHalfS`, the `mutLoanRightForgetOr?` transport
    fires on `conHalfS`, and the mutLoanRight reader fires on `conHalfS`, then
    `composeBothLoanInvFlip` is `some`. -/
theorem composeBothLoanInvFlip_isSome_of_views {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hdl : (GenChain.asMutLoanDeadLeft? (InvSplit.GenChain.covHalfS w.1)).isSome = true)
    (hfg : (GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩
              (InvSplit.GenChain.conHalfS w.1)).isSome = true)
    (hmr : (GenChain.asMutLoanRight? (InvSplit.GenChain.conHalfS w.1)).isSome = true) :
    (composeBothLoanInvFlip hwa hwb c hr hf w rec).isSome = true := by
  unfold composeBothLoanInvFlip
  dsimp only
  split
  · rename_i h; rw [h] at hdl; exact absurd hdl (by simp)
  · split
    · rename_i h; rw [h] at hfg; exact absurd hfg (by simp)
    · split
      · rename_i h; rw [h] at hmr; exact absurd hmr (by simp)
      · rfl

end BothBlkArm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BothBlkArm.composeBothLoanInv
#print axioms BorrowCheck.BC.BothBlkArm.composeBothLoanInvFlip
#print axioms BorrowCheck.BC.BothBlkArm.composeBothLoanInv_isSome_of_views
#print axioms BorrowCheck.BC.BothBlkArm.composeBothLoanInvFlip_isSome_of_views
end Audit

