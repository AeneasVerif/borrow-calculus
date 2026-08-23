import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalProbe

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalProve —
  **Lane E-prove**: the attempt to PROVE `Coverage.ForgetBackTotalOn`
  on the `allBase` domain (hole D9 / `hT`).

  Created empty by the supervisor and pre-registered in the `Scratch` aggregator
  so that the owning agent never has to edit `Scratch.lean` (a shared file).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.

  ## Verdict (see `reports/report-laneep-forget-total-prove.md`)

  The literal statement `Coverage.ForgetBackTotalOn allBase` quantifies over
  **every** `gc : FrozenGC` and is therefore FALSE: the exhausted budget
  `ForgetTotalProbe.zeroGC` (`X = (0,0,0)`) defeats the one arm of `forgetBack`
  that consults `gc` — `forgetMutBorrow`, the `F → GC` splice — and no other arm
  serves a mutable-borrow chain.  (The arm-level refutation itself is owned and
  machine-checked by the sibling lane `ForgetTotalRefute`; this module does not
  duplicate it.)

  The honest **positive** object is a *budget-aware* strengthening whose `gc.X`
  dominates the spliced chains, which is exactly what the consumer
  `composeForgetGate` supplies: `gc := ⟨(c.comp₁, c.decl, c.mass), rec⟩`
  (`SubtypeTCompose.lean:1730`).  This module machine-checks the positive-side
  facts that pin down where that budget argument must come from:

  * `chain_decl_eq_zero_of_allBase` — on `allBase` the chain's `decl` charge is
    `0`, so the splice's documented *free case* (`splice_free_of_decl_lt`, which
    needs `k.decl < gc.X.2.1`) is **structurally unavailable**: with the
    consumer's budget `gc.X.2.1 = c.decl = 0`, and the residual `MLt` must be met
    on the `comp₁`/`mass` components.  `splice_free_case_unavailable_on_allBase`
    records exactly that.
  * `forgetBack_isSome_of_forgetShape` — the `gc`-independent slice of the
    domain: whenever the chain's left endpoint is forget-immediate (`⊥`, a
    literal, or a shared borrow) `forgetBack` answers `some` for **every** `gc`,
    with no dispatch and no budget.  So the positive direction is unconditional
    off the structural arms; the budget is only ever at issue on the
    mutable-borrow arm.
  * `forgetMutBorrow_eq_none_of_splice_none` — the general characterisation (any
    uniformly-declining `gc`, not just `zeroGC`): the mutable-borrow arm declines
    exactly when the splice does, so a budget-aware repair must make the splice
    fire.
-/

namespace BorrowCheck.BC
namespace ForgetTotalProve

open BorrowCheck.BC.ForgetTotalProbe

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## 1. `allBase` forces the whole chain's declared-type charge to `0` -/

/-- A `Gen` that uses only `base` carries no declared type: `declSize = 0`.
    (`subst`/`declSub`/`flip`/`both` are all refuted by `Uses GenKinds.allBase`.) -/
theorem gen_declSize_eq_zero_of_uses_allBase {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) (h : g.Uses GenKinds.allBase) :
    g.declSize = 0 := by
  cases g with
  | base _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.elim
  | flip _ => exact h.1.elim
  | both _ _ => exact h.1.elim

/-- ⭐ **On the `allBase` domain the chain's `decl` component is `0`.** -/
theorem chain_decl_eq_zero_of_allBase {Γ : LftCtx} {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b),
      c.AllUses GenKinds.allBase → c.decl = 0
  | _, _, .single g, h => by
      simp only [GenChain.decl]
      exact gen_declSize_eq_zero_of_uses_allBase g h
  | _, _, .cons g t, h => by
      simp only [GenChain.decl]
      rw [gen_declSize_eq_zero_of_uses_allBase g h.1,
        chain_decl_eq_zero_of_allBase t h.2]

/-- ⭐ **The splice's decl-drop *free case* cannot fire on an `allBase` chain.**
    `FrozenGC.splice_free_of_decl_lt` discharges the ordering conjunct from
    `k.comp₁ ≤ gc.X.1 ∧ k.decl < gc.X.2.1`.  The consumer's frozen budget has
    `gc.X = (c.comp₁, c.decl, c.mass)`, so `gc.X.2.1 = c.decl`, and on `allBase`
    that is `0`; `k.decl < 0` is impossible.  Hence on `allBase` the residual
    `MLt` must be met on the `comp₁`/`mass` components — never for free. -/
theorem splice_free_case_unavailable_on_allBase {Γ : LftCtx} {p : Variance}
    {a b : Value} (c : GenChain D Δ Γ p a b) (hc : c.AllUses GenKinds.allBase)
    {Γ' : LftCtx} {x y : Value} (k : GenChain D Δ Γ' .covariant x y)
    (gc : FrozenGC D Δ) (hX : gc.X.2.1 = c.decl) :
    ¬ (k.comp₁ ≤ gc.X.1 ∧ k.decl < gc.X.2.1) := by
  rw [hX, chain_decl_eq_zero_of_allBase c hc]
  omega

/-! ## 2. The `gc`-independent positive slice: a forget-immediate left endpoint -/

/-- ✅ **Unconditional totality off the structural arms.**  When the chain's left
    endpoint `a` is forget-immediate — `⊥`, a literal or a shared borrow, i.e.
    `forgetShape? a = some r` — `forgetBack` answers `some r` for **every** `gc`,
    with no normalisation, no dispatch and no budget consulted.  So on the
    sub-domain of `allBase` chains with a forget-immediate left endpoint,
    `ForgetBackTotalOn` holds outright; the budget is only ever at issue when the
    left endpoint is a live mutable borrow (dispatch arm 8). -/
theorem forgetBack_isSome_of_forgetShape {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (gc : FrozenGC D Δ) {r : ForgettableT D Δ Γ ins a}
    (h : forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a = some r) :
    (forgetBack c hf gc).isSome = true := by
  simp only [forgetBack, forgetBackFuel, h, Option.isSome_some]

/-! ## 3. The mutable-borrow arm declines exactly when the splice does -/

/-- **The `F → GC` splice arm returns `none` whenever the frozen budget's splice
    uniformly declines.**  Both readings of the carried derivation
    (`Forgettable-MutableBorrow-Endable` via `.inr`, `Forgettable-MutableBorrow`
    via `.inl`) end in `gc.splice? … | none => none`, so if every `gc.splice?` is
    `none` the whole arm is `none` — independent of `asMutBorrowBlkF?`, `rec`, or
    the domain.  A budget-aware repair therefore has to make the splice *fire*;
    that is the whole content of the residual `MLt` obligation. -/
theorem forgetMutBorrow_eq_none_of_splice_none {Γ : LftCtx} {ins : Bool}
    {a b : Value} (c nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes) (gc : FrozenGC D Δ)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass))
    (hsp : ∀ {Γ' : LftCtx} {x y : Value}
      (k : GenChain D Δ Γ' .covariant x y), gc.splice? k = none) :
    forgetMutBorrow c nc hf hle hnd gc rec = none := by
  simp only [forgetMutBorrow]
  cases hv : GenChain.asMutBorrowBlkF? nc with
  | none => rfl
  | some v =>
      obtain ⟨α, τ_p, τ_c, β, τ'_p, τ'_c, ⟨ha⟩, ⟨hb⟩, ⟨hlc⟩, pc, ccw⟩ := v
      subst hb
      dsimp only
      cases hf.descMutBorrow with
      | inr hend => simp only [hsp]
      | inl hmb =>
          cases hrec : rec ccw.1 hmb.2.1
              (MLt.forget_step_card_nodes
                (ForgetState.comp₁_le (ccw.2.trans hnd).subperm
                  hmb.2.2.2.2.subperm)
                hmb.2.2.2.1) with
          | none => simp only [hrec]
          | some hcur => simp only [hrec, hsp]

/-! ## 4. The one content-dependent arm (`forgetFront`) declines a live mutable borrow

  Priority-0 exclusivity check (see `reports/report-laneep-forget-total-prove.md`):
  of the thirteen budget-free `forgetDispatch` arms, twelve decline a `mutBorrow`
  endpoint by a *type-level* impossibility (their `asX?` view's payload asserts
  `a = .box/.tuple/.mutLoan/.shrLoan/.adt/…`). The only content-dependent one is
  arm 1 `forgetFront`, whose `asForgetGate?` reads the head derivation. This
  machine-checks that it declines a **live** structural mutable borrow
  (`Subtype-MutableBorrow`, not `-Dead-Right`), so no budget-free arm serves it —
  hence `Coverage.ForgetBackTotalOn allBase` is false at `zeroGC`. -/

/-- `asForgetGate?` declines a live structural `Subtype-MutableBorrow`: it accepts
    only `bot`, `mutBorrowDeadRight`, `shrBorrowDeadRight`. -/
theorem asForgetGate?_none_of_mutBorrow {Γ : LftCtx} {α β : Option Lifetime}
    {τ_p τ_c τ'_p τ'_c : Value} (hge : LftGe Γ α β)
    (hp : SubtypeT D Δ Γ τ'_p τ_p) (hc : SubtypeT D Δ Γ τ_c τ'_c) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.mutBorrow rfl rfl hge hp hc))).asForgetGate? = none := by
  simp only [Gen.asForgetGate?, SubtypeVT.asForgetGate?]

/-- ⭐ **Arm 1 `forgetFront` declines a single live-mutable-borrow base chain.**
    Together with the type-level declension of the other twelve budget-free arms
    and the budget-death of arm 8 (`forgetMutBorrow_eq_none_of_splice_none`), this
    closes the exclusivity gap the refutation review flagged. -/
theorem forgetFront_none_of_mutBorrow_single {ins : Bool} {Γ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Value}
    (hge : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p)
    (hc : SubtypeT D Δ Γ τ_c τ'_c) :
    forgetFront (D := D) (Δ := Δ) (Γ := Γ) (ins := ins)
      (GenChain.single
        (Gen.base (.covariant (SubtypeT.mutBorrow rfl rfl hge hp hc)))) = none := by
  simp only [forgetFront, Gen.asForgetGate?, SubtypeVT.asForgetGate?]

end ForgetTotalProve
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetTotalProve.chain_decl_eq_zero_of_allBase
#print axioms BorrowCheck.BC.ForgetTotalProve.splice_free_case_unavailable_on_allBase
#print axioms BorrowCheck.BC.ForgetTotalProve.forgetBack_isSome_of_forgetShape
#print axioms BorrowCheck.BC.ForgetTotalProve.forgetMutBorrow_eq_none_of_splice_none
#print axioms BorrowCheck.BC.ForgetTotalProve.forgetFront_none_of_mutBorrow_single
end Audit
