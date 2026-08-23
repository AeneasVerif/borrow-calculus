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

/-! ## §6 (`laneep3`, TASK 19) — ⭐⭐ THE THREE "UNSERVED" CONSTRUCTORS **ARE** SERVED

`Subtype-Bot`, `Subtype-MutableBorrow-Dead-Right` and `Subtype-SharedBorrow-Dead-Right` have no
`composeBot`/`composeMutBorrowDeadRight`/`composeShrBorrowDeadRight` **by name** — a recursive
grep of `^noncomputable def compose` returns no such declaration.  But they are **not missing
arms**: all three are read by the single view `SubtypeVT.asForgetGate?`
(`ForgetBack.lean:217-238`), whose own docstring calls them *"the same case"*, and that view is
what `composeForgetGate` / `composeForgetGateContra` / `composeForgetGateInv` dispatch on — the
full three-polarity family.

The three theorems below check that at the guard, by `simp only` on the view's own equations:
each of the three constructors makes `Gen.asForgetGate?` answer `some`.  They are the positive
counterparts of `asForgetGate?_none_of_mutBorrow` above.  ⇒ this is case **(c)** of the
supervisor's taxonomy — *folded into another arm under a different name* — **not** case (d), a
genuine gap.  See `reports/report-laneep-forget-total-prove.md` §19. -/

/-- ⭐ **`Subtype-Bot` IS served** — `asForgetGate?` answers `some` on it. -/
theorem asForgetGate?_isSome_bot {Γ : LftCtx} {τ τ_b : Value}
    (hfb : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.bot (v₀ := τ) (τ := τ) (τ_b := τ_b)
        rfl rfl hfb hc))).asForgetGate?.isSome = true := by
  simp only [Gen.asForgetGate?, SubtypeVT.asForgetGate?]
  rfl

/-- ⭐ **`Subtype-MutableBorrow-Dead-Right` IS served.** -/
theorem asForgetGate?_isSome_mutBorrowDeadRight {Γ : LftCtx} {v₀ : Value}
    {α : Option Lifetime} {τ_p τ_c : Value} (hdead : LftDead Γ α)
    (hfb : ForgettableT D Δ Γ false v₀) (hpc : Compat D τ_p τ_c)
    (hc : Compat D v₀ (.mutBorrow α τ_p τ_c)) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.mutBorrowDeadRight rfl hdead hfb hpc
        hc))).asForgetGate?.isSome = true := by
  simp only [Gen.asForgetGate?, SubtypeVT.asForgetGate?]
  rfl

/-- ⭐ **`Subtype-SharedBorrow-Dead-Right` IS served.** -/
theorem asForgetGate?_isSome_shrBorrowDeadRight {Γ : LftCtx} {v₀ : Value}
    {α : Option Lifetime} {τ : Value} (hdead : LftDead Γ α)
    (hfb : ForgettableT D Δ Γ false v₀) (hc : Compat D v₀ (.shrBorrow α τ)) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.shrBorrowDeadRight rfl hdead hfb
        hc))).asForgetGate?.isSome = true := by
  simp only [Gen.asForgetGate?, SubtypeVT.asForgetGate?]
  rfl

/-- ⭐⭐ **…and therefore a one-element chain ending in any of the three satisfies
    `GenChain.EndsInGate`** — the exact hypothesis `composeForgetGate`'s totality theorem
    (`FrontWalk.composeForgetGate_isSome_of_walk`) consumes.  So the arm is *engaged* on these
    constructors, never shape-declining: whatever decline remains is the **walk's**, i.e. H3. -/
theorem endsInGate_of_asForgetGate?_isSome {Γ : LftCtx} {a b : Value}
    (g : Gen D Δ Γ .covariant a b) (h : g.asForgetGate?.isSome = true) :
    GenChain.EndsInGate (GenChain.single g) := h

/-- ⭐⭐ **…and `Subtype-refl` needs no arm — PROVED, not assumed.**  `Gen.isRefl?`
    (`Step/Normalise.lean:486-494`) answers `some` on a `base` element whose derivation is
    `SubtypeT.refl`, at every polarity; and `GenChain.NoRefl` (`:561-564`) — a **field of the
    `Normalised` certificate every dispatch arm receives** (`SubtypeTReachable.lean:47-52`,
    third conjunct) — says every element's `isRefl?` is `none`.  ⇒ a `refl` element cannot
    occur in `w.1`, the chain the arms actually read.  RULE 49: this is pinned by the *type*
    the arms already take, so it costs no hypothesis. -/
theorem isRefl?_isSome_of_refl {Γ : LftCtx} {a b : Value} (h : a = b) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.refl h))).isRefl?.isSome = true := by
  simp only [Gen.isRefl?]
  rfl

/-- …hence a `Normalised` chain cannot be a single `Subtype-refl` element. -/
theorem noRefl_excludes_refl {Γ : LftCtx} {a b : Value} (h : a = b)
    (hn : GenChain.NoRefl (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (GenChain.single (Gen.base (.covariant (SubtypeT.refl h))))) : False := by
  have hs := isRefl?_isSome_of_refl (D := D) (Δ := Δ) (Γ := Γ) h
  rw [show GenChain.NoRefl (GenChain.single
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.refl h)))) =
      ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.refl h))).isRefl? = none) from rfl] at hn
  rw [hn] at hs
  exact absurd hs (by simp)

/-! ## §7 (`laneep3`, TASK 20) — ⭐⭐ THE MUTABLE/SHARED ASYMMETRY IN THE FORGET LAYER IS **DELIBERATE AND SEMANTIC**

Read from the `ForgettableT` inductive itself (`SubtypeT.lean`, constructor list):

* `ForgettableT.mutBorrow` — premises `SubtypeT D Δ (Γ.kill β) τ_c τ_p` **and**
  `ForgettableT D Δ Γ true τ_c`;
* `ForgettableT.mutBorrowEndable` — premise `SubtypeT D Δ Γ τ_c τ_p`;
* ⭐ **`ForgettableT.shrBorrow` — NO premise at all.**  Just the two shape equations, a `LftGe`
  and a `SharedSubtype` side condition; **no `ForgettableT` and no `SubtypeT` sub-derivation.**

`mutBorrow`/`mutBorrowEndable` are the **only** forgettability rules with a `SubtypeT` premise —
which is precisely what `ForgetBack.lean` §78 says the `F → GC` splice exists for
(*"`Subtype-MutableBorrow` is the one forgettability rule whose premise is a **subtyping**
derivation … so carrying it backwards needs the `GC` recursion"*).  A shared borrow is
forgettable **outright**, so it needs no recursion, no composition and no budget — and
accordingly `forgetShape?` (`ForgetBack.lean:335-340`) answers `some (.shrBorrow rfl)` for it
**before `forgetBack` normalises or dispatches at all**.

⇒ **there is no shared-borrow arm in `forgetDispatch` because none is needed, and no shared-side
splice because there is nothing to splice.**  The asymmetry is a property of the *rules*, not an
oversight in the *arms*.  This also explains the observation in §19.5 that `shrBorrowDeadRight`
seeds a shared `ForgettableT` that `forgetMutBorrow` never reads. -/

/-- ⭐ **A shared borrow is forget-immediate** — `forgetShape?` serves it with a premise-free
    derivation, before any dispatch. -/
theorem forgetShape?_shrBorrow {Γ : LftCtx} {ins : Bool} {α : Option Lifetime} {τ : Value} :
    forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) (.shrBorrow α τ)
      = some (.shrBorrow rfl) := rfl

/-- ⭐⭐ **…hence `forgetBack` is TOTAL on a shared-borrow left endpoint, for EVERY budget.**
    Contrast `forgetMutBorrow`, whose only exit is `gc.splice?`
    (`forgetMutBorrow_eq_none_of_splice_none` above).  This is the exact statement of the
    mutable/shared asymmetry at the guards: the shared side never consults `gc`. -/
theorem forgetBack_isSome_shrBorrow {Γ : LftCtx} {ins : Bool}
    {α : Option Lifetime} {τ b : Value}
    (c : GenChain D Δ Γ .covariant (.shrBorrow α τ) b)
    (hf : ForgettableT D Δ Γ ins b) (gc : FrozenGC D Δ) :
    (forgetBack c hf gc).isSome = true :=
  forgetBack_isSome_of_forgetShape c hf gc forgetShape?_shrBorrow

/-! ## §8 (`laneep3`, TASK 21) — H1 (`GateResidual`) — the contravariant gate pruning

`GateResidual` (`Scratch/Assembly.lean:66-71`) is `rec`-free and budget-free, so unlike H3 its
decline set **is** a set of chains. Its hypothesis is `t.gatedAtClaimedEnd` at
`p = .contravariant`, i.e. `t.headIsGated ∨ (asMutLoanRightFirstScan? t).isSome`
(`Scratch/GlobalCoverage.lean:837-857`), and `Gen.IsGated` (`:806-814`) is a **four**-way
disjunction. The first pruning step is that one of the four is unsatisfiable at contravariant:
`SubtypeVT.asForgetGate?` (`ForgetBack.lean:217-238`) answers `none` on `contravariant` and
`invariant` outright, and every non-`base` `Gen` constructor answers `none` too.
See `reports/report-laneep-forget-total-prove.md` §21. -/

/-- ⭐ **`Gen.asForgetGate?` is `none` at every polarity but `covariant`, for EVERY element.**
    So `Gen.IsGated` loses its `asForgetGate?` disjunct off covariant and reduces there to
    `asMutLoanRightLast? ∨ asForgetGateFirst? ∨ asMutLoanRightFirst?`.  (The contravariant gate
    reader is `asForgetGateFirst?`, `ForgetBack.lean:1696-1702`, which is the `none` one at
    covariant — the two are mirrors, not duplicates.)

    ⚠ Stated **polymorphically in `p`** with `p ≠ .covariant` as a hypothesis, not at
    `p := .contravariant`: `cases` on a `Gen` at a *fixed* variance fails on the `flip`
    constructor, because dependent elimination cannot solve `Variance.contravariant = p.reverse`.
    That is the same trap `Gen.asForgetGate?`'s own definition documents. -/
theorem asForgetGate?_none_of_ne_covariant {Γ : LftCtx} {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p ≠ .covariant) : g.asForgetGate? = none := by
  cases g with
  | base h =>
      cases h with
      | covariant _ => exact absurd rfl hp
      | contravariant _ => rfl
      | invariant _ _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

end ForgetTotalProve
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetTotalProve.chain_decl_eq_zero_of_allBase
#print axioms BorrowCheck.BC.ForgetTotalProve.splice_free_case_unavailable_on_allBase
#print axioms BorrowCheck.BC.ForgetTotalProve.forgetBack_isSome_of_forgetShape
#print axioms BorrowCheck.BC.ForgetTotalProve.forgetMutBorrow_eq_none_of_splice_none
#print axioms BorrowCheck.BC.ForgetTotalProve.forgetFront_none_of_mutBorrow_single
#print axioms BorrowCheck.BC.ForgetTotalProve.asForgetGate?_isSome_bot
#print axioms BorrowCheck.BC.ForgetTotalProve.asForgetGate?_isSome_mutBorrowDeadRight
#print axioms BorrowCheck.BC.ForgetTotalProve.asForgetGate?_isSome_shrBorrowDeadRight
#print axioms BorrowCheck.BC.ForgetTotalProve.endsInGate_of_asForgetGate?_isSome
#print axioms BorrowCheck.BC.ForgetTotalProve.isRefl?_isSome_of_refl
#print axioms BorrowCheck.BC.ForgetTotalProve.noRefl_excludes_refl
#print axioms BorrowCheck.BC.ForgetTotalProve.forgetShape?_shrBorrow
#print axioms BorrowCheck.BC.ForgetTotalProve.forgetBack_isSome_shrBorrow
#print axioms BorrowCheck.BC.ForgetTotalProve.asForgetGate?_none_of_ne_covariant
end Audit
