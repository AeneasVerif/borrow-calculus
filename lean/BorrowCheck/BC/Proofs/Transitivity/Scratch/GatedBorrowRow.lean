import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedReduce
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CovBaseResidue

/-!
  Scratch.GatedBorrowRow — **laneH1: rows 2 and 3 of the endpoint-intersection
  table** (`GatedReduce.BorrowRowResidual`), the sole remaining content of
  `Hgated`.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  ## The shape of the obligation

  `g` is a **borrow congruence**, `t`'s head `h` is a **contravariant forget
  gate**, and by `GatedEndpoints.gateFirst_leftShape` the gate rule is
  `mutBorrowDeadRight` or `shrBorrowDeadRight` matching `g`'s family.  The pair
  is exactly `SubtypeT.pairContract?`'s two rows (`Step/Loans.lean`) — read in
  the `[gate, congruence]` order, which is what `SubtypeVT.pairContract?`'s
  **contravariant arm supplies by swapping its arguments**.  So `asLoanCancelBlk?`
  (`ViewFires` disjunct 14) fires.

  ⚠⚠ **The obstruction that is NOT in the predecessor's account.**
  `Gen.pairContract?` only fires on a pair of **`Gen.base`** elements, and
  `Gen.asMutBorrowB?` / `asShrBorrowB?` also accept `Gen.flip` and `Gen.both`.
  `.both` is `invariant`-only so it cannot arise here, but `.flip` can — a
  covariant borrow congruence read backwards.  This file shows the flip case is
  excluded **by `FlipFree`**, which is why `BorrowRowResidual` needs
  `g.pushFlip? = none`.  ⚠ That is a THIRD RULE-57-sound hypothesis: `hff'.1`
  is in scope at both `Hgated` call sites in `Assembly.lean`.
-/

namespace BorrowCheck.BC
namespace GatedBorrowRow

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the contravariant-only gate view -/

/-- ⭐ **`Gen.asForgetGateFirst?` is `none` at every polarity but `contravariant`.**
    The mirror of `ForgetTotalProve.asForgetGate?_none_of_ne_covariant`.
    ⚠ Polymorphic in `p` for the `flip`-constructor reason both siblings record. -/
theorem asForgetGateFirst?_none_of_ne_contravariant {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p ≠ .contravariant) :
    g.asForgetGateFirst? = none := by
  cases g with
  | base h =>
      cases h with
      | covariant _ => rfl
      | contravariant _ => exact absurd rfl hp
      | invariant _ _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-! ## §2 — `FlipFree` forces the MUTABLE borrow congruence to be a `base` element -/

/-- ⚠ **An obstruction the predecessor's account does not mention.**
    `Gen.pairContract?` fires only on a pair of `Gen.base` elements, but
    `Gen.asMutBorrowB?` also reads `Gen.flip` (through `Gen.asMutBorrowF?`) and
    `Gen.both`.  ⭐ `.both` is `invariant`-only (`SubtypeTGen.lean`, `Gen.both`),
    and the `.flip` case is killed by `FlipFree`: `Gen.pushFlip?` answers `some`
    on `.flip (.base h)` unless the reversed element is a `refl`, and a
    `mutBorrow` congruence is not a `refl`.

    ⚠ ⛔ **The SHARED mirror of this lemma is FALSE** — see §4. -/
theorem base_of_mutBorrowCmp {p : Variance} {a m : Value} (g : Gen D Δ Γ p a m)
    (hnr : g.isRefl? = none) (hff : g.pushFlip? = none) (hp : p ≠ .invariant)
    (hcb : g.asMutBorrowB?.isSome = true) :
    ∃ h : SubtypeVT D Δ Γ p a m, g = .base h := by
  cases g with
  | base h => exact ⟨h, rfl⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?] at hcb
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?] at hcb
  | both _ _ => exact absurd rfl hp
  | flip g₀ =>
      exfalso
      cases g₀ with
      | base h₁ =>
          exact absurd hff (Coverage.Gen.pushFlip?_flip_base_ne_none
            (Gen.isRefl?_of_flip_eq_none hnr))
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?] at hcb
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?] at hcb
      | flip _ =>
          simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?] at hcb
      | both _ _ =>
          simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?] at hcb

/-! ## §3 — ROW 2 (mutable): the pair CONTRACTS -/

/-- `Gen.asForgetGateFirst?` is `none` on every non-`base` element. -/
theorem base_of_forgetGateFirst {p : Variance} {m x : Value} (h : Gen D Δ Γ p m x)
    (hg : h.asForgetGateFirst?.isSome = true) :
    ∃ hh : SubtypeVT D Δ Γ p m x, h = .base hh := by
  cases h with
  | base hh => exact ⟨hh, rfl⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asForgetGateFirst?] at hg
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asForgetGateFirst?] at hg
  | flip _ => simp [Gen.asForgetGateFirst?] at hg
  | both _ _ => simp [Gen.asForgetGateFirst?] at hg

/-- ⭐⭐ **ROW 2 OF THE ENDPOINT-INTERSECTION TABLE, PROVED.**
    A mutable-borrow congruence in front of a contravariant forget gate
    **contracts**: `Gen.pairContract?` fires.

    ⭐ And it fires *because* we are contravariant: `SubtypeT.pairContract?`'s
    two rows need the **gate first**, and `SubtypeVT.pairContract?`'s
    contravariant arm swaps its two arguments (`Step/Loans.lean`).  The
    covariant reading of the same pair would not contract. -/
theorem pairContract_isSome_mutRow (hD : D.WellFormed) {a m x : Value}
    (g : Gen D Δ Γ .contravariant a m) (h : Gen D Δ Γ .contravariant m x)
    (hwa : a.WellFormed D Δ) (hnr : g.isRefl? = none) (hff : g.pushFlip? = none)
    (hcb : g.asMutBorrowB?.isSome = true)
    (hgate : h.asForgetGateFirst?.isSome = true) :
    (g.pairContract? h).isSome = true := by
  obtain ⟨hg, rfl⟩ := base_of_mutBorrowCmp g hnr hff (by simp) hcb
  obtain ⟨hh, rfl⟩ := base_of_forgetGateFirst h hgate
  cases hg with
  | contravariant g₀ =>
      cases hh with
      | contravariant h₀ =>
          cases h₀ with
          | bot hv hv' hfb hcm =>
              subst hv'
              obtain ⟨_, _, _, hs⟩ := GatedEndpoints.mutBorrow_right _ hcb
              exact Value.noConfusion hs
          | shrBorrowDeadRight hv' hd hf hc =>
              subst hv'
              obtain ⟨_, _, _, hs⟩ := GatedEndpoints.mutBorrow_right _ hcb
              exact Value.noConfusion hs
          | mutBorrowDeadRight hv' hd hf hpc hc =>
              subst hv'
              cases g₀ with
              | mutBorrow hw hw' hle hpp hcc =>
                  subst hw'
                  unfold Gen.pairContract?
                  rw [dif_pos ⟨hD, hwa⟩]
                  -- ⚠ `rfl` alone does NOT close this: the `Gen.casesOn` that
                  -- `Gen.pairContract?`'s tactic-mode `cases g` generates carries
                  -- index equations (including `Variance.contravariant = a`), and
                  -- they block whnf until the middle-value equation is consumed.
                  cases hw
                  rfl
              | _ =>
                  simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?,
                    SubtypeVT.descMutBorrow?] at hcb
          | _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate

/-! ## §4 — the chain step, and ROW 2 reaching `ViewFires` -/

/-- `GenChain.asLoanCancelBlk?` fires on `cons g t` as soon as the pair
    (`g`, `t`'s head) contracts.  Both of its `cons` arms try `pairStep?` first
    and `pairContractBlk?` second, and **both** answers are `some`. -/
theorem loanCancelBlk_cons {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) :
    ∀ (t : GenChain D Δ Γ p m b),
      (match t with
        | .single h => (g.pairContractBlk? h).isSome = true
        | .cons h _ => (g.pairContractBlk? h).isSome = true) →
      (GenChain.asLoanCancelBlk? (GenChain.cons g t)).isSome = true
  | .single h, hp => by
      cases hps : g.pairStep? h with
      | some r => simp only [GenChain.asLoanCancelBlk?, hps, Option.isSome_some]
      | none =>
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hp
          simp only [GenChain.asLoanCancelBlk?, hps, hr, Option.isSome_some]
  | .cons h t', hp => by
      cases hps : g.pairStep? h with
      | some r => simp only [GenChain.asLoanCancelBlk?, hps, Option.isSome_some]
      | none =>
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hp
          simp only [GenChain.asLoanCancelBlk?, hps, hr, Option.isSome_some]

/-- `GenChain.asLoanCancelBlk?` is `ViewFires`\' **fourteenth** disjunct. -/
theorem viewFires_of_loanCancelBlk {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl) (hD : D.WellFormed) (ctor : Nat)
    (h : (GenChain.asLoanCancelBlk? c).isSome = true) : c.ViewFires hnr hD ctor := by
  unfold GenChain.ViewFires
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h

/-- ⭐⭐⭐ **ROW 2 REACHES `ViewFires`.** -/
theorem viewFires_mutRow (hD : D.WellFormed) (ctor : Nat) {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (t : GenChain D Δ Γ .contravariant m b)
    (hnr : (GenChain.cons g t).NoRefl) (hwa : a.WellFormed D Δ)
    (hff : g.pushFlip? = none) (hcb : g.asMutBorrowB?.isSome = true)
    (hfg : GatedReduce.headIsForgetGateFirst t) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  refine viewFires_of_loanCancelBlk _ hnr hD ctor (loanCancelBlk_cons g t ?_)
  revert hfg
  cases t with
  | single h =>
      exact fun hfg => Gen.pairContractBlk?_isSome_of_pairContract? g h
        (pairContract_isSome_mutRow hD g h hwa hnr.1 hff hcb hfg)
  | cons h t' =>
      exact fun hfg => Gen.pairContractBlk?_isSome_of_pairContract? g h
        (pairContract_isSome_mutRow hD g h hwa hnr.1 hff hcb hfg)

/-! ## §4b — ROW 3, the NON-BLOCK half: the shared pair contracts too -/

/-- `Gen.asShrBorrow?` — unlike `Gen.asShrBorrowB?` — is **base-only**
    (`Step/Loans.lean`: `| base h => h.descShrBorrow? | _ => none`).  It is the
    exact discriminator between the two halves of row 3. -/
theorem base_of_shrBorrowCmp {p : Variance} {a m : Value} (g : Gen D Δ Γ p a m)
    (hb : g.asShrBorrow?.isSome = true) :
    ∃ hg : SubtypeVT D Δ Γ p a m, g = .base hg := by
  cases g with
  | base hg => exact ⟨hg, rfl⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asShrBorrow?] at hb
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asShrBorrow?] at hb
  | flip _ => simp [Gen.asShrBorrow?] at hb
  | both _ _ => simp [Gen.asShrBorrow?] at hb

/-- ⭐⭐ **ROW 3, NON-BLOCK HALF, PROVED.**  Mirror of
    `pairContract_isSome_mutRow` on `SubtypeT.pairContract?`\'s *other* row. -/
theorem pairContract_isSome_shrRow (hD : D.WellFormed) {a m x : Value}
    (g : Gen D Δ Γ .contravariant a m) (h : Gen D Δ Γ .contravariant m x)
    (hwa : a.WellFormed D Δ) (hb : g.asShrBorrow?.isSome = true)
    (hgate : h.asForgetGateFirst?.isSome = true) :
    (g.pairContract? h).isSome = true := by
  obtain ⟨hg, rfl⟩ := base_of_shrBorrowCmp g hb
  obtain ⟨hh, rfl⟩ := base_of_forgetGateFirst h hgate
  cases hg with
  | contravariant g₀ =>
      cases hh with
      | contravariant h₀ =>
          cases h₀ with
          | bot hv hv' hfb hcm =>
              subst hv'
              obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hb
              exact Value.noConfusion w.2.2.2.2.2.1.down
          | mutBorrowDeadRight hv' hd hf hpc hc =>
              subst hv'
              obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hb
              exact Value.noConfusion w.2.2.2.2.2.1.down
          | shrBorrowDeadRight hv' hd hf hc =>
              subst hv'
              cases g₀ with
              | shrBorrow hw hw' hge hss =>
                  subst hw'
                  unfold Gen.pairContract?
                  rw [dif_pos ⟨hD, hwa⟩]
                  cases hw
                  rfl
              | _ => simp [Gen.asShrBorrow?, SubtypeVT.descShrBorrow?] at hb
          | _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate

/-- ⭐ **ROW 3, NON-BLOCK HALF, REACHES `ViewFires`.** -/
theorem viewFires_shrRow_base (hD : D.WellFormed) (ctor : Nat) {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (t : GenChain D Δ Γ .contravariant m b)
    (hnr : (GenChain.cons g t).NoRefl) (hwa : a.WellFormed D Δ)
    (hb : g.asShrBorrow?.isSome = true)
    (hfg : GatedReduce.headIsForgetGateFirst t) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  refine viewFires_of_loanCancelBlk _ hnr hD ctor (loanCancelBlk_cons g t ?_)
  revert hfg
  cases t with
  | single h =>
      exact fun hfg => Gen.pairContractBlk?_isSome_of_pairContract? g h
        (pairContract_isSome_shrRow hD g h hwa hb hfg)
  | cons h t' =>
      exact fun hfg => Gen.pairContractBlk?_isSome_of_pairContract? g h
        (pairContract_isSome_shrRow hD g h hwa hb hfg)

/-! ## §5 — ⏳ WHAT IS LEFT: **the SHARED row alone** -/

/-- ⏳ **ROW 3 — the shared-borrow row, and the ONLY remaining content of
    `Hgated`.** -/
def ShrRowResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (hD : D.WellFormed) (ctor : Nat) : Prop :=
  ∀ {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
    (t : GenChain D Δ Γ .contravariant m b)
    (hnr : (GenChain.cons g t).NoRefl),
    a.WellFormed D Δ → g.pushFlip? = none →
    g.asShrBorrowB?.isSome = true →
    GatedReduce.headIsForgetGateFirst t →
    (GenChain.cons g t).ViewFires hnr hD ctor

/-- ⭐⭐⭐ **`BorrowRowResidual` COLLAPSES TO `ShrRowResidual`.** -/
theorem borrowRow_of_shrRow (hD : D.WellFormed) (ctor : Nat)
    (HS : ShrRowResidual D Δ Γ hD ctor) :
    GatedReduce.BorrowRowResidual D Δ Γ hD ctor := by
  intro a m b g t hnr hwa hff hcb hfg
  rcases hcb with hcb | hcb
  · exact viewFires_mutRow hD ctor g t hnr hwa hff hcb hfg
  · exact HS g t hnr hwa hff hcb hfg

/-! ## §6 — ⛔ THE FINAL RESIDUE IS A **SHARED-BORROW BLOCK**, and that is the
    same asymmetry R1/D7 keep producing -/

/-- ⛔⏳ **THE LAST THING `Hgated` OWES.**

    `Gen.asShrBorrowB?` reaches `Gen.asShrBorrowBlk?` (`Step/Loans.lean`), whose
    `.subst` arm fires whenever the declared type is a `.shrBorrow` — so a
    **shared-borrow block** satisfies the comparison side of row 3 while being no
    `Gen.base` at all.  `Gen.pairContract?` fires only on a pair of `Gen.base`
    elements, so the contraction that serves the non-block half is unavailable.

    ⚠⚠ **`FlipFree` does NOT remove it.**  A *flipped* block survives:
    `Coverage.Gen.pushFlip?_flip_subst_eq_none` (`Scratch/ForgetCoverage.lean`) proves
    `(Gen.flip (Gen.subst …)).pushFlip? = none` by `rfl`.  So both `.subst` and
    `.flip (.subst …)` shared-borrow blocks are in the domain.

    ⚠ **And the MUTABLE mirror does not exist**: `Gen.asMutBorrowB?` routes
    through `Gen.asMutBorrow?`, which is `none` on `.subst`, and there is no
    shipped `Gen.asMutBorrowBlk?`.  ⇒ the residue is **shared-only** — the same
    mutable/shared asymmetry as R1 and D7. -/
def ShrBlockRowResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (hD : D.WellFormed) (ctor : Nat) : Prop :=
  ∀ {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
    (t : GenChain D Δ Γ .contravariant m b)
    (hnr : (GenChain.cons g t).NoRefl),
    a.WellFormed D Δ → g.pushFlip? = none →
    g.asShrBorrowB?.isSome = true → g.asShrBorrow? = none →
    GatedReduce.headIsForgetGateFirst t →
    (GenChain.cons g t).ViewFires hnr hD ctor

/-- ⭐⭐⭐ **`ShrRowResidual` COLLAPSES TO THE BLOCK HALF.** -/
theorem shrRow_of_shrBlockRow (hD : D.WellFormed) (ctor : Nat)
    (HS : ShrBlockRowResidual D Δ Γ hD ctor) : ShrRowResidual D Δ Γ hD ctor := by
  intro a m b g t hnr hwa hff hcb hfg
  by_cases hb : g.asShrBorrow?.isSome = true
  · exact viewFires_shrRow_base hD ctor g t hnr hwa hb hfg
  · exact HS g t hnr hwa hff hcb
      (Option.not_isSome_iff_eq_none.mp (by simpa using hb)) hfg

/-- ⭐⭐ **THE BLOCK-CANCEL ESCAPE IS PROVABLY UNAVAILABLE HERE — checked, not
    predicted.**  `Gen.contractShrBlk?` is `Gen.pairContractBlk?`\'s only
    addition over `Gen.pairContract?`, and it opens with
    `dite (0 < h.declSize)`: the **right** element must be the block.  In H1\'s
    orientation the right element is the **gate**, which is a `Gen.base`
    (`base_of_forgetGateFirst`) and `Gen.declSize (.base _) = 0`
    (`SubtypeTMeasure.lean`).  So it declines before it ever looks at `g`.

    ⛔ ⇒ **disjunct 14 cannot serve the block residue at all**, and closing
    `ShrBlockRowResidual` needs either a vacuity argument or a **`[block, gate]`
    mirror** of `Gen.contractShrBlk?` (which is written for `[gate, block]`).
    ⚠ This is a negative, so per the decay law it is stated with its mechanism
    and proved rather than asserted. -/
theorem contractShrBlk_none_of_gate_right (hD : D.WellFormed) {a m x : Value}
    (hwa : a.WellFormed D Δ) (g : Gen D Δ Γ .contravariant a m)
    (h : Gen D Δ Γ .contravariant m x)
    (hgate : h.asForgetGateFirst?.isSome = true) :
    Gen.contractShrBlk? hD hwa g h = none := by
  obtain ⟨hh, rfl⟩ := base_of_forgetGateFirst h hgate
  unfold Gen.contractShrBlk?
  rw [dif_neg (by simp [Gen.declSize])]

/-- ⛔ …hence on the block residue `Gen.pairContractBlk?` is exactly
    `Gen.pairContract?`, which is `none` because `g` is not a `Gen.base`. -/
theorem pairContractBlk_eq_pairContract_of_gate_right {a m x : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ .contravariant a m) (h : Gen D Δ Γ .contravariant m x)
    (hgate : h.asForgetGateFirst?.isSome = true)
    (hpc : g.pairContract? h = none)
    -- ⛔⛔ **OBITUARY (laneShr).**  This theorem was FALSE as stated the moment
    -- the contravariant `[block, gate]` row landed: a *gate on the right* adds
    -- nothing over `pairContract?` was **precisely the belief that hid the
    -- missing row**, and the row refutes it
    -- (`GatedContraContract.pairContractBlk_eq_pairContract_of_gate_right_dies`,
    -- machine-checked on the inhabited pair ⟨blockW, gateW⟩).
    -- ⭐ Retired, not deleted: it stays TRUE, and every consumer that does not
    -- put a shared-borrow **block** on the left keeps it, by supplying the one
    -- new hypothesis below.
    (hL : g.asShrBorrowF? = none)
    -- ⭐ laneShr (mutable landing): the mutable twin of `hL`.
    (hLm : g.asMutBorrowBlkFF? = none)
    (hnb : ∀ k : SubtypeVT D Δ Γ .contravariant a m, g ≠ Gen.base k) :
    g.pairContractBlk? h = none := by
  simp only [Gen.pairContractBlk?, hpc]
  rw [dif_pos ⟨hD, hwa⟩,
    Gen.contractMutBlk?_eq_none_of_leftNotBase hD hwa g h hnb,
    contractShrBlk_none_of_gate_right hD hwa g h hgate,
    Gen.contractShrBlkContra?_eq_none_of_noShrBorrow hD hwa g h hL,
    Gen.contractMutBlkContra?_eq_none_of_noMutBorrow hD hwa g h hLm]
  rfl

/-- ⭐⭐⭐ **THE WHOLE CHAIN, IN ONE STATEMENT.**  Inhabit `ShrBlockRowResidual`
    and `Hgated` is discharged. -/
theorem borrowRow_of_shrBlockRow (hD : D.WellFormed) (ctor : Nat)
    (HS : ShrBlockRowResidual D Δ Γ hD ctor) :
    GatedReduce.BorrowRowResidual D Δ Γ hD ctor :=
  borrowRow_of_shrRow hD ctor (shrRow_of_shrBlockRow hD ctor HS)

/-! ## §7 — ⭐ THE VACUITY TEST: the decline lemmas

⭐⭐ **The structural finding that makes this test cheap, and it is not what the
brief assumed.**  `Assembly.GateResidual` — and therefore
`ShrBlockRowResidual` — carries **no `Reachable`, no `Fresh`, no `Normalised`**.
`globalCoverageA` holds `hr : c.Reachable` but hands `viewFiresAQ` only
`w.1`; `viewFiresAQ`\'s signature has no reachability hypothesis at all (its own
docstring calls that "the `Reachable` weakening … already in force"), and
`Hgated` is applied to a `cons`-decomposition **inside** that induction.
⇒ **A witness refuting `ShrBlockRowResidual` needs no `Reachable` derivation.**
It needs only: the two view facts, `NoRefl`, `FlipFree`, and `a.WellFormed`.

⚠ The two remaining call-site hypotheses that a lane might hope to add were
checked at source and **neither removes the block**:
* `Normal` (`g.handOut? = none`) — `Gen.handOut?`\'s `.subst` arms are exactly
  `.var`, `.lit`, `.bot`, everything else falling to `| _ => none`
  (`Step/Normalise.lean`).  A `.subst` over a `.shrBorrow` declared type is
  `Normal`.
* `AllUses NoDeclSub.NDS` — `GenKinds.noDeclSub = ⟨True, False, True, True⟩`
  (`SubtypeTGen.lean`), i.e. `subst := True`.  It forbids `declSub`, **not**
  `subst`. -/

/-- ⭐ **No non-`base` element is gated.**  All four of `Gen.IsGated`\'s views
    answer `none` on `subst`, `declSub`, `flip` and `both`.  In particular a
    shared-borrow **block** is not gated — which is what closes `ViewFires`\'
    fifteenth disjunct on the block residue. -/
theorem not_isGated_subst {p : Variance}
    (T_d : TypeDecl) (σ : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    ¬ Gen.IsGated (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps) := by
  rintro (h | h | h | h) <;> exact absurd h (by simp [Gen.asMutLoanRightLast?,
    Gen.asForgetGate?, Gen.asForgetGateFirst?, Gen.asMutLoanRightFirst?])

/-- ⭐ …and for a `flip`, likewise. -/
theorem not_isGated_flip {p : Variance} {a b : Value} (g₀ : Gen D Δ Γ p a b) :
    ¬ Gen.IsGated (Gen.flip g₀) := by
  rintro (h | h | h | h) <;> exact absurd h (by simp [Gen.asMutLoanRightLast?,
    Gen.asForgetGate?, Gen.asForgetGateFirst?, Gen.asMutLoanRightFirst?])

/-- ⭐⭐ **The gate declines the shared-borrow ELEMENT view.**  All three firing
    arms of `SubtypeVT.asForgetGateFirst?` are `bot` / `mutBorrowDeadRight` /
    `shrBorrowDeadRight`, and `SubtypeVT.descShrBorrow?` reads only `shrBorrow`.

    ⛔ ⇒ **`ViewFires`\' eighth disjunct `GenChain.asShrBorrow?` cannot fire on
    the block residue**, because that view is a **strict uniform walk**: its
    `.cons` arm is `match g.asShrBorrowB?, c.asShrBorrow? with | some w, some v =>
    … | _, _ => none` (`Step/Loans.lean`).  ⚠ RULE 39 discharged by reading the
    none-branch, not the name. -/
theorem gate_asShrBorrowB?_none {p : Variance} {m x : Value}
    (h : Gen D Δ Γ p m x) (hgate : h.asForgetGateFirst?.isSome = true) :
    h.asShrBorrowB? = none := by
  obtain ⟨hh, rfl⟩ := base_of_forgetGateFirst h hgate
  cases hh with
  | covariant _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate
  | invariant _ _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate
  | contravariant h₀ =>
      cases h₀ <;>
        first
          | rfl
          | simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate

end GatedBorrowRow
end BorrowCheck.BC

section Audit
-- ⭐ EXHAUSTIVE: one `#print axioms` per theorem in this module.
-- ⚠ A partial audit is a standing test that cannot fail.
#print axioms BorrowCheck.BC.GatedBorrowRow.asForgetGateFirst?_none_of_ne_contravariant
#print axioms BorrowCheck.BC.GatedBorrowRow.base_of_mutBorrowCmp
#print axioms BorrowCheck.BC.GatedBorrowRow.base_of_forgetGateFirst
#print axioms BorrowCheck.BC.GatedBorrowRow.pairContract_isSome_mutRow
#print axioms BorrowCheck.BC.GatedBorrowRow.loanCancelBlk_cons
#print axioms BorrowCheck.BC.GatedBorrowRow.viewFires_of_loanCancelBlk
#print axioms BorrowCheck.BC.GatedBorrowRow.viewFires_mutRow
#print axioms BorrowCheck.BC.GatedBorrowRow.base_of_shrBorrowCmp
#print axioms BorrowCheck.BC.GatedBorrowRow.pairContract_isSome_shrRow
#print axioms BorrowCheck.BC.GatedBorrowRow.viewFires_shrRow_base
#print axioms BorrowCheck.BC.GatedBorrowRow.borrowRow_of_shrRow
#print axioms BorrowCheck.BC.GatedBorrowRow.shrRow_of_shrBlockRow
#print axioms BorrowCheck.BC.GatedBorrowRow.contractShrBlk_none_of_gate_right
#print axioms BorrowCheck.BC.GatedBorrowRow.pairContractBlk_eq_pairContract_of_gate_right
#print axioms BorrowCheck.BC.GatedBorrowRow.borrowRow_of_shrBlockRow
#print axioms BorrowCheck.BC.GatedBorrowRow.not_isGated_subst
#print axioms BorrowCheck.BC.GatedBorrowRow.not_isGated_flip
#print axioms BorrowCheck.BC.GatedBorrowRow.gate_asShrBorrowB?_none
end Audit
