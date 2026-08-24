import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvContractRow

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvContractServe —
  ⭐⭐⭐ **IS `ceChain2` SERVED?  YES — and here is the chain-level proof.**
  `laneInv`.  Successor to `Scratch/InvContractRow.lean` (which is now stable
  and may be frozen/registered).

  `InvContractRow` proved the *pair* contracts.  This module carries the two
  remaining links:

  * §1 — `pairContractVTG?`, the **exact landing body** for
    `SubtypeVT.pairContract?` (all three polarities), and `genPairContractG?`,
    the `Gen`-level definition it induces.  ⭐ `ce2_genPairContractG_isSome`:
    the widened element-level contraction **fires on `ceChain2`'s pair**.
  * §2 — two theorems about the **SHIPPED, UNMODIFIED**
    `GenChain.asLoanCancelBlk?` and `composeLoanCancel`, whose hypothesis is
    *literally* what §1 delivers (RULE 59: the hypothesis is the landing's own
    output, so the step cannot be out of domain).

  ⇒ §1 ∘ §2 = **arm 19 claims `ceChain2`**, and `ce2_dispatch_gap` dies.

  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace InvContractServe

open InvContractRow InvGatedServe BotReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the landing body, and the element level -/

/-- ⭐⭐ **THE EXACT LANDING BODY for `SubtypeVT.pairContract?`.**  Covariant and
    contravariant are the shipped bodies verbatim over the widened row set;
    `invariant` is `WallDispatch.pairContractInv`'s body, also verbatim.
    ⛔ **Nothing about the gluing changed.  Only the rows underneath it.** -/
noncomputable def pairContractVTG? {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeVT D Δ Γ p a m) (hh : SubtypeVT D Δ Γ p m b) :
    Option (SubtypeVT.PairContract D Δ Γ p a b hg.npromo hh.npromo hg.size
      hh.size hg.nodes hh.nodes) := by
  cases hg with
  | covariant g₀ =>
      cases hh with
      | covariant h₀ =>
          exact (pairContractG? hD hwa g₀ h₀).map (fun r =>
            ⟨.covariant r.elem,
              by simp only [SubtypeVT.npromo]; exact r.hnpromo,
              by simp only [SubtypeVT.size]; have := r.hsize; omega,
              by simp only [SubtypeVT.nodes_covariant]
                 exact r.nelem.trans (List.sublist_append_left _ _)⟩)
  | contravariant g₀ =>
      cases hh with
      | contravariant h₀ =>
          have hwm : m.WellFormed D Δ :=
            (Subtype.wellFormed_iff hD g₀.toProp).mpr hwa
          have hwb : b.WellFormed D Δ :=
            (Subtype.wellFormed_iff hD h₀.toProp).mpr hwm
          exact (pairContractG? hD hwb h₀ g₀).map (fun r =>
            ⟨.contravariant r.elem,
              by simp only [SubtypeVT.npromo]; have := r.hnpromo; omega,
              by simp only [SubtypeVT.size]; have := r.hsize; omega,
              by simp only [SubtypeVT.nodes_contravariant]
                 exact r.nelem.trans (List.sublist_append_right _ _)⟩)
  | invariant g₀ g₁ =>
      cases hh with
      | invariant h₀ h₁ => exact pairContractInvG hD hwa g₀ g₁ h₀ h₁

/-- The `Gen`-level contraction the landing induces.  ⛔ Byte-identical to the
    shipped `Gen.pairContract?` apart from the single call it delegates to —
    including the classical guard, which is **not** touched. -/
noncomputable def genPairContractG? {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (PairContract D Δ Γ p a b g.measure h.measure g.nodes h.nodes) := by
  refine @dite _ (D.WellFormed ∧ a.WellFormed D Δ) (Classical.propDecidable _)
    (fun hw => ?_) (fun _ => none)
  cases g with
  | base hg =>
      cases h with
      | base hh =>
          exact (pairContractVTG? hw.1 hw.2 hg hh).map (fun r =>
            ⟨.base r.elem,
              by simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                   Descends]
                 have h₁ := r.hnpromo
                 have h₂ := r.hsize
                 omega,
              by simp only [Gen.nodes]; exact r.nelem⟩)
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
      | flip _ => exact none
      | both _ _ => exact none
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- ⭐⭐⭐ **THE ELEMENT-LEVEL HEADLINE.**  After the landing,
    `Gen.pairContract?` **fires** on `ceChain2`'s only pair — the pair on which
    `InvGatedDispatch.ce2_pairContract_none` currently proves it declines. -/
theorem ce2_genPairContractG_isSome (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (genPairContractG? (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z))
      (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z))).isSome = true := by
  unfold genPairContractG?
  split
  · rfl
  · rename_i hno
    exact absurd ⟨hD, hwa⟩ hno

/-! ## §2 — the SHIPPED chain scan and the SHIPPED arm 19

⭐ Neither definition below is copied or modified: these are theorems **about
`GenChain.asLoanCancelBlk?` and `composeLoanCancel` as they ship**, whose
hypothesis is *literally* the `isSome` that §1 delivers.  RULE 59: the step
cannot be out of domain, because the hypothesis is the landing's own output. -/

/-- ⭐ **The chain scan claims a two-element chain as soon as the contraction
    does.**  `Gen.pairContractBlk?` tries `Gen.pairContract?` first, and
    `asLoanCancelBlk?` on `.cons g (.single h)` reads exactly that. -/
theorem asLoanCancelBlk_isSome_of_pairContract {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hs : g.pairStep? h = none)
    (hc : (g.pairContract? h).isSome = true) :
    (GenChain.asLoanCancelBlk?
      (GenChain.cons g (GenChain.single h))).isSome = true := by
  have hb : (g.pairContractBlk? h).isSome = true :=
    Gen.pairContractBlk?_isSome_of_pairContract? g h hc
  simp only [GenChain.asLoanCancelBlk?, hs]
  cases hbc : g.pairContractBlk? h with
  | none => rw [hbc] at hb; exact absurd hb (by simp)
  | some _ => rfl

/-- ⭐⭐ **ARM 19 FIRES.**  `composeLoanCancel` is `some` exactly when the
    normalised chain's `asLoanCancelBlk?` is. -/
theorem composeLoanCancel_isSome_of_asLoanCancelBlk {p : Variance} {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asLoanCancelBlk? w.1).isSome = true) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true := by
  unfold composeLoanCancel
  split
  · rename_i hlc; rw [hlc] at h; exact absurd h (by simp)
  · rfl

#print axioms pairContractVTG?
#print axioms genPairContractG?
#print axioms ce2_genPairContractG_isSome
#print axioms asLoanCancelBlk_isSome_of_pairContract
#print axioms composeLoanCancel_isSome_of_asLoanCancelBlk

/-! ## §3 — ⭐⭐⭐ THE ANSWER: `ceChain2` IS SERVED -/

/-- ⭐⭐⭐ **`ceChain2` IS SERVED BY ARM 19 (`composeLoanCancel`).**

    Exactly **one** hypothesis, `hland`, and it is *literally* the statement
    `InvGatedDispatch.ce2_pairContract_none` currently refutes — i.e. precisely
    what the landing flips, and what `ce2_genPairContractG_isSome` proves the
    widened definition delivers.

    ⇒ ⭐⭐ `ce2_asLoanCancelBlk_none`, `ceChain2_allArmsDecline`,
    `ce2_dispatch_gap` and `globalCoverageA_residuals_jointly_unsatisfiable`
    all die, and the arm that claims the chain is **arm 19** — the one
    `laneA1` proved is the only structurally available server. -/
theorem ce2_served_by_arm19 (Z : Value)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (hr : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Reachable)
    (hf : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Fresh)
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass))
    (hland : ((Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).pairContract?
        (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z))).isSome = true) :
    (composeLoanCancel hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf
      (ceW2 Z) rec).isSome = true := by
  refine composeLoanCancel_isSome_of_asLoanCancelBlk hwa hwb _ hr hf _ rec ?_
  rw [ceW2_val]
  refine asLoanCancelBlk_isSome_of_pairContract _ _ ?_ hland
  rfl

#print axioms ce2_served_by_arm19

/-! ## §4 — ⭐⭐⭐ THE LANDING, AS A SINGLE HYPOTHESIS

⭐ RULE 59, to the letter: the one hypothesis below is *literally* the edit —
*"`SubtypeVT.pairContract?` is `pairContractVTG?`"* — so the conclusion cannot
be out of domain, and landing the edit discharges it by `rfl`. -/

/-- The edit, as a proposition. -/
def IsLanded (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Prop :=
  ∀ {q : Variance} {x y z : Value} (hD : D.WellFormed) (hwx : x.WellFormed D Δ)
    (hg : SubtypeVT D Δ Γ q x y) (hh : SubtypeVT D Δ Γ q y z),
    SubtypeVT.pairContract? hD hwx hg hh = pairContractVTG? hD hwx hg hh

/-- `pairContractVTG?` fires on `ceChain2`'s pair — the invariant branch,
    reached through `pairContractInvG`. -/
theorem ce2_pairContractVTG_isSome (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (pairContractVTG? (Γ := Γ) hD hwa (shrHeadVt (Δ := Δ) (Γ := Γ) Z)
      (shrGateVt (Δ := Δ) (Γ := Γ) Z)).isSome = true := by
  rfl

/-- ⭐ The edit propagates to the element level: `Gen.pairContract?` fires on
    `ceChain2`'s pair, where `InvGatedDispatch.ce2_pairContract_none` currently
    proves it declines. -/
theorem ce2_pairContract_isSome_of_landed (Z : Value) (hl : IsLanded E Δ Γ)
    (hD : E.WellFormed) (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    ((Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).pairContract?
      (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z))).isSome = true := by
  simp only [Gen.pairContract?]
  split
  · rename_i hw
    rw [hl]
    simpa only [Option.isSome_map] using ce2_pairContractVTG_isSome Z hw.1 hw.2
  · rename_i hno
    exact absurd ⟨hD, hwa⟩ hno

/-- ⭐⭐⭐⭐ **THE HEADLINE, UNCONDITIONAL ON ANYTHING BUT THE EDIT ITSELF.**

    *If* `SubtypeVT.pairContract?`'s invariant branch is the widened body, *then*
    **arm 19 claims `ceChain2`** — the witness that refuted `Hinvgate` and made
    `globalCoverageA` vacuous. Every other step is proved here. -/
theorem ce2_served_of_landed (Z : Value) (hl : IsLanded E Δ Γ)
    (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (hr : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Reachable)
    (hf : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Fresh)
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    (composeLoanCancel hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf
      (ceW2 Z) rec).isSome = true :=
  ce2_served_by_arm19 Z hwa hwb hr hf rec
    (ce2_pairContract_isSome_of_landed Z hl hD hwa)

#print axioms IsLanded
#print axioms ce2_pairContractVTG_isSome
#print axioms ce2_pairContract_isSome_of_landed
#print axioms ce2_served_of_landed


/-! ## §5 — ⭐⭐⭐ DOES THE ROW GENERALISE TO THE **LOAN** FAMILY?  **NO** — and here is the law.

⭐ The row of `InvContractRow` §1 is free for one reason, and the reason is a
**measure** reason, not a rule-shape one:

> ⭐⭐ **A pairwise contraction is measure-free exactly when the output rule's
> `SubtypeT`-child cost is either REUSED VERBATIM or NOT COUNTED AT ALL.**

Read `SubtypeTMeasure.lean:72` and the split is total:

| rule | `SubtypeT.size` | child counted? |
|---|---|---|
| `bot`, `mutBorrowDeadRight`, `shrBorrowDeadRight` | `1 + hf.size`, `hf : ForgettableT` | ⭐ **reused verbatim** |
| `shrBorrow` | **`1`** — its `SharedSubtype` child is **not counted at all** | ⭐ **free** |
| `refl` | `1` | trivial |
| ⛔ `mutLoanSame`, `shrLoanRight`, `mutLoanDeadLeft`, `shrLoanDeadLeft` | `1 + h.size`, `h : SubtypeT` | ⛔ **counted** |
| ⛔ `mutLoanRight` | `1 + h.size + hf.size` | ⛔ **counted** |

⚠ **The model's second cube uses exactly `MutLoanSame`, `MutLoanDeadLeft`,
`ShrLoanRight`, `ShrLoanDeadLeft` — all four in the counted column.**

⇒ ⛔ For a loan pair the output's child must relate the two elements' *inner*
types, which no input carries: it must be **composed**, and a composed child has
**no size bound**, so `SubtypeT.PairContract.hsize`'s strict decrease cannot be
established. ⭐ **The loan family's invariant hole is structurally a SECOND
construction, and it is not a contraction at all.**

§5.1 is the criterion's **positive control** — a new free row it predicts in a
family nobody has cubed. §5.2 is its **negative control**. -/

/-- ⭐⭐ **POSITIVE CONTROL, and a genuinely NEW free row: `(shrBorrow, shrBorrow)`
    contracts.**  Predicted by the criterion *before* it was built: the composed
    child is a `SharedSubtype`, and `SubtypeT.size (.shrBorrow …) = 1`
    **independently of its child**, so composing it costs the measure nothing.
    `SharedSubtype.trans` already exists (`Proofs/SharedTransitivity.lean:108`)
    — shared subtyping is a self-contained fragment, so this is **not** circular
    with the theorem under construction. -/
noncomputable def shrCmpCmpRow {a m b : Value} {α β γ : Option Lifetime}
    {τ τ' σ : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hv : a = .shrBorrow α τ) (hv' : m = .shrBorrow β τ')
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ')
    (hw' : b = .shrBorrow γ σ)
    (hle' : LftGe Γ β γ) (hss' : SharedSubtype D Δ Γ τ' σ) :
    SubtypeT.PairContract D Δ Γ a b
      (SubtypeT.shrBorrow hv hv' hle hss).npromo
      (SubtypeT.shrBorrow hv' hw' hle' hss').npromo
      (SubtypeT.shrBorrow hv hv' hle hss).size
      (SubtypeT.shrBorrow hv' hw' hle' hss').size
      (SubtypeT.shrBorrow hv hv' hle hss).nodes
      (SubtypeT.shrBorrow hv' hw' hle' hss').nodes := by
  have hwt : τ.WellFormed D Δ := by
    subst hv; exact Value.WellFormed.shrBorrow_iff.mp hwa
  refine ⟨.shrBorrow hv hw' (LftLe.trans hle' hle)
      (SharedSubtype.trans hD hwt hss hss'), ?_, ?_, ?_⟩
  · simp only [SubtypeT.npromo]; omega
  · simp only [SubtypeT.size]; omega
  · simp only [SubtypeT.nodes, SubtypeT.skel,
      DerivSkel.nodes_ordinary .shrBorrow rfl, List.map_nil, List.flatten_nil]
    exact List.Sublist.refl _

/-- ⛔ **NEGATIVE CONTROL 1**: the gate-replay family declines when the RIGHT
    element is a loan introduction — `shrLoanRight` is not a forget gate, so
    there is no premise to replay. -/
theorem gateReplay_declines_shrLoanRight {a m b : Value} {τ' : Value}
    {α : Option Lifetime}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hg : SubtypeT D Δ Γ a m)
    (hw : m = m) (hw' : b = .shrLoan α τ') (hch : SubtypeT D Δ Γ m τ') :
    gateReplayRow? hD hwa hg (SubtypeT.shrLoanRight hw hw' hch) = none := by
  unfold gateReplayRow?
  cases leftForget? hg <;> rfl

/-- ⛔ **NEGATIVE CONTROL 2**: …and when the LEFT element is a loan elimination,
    it supplies no `ForgettableT` at the pair's left endpoint. -/
theorem leftForget_declines_shrLoanDeadLeft {a m : Value} {τ τ' : Value}
    {α : Option Lifetime}
    (hv : a = .shrLoan α τ) (hv' : m = τ') (hd : LftDead Γ α)
    (hch : SubtypeT D Δ Γ τ τ') :
    leftForget? (D := D) (Δ := Δ) (SubtypeT.shrLoanDeadLeft hv hv' hd hch)
      = none :=
  rfl

#print axioms shrCmpCmpRow
#print axioms gateReplay_declines_shrLoanRight
#print axioms leftForget_declines_shrLoanDeadLeft


/-! ## §6 — ⭐⭐⭐ THE ALLOCATED CUBE CELL: `("inv","gate,block","shrBorrowDeadRight","ShrB")`

⭐ `Gen.contractShrBlk?` (`Step/BlockCancel.lean:62`) has
`| invariant _ _ => exact none`.  This section builds the body that branch needs,
as a **standalone declaration with the same obligations** (`WallDispatch`
precedent), so the held file is opened once and only when the construction is
known to typecheck.

⭐⭐ **Both ingredients are already mine:**
* the forward half is `BlockCtorScope.contractShrGateBlk`'s construction verbatim
  — the gate's `ForgettableT` premise is **reused**, so `comp₃` is charged
  nothing;
* ⭐ the backward half is **free by `InvContractRow`'s ENTRY-2 insight**: the
  cube's cell is `Slot::Base(g, g)`, so the invariant gate element's *backward*
  half is also a `shrBorrowDeadRight`, and its target `a` is therefore a
  `.shrBorrow` — whose `ForgettableT` is the **nullary** `ForgettableT.shrBorrow`.
  ⇒ the backward gate is rebuilt at `b` with **no transport and no composition**.

⚠ `hcmb` is taken as a hypothesis here; in the branch it is
`Subtype.toCompat hD h.denote.out_inv.1.toProp hwm`, the same way the covariant
arm obtains it from `h.denote.out_cov`. -/

/-- ⭐⭐⭐ **The invariant `[gate, block]` shared contraction.**  One element
    replacing the pair, with the pair's endpoints, at `invariant`. -/
noncomputable def contractShrGateBlkInv {a m b : Value}
    {ag aw bw : Option Lifetime} {ta tw sw : Value}
    (hD : D.WellFormed)
    -- the invariant GATE element's two halves, both `shrBorrowDeadRight`
    (hvm : m = .shrBorrow ag tw) (hdg : LftDead Γ ag)
    (hfg : ForgettableT D Δ Γ false a) (hcg : Compat D a (.shrBorrow ag tw))
    (hva : a = .shrBorrow aw ta) (hda : LftDead Γ aw)
    (hfa : ForgettableT D Δ Γ false m) (hca : Compat D m (.shrBorrow aw ta))
    -- the BLOCK's shared-borrow view, as `Gen.asShrBorrowF?` returns it
    (hwb : b = .shrBorrow bw sw) (hcomp : LftEq Γ ag bw)
    (hcmb : Compat D m b) :
    SubtypeVT D Δ Γ .invariant a b :=
  .invariant
    (.shrBorrowDeadRight hwb (LftDead.leDead hdg hcomp.2) hfg
      (hwb ▸ Compat.trans (hvm ▸ hcg) hcmb))
    (.shrBorrowDeadRight hva hda (ForgettableT.shrBorrow hwb)
      (Compat.trans hcmb.symm (hva ▸ hca)))

/-- ⭐⭐ **The measure obligation of the cell, discharged.**  `comp₁` and `comp₃`
    are `≤` and the strict drop is `comp₂` — `0 < h.declSize`, i.e. *"the right
    element is a block"* — exactly as in the covariant twin.

    ⭐ The forward half **reuses** the gate's `ForgettableT` verbatim, so it costs
    what it cost; the backward half is a **leaf** (`ForgettableT.shrBorrow`, size
    1), so it costs 2 against the original backward gate's `1 + hfa.size ≥ 2`.
    ⇒ the invariant element is **no larger than the gate element it replaces**. -/
theorem contractShrGateBlkInv_measure {a m b : Value}
    {ag aw bw : Option Lifetime} {ta tw sw : Value}
    (hD : D.WellFormed)
    (hvm : m = .shrBorrow ag tw) (hdg : LftDead Γ ag)
    (hfg : ForgettableT D Δ Γ false a) (hcg : Compat D a (.shrBorrow ag tw))
    (hva : a = .shrBorrow aw ta) (hda : LftDead Γ aw)
    (hfa : ForgettableT D Δ Γ false m) (hca : Compat D m (.shrBorrow aw ta))
    (hwb : b = .shrBorrow bw sw) (hcomp : LftEq Γ ag bw)
    (hcmb : Compat D m b) :
    (contractShrGateBlkInv hD hvm hdg hfg hcg hva hda hfa hca hwb hcomp
        hcmb).npromo
      ≤ (SubtypeVT.invariant (SubtypeT.shrBorrowDeadRight hvm hdg hfg hcg)
          (SubtypeT.shrBorrowDeadRight hva hda hfa hca)).npromo ∧
    (contractShrGateBlkInv hD hvm hdg hfg hcg hva hda hfa hca hwb hcomp
        hcmb).size
      ≤ (SubtypeVT.invariant (SubtypeT.shrBorrowDeadRight hvm hdg hfg hcg)
          (SubtypeT.shrBorrowDeadRight hva hda hfa hca)).size := by
  have hfp : 0 < hfa.size := by
    cases hfa <;> simp only [ForgettableT.size] <;> omega
  constructor
  · simp only [contractShrGateBlkInv, SubtypeVT.npromo, SubtypeT.npromo,
      ForgettableT.npromo]
    omega
  · simp only [contractShrGateBlkInv, SubtypeVT.size, SubtypeT.size,
      ForgettableT.size]
    omega

/-- ⭐ **The node obligation**: the invariant element's nodes are the forward
    gate's, verbatim, and the backward half contributes none. -/
theorem contractShrGateBlkInv_nodes {a m b : Value}
    {ag aw bw : Option Lifetime} {ta tw sw : Value}
    (hD : D.WellFormed)
    (hvm : m = .shrBorrow ag tw) (hdg : LftDead Γ ag)
    (hfg : ForgettableT D Δ Γ false a) (hcg : Compat D a (.shrBorrow ag tw))
    (hva : a = .shrBorrow aw ta) (hda : LftDead Γ aw)
    (hfa : ForgettableT D Δ Γ false m) (hca : Compat D m (.shrBorrow aw ta))
    (hwb : b = .shrBorrow bw sw) (hcomp : LftEq Γ ag bw)
    (hcmb : Compat D m b) :
    List.Sublist
      (contractShrGateBlkInv hD hvm hdg hfg hcg hva hda hfa hca hwb hcomp
        hcmb).nodes
      (SubtypeVT.invariant (SubtypeT.shrBorrowDeadRight hvm hdg hfg hcg)
          (SubtypeT.shrBorrowDeadRight hva hda hfa hca)).nodes := by
  simp only [contractShrGateBlkInv, SubtypeVT.nodes_invariant,
    SubtypeT.nodes, SubtypeT.skel, ForgettableT.nodes, ForgettableT.skel,
    DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl, DerivSkel.nodes,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  exact (List.Sublist.refl _).trans (List.sublist_append_left _ _)

#print axioms contractShrGateBlkInv
#print axioms contractShrGateBlkInv_measure
#print axioms contractShrGateBlkInv_nodes

end InvContractServe
end BorrowCheck.BC
