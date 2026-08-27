import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1RowBStrand
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1RowBCore
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanSrcDisposition
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBridge2

/-! # ⛔⛔ The `composeMutLoanRight` re-routing does **NOT** generalise to row B

`Block1RowBStrand` §11 showed that `composeMutLoanRight`'s chain view fires on
`Block1RowBStrand.StrandChain`.  The natural conclusion — *"row B's states are
served by `composeMutLoanRight`, so the stranded route can be replaced"* — is
**false**, and this module records why, from row B's **own** domain rather than
from the witness.

⭐ Row B's domain contains a **second, structurally different family**, and this
lane has had a witness for it since Addendum 7: `Block1RowBCore.RowBChain`
(`[subst@mutLoan, mutLoanDeadLeft]`).  It is covariant, gate-free, and its head
is **not** a loan introduction — so it satisfies exactly the hypotheses row B's
consumer supplies — and `Block1RowBCore.RowBChain_no_mutLoanRight` (already
proved in this tree) says `GenChain.asMutLoanRight?` **declines** on it.

⇒ ⛔ **Row B's domain is not served by one arm.**
-/

namespace BorrowCheck.BC
namespace Block1RowBReroute

/-- ⛔⛔ **The two row-B families disagree about `composeMutLoanRight`.**

Both chains are covariant, gate-free and non-introduction-headed — i.e. both are
inside row B's domain as its consumer supplies it — yet the arm's chain view
fires on one and declines on the other.

⇒ **no single arm serves row B**, and the re-routing must name at least two. -/
theorem rowB_domain_splits_on_mutLoanRight :
    -- the `StrandChain` family: the arm's view FIRES
    (¬ Block1RowBStrand.StrandChain.HeadIsLoanIntroP ∧
      ¬ Block1RowBStrand.StrandChain.AnyGate ∧
      (GenChain.asMutLoanRight? Block1RowBStrand.StrandChain).isSome = true) ∧
    -- the `RowBChain` family: the same view DECLINES
    (¬ Block1RowBCore.RowBChain.HeadIsLoanIntroP ∧
      ¬ Block1RowBCore.RowBChain.AnyGate ∧
      GenChain.asMutLoanRight? Block1RowBCore.RowBChain = none) :=
  ⟨⟨Block1RowBStrand.StrandChain_not_headIntro,
     Block1RowBStrand.StrandChain_gateFree,
     Block1RowBStrand.StrandChain_asMutLoanRight⟩,
   ⟨Block1RowBCore.RowBChain_not_headIntro,
     Block1RowBCore.RowBChain_gateFree,
     Block1RowBCore.RowBChain_no_mutLoanRight⟩⟩

end Block1RowBReroute
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1RowBReroute.rowB_domain_splits_on_mutLoanRight
end Audit

namespace BorrowCheck.BC
namespace Block1RowBReroute

open Block1HloanClose

/-! ## ⭐⭐ …and the OTHER family refutes the `Elim` condition -/

theorem asShrLoanDeadLeftFirst_eq_none_of_castParts {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asShrLoanDeadLeftFirst? = none) :
    (Gen.castParts hx hy g).1.asShrLoanDeadLeftFirst? = none := by
  subst hx; subst hy; exact h

theorem isFlip_castParts {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    Gen.IsFlip (Gen.castParts hx hy g).1 = Gen.IsFlip g := by
  subst hx; subst hy; rfl

theorem ReachDeadElem_isElim : Gen.IsElim ReachDeadElem :=
  Or.inl (by
    simp [ReachDeadElem, Gen.asMutLoanDeadLeftFirst?,
      SubtypeVT.descMutLoanDeadLeft?, ReachDeadDeriv])

theorem ReachConcreteBlock_not_isElim : ¬ Gen.IsElim ReachConcreteBlock := by
  have h1 : ReachConcreteBlock.asMutLoanDeadLeftFirst? = none :=
    asMutLoanDeadLeftFirst_eq_none_of_castParts _ _ _ rfl
  have h2 : ReachConcreteBlock.asShrLoanDeadLeftFirst? = none :=
    asShrLoanDeadLeftFirst_eq_none_of_castParts _ _ _ rfl
  rintro (h | h)
  case inl => rw [h1] at h; exact Bool.noConfusion h
  case inr => rw [h2] at h; exact Bool.noConfusion h

theorem ReachConcreteBlock_not_isFlip : ¬ Gen.IsFlip ReachConcreteBlock := by
  unfold ReachConcreteBlock
  rw [isFlip_castParts]
  exact id

theorem not_RowBChain_headMoves :
    ¬ GenChain.headMoves ReachConcreteBlock (GenChain.single ReachDeadElem) := by
  simp only [GenChain.headMoves, Gen.PairMovesBlk,
    ReachBlockDead_pairStep_none,
    ReachBlockDead_pairContractBlk_none, Option.isSome_none,
    Bool.false_eq_true, or_self, not_false_eq_true]

/-- ⛔⛔ **`RowBChain` STRANDS ITS ELIMINATION.**  The elimination's left
neighbour is a `subst` block: not an elimination, no local step, and
`endElimFires` needs a **flip** there. -/
theorem RowBChain_not_noStrandedElim :
    ¬ Block1RowBCore.RowBChain.NoStrandedElim := by
  intro h
  rcases h with ⟨himp, -⟩
  rcases himp ReachDeadElem_isElim with h | h | h
  case inl => exact ReachConcreteBlock_not_isElim h
  case inr.inl => exact not_RowBChain_headMoves h
  case inr.inr => exact ReachConcreteBlock_not_isFlip h.1

end Block1RowBReroute
end BorrowCheck.BC

namespace BorrowCheck.BC
namespace Block1RowBReroute

open Block1HloanClose

/-- ⛔⛔⛔ **`QuantRemeasureStranded.HseCell` at `.covariant` is REFUTED TOO.**

`Block1RowBCore.RowBChain` is `Normal`, `NoRefl` and `FlipFree` — exactly
`QuantRemeasureStranded.noStrandedElim_of_cell`'s domain — and it strands its
elimination.

⚠ **The covariant instance only**, as with `HsiCell`: the cell is indexed by `p`
and per-polarity instances are different propositions.  I assert nothing about
`.contravariant` or `.invariant`.

⚠ And note which witness does it: **`StrandChain` does NOT** — its `Elim`
conjuncts are vacuous.  It takes the *other* row-B family. -/
theorem not_HseCell_covariant :
    ¬ QuantRemeasureStranded.HseCell ReachD ReachΔ ReachΓ .covariant := by
  intro H
  exact RowBChain_not_noStrandedElim
    (QuantRemeasureStranded.noStrandedElim_of_cell H Block1RowBCore.RowBChain
      Block1RowBCore.RowBChain_normal Block1RowBCore.RowBChain_noRefl
      Block1RowBCore.RowBChain_flipFree)

/-- ⭐⭐ **BOTH stranded cells are refuted at covariant**, by two different
witnesses from row B's own domain. -/
theorem both_cells_refuted_covariant :
    ¬ QuantRemeasureStranded.HsiCell ReachD ReachΔ ReachΓ .covariant ∧
      ¬ QuantRemeasureStranded.HseCell ReachD ReachΔ ReachΓ .covariant :=
  ⟨Block1RowBStrand.not_HsiCell_covariant, not_HseCell_covariant⟩

end Block1RowBReroute
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1RowBCore.RowBChain_normal
#print axioms BorrowCheck.BC.Block1RowBCore.RowBChain_noRefl
#print axioms BorrowCheck.BC.Block1RowBCore.RowBChain_flipFree
#print axioms BorrowCheck.BC.QuantRemeasureStranded.noStrandedElim_of_cell
#print axioms BorrowCheck.BC.Block1RowBReroute.RowBChain_not_noStrandedElim
#print axioms BorrowCheck.BC.Block1RowBReroute.not_HseCell_covariant
#print axioms BorrowCheck.BC.Block1RowBReroute.both_cells_refuted_covariant
end Audit

namespace BorrowCheck.BC
namespace Block1RowBReroute

open Block1HloanClose

/-! ## ⭐⭐ laneFR2's missing predicate, discharged in live

`GenChain.HeadIsLoanIntroP` is declared in `Block1HloanClose`
(`Scratch/Block1HloanClose.lean`) and does **not** resolve in `-w5`, so laneFR2
left it out of `chainW2`'s domain check rather than asserting it.  ⭐ Both
`GateBridge2.LaneGate.chainW2` and its supporting facts **do** resolve in live,
so the predicate can be evaluated here directly — no import across trees, and
nothing of laneFR2's re-proved. -/

/-- ⛔ **`chainW2`'s head is NOT a loan introduction.**

Its head `GateBridge2.LaneGate.genW` is a `base` over `SubtypeT.consAdt`, and all
three head readers — `asMutLoanSameLast?`, `asShrLoanRightLast?`,
`asMutLoanRightLast?` — descend through `SubtypeVT.descMutLoanSame?` /
`.descShrLoanRight?` / `.descMutLoanRight?`, which match `mutLoanSame`,
`shrLoanRight` and `mutLoanRight` respectively.  A `consAdt` is none of the three.

⚠ Checked by reduction, **not** by reading the constructor name — a read that
stopped at one arm cost this lane a false obstruction two rounds ago. -/
theorem chainW2_not_headIsLoanIntroP {Δ : TyVarCtx} {Γ : LftCtx} :
    ¬ (GateBridge2.LaneGate.chainW2 (Δ := Δ) (Γ := Γ)).HeadIsLoanIntroP := by
  have h1 : (GateBridge2.LaneGate.genW (Δ := Δ) (Γ := Γ)).asMutLoanSameLast?
      = none := rfl
  have h2 : (GateBridge2.LaneGate.genW (Δ := Δ) (Γ := Γ)).asShrLoanRightLast?
      = none := rfl
  have h3 : (GateBridge2.LaneGate.genW (Δ := Δ) (Γ := Γ)).asMutLoanRightLast?
      = none := rfl
  rintro ((h | h) | h)
  case inl.inl => rw [h1] at h; exact Bool.noConfusion h
  case inl.inr => rw [h2] at h; exact Bool.noConfusion h
  case inr => rw [h3] at h; exact Bool.noConfusion h

/-! ## ⭐⭐ Does row B's consumer supply `NoUnfold`?  — **no**, at chain level

`NoUnfold` (laneFR2's, `-w5`) is the condition `c.nodes = []`; it is *not* a
`Reachable` refinement and is carried separately.  ⚠ `SubtypeTNodes` tags
`consAdt` as an unfold, so `chainW2` violates it while
`Block1RowBStrand.StrandChain_nodes` satisfies it — laneFR2's separation is real.

The question the supervisor set is whether row B's **consumer** hands `NoUnfold`
over.  Below is the chain-level half, machine-checked; the state-level half is a
structural read recorded in the report (⚠ `AdmittedState` cannot be refuted
directly because its `recur : ComposeRec` field is circular). -/

/-- Row B's chain-level domain, exactly the conjuncts its consumer supplies. -/
def RowBChainDomainSuppliesNoUnfold : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Fresh → c.Normal → c.NoRefl → c.FlipFree →
    ¬ c.AnyGate → ¬ c.HeadIsLoanIntroP → c.nodes = []

/-- ⛔ **Row B's domain does NOT entail `NoUnfold`.**

⚠ Stated with laneFR2's two `-w5` facts as **hypotheses**, so nothing of
laneFR2's is re-proved here: `hga` is its `LaneFRRowB.chainW2_not_anyGate` and
`hnu` its `chainW2_not_noUnfold`.  Everything else — `Reachable`, `Fresh`,
`Normal`, `NoRefl`, `FlipFree` — is already published in live's `GateBridge2`,
and the missing conjunct `¬ HeadIsLoanIntroP` is discharged above.

⇒ adopting `NoUnfold` into row B would be **strictly extra**, not something the
consumer already provides. -/
theorem not_rowBChainDomainSuppliesNoUnfold {Δ : TyVarCtx} {Γ : LftCtx}
    (hga : ¬ (GateBridge2.LaneGate.chainW2 (Δ := Δ) (Γ := Γ)).AnyGate)
    (hnu : (GateBridge2.LaneGate.chainW2 (Δ := Δ) (Γ := Γ)).nodes ≠ []) :
    ¬ RowBChainDomainSuppliesNoUnfold := by
  intro h
  exact hnu (h _ GateBridge2.LaneGate.chainW2_reachable
    GateBridge2.LaneGate.chainW2_fresh GateBridge2.LaneGate.chainW2_normal
    GateBridge2.LaneGate.chainW2_noRefl GateBridge2.LaneGate.chainW2_flipFree
    hga chainW2_not_headIsLoanIntroP)

end Block1RowBReroute
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1RowBReroute.chainW2_not_headIsLoanIntroP
#print axioms BorrowCheck.BC.Block1RowBReroute.not_rowBChainDomainSuppliesNoUnfold
end Audit

namespace BorrowCheck.BC
namespace Block1RowBReroute

open Block1HloanClose

/-! ## ⭐⭐⭐ §4 — ROW B AS A `NoUnfold` DICHOTOMY

Every route to row B tried so far is closed (`globalCoverageA`'s stranded clause,
the `composeMutLoanRight` re-routing, tightening `Reachable`, `recur`).  What is
left is a **case split on `NoUnfold`** — a genuine dichotomy on the normalised
chain, not a condition anyone must supply:

* chains **with** an unfold node are the domain where `composeMutLoanRight`'s
  walk is known to decline (laneFR2's `chainW2`), and where the **scanning** arm
  `composeLoanCancel` is the candidate;
* chains **without** one are the domain of `composeMutLoanRight`.

⚠ **Both halves are parameters, and both are honest.** The `NoUnfold` half is
*not* established either — `composeMutLoanRight` needs **view *and* walk**, and
the walk is only known to decline on a chain that **fails** `NoUnfold`, so
nothing carries over.  Neither half is assumed to follow from the other.

⛔ **Neither witness appears below.** The split is on `NoUnfold` itself; nothing
here mentions `chainW2` or `StrandChain`. -/

/-- `NoUnfold` on a chain: it contributes no ADT-unfold node.

⚠ Declared locally rather than imported: laneFR2's `NoUnfold` lives in `-w5` and
is not in live.  ⚠ Note `SubtypeTNodes` tags `consAdt` (and `adtStruct`) as
unfolds, so this is a real restriction, not a vacuous one. -/
def RowBNoUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (c : GenChain D Δ Γ p a b) : Prop :=
  c.nodes = []

/-- ⭐ **Half 1** — on row B's states whose normalisation has **no** unfold node,
`composeMutLoanRight` (module `Transitivity.SubtypeTCompose`; predecessor
`composeShrLoanDeadLeft`, successor `composeMutLoanRightContra`) fires.

⚠ Stated at the **arm**, so a producer must supply both the view and the walk;
`AndRecWall.composeMutLoanRight_isSome_of_view_of_walk` is the intended route. -/
def CovariantNoUnfoldMutLoanRight : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    s.p = .covariant → ¬ s.w.1.HeadIsLoanIntroP →
    RowBNoUnfold s.w.1 →
    (composeMutLoanRight s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true

/-- ⭐ **Half 2** — on row B's states whose normalisation **has** an unfold node,
`composeLoanCancel`'s **chain view** fires.  (Module `Transitivity.SubtypeTCompose`;
predecessor `composeMutLoanRightInv`, successor: the cascade's `sorry`.)

⭐ Stated at the *view* rather than at the arm because `composeLoanCancel` is the
**scanning** arm and `Block1HloanRepaired.coveredPlusGBL_of_cancel` already turns
the bare view into coverage with **no walk obligation** — so this is exactly the
proposition laneDemand is testing in `-w3`, and a YES discharges it verbatim. -/
def CovariantUnfoldLoanCancel : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    s.p = .covariant → ¬ s.w.1.HeadIsLoanIntroP →
    ¬ RowBNoUnfold s.w.1 →
    (GenChain.asLoanCancelBlk? s.w.1).isSome = true

/-- ⭐⭐⭐ **ROW B FROM THE `NoUnfold` DICHOTOMY** — two leaves, both consumed.

Supersedes the five-leaf `Block1RowBFromGlobal.rowB_of_leaves` route, whose
`CovariantNonIntroNoStranded` leaf is refuted at covariant
(`Block1RowBStrand.not_HsiCell_covariant`, `not_HseCell_covariant`). -/
theorem rowB_of_noUnfold_dichotomy
    (H1 : CovariantNoUnfoldMutLoanRight) (H2 : CovariantUnfoldLoanCancel) :
    Block1HclassRows.CovariantNonIntroCovered := by
  intro D Δ s hbv hgb hp hhead
  by_cases hnu : RowBNoUnfold s.w.1
  · exact Block1CoveredPlus.coveredPlusGBL_of_covered s
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl (H1 s hbv hgb hp hhead hnu))
  · exact Block1HloanRepaired.coveredPlusGBL_of_cancel s
      (H2 s hbv hgb hp hhead hnu)

end Block1RowBReroute
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1RowBReroute.rowB_of_noUnfold_dichotomy
end Audit
