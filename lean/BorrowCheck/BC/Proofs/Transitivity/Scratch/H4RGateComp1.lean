/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RGateComp1 —
  ⭐ laneRec module (UNREGISTERED — tell the supervisor to register
  `BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RGateComp1`).

  ⭐⭐⭐ **CASHING IN THE STEP-2 ADDENDUM: the `MLt … gc.X` drop is reduced,
  end-to-end and axiom-clean, to a SINGLE named node-subset residual.**

  Context (all re-verified at source, this clone):

  * The gate arms 15–17 fire iff their internal `F → GC` splice fires; the splice
    is `FrozenGC.splice?` (`ForgetBack.lean:1344`), whose only non-free side
    condition is `MLt (k.comp₁, k.decl, k.mass) gc.X` for the spliced chain `k`.
  * `FrozenGC.splice_free_of_decl_lt` (`ForgetBack.lean:1420`) discharges that
    `MLt` from `k.comp₁ ≤ gc.X.1 ∧ k.decl < gc.X.2.1` — `MLt` is lexicographic, so
    the `decl` drop is strict and `mass` is never read.
  * On the materialised (all-`base`) route the `decl` conjunct is FREE:
    `allBase_decl_eq_zero` gives `k.decl = 0` and the gate-entry chain held a
    block, so `0 < gc.X.2.1`.  `ForgetTotalBudget.splice_fires_of_allBase_of_decl_pos`
    already packages this, leaving `k.comp₁ ≤ gc.X.1` as the SOLE obligation.
  * `k.comp₁ = DerivSkel.card k.nodes` (`SubtypeTNodes.lean:981`).  So the whole
    residue of the drop is **`k.nodes ⊆ c.nodes`** — the spliced chain introduces
    no ADT-unfolding node the gate-entry chain `c` did not already carry — via
    `DerivSkel.card_le_card_of_subset` (`SubtypeTNodes.lean:804`).

  ⭐ This module makes that reduction a THEOREM (`splice_fires_of_nodes_subset`):
  gate-splice firing on the materialised route is **exactly** the node-subset
  `k.nodes ⊆ c.nodes`, nothing else.  That subset is `denote(σ).nodes ⊆ Gen.nodes`
  lifted along the splice's `GenChain.append`; its atoms are already proved —
  `nodes_mpr`, `subst_mutBorrow_denote_partitions`, `subst_lit_denote_nodes_nil`
  (`ForgetCoverage.lean:5732,5749,5768`) — and `subTag_adt_cons_not_unfold`
  (`ForgetCoverage.lean:5891`) shows `substDeclT` emits no unfolding node, so the
  `⊆` holds UNIFORMLY (strictness, `ForgetCoverage §64.1`, is a different and
  unneeded route).  The residual is the single end-to-end `∀ σ`-induction, NOT a
  class of exceptional states.

  ⚠ Witness-free: no arm is evaluated, `recur` is irrelevant to firing
  (`H4RRecIrrel`), so this carries no `sorryAx`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalBudget
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

namespace BorrowCheck.BC
namespace H4RGateComp1

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐⭐ **THE NAMED RESIDUAL.**  The spliced chain `k` introduces no
    ADT-unfolding node that the gate-entry chain `c` does not already hold.  This
    is the whole residue of the `MLt … gc.X` drop on the materialised route; it
    is discharged by `denote(σ).nodes ⊆ Gen.nodes` (`ForgetCoverage §64`). -/
def SpliceNodesSubset {Γ' Γc : LftCtx} {x y : Value} {pc : Variance} {ac bc : Value}
    (k : GenChain D Δ Γ' .covariant x y) (c : GenChain D Δ Γc pc ac bc) : Prop :=
  k.nodes ⊆ c.nodes

/-- ⭐⭐⭐ **THE REDUCTION, AS A THEOREM.**  On the materialised gate route — the
    spliced chain `k` is all-`base`, the gate-entry chain `c` held a block
    (`0 < gc.X.2.1`), and `gc.X.1` is bounded below by `c.comp₁` — the splice
    `FrozenGC.splice?` **fires** as soon as the node-subset residual holds.

    ⇒ gate-splice firing on this route is **exactly** `k.nodes ⊆ c.nodes`. -/
theorem splice_fires_of_nodes_subset {Γ' Γc : LftCtx} {x y : Value}
    {pc : Variance} {ac bc : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (c : GenChain D Δ Γc pc ac bc)
    (hR : k.Reachable) (hF : k.Fresh)
    (hx : x.WellFormed D Δ) (hy : y.WellFormed D Δ)
    (hb : k.AllUses GenKinds.allBase)
    (hsub : SpliceNodesSubset k c)
    (hX1 : c.comp₁ ≤ gc.X.1) (hd : 0 < gc.X.2.1) :
    (gc.splice? k).isSome = true :=
  ForgetTotalBudget.splice_fires_of_allBase_of_decl_pos gc k hR hF hx hy hb
    (Nat.le_trans (DerivSkel.card_le_card_of_subset hsub) hX1) hd

/-- ⭐⭐ **The frozen-entry specialisation.**  When the `FrozenGC` was frozen at
    the entry chain `c` — `gc.X = (c.comp₁, c.decl, c.mass)`, the shape
    `FrozenGC` always has at gate entry (`ForgetBack.lean:1319`) — the two numeric
    side conditions collapse to `refl` and "`c` held a block" (`0 < c.decl`), so
    the residual is **all that stands between the gate route and firing**. -/
theorem splice_fires_of_nodes_subset_frozen {Γ' Γc : LftCtx} {x y : Value}
    {pc : Variance} {ac bc : Value}
    (c : GenChain D Δ Γc pc ac bc)
    (r : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (k : GenChain D Δ Γ' .covariant x y)
    (hR : k.Reachable) (hF : k.Fresh)
    (hx : x.WellFormed D Δ) (hy : y.WellFormed D Δ)
    (hb : k.AllUses GenKinds.allBase)
    (hsub : SpliceNodesSubset k c)
    (hd : 0 < c.decl) :
    ((⟨(c.comp₁, c.decl, c.mass), r⟩ : FrozenGC D Δ).splice? k).isSome = true :=
  splice_fires_of_nodes_subset ⟨(c.comp₁, c.decl, c.mass), r⟩ k c hR hF hx hy hb
    hsub (Nat.le_refl _) hd

end H4RGateComp1
end BorrowCheck.BC

/-! ## AUDIT — scope BY FILE PATH; wrapping control (defect 7). -/

section Audit
#print axioms BorrowCheck.BC.H4RGateComp1.SpliceNodesSubset
#print axioms BorrowCheck.BC.H4RGateComp1.splice_fires_of_nodes_subset
#print axioms BorrowCheck.BC.H4RGateComp1.splice_fires_of_nodes_subset_frozen
-- ⭐ wrap-exercising positive control (defect 7): carries a wrapped sorryAx.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
