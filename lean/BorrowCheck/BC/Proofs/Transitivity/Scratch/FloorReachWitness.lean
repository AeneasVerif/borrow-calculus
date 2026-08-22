/-
  Scratch.FloorReachWitness — reconciling `fallthrough_reachable_fresh_stamped`
  with `reachable_allUses_noDeclSub_uncond`.

  Additive probe.  Not imported by `BorrowCheck.BC`.  No `sorry`, no `axiom`,
  no `native_decide`.

  Claim under test: the witness chain is `Reachable` AND reaches the
  fall-through, so does it contradict the unreachability of the floor?

  Answer: NO.  The witness's second element is a `Gen.subst`, and
  `NDS.subst = True`.  `AllUses NDS` forbids only `declSub`.  The witness is
  therefore *predicted* by the theorem, not in tension with it — and it is not
  a member of the floor, whose five shapes all carry a `declSub`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace FloorReachWitness

open NoDeclSub

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## 1. `Gen.IsBlock` means `Gen.subst`, and `NDS` permits it. -/

/-- ✅ A block element (`Gen.IsBlock`, i.e. a `Gen.subst`) satisfies `Uses NDS`.
    So the witness's block is exactly what a reachable chain is *allowed* to
    carry. -/
theorem isBlock_uses_NDS {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → Gen.IsBlock g → g.Uses NDS
  | .base _, h => absurd h id
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, _ => trivial
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, h => absurd h id
  | .flip _, h => absurd h id
  | .both _ _, h => absurd h id

/-- ✅ ⚠ **A `declSub` is NOT a `Gen.IsBlock`.**  The two notions are disjoint,
    so the witness's `IsSingleBlock` tail cannot be one of the floor's
    `declSub` elements. -/
theorem declSub_not_isBlock {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
    ¬ Gen.IsBlock (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p)
        T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p) :=
  id

/-- A `Subtype-MutableLoan-Same` head is a `base`, so it too satisfies
    `Uses NDS`. -/
theorem isMutLoanSameBase_uses_NDS {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → Gen.IsMutLoanSameBase g → g.Uses NDS
  | .base _, _ => trivial
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, h => absurd h id
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, h => absurd h id
  | .flip _, h => absurd h id
  | .both _ _, h => absurd h id

/-- A single-block chain satisfies `AllUses NDS`. -/
theorem isSingleBlock_allUses_NDS {p : Variance} {a b : Value} :
    (c : GenChain D Δ Γ p a b) → c.IsSingleBlock → c.AllUses NDS
  | .single g, h => isBlock_uses_NDS g h
  | .cons _ _, h => absurd h id

/-! ## 2. ⚠⚠ The witness shape satisfies `AllUses NDS`. -/

/-- ✅✅ **No tension.**  The exact shape `fallthrough_reachable_fresh_stamped`
    exhibits — an `IsMutLoanSameBase` head consed onto an `IsSingleBlock` tail —
    satisfies `AllUses NDS`.  So `reachable_allUses_noDeclSub_uncond` says
    nothing against it: the theorem forbids `declSub`, and this chain has none.

    The witness and the unreachability theorem are **both true and mutually
    consistent**.  The witness is simply not a member of the floor. -/
theorem witness_shape_allUses_NDS {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (hg : Gen.IsMutLoanSameBase g)
    (t : GenChain D Δ Γ p m b) (ht : t.IsSingleBlock) :
    (GenChain.cons g t).AllUses NDS :=
  ⟨isMutLoanSameBase_uses_NDS g hg, isSingleBlock_allUses_NDS t ht⟩

/-- The contrapositive, stated for the record: the witness shape is **not** of
    the floor's form, because the floor's tail element is a `declSub` and the
    witness's is a `subst`. -/
theorem witness_shape_ne_floor_shape {p : Variance} {m b : Value}
    (t : GenChain D Δ Γ p m b) (ht : t.IsSingleBlock) :
    ¬ ∃ (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
        (αs : List (Option Lifetime)) (τs : List Value)
        (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
        (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
        (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
        (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
        (hwf_p : σ_p.WellFormed D T_d.tyVarCtx)
        (hm : m = σ_c.substDecl T_d αs τs) (hb : b = σ_p.substDecl T_d αs τs),
        t = hm ▸ hb ▸ GenChain.single (Gen.declSub T_d σ_c σ_p Γ_d αs τs
          hD hsub hok har_c har_p hwf_c hwf_p) := by
  rintro ⟨T_d, σ_c, σ_p, Γ_d, αs, τs, hD, hsub, hok, har_c, har_p, hwf_c,
    hwf_p, rfl, rfl, rfl⟩
  exact ht

end FloorReachWitness
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.FloorReachWitness.isBlock_uses_NDS
#print axioms BorrowCheck.BC.FloorReachWitness.declSub_not_isBlock
#print axioms BorrowCheck.BC.FloorReachWitness.isMutLoanSameBase_uses_NDS
#print axioms BorrowCheck.BC.FloorReachWitness.isSingleBlock_allUses_NDS
#print axioms BorrowCheck.BC.FloorReachWitness.witness_shape_allUses_NDS
#print axioms BorrowCheck.BC.FloorReachWitness.witness_shape_ne_floor_shape
#print axioms BorrowCheck.BC.Coverage.fallthrough_reachable_fresh_stamped
#print axioms BorrowCheck.BC.Coverage.introBlockShape_reaches_fallthrough_prop
#print axioms BorrowCheck.BC.Coverage.loanDecl_wf
end Audit
