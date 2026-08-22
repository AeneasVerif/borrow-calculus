/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvSplitReachDeclSub —
  **a scratch check, not part of the construction.**

  The covariant-residue refutation reports that every surviving covariant class
  is a **`declSub` at a block head** — e.g. `[base[MutLoan], declSub[MutL,MutL]]`
  — and that `declSub` cannot be admitted there.

  ⚠ But `composeFuel` only ever runs on **`Reachable`** chains, and
  `Coverage.reachable_allUses_noDeclSub_uncond` says every reachable chain is
  `declSub`-free — **unconditionally**, its `RemainingDescents` hypothesis being
  an *empty* structure discharged by `⟨⟩`.

  This module checks that claim to the letter: the structure really is empty, the
  theorem really is unconditional, `Coverage.NDS` really forbids `declSub`, and the whole
  thing really is axiom-clean.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`**,
  **no `axiom`** and **no `native_decide`**.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Coverage
import BorrowCheck.BC.Proofs.Transitivity.InvSplit

namespace BorrowCheck.BC
namespace InvSplitReachDeclSub

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ✅ **`RemainingDescents` is empty** — inhabited by `⟨⟩`, with no fields, so it
    imposes no obligation at all. -/
example : Coverage.RemainingDescents D Δ := ⟨⟩

/-- ✅ **`Coverage.NDS` forbids `declSub`.** -/
example : (Coverage.NDS.declSub : Prop) = False := rfl

/-- ✅ **…and permits `flip`** — which is what lets the split's `flip(subst)`
    elements keep the invariant. -/
example : (Coverage.NDS.flip : Prop) = True := rfl

/-- ✅✅ **Every reachable chain is `declSub`-free, unconditionally.**  Restated
    here with no hypothesis beyond `Reachable`, to make the shape unmistakable. -/
theorem reachable_no_declSub {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) : c.AllUses Coverage.NDS :=
  Coverage.reachable_allUses_noDeclSub_uncond hr

/-- A single-element reachable chain therefore cannot be a `declSub`. -/
theorem reachable_single_not_declSub {p : Variance} {a b : Value}
    {g : Gen D Δ Γ p a b} (hr : (GenChain.single g).Reachable) :
    g.Uses Coverage.NDS := reachable_no_declSub hr

/-- …and neither can any element of a longer one: the head. -/
theorem reachable_cons_head_not_declSub {p : Variance} {a m b : Value}
    {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (hr : (GenChain.cons g t).Reachable) : g.Uses Coverage.NDS :=
  (reachable_no_declSub hr).1

/-- ⚠ **The consequence for the refutation.**  A chain whose head is a
    `Gen.declSub` is **not reachable** — so `[base[…], declSub[…]]` and every
    other `declSub`-headed class is outside the domain `composeFuel` is ever
    applied to. -/
theorem declSub_head_not_reachable {p : Variance} {b : Value}
    (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
    (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed)
    (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx)
    (t : GenChain D Δ Γ p (σ_p.substDecl T_d αs τs) b) :
    ¬ (GenChain.cons
        (Gen.declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p)
        t).Reachable := by
  intro hr
  exact reachable_cons_head_not_declSub hr

/-- …and the same for a `declSub` **alone**. -/
theorem declSub_single_not_reachable {p : Variance}
    (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
    (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed)
    (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
    ¬ (GenChain.single
        (Gen.declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p)
      : GenChain D Δ Γ p _ _).Reachable := by
  intro hr
  exact reachable_single_not_declSub hr

/-! ## The combination — the answer to "does the split add to the survivors?"

The surviving covariant classes are `declSub`-headed.  The split preserves
`AllUses NDS` (`InvSplit.covHalfS_noDeclSub`, `InvSplit.reverse_noDeclSub`), and
every reachable chain satisfies it.  **So the split cannot produce a
`declSub`-headed covariant chain from a reachable input.** -/

/-- ✅✅ **Splitting a REACHABLE invariant chain yields `declSub`-free covariant
    chains** — block-carrying or not. -/
theorem split_of_reachable_is_declSub_free {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) (hr : c.Reachable) :
    (InvSplit.GenChain.covHalfS c).AllUses Coverage.NDS ∧
      (InvSplit.GenChain.conHalfS c).AllUses Coverage.NDS :=
  InvSplit.covHalfS_noDeclSub c (Coverage.reachable_allUses_noDeclSub_uncond hr)

/-- ✅ …and reversing a reachable chain likewise. -/
theorem reverse_of_reachable_is_declSub_free {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) :
    c.reverse.AllUses Coverage.NDS :=
  InvSplit.reverse_noDeclSub c (Coverage.reachable_allUses_noDeclSub_uncond hr)

section Audit
#print axioms BorrowCheck.BC.Coverage.reachable_allUses_noDeclSub
#print axioms BorrowCheck.BC.Coverage.reachable_allUses_noDeclSub_uncond
#print axioms BorrowCheck.BC.InvSplitReachDeclSub.reachable_no_declSub
#print axioms BorrowCheck.BC.InvSplitReachDeclSub.declSub_head_not_reachable
#print axioms BorrowCheck.BC.InvSplitReachDeclSub.declSub_single_not_reachable
#print axioms BorrowCheck.BC.InvSplitReachDeclSub.split_of_reachable_is_declSub_free
#print axioms BorrowCheck.BC.InvSplitReachDeclSub.reverse_of_reachable_is_declSub_free
end Audit

end InvSplitReachDeclSub
end BorrowCheck.BC
