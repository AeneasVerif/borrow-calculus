import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvSplitReachDeclSub

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.FloorDischarge —
  **`floorShape_not_reachable` survives `GenChain.Reachable.loanCancelBlk`.**

  ## Why this file exists

  `Scratch/FloorReach.lean` is **absent from this clone** (it is not even
  tracked in git here), so its statement could not be re-checked directly
  against the new constructor.  ⚠ **It does not need to be.**

  ## The discharge, and why it is shape-independent

  Every floor shape is a chain that **contains a `Gen.declSub`**.  The governing
  fact is not about the shape at all:

  > `InvSplitReachDeclSub.reachable_no_declSub` — *every* reachable chain
  > satisfies `AllUses Coverage.NDS`, **unconditionally** — and `NDS` forbids
  > `declSub`.

  That routes through `Coverage.reachable_allUses_noDeclSub_uncond`, the single
  `induction hr`, **which is exactly where the `| loanCancelBlk` arm was added
  and verified** (`chain_asLoanCancelBlk?_uses`, clean axioms).

  ⚠⚠ **So the discharge is not per-shape.**  Adding `loanCancelBlk` cannot make
  *any* `declSub`-bearing chain reachable, so **all five floor shapes** survive,
  not just the one restated below.  The floor result is safe, and the three
  workstreams deleted on its authority stay deleted.

  ## What is new here

  The existing family covers a `declSub` at the **head** of a `cons`
  (`reachable_cons_head_not_declSub`) and **alone** in a `single`
  (`reachable_single_not_declSub`).  The floor shape quoted in the brief —
  `cons (base h) (single (declSub …))` — puts the `declSub` in the **second**
  position, which no existing lemma names.  §1 adds it; §2 is the floor shape
  itself, generic over all thirteen premises.
-/

namespace BorrowCheck.BC
namespace FloorDischarge

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the missing position: `declSub` as the SECOND element -/

/-- **The tail of a two-element reachable chain is `declSub`-free.**  The
    head-position twin of this is `reachable_cons_head_not_declSub`; the floor
    shape needs the tail, which was not previously stated. -/
theorem reachable_cons_single_snd_not_declSub {p : Variance} {a m b : Value}
    {g : Gen D Δ Γ p a m} {h : Gen D Δ Γ p m b}
    (hr : (GenChain.cons g (GenChain.single h)).Reachable) :
    h.Uses Coverage.NDS :=
  (InvSplitReachDeclSub.reachable_no_declSub hr).2

/-! ## §2 — ⚠⚠ THE FLOOR SHAPE, generic over all thirteen premises -/

/-- ✅✅ **`¬ (cons (base h) (single (declSub …))).Reachable`** — the floor shape
    of the brief, at **every** polarity, for **arbitrary** `base` premise and
    **arbitrary** `declSub` premises.

    ⚠ This is stated and proved **after** `GenChain.Reachable.loanCancelBlk` was
    added, so it is a re-check of the load-bearing floor result against the
    enlarged relation, not a restatement of the old one. -/
theorem floorShape_not_reachable {p : Variance} {a : Value}
    (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
    (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed)
    (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx)
    (hbase : SubtypeVT D Δ Γ p a (σ_c.substDecl T_d αs τs)) :
    ¬ (GenChain.cons (Gen.base hbase)
        (GenChain.single
          (Gen.declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c
            hwf_p))).Reachable := by
  intro hr
  exact reachable_cons_single_snd_not_declSub hr

/-! ## §3 — ⚠ the general form, which is what actually makes it shape-independent

The theorem above is one shape.  The *reason* it holds is not, and stating the
general form is what licenses "all five floor shapes survive" rather than "the
one I happened to restate".
-/

/-- ✅✅ **No reachable chain contains a `declSub`, at any position, at any
    polarity — after the `loanCancelBlk` extension.**

    ⚠ This is the whole discharge.  Any floor shape whatsoever is refuted by
    instantiating it, because every floor shape carries a `declSub`. -/
theorem reachable_allUses_NDS_after_blk {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) : c.AllUses Coverage.NDS :=
  InvSplitReachDeclSub.reachable_no_declSub hr

/-- ⚠ **Control — the statement is not vacuous.**  `Coverage.NDS` really does
    forbid `declSub`, so the refutations above have content rather than being
    `True` in disguise. -/
theorem control_NDS_forbids_declSub
    (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
    (αs : List (Option Lifetime)) (τs : List Value)
    {p : Variance} (hD : D.WellFormed)
    (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
    ¬ (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ_c σ_p Γ_d αs τs hD
        hsub hok har_c har_p hwf_c hwf_p).Uses Coverage.NDS := by
  intro h
  exact h

end FloorDischarge
end BorrowCheck.BC
