import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateFreeSucc

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ElimStrand — `laneIntegrate`.

  ⭐⭐⭐ **THE ELIM VERDICT: the Intro mirror does NOT hold — gate-freeness does
  NOT restore the `NoStrandedElim` route.**

  The two escapes are **not** symmetric (`ForgetBack`/`GlobalCoverage`, verified):
  * `GenChain.endReadFires` (Intro escape) keys on **`Gen.IsBlock`** — a `subst`
    block at the tail rescues a stranded intro (`GlobalCoverage.lean:788`);
  * `GenChain.endElimFires` (Elim escape) keys on **`Gen.IsFlip`** — only a `flip`
    to the LEFT rescues a stranded elim (`GlobalCoverage.lean:820`).

  ⭐ Intro's refutation used `bot` (a forget-gate) as the blocking successor;
  gate-freeness deletes it (`GateFreeSucc`), and every OTHER Intro blocker that
  strands is a `subst`, which `endReadFires` **rescues**.  ⇒ gate-free Intro is
  restored.

  ⛔ **Elim is different.**  `Gen.IsElim` = `mutLoanDeadLeft`/`shrLoanDeadLeft`
  (`GlobalCoverage.lean:715`) — **neither is a forget-gate**, so gate-freeness
  deletes **zero** elim successors.  And the dangerous blocker for an elim is a
  **raw `subst`** (`IsBlock`, gate-free — `asForgetGate? subst = none`), which
  `endElimFires` does **NOT** rescue (it needs `IsFlip`, and `subst` is not a
  `flip`).  ⇒ **`[subst-raw, mutLoanDeadLeft-elim]` is a GATE-FREE candidate
  counterexample to `NoStrandedElim`** that gate-freeness cannot delete.

  ⭐⭐ **HEADLINE-LEVEL**: `H4RResidue`'s route is NOT fully restored — the Elim
  half has a gate-free vulnerability the Intro half did not, because the escape
  keys on `IsFlip` not `IsBlock`.  ⛔ Whether the candidate is reachable and
  non-moving is `laneBlock23`'s move analysis; but gate-freeness — the lever that
  saved Intro — **does not bite here**.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace ElimStrand

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §1 — THE ELIM ESCAPE NEEDS A FLIP (the structural obstruction) -/

/-- ⭐ **`endElimFires` at a length-2 chain is exactly `IsFlip g ∧ IsElim h`.** -/
theorem endElimFires_cons_single_iff {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) :
    (GenChain.cons g (GenChain.single h)).endElimFires ↔
      (Gen.IsFlip g ∧ Gen.IsElim h) := Iff.rfl

/-- ⭐⭐ **The Elim escape CANNOT fire without a flip on the left.**  So a stranded
    elim whose left neighbour is not a `flip` is **not** rescued by `endElimFires`
    — whatever else the left neighbour is. -/
theorem not_endElimFires_cons_single_of_not_isFlip {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hnf : ¬ Gen.IsFlip g) :
    ¬ (GenChain.cons g (GenChain.single h)).endElimFires :=
  fun hf => hnf hf.1

/-! ## §2 — A gate-free NON-FLIP LEFT IS NOT RESCUED (why gate-freeness is powerless)

A `subst` blocker is gate-free (`asForgetGate? subst = none`, `ForgetBack.lean:256`) and
is `IsBlock` but **not** `IsFlip` — so `endElimFires` cannot use it, and gate-freeness
cannot delete it.  These two facts make gate-freeness powerless against the Elim
vulnerability, unlike the Intro case where a `subst` tail *is* rescued by `endReadFires`. -/

/-- ⭐⭐ **THE OBSTRUCTION, packaged.**  For a stranded elim `[g, h]` (`IsElim h`)
    whose left `g` is gate-free but **not** a flip: `endElimFires` cannot rescue it
    (`§1`), and gate-freeness cannot delete `g`.  ⇒ this shape is a genuine
    gate-free `NoStrandedElim` failure candidate.  ⛔ `subst` is exactly such a `g`
    (gate-free, `IsBlock` not `IsFlip`) — unlike the Intro case, where a `subst`
    tail *is* rescued by `endReadFires`. -/
theorem gateFree_nonFlip_left_not_rescued {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hgf : g.asForgetGate? = none) (hnf : ¬ Gen.IsFlip g) :
    g.asForgetGate? = none ∧ ¬ (GenChain.cons g (GenChain.single h)).endElimFires :=
  ⟨hgf, not_endElimFires_cons_single_of_not_isFlip g h hnf⟩

end ElimStrand
end BorrowCheck.BC

/-! ## §3 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.ElimStrand.endElimFires_cons_single_iff
#print axioms BorrowCheck.BC.ElimStrand.not_endElimFires_cons_single_of_not_isFlip
#print axioms BorrowCheck.BC.ElimStrand.gateFree_nonFlip_left_not_rescued
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
