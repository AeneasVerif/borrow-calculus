import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RReduce

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RRoute — `laneIntegrate`.

  ⭐⭐⭐ **THE ROUTE VERDICT for `H4RResidue` after `reachable_noStrandedIntro`
  was refuted.**

  `laneBlock23` refuted `reachable_noStrandedIntro` with the witness
  `[mutLoanSame-intro (τ → mutLoan α τ', α dead), bot (mutLoan α τ' → ⊥)]`.
  ⭐ **But its `bot` tail is a FORGET-GATE** (`SubtypeVT.asForgetGate?`'s `bot`
  arm, `ForgetBack.lean:224`), so the witness chain has `AnyGate`, hence
  `GateBlockCov`, hence `GateBlockR` — it lands in the **GATE block (2/3)**, served
  by the gate-arm route (`Hserve`), and **never reaches `viewFires`**.

  ⇒ ⭐⭐ **The refutation does NOT kill `h4R`'s route.**  `viewFires` is invoked (by
  `H4RResidue`) only on **gate-free** chains, where it needs `NoStrandedIntro` on
  *that* chain; the refutation witness is **gated**, so it does not bear on the
  gate-free obligation.  The defect is in the **over-broad domain** of the general
  `reachable_noStrandedIntro` — it is demanded on *all* reachable chains but needed
  only on the gate-free ones that actually reach `viewFires`.  Same class as
  `GateBlockCov`-false-at-contravariant: a globally-demanded, locally-unneeded
  precondition.

  This module lands the domain fact that makes the verdict precise: **every block-4
  (`H4RResidue`) state is gate-free**, so the gated witness is out of its domain.
  ⇒ `h4R` needs only `NoStrandedIntro` **restricted to gate-free chains** — a
  strictly narrower obligation the refutation does not touch, whose own truth is a
  new (open) target.  ⛔ Not a proof that `h4R` closes; a proof that this
  refutation does not close it.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace H4RRoute

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **A gate anywhere in the normalised chain puts the state in `GateBlockR`.**
    (`AnyGate → GateBlockCov`, `Residual.gateBlockCov_of_anyGate`, at every
    polarity.) -/
theorem gateBlockR_of_anyGate (s : AdmittedState D Δ) (h : s.w.1.AnyGate) :
    s.GateBlockR :=
  GenChain.gateBlockCov_of_anyGate s.w.1 h

/-- ⭐⭐ **EVERY block-4 (`H4RResidue`) state is GATE-FREE** — no element of its
    normalised chain is a forget-gate.  Contrapositive of `gateBlockR_of_anyGate`.

    ⇒ the Intro-refutation witness (a `bot`-tailed, hence gated, chain) is **NOT**
    in block 4: it lands in the gate block, is served by the gate-arm route, and
    its failure of `NoStrandedIntro` **never reaches `h4R`'s `viewFires`
    invocation**.  ⇒ `h4R` needs only the gate-free-restricted stranding, which
    this witness does not refute. -/
theorem no_gate_of_not_gateBlockR (s : AdmittedState D Δ) (h : ¬ s.GateBlockR) :
    ¬ s.w.1.AnyGate :=
  fun hg => h (gateBlockR_of_anyGate s hg)

end H4RRoute
end BorrowCheck.BC

/-! ## §2 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.H4RRoute.gateBlockR_of_anyGate
#print axioms BorrowCheck.BC.H4RRoute.no_gate_of_not_gateBlockR
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
