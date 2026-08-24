import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RRoute

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GateFreeSucc — `laneIntegrate`.

  ⭐⭐ The domain-restriction lemmas `laneBlock23` needs to finish the gate-free
  `NoStrandedIntro` sweep — the sole remaining route for `H4RResidue`.

  ⭐ **`asForgetGate?` fires EXACTLY on `{bot, mutBorrowDeadRight, shrBorrowDeadRight}`**
  (covariant; `SubtypeVT.asForgetGate?`, `ForgetBack.lean:222-244`, `_ => none`).
  So on a **gate-free** chain (`¬ AnyGate`, which every block-4 state is by
  `H4RRoute.no_gate_of_not_gateBlockR`), **no element is one of those three**.  Of
  `laneBlock23`'s **9** `mutLoanSame`-intro successors
  (`refl, mutLoan, bot, mutBorrowDeadRight, shrBorrowDeadRight, mutLoanDeadLeft,
  mutLoanRight, mutLoanSame, shrLoanRight`), gate-freeness deletes exactly the
  **3 gate ones — `bot`, `mutBorrowDeadRight`, `shrBorrowDeadRight` — including the
  `bot` that produced the refutation.**  ⇒ the known counterexample does not
  survive the gate-free restriction.

  These lemmas hand `laneBlock23` the deletion as `h.asForgetGate? = none` on the
  successor, so their per-rule case split discharges the three gate cases by
  contradiction.  ⛔ I do **not** duplicate their move sweep on the remaining six.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace GateFreeSucc

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- ⭐ **Gate-free `cons` ⇒ its head is not a forget-gate.** -/
theorem not_anyGate_cons_head {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : ¬ (GenChain.cons g t).AnyGate) :
    g.asForgetGate? = none := by
  cases hg : g.asForgetGate? with
  | none => rfl
  | some v => exact absurd (Or.inl (by rw [hg]; rfl)) h

/-- ⭐ **Gate-free `cons` ⇒ its tail is gate-free.** -/
theorem not_anyGate_cons_tail {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : ¬ (GenChain.cons g t).AnyGate) :
    ¬ t.AnyGate :=
  fun ht => h (Or.inr ht)

/-- ⭐⭐ **THE SUCCESSOR IS NOT A FORGET-GATE.**  On a gate-free chain
    `cons g (cons h t)`, the second element `h` has `asForgetGate? = none` — so it
    is **not** `bot`/`mutBorrowDeadRight`/`shrBorrowDeadRight`.  This is what
    `laneBlock23` consumes to delete the three gate successors of the
    `mutLoanSame`-intro branch (including the refutation's `bot`) by contradiction. -/
theorem successor_asForgetGate_none {a m n b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m n) (t : GenChain D Δ Γ p n b)
    (hng : ¬ (GenChain.cons g (GenChain.cons h t)).AnyGate) :
    h.asForgetGate? = none :=
  not_anyGate_cons_head h t (not_anyGate_cons_tail g (GenChain.cons h t) hng)

/-- ⭐⭐ **AT THE STATE LEVEL, for `laneBlock23`.**  Every block-4 (`H4RResidue`)
    admitted state has a gate-free normalised chain
    (`H4RRoute.no_gate_of_not_gateBlockR`), so its successor deletion applies:
    packaged as the gate-freeness of `s.w.1` itself. -/
theorem block4_w1_not_anyGate {Δ' : TyVarCtx} (s : AdmittedState D Δ')
    (h : ¬ s.GateBlockR) : ¬ s.w.1.AnyGate :=
  H4RRoute.no_gate_of_not_gateBlockR s h

end GateFreeSucc
end BorrowCheck.BC

/-! ## §2 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.GateFreeSucc.not_anyGate_cons_head
#print axioms BorrowCheck.BC.GateFreeSucc.not_anyGate_cons_tail
#print axioms BorrowCheck.BC.GateFreeSucc.successor_asForgetGate_none
#print axioms BorrowCheck.BC.GateFreeSucc.block4_w1_not_anyGate
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
