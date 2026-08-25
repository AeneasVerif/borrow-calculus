/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RRecIrrel —
  ⭐ laneRec module (UNREGISTERED — tell the supervisor to register
  `BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RRecIrrel`).

  ⭐⭐⭐ **THE `rec`-IRRELEVANCE OF ARM FIRING, MACHINE-CHECKED AT ITS SOLE SITE.**

  The endgame's `H4RResidue` conjunct is `CLOSED-MODULO-rec` in the sense of
  `H4RRecFloor.h4RResidueBorrow_iff_recArm`: the residual goal is EXACTLY
  "one of the `rec`-consuming arms 9–19 fires on the chain".  The tempting reading
  — "`AdmittedState` carries `recur` as a FIELD, so in the fall-through we already
  HAVE a `rec`, hence `H4RResidue` is closed OUTRIGHT" — is a **false dilemma**,
  and this module pins down why with a theorem rather than prose.

  ⛔ **`recur` being ambient buys NOTHING toward coverage**, because whether an arm
  *fires* (`.isSome`) is **independent of the value of `rec`**.  Every one of the
  `rec`-consuming arms threads `rec` into the forget-gate machinery as
  `FrozenGC ⟨X, rec⟩`, and the ONLY place `FrozenGC.gcRec` is ever consumed in the
  whole development is the `some`-branch of `FrozenGC.splice?`
  (`ForgetBack.lean:1352`), whose surrounding `dite` guard —
  `MLt (k.comp₁, k.decl, k.mass) gc.X` — mentions only `gc.X = (c.comp₁, c.decl,
  c.mass)` and the chain, never `gc.gcRec`.  `FrozenGC.splice?_isSome` /
  `FrozenGC.splice?_eq_none` (`ForgetBack.lean:1429`, `:1438`) already prove the
  splice fires ⟺ its side-conditions, with `gcRec` nowhere in the guard.

  ⇒ Firing at the splice — hence firing of the whole forget-gate arm — is a
  function of `X` and the chain alone.  The theorems below make that a machine
  statement: `splice?` at a fixed `X` returns the SAME `Option.isSome` (and the
  same `= none`) for ANY two recursors.  So an ambient `recur` supplies the
  ARGUMENT an arm needs but contributes NOTHING to whether it fires; what remains
  open in `H4RResidue` is a genuine, `rec`-value-independent **coverage** fact
  about the chain shape, not the availability of a recursor.

  ⚠ Witness-free: no arm is evaluated, no `ComposeRec.ofFuel` is invoked, so this
  carries no `sorryAx` — it is the honest dual of the `ofFuel` circularity, which
  bites only when one tries to CONSTRUCT a decline witness, never when PROVING a
  ∀-statement whose `recur` is a given field.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

namespace BorrowCheck.BC
namespace H4RRecIrrel

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}

/-- ⭐⭐⭐ **THE SPLICE FIRES INDEPENDENTLY OF THE RECURSOR.**  For a fixed frozen
    triple `X`, `FrozenGC.splice?` returns the same `isSome` for any two recursors
    `r₁ r₂ : ComposeRec D Δ X`.  The `dite` guard of `splice?` never mentions
    `gcRec`, so the choice of recursor cannot change whether the arm fires. -/
theorem splice?_isSome_rec_irrel {x y : Value} (X : Nat × Nat × Nat)
    (r₁ r₂ : ComposeRec D Δ X) (k : GenChain D Δ Γ' .covariant x y) :
    ((⟨X, r₁⟩ : FrozenGC D Δ).splice? k).isSome
      = ((⟨X, r₂⟩ : FrozenGC D Δ).splice? k).isSome := by
  by_cases h : k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ
      ∧ MLt (k.comp₁, k.decl, k.mass) X
  · rw [FrozenGC.splice?_isSome (⟨X, r₁⟩ : FrozenGC D Δ) k h,
        FrozenGC.splice?_isSome (⟨X, r₂⟩ : FrozenGC D Δ) k h]
  · rw [FrozenGC.splice?_eq_none (⟨X, r₁⟩ : FrozenGC D Δ) k h,
        FrozenGC.splice?_eq_none (⟨X, r₂⟩ : FrozenGC D Δ) k h]

/-- ⭐⭐ **…and it declines independently of the recursor too.**  The `= none`
    companion of `splice?_isSome_rec_irrel`, in the form a decline argument uses. -/
theorem splice?_eq_none_rec_irrel {x y : Value} (X : Nat × Nat × Nat)
    (r₁ r₂ : ComposeRec D Δ X) (k : GenChain D Δ Γ' .covariant x y) :
    (⟨X, r₁⟩ : FrozenGC D Δ).splice? k = none
      ↔ (⟨X, r₂⟩ : FrozenGC D Δ).splice? k = none := by
  have hb := splice?_isSome_rec_irrel X r₁ r₂ k
  cases h1 : (⟨X, r₁⟩ : FrozenGC D Δ).splice? k <;>
    cases h2 : (⟨X, r₂⟩ : FrozenGC D Δ).splice? k <;> simp_all

end H4RRecIrrel
end BorrowCheck.BC

/-! ## AUDIT — scope BY FILE PATH; wrapping control (defect 7). -/

section Audit
#print axioms BorrowCheck.BC.H4RRecIrrel.splice?_isSome_rec_irrel
#print axioms BorrowCheck.BC.H4RRecIrrel.splice?_eq_none_rec_irrel
-- ⭐ wrap-exercising positive control (defect 7): carries a wrapped sorryAx.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
