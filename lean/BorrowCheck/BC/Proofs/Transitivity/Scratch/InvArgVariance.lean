/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvArgVariance —
  **a control on `Scratch/BotReach.lean`'s reachable-invariant-`bot` result.**

  `BotReach` derives its invariant element from two facts stated at
  `DeclCtx.empty`:

  * `TypeDecl.tyVarVariance` is **total with default `.invariant`**
    (`Declarations.lean:171`), and
  * `DeclCtx.lookup` is **total with default `TypeDecl.default`**
    (`:143`), whose `typeVars = []`.

  So at `DeclCtx.empty` every type parameter of every name is invariant *because
  nothing is declared*.  The question this module settles: **is that an artefact
  of the empty context?**

  **Answer: no — and the gap is WIDER at realistic contexts, not narrower.**
  §2 exhibits a *non-degenerate* `DeclCtx` (every name declared, `DeclCtx.Mem`
  machine-checked) at which the descent still lands at `invariant`, for two
  independent reasons; §3 shows the default bites even at a **fully covariant**
  declaration; §4 shows `invariant` is absorbing, so one such step is permanent.

  Everything below is by `rfl` or `decide` on closed data.
  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace InvArgVariance

/-! # §1 — the control: reproduce the empty-context facts

Stated here so the comparison in §2 is against a checked baseline rather than
against a remembered one. -/

/-- ✅ At `DeclCtx.empty` every type parameter of every name is `invariant`. -/
theorem tyVarVariance_empty (T : String) (j : Nat) :
    (DeclCtx.empty.lookup T).tyVarVariance j = .invariant := rfl

/-- ✅ …and `DeclCtx.empty` declares nothing — the witness is degenerate. -/
theorem empty_not_mem (T : String) : ¬ DeclCtx.empty.Mem T := by
  intro h; exact absurd h (by simp [DeclCtx.Mem, DeclCtx.empty])

/-! # §2 — a NON-DEGENERATE context

`ctxAll tv` declares **every** type name, each with a single type parameter at
variance `tv.variance`.  `DeclCtx.Mem` holds, so `TypeDecl.default` is never
consulted: whatever these lemmas show is a property of a *declared* type. -/

def tvOf (v : Variance) : TyVarBinder := ⟨"X", v⟩

def declOf (v : Variance) : TypeDecl :=
  { TypeDecl.default with typeVars := [tvOf v] }

def ctxAll (v : Variance) : DeclCtx := ⟨fun _ => some (declOf v)⟩

/-- ✅ **Non-degeneracy, machine-checked**: every name *is* declared. -/
theorem ctxAll_mem (v : Variance) (T : String) : (ctxAll v).Mem T := rfl

/-- ✅ …and the lookup returns the *declared* type, not the default. -/
theorem ctxAll_lookup (v : Variance) (T : String) :
    (ctxAll v).lookup T = declOf v := rfl

/-- ✅ **The covariant declaration escapes this route.**  A declared covariant
    parameter reports `covariant`, so the `adtArg` descent from a covariant
    chain stays covariant — the invariant `bot` does **not** arise here. -/
theorem tyVarVariance_declared_covariant (T : String) :
    ((ctxAll .covariant).lookup T).tyVarVariance 0 = .covariant := rfl

theorem compose_covariant_declared (T : String) :
    Variance.compose .covariant
      (((ctxAll .covariant).lookup T).tyVarVariance 0) = .covariant := rfl

/-- ⚠⚠ **…but a declared INVARIANT parameter does not.**  This is an ordinary
    declaration — any parameter occurring under a `&mut` is invariant — and the
    `adtArg` descent from the **covariant** entry lands at `invariant`, exactly
    as at `DeclCtx.empty`.

    **So the gap is not an artefact of the empty context.** -/
theorem tyVarVariance_declared_invariant (T : String) :
    ((ctxAll .invariant).lookup T).tyVarVariance 0 = .invariant := rfl

theorem compose_invariant_declared (T : String) :
    Variance.compose .covariant
      (((ctxAll .invariant).lookup T).tyVarVariance 0) = .invariant := rfl

/-- ⚠ **And a declared CONTRAVARIANT parameter reaches it in two steps.**
    `covariant.compose .contravariant = .contravariant`, and a contravariant
    chain descending through an invariant parameter is again invariant. -/
theorem compose_contravariant_declared (T : String) :
    Variance.compose .covariant
      (((ctxAll .contravariant).lookup T).tyVarVariance 0) = .contravariant := rfl

theorem compose_contra_then_invariant (T : String) :
    Variance.compose .contravariant
      (((ctxAll .invariant).lookup T).tyVarVariance 0) = .invariant := rfl

/-! # §3 — ⚠⚠ the default bites even at a FULLY COVARIANT declaration

`GenChain.Reachable.adtArg` (`SubtypeTReachable.lean:115-119`) bounds `j` by the
**value's** argument lists, not by the declaration's arity.  `tyVarVariance` is
total, so an index past the declared arity returns the default `.invariant` —
**at a declared, covariant type.**

⚠ Whether such a `j` is *reachable* depends on whether `asAdtArg?` can present a
value whose argument list is longer than the declaration's; I do **not** claim it
is.  What is machine-checked here is only that the *variance lookup* yields
`invariant` there, so covariance of the declaration is **not** by itself enough
to rule the invariant descent out. -/

theorem tyVarVariance_out_of_range_covariant (T : String) (j : Nat) :
    ((ctxAll .covariant).lookup T).tyVarVariance (j + 1) = .invariant := rfl

/-! # §4 — `invariant` is absorbing, so one such step is permanent -/

theorem compose_invariant_absorbing (v : Variance) :
    Variance.compose .invariant v = .invariant := rfl

theorem compose_into_invariant (v : Variance) (T : String) :
    Variance.compose v (((ctxAll .invariant).lookup T).tyVarVariance 0)
      = .invariant := by cases v <;> rfl

/-! # §5 — ⛔ THE RULING: the empty context does not rescue us

`BorrowCheck.BC.Subtype.trans` is **universally quantified over `D : DeclCtx`**
(see the `#check` below).  A `DeclCtx.empty` witness is therefore an instance the
theorem must discharge, exactly like any other.

> ⛔ **The "it is only the empty context" objection is CONSIDERED AND DOES NOT
> RESCUE US: `Subtype.trans` quantifies over every `DeclCtx`, so a degenerate
> context is a genuine obligation — and §2 shows the same descent occurs at a
> non-degenerate context with an ordinary invariant type parameter anyway.**

⚠ Recorded so it is not re-raised as a fresh idea. -/

section Ruling
#check @BorrowCheck.BC.Subtype.trans
end Ruling

section Audit
#print axioms BorrowCheck.BC.InvArgVariance.tyVarVariance_empty
#print axioms BorrowCheck.BC.InvArgVariance.empty_not_mem
#print axioms BorrowCheck.BC.InvArgVariance.ctxAll_mem
#print axioms BorrowCheck.BC.InvArgVariance.ctxAll_lookup
#print axioms BorrowCheck.BC.InvArgVariance.tyVarVariance_declared_covariant
#print axioms BorrowCheck.BC.InvArgVariance.compose_covariant_declared
#print axioms BorrowCheck.BC.InvArgVariance.tyVarVariance_declared_invariant
#print axioms BorrowCheck.BC.InvArgVariance.compose_invariant_declared
#print axioms BorrowCheck.BC.InvArgVariance.compose_contravariant_declared
#print axioms BorrowCheck.BC.InvArgVariance.compose_contra_then_invariant
#print axioms BorrowCheck.BC.InvArgVariance.tyVarVariance_out_of_range_covariant
#print axioms BorrowCheck.BC.InvArgVariance.compose_invariant_absorbing
#print axioms BorrowCheck.BC.InvArgVariance.compose_into_invariant
end Audit

end InvArgVariance
end BorrowCheck.BC
