/-
  BorrowCheck.LLBCA.Proofs.Sim.EnvLemmas — Reusable lemmas about `Env.consAnon` and reads.

  `Env.consAnon v Ω` prepends an anonymous binding `_ ↦ v`, shifting every existing position by
  one. These lemmas characterize `Env.lookup` / `EnvRead` on the extended environment, which is
  what the `WellFormedVal (v, Ω)` obligations reduce to.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Path

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Path)

@[simp]
theorem consAnon_lookup_zero (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).lookup 0 = some v := rfl

@[simp]
theorem consAnon_lookup_succ (v : Value) (Ω : Env) (i : Nat) :
    (Env.consAnon v Ω).lookup (i + 1) = Ω.lookup i := rfl

/-- Reading the extended environment at a shifted position is reading the original. -/
theorem consAnon_envRead_succ {v : Value} {Ω : Env} {projs : BC.PathElems} {i : Nat} {r : Value} :
    EnvRead (Env.consAnon v Ω) ⟨i + 1, projs⟩ r ↔ EnvRead Ω ⟨i, projs⟩ r := by
  constructor
  · intro h
    cases h with
    | base hl hread =>
        simp only [consAnon_lookup_succ] at hl
        exact EnvRead.base hl hread
  · intro h
    cases h with
    | base hl hread =>
        refine EnvRead.base ?_ hread
        simp only [consAnon_lookup_succ]; exact hl

/-- Reading the extended environment at position 0 is reading the prepended value. -/
theorem consAnon_envRead_zero {v : Value} {Ω : Env} {projs : BC.PathElems} {r : Value} :
    EnvRead (Env.consAnon v Ω) ⟨0, projs⟩ r ↔ Read v projs r := by
  constructor
  · intro h
    cases h with
    | base hl hread =>
        simp only [consAnon_lookup_zero, Option.some.injEq] at hl
        subst hl; exact hread
  · intro h
    exact EnvRead.base (by simp) h

end BorrowCheck.LLBCA
