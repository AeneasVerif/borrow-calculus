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

theorem PlaceEval.mapEnv {Γ : BC.LftCtx} {Ω Ω' : Env} (f : BC.Path → BC.Path)
    (happend : ∀ (π : BC.Path) (e : BC.PathElem),
      f (π ++ [e]) = f π ++ [e])
    (hloan : ∀ {π : BC.Path} {ℓ : LoanId} {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan ℓ α v) →
      EnvRead Ω' (f π) (.shrLoan ℓ α v))
    {π π' : BC.Path} {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ Ω' (f π) v P k v' (f π') := by
  induction h with
  | base hP hv =>
      exact PlaceEval.base hP hv
  | derefBox hv hP _ ih =>
      apply PlaceEval.derefBox hv hP
      simpa [happend] using ih
  | derefMutBorrow hv hP hk _ ih =>
      apply PlaceEval.derefMutBorrow hv hP
      rcases hk with hk | hk | hk
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr hk)
      simpa [happend] using ih
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      apply PlaceEval.derefMutBorrowDerefCapa hv hP hk hle
      simpa [happend] using ih
  | derefShrBorrow hv hread hPk hk _ ih =>
      apply PlaceEval.derefShrBorrow hv (hloan hread) hPk hk
      simpa [happend] using ih
  | enterDeadMutBorrow hv hk _ ih =>
      apply PlaceEval.enterDeadMutBorrow hv hk
      simpa [happend] using ih
  | enterDeadShrBorrow hv hk _ ih =>
      apply PlaceEval.enterDeadShrBorrow hv hk
      simpa [happend] using ih
  | enterSharedLoan hv hk _ ih =>
      apply PlaceEval.enterSharedLoan hv hk
      simpa [happend] using ih
  | enterVirtualMutLoan hv hk _ ih =>
      apply PlaceEval.enterVirtualMutLoan hv hk
      simpa [happend] using ih
  | enterFakeMutLoan hv _ ih =>
      apply PlaceEval.enterFakeMutLoan hv
      simpa [happend] using ih
  | enterVirtualBottom hv _ ih =>
      apply PlaceEval.enterVirtualBottom hv
      simpa [happend] using ih
  | fieldTuple hv hlookup hP _ ih =>
      apply PlaceEval.fieldTuple hv hlookup hP
      simpa [happend] using ih
  | fieldAdt hv hlookup hP _ ih =>
      apply PlaceEval.fieldAdt hv hlookup hP
      simpa [happend] using ih

def shiftPath : BC.Path → BC.Path
  | ⟨i, P⟩ => ⟨i + 1, P⟩

@[simp]
theorem shiftPath_append (π : BC.Path) (e : BC.PathElem) :
    shiftPath (π ++ [e]) = shiftPath π ++ [e] := by
  obtain ⟨i, P⟩ := π
  rfl

theorem PlaceEval.consAnon {Γ : BC.LftCtx} {Ω : Env} {v₀ v v' : Value}
    {π π' : BC.Path} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ (Env.consAnon v₀ Ω) (shiftPath π) v P k v'
      (shiftPath π') :=
  h.mapEnv shiftPath shiftPath_append
    (fun hread => (consAnon_envRead_succ (v := v₀)).mpr hread)

end BorrowCheck.LLBCA
