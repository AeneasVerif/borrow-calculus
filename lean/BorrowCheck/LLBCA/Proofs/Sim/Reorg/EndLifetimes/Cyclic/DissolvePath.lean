module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Restore
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.CyclicPair

@[expose] public section

/-!
# The leaf dichotomy for a cyclic pair

`Reorg-EndLifetimes`'s cycle-dissolution phase applies
`ReorgEnd-CyclicMutableBorrow`, whose third premise is
`Path.Disjoint π_b π_l`. This module supplies it.

`EnvRead.cyclicMutLoan_disjoint_or_inside` is the cyclic analogue of
`EnvRead.mutLoan_disjoint_or_inside` (`Restore.lean`): a cyclic mutable loan
stores no value, so nothing is reachable *through* it, and a cyclic mutable
borrow is entered through `PathElem.cycle` (never `deref`), so a loan reachable
from the borrow lies under `π_b ++ [cycle]`.

`Env.brokenCycle_disjoint` then reads the dichotomy the other way round: when
`Env.ClosedCycles` fails, the witnessing loan has *some* partner borrow
(`Env.WellFormed.cmlToCmb`) which, by the failure of closedness, does not
contain it — so the two paths are disjoint, which is exactly what
`ReorgEnd-CyclicMutableBorrow` needs.

Both imports are load-bearing: `Restore.lean` and `CyclicPair.lean` are
incomparable in the import DAG (they are first joined at `HardStep.lean`), and
this module uses `Read.cyclicMutLoan_nil` from the former's closure
(`TransformGiveBack.lean`) and `Read.cyclicMutBorrow_child` from the latter.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **W2a** — a cyclic mutable loan and a cyclic mutable borrow are either on
    disjoint paths, or the loan lies under the borrow's `cycle` child.

    This is the cyclic analogue of `EnvRead.mutLoan_disjoint_or_inside`; the
    identifiers of the two values are unrelated, so it is a pure path fact. -/
theorem EnvRead.cyclicMutLoan_disjoint_or_inside {Ω : Env} {π_l π_b : Path}
    {vis : Bool} {ℓ ℓ_b : LoanId} {α β : Option Lifetime}
    {τ_f τ_p τ_c : BC.Value} {τs : List BC.Value} {v_c : Value}
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs))
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ_b β τ_p τ_c v_c)) :
    Path.Disjoint π_l π_b ∨
      Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l := by
  obtain ⟨pos_l, P_l⟩ := π_l
  obtain ⟨pos_b, P_b⟩ := π_b
  by_cases hpos : pos_l = pos_b
  · subst hpos
    rcases Classical.em (P_l <+: P_b) with ⟨Q, hQ⟩ | hnotlb
    · -- the borrow would be reachable *from* the loan, which is a leaf
      subst hQ
      obtain ⟨w, hw, hinner⟩ := EnvRead.split hborrow
      obtain rfl : w = Value.cyclicMutLoan vis ℓ α τ_f τs :=
        EnvRead.det hw hloan
      obtain rfl : Q = [] := Read.cyclicMutLoan_nil hinner
      have hvalue := Read.det hinner (Read.base rfl rfl)
      simp at hvalue
    · rcases Classical.em (P_b <+: P_l) with ⟨Q, hQ⟩ | hnotbl
      · -- the loan is reachable from the borrow: the first step is `cycle`
        subst hQ
        obtain ⟨w, hw, hinner⟩ := EnvRead.split hloan
        obtain rfl : w = Value.cyclicMutBorrow ℓ_b β τ_p τ_c v_c :=
          EnvRead.det hw hborrow
        cases Q with
        | nil =>
            have hvalue := Read.det hinner (Read.base rfl rfl)
            simp at hvalue
        | cons e Q' =>
            obtain ⟨rfl, _⟩ := Read.cyclicMutBorrow_child hinner
            exact Or.inr ⟨rfl, ⟨Q', by simp⟩⟩
      · exact Or.inl ⟨fun h => hnotlb h.2, fun h => hnotbl h.2⟩
  · exact Or.inl ⟨fun h => hpos h.1, fun h => hpos h.1.symm⟩

/-- **W2b** — a broken cycle yields a *disjoint* partner.

    `Env.ClosedCycles` fails at some cyclic mutable loan `ℓ`; the environment
    invariant still provides a partner cyclic mutable borrow carrying the loan's
    base future type, and closedness fails precisely because that borrow does
    not contain the loan. The dichotomy above then upgrades "not contained" to
    "disjoint", which is the premise
    `ReorgEnd-CyclicMutableBorrow` demands. -/
theorem Env.brokenCycle_disjoint {Γ : BC.LftCtx} {Ω : Env}
    {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hbroken : ¬ Ω.ClosedCycles) :
    ∃ (π_l π_b : Path) (vis : Bool) (ℓ : LoanId)
      (α β : Option Lifetime) (τ_f τ_p τ_c : BC.Value)
      (τs : List BC.Value) (v_c : Value),
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs) ∧
      EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) ∧
      HasType D Δ Γ ∅ v_c τ_f ∧
      Path.Disjoint π_b π_l := by
  have hwitness :
      ∃ (π_l : Path) (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs) ∧
        ∀ (π_b : Path) (β : Option Lifetime) (τ_p τ_c : BC.Value)
          (v_c : Value),
          EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) →
          ¬ Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l := by
    by_contra hcon
    refine hbroken ?_
    intro π_l vis ℓ α τ_f τs hread
    by_contra hno
    exact hcon ⟨π_l, vis, ℓ, α, τ_f, τs, hread, by
      intro π_b β τ_p τ_c v_c hb hp
      exact hno ⟨π_b, β, τ_p, τ_c, v_c, hb, hp⟩⟩
  obtain ⟨π_l, vis, ℓ, α, τ_f, τs, hloan, hnoinside⟩ := hwitness
  obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, htype⟩ := hwf.cmlToCmb hloan
  rcases EnvRead.cyclicMutLoan_disjoint_or_inside hloan hborrow with
    hdisj | hinside
  · exact ⟨π_l, π_b, vis, ℓ, α, β, τ_f, τ_p, τ_c, τs, v_c,
      hloan, hborrow, htype, ⟨hdisj.2, hdisj.1⟩⟩
  · exact absurd hinside (hnoinside π_b β τ_p τ_c v_c hborrow)

end BorrowCheck.LLBCA

end
