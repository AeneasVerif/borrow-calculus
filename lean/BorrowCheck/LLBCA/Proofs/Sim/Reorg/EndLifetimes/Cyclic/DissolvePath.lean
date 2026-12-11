module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Restore
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.CyclicPair
public import BorrowCheck.BC.Proofs.Basic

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
    {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ_b Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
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
      obtain rfl : w = Value.cyclicMutLoan vis ℓ Α_c α τ_f τs :=
        EnvRead.det hw hloan
      obtain rfl : Q = [] := Read.cyclicMutLoan_nil hinner
      have hvalue := Read.det hinner (Read.base rfl rfl)
      simp at hvalue
    · rcases Classical.em (P_b <+: P_l) with ⟨Q, hQ⟩ | hnotbl
      · -- the loan is reachable from the borrow: the first step is `cycle`
        subst hQ
        obtain ⟨w, hw, hinner⟩ := EnvRead.split hloan
        obtain rfl : w = Value.cyclicMutBorrow ℓ_b Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c :=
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
private theorem EnvRead.cyclicReserved_disjoint_or_inside {Ω : Env}
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {β_b : Option Lifetime} {f f_b_0 f_b p : BC.Ty} {ts ts_b : List BC.Ty} {current : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β f ts current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b)) :
    Path.Disjoint π_l π_b ∨ Path.IsPrefix (π_l ++ [PathElem.loan]) π_b := by
  by_cases hp : Path.IsPrefix π_l π_b
  · obtain ⟨S, hS⟩ := hp.2
    have he : π_b = ⟨π_l.pos, π_l.projs ++ S⟩ := by
      have hpos := hp.1.symm
      cases π_b
      simp_all
    subst π_b
    obtain ⟨w, hw, hi⟩ := hb.split
    have he : w = .cyclicResLoan vis ℓ Α_c β₀ β f ts current := hw.det hl
    subst w
    cases S with
    | nil => have he := hi.det (.base rfl rfl); cases he
    | cons e S =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hi
        cases e with
        | loan => exact .inr ⟨rfl, ⟨S, by simp⟩⟩
        | var | deref | cycle | bot | field | ifThenElse => cases hc
  · apply Or.inl
    refine ⟨hp, ?_⟩
    intro hrev
    obtain ⟨S, hS⟩ := hrev.2
    have he : π_l = ⟨π_b.pos, π_b.projs ++ S⟩ := by
      have hpos := hrev.1.symm
      cases π_l
      simp_all
    subst π_l
    obtain ⟨w, hw, hi⟩ := hl.split
    have he : w = .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b := hw.det hb
    subst w
    cases S with
    | nil => have he := hi.det (.base rfl rfl); cases he
    | cons e S =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hi
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => cases hc

theorem EnvRead.cyclicResBorrow_disjoint_or_inside {Ω : Env}
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {β_b : Option Lifetime} {f f_b_0 f_b p : BC.Ty} {ts ts_b : List BC.Ty} {current : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β f ts current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b)) :
    Path.Disjoint π_l π_b ∨ Path.IsPrefix (π_l ++ [PathElem.loan]) π_b :=
  hl.cyclicReserved_disjoint_or_inside hb

theorem Env.brokenCycle_disjoint {Γ : BC.LftCtx} {Ω : Env}
    {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hbroken : ¬ Ω.ClosedCycles) :
    (∃ (π_l π_b : Path) (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
      (α β : Option Lifetime) (τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Ty)
      (τs : List BC.Ty) (v_c : Value),
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
      HasType D Δ Γ ∅ v_c τ_f ∧
      Path.Disjoint π_b π_l) ∨
    (∃ (π_l π_b : Path) (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
      (β₀ β : Lifetime) (β_b : Option Lifetime) (f f_b_0 f_b p : BC.Ty)
      (ts ts_b : List BC.Ty) (current : Value),
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β f ts current) ∧
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b) ∧
      HasType D Δ Γ ∅ current p ∧ BC.Subtype D Δ.toBC Γ ∅ f_b f ∧
      Path.Disjoint π_l π_b) := by
  have hcases : (¬ (∀ {π_l vis ℓ Α_c α f ts},
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α f ts) →
      ∃ π_b β p₀ p c₀ c current, EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β p₀ p c₀ c current) ∧
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l)) ∨
    (¬ (∀ {π_b ℓ Α_c β₀ β f₀ f p ts},
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
      ∃ π_l vis β_l f_l ts_l current,
        EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) ∧
        Path.IsPrefix (π_l ++ [PathElem.loan]) π_b)) := by
    exact not_and_or.mp hbroken
  rcases hcases with hold | hreserved
  case inl =>
    apply Or.inl
    have hwitness :
        ∃ (π_l : Path) (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime)
          (τ_f : BC.Ty) (τs : List BC.Ty),
          EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
          ∀ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty)
            (v_c : Value),
            EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
            ¬ Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l := by
      by_contra hcon
      refine hold ?_
      intro π_l vis ℓ A α τ_f τs hread
      by_contra hno
      exact hcon ⟨π_l, vis, ℓ, A, α, τ_f, τs, hread, by
        intro π_b β τ_p_0 τ_p τ_c_0 τ_c v_c hb hp
        exact hno ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hp⟩⟩
    obtain ⟨π_l, vis, ℓ, A, α, τ_f, τs, hloan, hnoinside⟩ := hwitness
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := hwf.cmlToCmb_le hcl hloan
    rcases EnvRead.cyclicMutLoan_disjoint_or_inside hloan hborrow with
      hdisj | hinside
    · exact ⟨π_l, π_b, vis, ℓ, A, α, β, τ_f, τ_p_0, τ_p, τ_c_0, τ_c, τs, v_c,
        hloan, hborrow, htype, ⟨hdisj.2, hdisj.1⟩⟩
    · exact absurd hinside (hnoinside π_b β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow)
  case inr =>
    apply Or.inr
    by_contra hn
    apply hreserved
    intro π_b ℓ A β₀ β_b f_b₀ f_b p ts_b hb
    obtain ⟨π_l, vis, β, f, ts, current, hl, ht, hf⟩ := hwf.crbToCrl_le hcl hb
    rcases hl.cyclicReserved_disjoint_or_inside hb with hd | hp
    · exact (hn ⟨π_l, π_b, vis, ℓ, A, β₀, β, β_b, f, f_b₀, f_b, p, ts, ts_b,
        current, hl, hb, ht, hf, hd⟩).elim
    · exact ⟨π_l, vis, β, f, ts, current, hl, hp⟩

end BorrowCheck.LLBCA

end
