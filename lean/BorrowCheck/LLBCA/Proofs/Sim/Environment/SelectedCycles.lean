module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.ClosedCycles.cml_has_cycle {Ω : Env} (hc : Ω.ClosedCycles)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ ts)) : PathElem.cycle ∈ π.projs := by
  obtain ⟨π_b, β, tp₀, tp, tc₀, tc, v, hb, hp⟩ := hc.1 hr
  exact hp.2.sublist.subset (by simp)

/-- The source-indexed path certificate excludes both ownership boundaries;
    absence of the old `.cycle` token alone would not exclude CRL entry. -/
theorem PlaceEval.restricted_no_cycle {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k v' π') (hc : Ω.ClosedCycles)
    (hr : EnvRead Ω π v) (hk : k ≠ .immut ∧ ∀ α, k ≠ .deref α)
    (hsafe : Ω.CycleFreePath π) : PathElem.cycle ∉ π'.projs := by
  obtain ⟨Q, hπ, hread, hsafeQ, hclosed⟩ := hp.local_cycles (hc.envRead hr hsafe) hk
  have hn : PathElem.cycle ∉ π.projs := by
    cases hr with
    | base hl hi => exact hi.no_cycle_of_safe (hsafe _ hl)
  rw [hπ, Path.append_projs]
  simp only [List.mem_append, not_or]
  exact ⟨hn, hread.no_cycle_of_safe hsafeQ⟩

theorem PlaceEval.mutable_no_cycle {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k v' π') (hc : Ω.ClosedCycles)
    (hr : EnvRead Ω π v) (hk : k = .mut) (hsafe : Ω.CycleFreePath π) :
    PathElem.cycle ∉ π'.projs := by
  subst k
  exact hp.restricted_no_cycle hc hr
    ⟨(by intro he; cases he), (by intro α he; cases he)⟩ hsafe

theorem Place.mutable_no_cycle {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path} (hp : Place Γ Ω p .mut v π) (hc : Ω.ClosedCycles) :
    PathElem.cycle ∉ π.projs := by
  cases hp with
  | base hf hl hp =>
      exact hp.mutable_no_cycle hc (.base hl (.base rfl rfl)) rfl
        (by intro root hroot; trivial)

theorem Place.noShrDeref_no_cycle {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path} (hp : Place Γ Ω p .noShrDeref v π) (hc : Ω.ClosedCycles) :
    PathElem.cycle ∉ π.projs := by
  cases hp with
  | base hf hl hp =>
      exact hp.restricted_no_cycle hc (.base hl (.base rfl rfl))
        ⟨(by intro he; cases he), (by intro α he; cases he)⟩
        (by intro root hroot; trivial)

theorem Place.mutable_outside_cmb {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π π_b : Path} (hp : Place Γ Ω p .mut v π) (hc : Ω.ClosedCycles) :
    ¬ Path.IsPrefix (π_b ++ [PathElem.cycle]) π := by
  intro hprefix
  exact hp.mutable_no_cycle hc (hprefix.2.sublist.subset (by simp))

theorem Env.ClosedCycles.move_operand {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v : Value} {π : Path} {τ : BC.Value} (hc : Ω.ClosedCycles)
    (hp : Place Γ Ω p .mut v π) (hw : EnvWrite Ω π (.bot none τ) Ω') :
    (Env.consAnon v Ω').ClosedCycles := by
  have hbot : (Value.bot none τ).ClosedCycles :=
    Value.ClosedCycles.bot (fun u he => by cases he)
  exact (hc.envWrite hw hbot (hp.cycleFreePath hc)).consAnon (hp.closedCycles hc)

theorem Env.ClosedCycles.store {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v old : Value} {π : Path} (hc : (Env.consAnon v Ω).ClosedCycles)
    (hp : Place Γ Ω p .mut old π) (hw : EnvWrite Ω π v Ω') :
    (Ω'.pushAnon old).ClosedCycles := by
  have htail : Ω.ClosedCycles := hc.tail_consAnon
  have hnew : v.ClosedCycles := hc.head_consAnon
  have hold : old.ClosedCycles := hp.closedCycles htail
  exact (htail.envWrite hw hnew (hp.cycleFreePath htail)).consAnon hold

end BorrowCheck.LLBCA

end
