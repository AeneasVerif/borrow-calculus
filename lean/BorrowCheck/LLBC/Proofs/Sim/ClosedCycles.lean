module

public import BorrowCheck.LLBC.Proofs.Sim.Place
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.ClosedCycles.cml_has_cycle {Ω : Env} (hc : Ω.ClosedCycles)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ α τ ts)) : PathElem.cycle ∈ π.projs := by
  obtain ⟨π_b, β, tp, tc, v, hb, hp⟩ := hc hr
  exact hp.2.sublist.subset (by simp)

theorem PlaceEval.restricted_no_cycle {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k v' π') (hc : Ω.ClosedCycles)
    (hr : EnvRead Ω π v) (hk : k ≠ .immut ∧ ∀ α, k ≠ .deref α)
    (hn : PathElem.cycle ∉ π.projs) :
    PathElem.cycle ∉ π'.projs := by
  induction hp with
  | base hP hv => exact hn
  | derefBox hv hP hp ih =>
      subst hv
      apply ih (hr.append (.derefBox rfl rfl (.base rfl rfl))) hk
      simpa using hn
  | derefMutBorrow hv hP hcap hp ih =>
      subst hv
      apply ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl))) hk
      simpa using hn
  | derefMutBorrowDerefCapa hv hP hcap hle hp ih =>
      exact (hk.2 _ hcap).elim
  | derefShrBorrow hv hl hP hcap hp ih =>
      rcases hcap with he | ⟨α, he, hle⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | enterDeadMutBorrow hv hcap hp ih | enterDeadShrBorrow hv hcap hp ih
  | enterVirtualMutLoan hv hcap hp ih =>
      rcases hcap with he | ⟨α, he⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | enterSharedLoan hv hcap hp ih =>
      subst hv
      apply ih (hr.append (.shrLoan rfl rfl (.base rfl rfl))) hk
      simpa using hn
  | enterFakeMutLoan hv hp ih =>
      subst hv
      apply ih (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))) hk
      simpa using hn
  | cyclicMutLoan hv hb hp ih =>
      subst hv
      exact False.elim (hn (hc.cml_has_cycle hr))
  | enterVirtualBottom hv hp ih =>
      subst hv
      apply ih (hr.append (.bot rfl rfl (.base rfl rfl))) hk
      simpa using hn
  | fieldTuple hv hg hP hp ih =>
      subst hv
      apply ih (hr.append (.fieldTuple rfl hg rfl (.base rfl rfl))) hk
      simpa using hn
  | fieldAdt hv hg hP hp ih =>
      subst hv
      apply ih (hr.append (.fieldAdt rfl hg rfl (.base rfl rfl))) hk
      simpa using hn

theorem PlaceEval.mutable_no_cycle {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k v' π') (hc : Ω.ClosedCycles)
    (hr : EnvRead Ω π v) (hk : k = .mut) (hn : PathElem.cycle ∉ π.projs) :
    PathElem.cycle ∉ π'.projs := by
  subst k
  exact hp.restricted_no_cycle hc hr
    ⟨(by intro he; cases he), (by intro α he; cases he)⟩ hn

theorem Place.mutable_no_cycle {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path} (hp : Place Γ Ω p .mut v π) (hc : Ω.ClosedCycles) :
    PathElem.cycle ∉ π.projs := by
  cases hp with
  | base hf hl hp =>
      exact hp.mutable_no_cycle hc (.base hl (.base rfl rfl)) rfl (by simp)

theorem Place.noShrDeref_no_cycle {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path} (hp : Place Γ Ω p .noShrDeref v π) (hc : Ω.ClosedCycles) :
    PathElem.cycle ∉ π.projs := by
  cases hp with
  | base hf hl hp =>
      exact hp.restricted_no_cycle hc (.base hl (.base rfl rfl))
        ⟨(by intro he; cases he), (by intro α he; cases he)⟩ (by simp)

theorem Place.mutable_outside_cmb {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π π_b : Path} (hp : Place Γ Ω p .mut v π) (hc : Ω.ClosedCycles) :
    ¬ Path.IsPrefix (π_b ++ [PathElem.cycle]) π := by
  intro hprefix
  exact hp.mutable_no_cycle hc (hprefix.2.sublist.subset (by simp))

theorem Place.closedCycles {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path} (hp : Place Γ Ω p .mut v π) (hc : Ω.ClosedCycles) :
    v.ClosedCycles :=
  hc.envRead hp.read_at_output (hp.mutable_no_cycle hc)

theorem Env.ClosedCycles.move_operand {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v : Value} {π : Path} {τ : BC.Value} (hc : Ω.ClosedCycles)
    (hp : Place Γ Ω p .mut v π) (hw : EnvWrite Ω π (.bot none τ) Ω') :
    (Env.consAnon v Ω').ClosedCycles := by
  have hn := hp.mutable_no_cycle hc
  have hbot : (Value.bot none τ).ClosedCycles :=
    Value.ClosedCycles.bot (fun u he => by cases he)
  intro π_l vis ℓ α τ_f ts hr
  exact Env.ClosedCycles.consAnon (hc.envWrite hw hbot hn) (hp.closedCycles hc) hr

theorem Env.ClosedCycles.store {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v old : Value} {π : Path} (hc : (Env.consAnon v Ω).ClosedCycles)
    (hp : Place Γ Ω p .mut old π) (hw : EnvWrite Ω π v Ω') :
    (Ω'.pushAnon old).ClosedCycles := by
  have htail : Ω.ClosedCycles := hc.tail_consAnon
  have hnew : v.ClosedCycles := hc.head_consAnon
  have hold : old.ClosedCycles := hp.closedCycles htail
  intro π_l vis ℓ α τ_f ts hr
  exact Env.ClosedCycles.consAnon
    (htail.envWrite hw hnew (hp.mutable_no_cycle htail)) hold hr

end BorrowCheck.LLBCA

end
