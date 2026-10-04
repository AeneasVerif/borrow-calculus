module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LocalCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] theorem consAnon_lookup_zero (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).lookup 0 = some v := rfl

@[simp] theorem consAnon_lookup_succ (v : Value) (Ω : Env) (i : Nat) :
    (Env.consAnon v Ω).lookup (i + 1) = Ω.lookup i := rfl

theorem consAnon_envRead_succ {v : Value} {Ω : Env} {projs : PathElems} {i : Nat} {r : Value} :
    EnvRead (Env.consAnon v Ω) ⟨i + 1, projs⟩ r ↔ EnvRead Ω ⟨i, projs⟩ r := by
  constructor
  · intro h
    cases h with
    | base hl hr => exact .base hl hr
  · intro h
    cases h with
    | base hl hr => exact .base hl hr

theorem consAnon_envRead_zero {v : Value} {Ω : Env} {projs : PathElems} {r : Value} :
    EnvRead (Env.consAnon v Ω) ⟨0, projs⟩ r ↔ Read v projs r := by
  constructor
  · intro h
    cases h with
    | base hl hr =>
        simp only [consAnon_lookup_zero, Option.some.injEq] at hl
        subst hl
        exact hr
  · intro h
    exact .base rfl h

theorem PlaceEval.mapEnv {Γ : BC.LftCtx} {Ω Ω' : Env} (f : Path → Path)
    (happend : ∀ (π : Path) (e : PathElem), f (π ++ [e]) = f π ++ [e])
    (hloan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) → EnvRead Ω' (f π) (.shrLoan vis ℓ α v))
    (hcyclic : ∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {v : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c v) →
      EnvRead Ω' (f π) (.cyclicMutBorrow ℓ β τ_p τ_c v))
    (hreserved : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ β₀ β τ_f τs v) →
      EnvRead Ω' (f π) (.cyclicResLoan vis ℓ β₀ β τ_f τs v))
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ Ω' (f π) v P k v' (f π') := by
  induction h with
  | base hP hv => exact .base hP hv
  | ifThenElse hv hi ih =>
      apply PlaceEval.ifThenElse hv
      simpa only [happend] using ih
  | derefBox hv hP hi ih =>
      apply PlaceEval.derefBox hv hP
      simpa only [happend] using ih
  | derefMutBorrow hv hP hk hi ih =>
      apply PlaceEval.derefMutBorrow hv hP hk
      simpa only [happend] using ih
  | derefMutBorrowDerefCapa hv hP hk hle hi ih =>
      apply PlaceEval.derefMutBorrowDerefCapa hv hP hk hle
      simpa only [happend] using ih
  | derefShrBorrow hv hr hP hk hi ih =>
      apply PlaceEval.derefShrBorrow hv (hloan hr) hP hk
      simpa only [happend] using ih
  | enterDeadMutBorrow hv hk hi ih =>
      apply PlaceEval.enterDeadMutBorrow hv hk
      simpa only [happend] using ih
  | enterDeadShrBorrow hv hk hi ih =>
      apply PlaceEval.enterDeadShrBorrow hv hk
      simpa only [happend] using ih
  | enterSharedLoan hv hk hi ih =>
      apply PlaceEval.enterSharedLoan hv hk
      simpa only [happend] using ih
  | enterVirtualMutLoan hv hk hi ih =>
      apply PlaceEval.enterVirtualMutLoan hv hk
      simpa only [happend] using ih
  | enterFakeMutLoan hv hi ih =>
      apply PlaceEval.enterFakeMutLoan hv
      simpa only [happend] using ih
  | cyclicMutLoan hv hr hi ih =>
      apply PlaceEval.cyclicMutLoan hv (hcyclic hr)
      simpa only [happend] using ih
  | enterReservedLoan hv hk hi ih =>
      apply PlaceEval.enterReservedLoan hv hk
      simpa only [happend] using ih
  | enterActivatedResLoan hv hi ih =>
      apply PlaceEval.enterActivatedResLoan hv
      simpa only [happend] using ih
  | enterActivatedResBorrow hv hi ih =>
      apply PlaceEval.enterActivatedResBorrow hv
      simpa only [happend] using ih
  | cyclicResBorrow hv hP hk hr hi ih =>
      apply PlaceEval.cyclicResBorrow hv hP hk (hreserved hr)
      simpa only [happend] using ih
  | enterVirtualBottom hv hi ih =>
      apply PlaceEval.enterVirtualBottom hv
      simpa only [happend] using ih
  | fieldTuple hv hg hP hi ih =>
      apply PlaceEval.fieldTuple hv hg hP
      simpa only [happend] using ih
  | fieldAdt hv hg hP hi ih =>
      apply PlaceEval.fieldAdt hv hg hP
      simpa only [happend] using ih

private theorem Env.closedCycles_iff {Ω : Env} :
    Env.ClosedCycles Ω ↔
      ∀ {i : Nat} {v : Value}, Ω.lookup i = some v → v.ClosedCycles := by
  constructor
  · intro h i v hlook
    constructor
    · intro Q vis ℓ α f ts hr
      obtain ⟨π_b, β, p, c, inner, hb, hpos, hpre⟩ :=
        h.1 (EnvRead.base (π := ⟨i, Q⟩) hlook hr)
      obtain ⟨pos, P⟩ := π_b
      change pos = i at hpos
      subst pos
      cases hb with
      | base hlook' hr' =>
          have he : _ = v := Option.some.inj (hlook'.symm.trans hlook)
          subst he
          exact ⟨P, β, p, c, inner, hr', hpre⟩
    · intro Q ℓ β₀ β f p ts hr
      obtain ⟨π_l, vis, β_l, f_l, ts_l, inner, hl, hpos, hpre⟩ :=
        h.2 (EnvRead.base (π := ⟨i, Q⟩) hlook hr)
      obtain ⟨pos, P⟩ := π_l
      change pos = i at hpos
      subst pos
      cases hl with
      | base hlook' hr' =>
          have he : _ = v := Option.some.inj (hlook'.symm.trans hlook)
          subst he
          exact ⟨P, vis, β_l, f_l, ts_l, inner, hr', hpre⟩
  · intro h
    constructor
    · intro π vis ℓ α f ts hr
      cases hr with
      | base hl hi =>
          obtain ⟨P, β, p, c, inner, hb, hpre⟩ := (h hl).1 hi
          exact ⟨⟨π.pos, P⟩, β, p, c, inner, .base hl hb, rfl, hpre⟩
    · intro π ℓ β₀ β f p ts hr
      cases hr with
      | base hl hi =>
          obtain ⟨P, vis, β_l, f_l, ts_l, inner, hlo, hpre⟩ := (h hl).2 hi
          exact ⟨⟨π.pos, P⟩, vis, β_l, f_l, ts_l, inner, .base hl hlo, rfl, hpre⟩

theorem Env.ClosedCycles.root {Ω : Env} {i : Nat} {v : Value}
    (h : Ω.ClosedCycles) (hl : Ω.lookup i = some v) : v.ClosedCycles :=
  Env.closedCycles_iff.mp h hl

theorem Env.ClosedCycles.of_roots {Ω : Env}
    (h : ∀ {i : Nat} {v : Value}, Ω.lookup i = some v → v.ClosedCycles) :
    Ω.ClosedCycles :=
  Env.closedCycles_iff.mpr h

theorem Env.ClosedCycles.consAnon {Ω : Env} {w : Value}
    (h : Env.ClosedCycles Ω) (hw : w.ClosedCycles) :
    Env.ClosedCycles (Env.consAnon w Ω) := by
  rw [Env.closedCycles_iff]
  intro i v hl
  cases i with
  | zero =>
      simp only [consAnon_lookup_zero, Option.some.injEq] at hl
      exact hl ▸ hw
  | succ i => exact h.root hl

theorem Env.ClosedCycles.tail_consAnon {Ω : Env} {w : Value}
    (h : Env.ClosedCycles (Env.consAnon w Ω)) : Env.ClosedCycles Ω := by
  rw [Env.closedCycles_iff] at h ⊢
  intro i v hl
  exact h (i := i + 1) hl

theorem Env.ClosedCycles.head_consAnon {Ω : Env} {w : Value}
    (h : Env.ClosedCycles (Env.consAnon w Ω)) : w.ClosedCycles :=
  h.root (i := 0) rfl

theorem Env.ClosedCycles.consAnonList {Ω : Env} : ∀ {held : List Value},
    Env.ClosedCycles Ω → (∀ w ∈ held, w.ClosedCycles) →
    Env.ClosedCycles (Env.consAnonList held Ω)
  | [], h, _ => h
  | w :: ws, h, hw =>
      (Env.ClosedCycles.consAnonList h (fun v hv => hw v (List.mem_cons_of_mem w hv))).consAnon
        (hw w (by simp))

theorem Env.ClosedCycles.tail_consAnonList {Ω : Env} : ∀ {held : List Value},
    Env.ClosedCycles (Env.consAnonList held Ω) → Env.ClosedCycles Ω
  | [], h => h
  | _ :: ws, h => Env.ClosedCycles.tail_consAnonList (held := ws) h.tail_consAnon

/-- Source-indexed certificate for an environment path, not merely a
    syntactic exclusion of the old `.cycle` projection. -/
def Env.CycleFreePath (Ω : Env) (π : Path) : Prop :=
  ∀ root, Ω.lookup π.pos = some root → root.CycleFreePath π.projs

/-- Actual restricted place evaluation supplies the ownership-safe path
    certificate and the complete two-family closure of its selected value. -/
theorem Place.cycleSafe {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {k : Capa} {v : Value} {π : Path}
    (hp : Place Γ Ω p k v π) (hc : Ω.ClosedCycles)
    (hk : k ≠ .immut ∧ ∀ α, k ≠ .deref α) :
    Ω.CycleFreePath π ∧ v.ClosedCycles := by
  cases hp with
  | @base i root hfind hlook hi =>
      obtain ⟨Q, hπ, hr, hs, ho⟩ := hi.local_cycles (hc.root hlook) hk
      rw [hπ]
      refine ⟨?_, ho⟩
      intro r hl
      change Ω.lookup i = some r at hl
      have he := Option.some.inj (hlook.symm.trans hl)
      subst r
      exact hs

theorem Place.cycleFreePath {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path} (hp : Place Γ Ω p .mut v π) (hc : Ω.ClosedCycles) :
    Ω.CycleFreePath π :=
  (hp.cycleSafe hc ⟨(by intro h; cases h), (by intro α h; cases h)⟩).1

theorem Place.noShrDeref_cycleFreePath {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path} (hp : Place Γ Ω p .noShrDeref v π) (hc : Ω.ClosedCycles) :
    Ω.CycleFreePath π :=
  (hp.cycleSafe hc ⟨(by intro h; cases h), (by intro α h; cases h)⟩).1

theorem Place.closedCycles {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path} (hp : Place Γ Ω p .mut v π) (hc : Ω.ClosedCycles) :
    v.ClosedCycles :=
  (hp.cycleSafe hc ⟨(by intro h; cases h), (by intro α h; cases h)⟩).2

theorem Env.ClosedCycles.envRead {Ω : Env} {π : Path} {v : Value}
    (h : Env.ClosedCycles Ω) (hr : EnvRead Ω π v)
    (hsafe : Ω.CycleFreePath π) : v.ClosedCycles := by
  cases hr with
  | base hl hi => exact (h.root hl).read_without_cycle hi (hsafe _ hl)

theorem Env.ClosedCycles.writeAt {Ω : Env} {w0 w' nv : Value} {i : Nat} {Pi : PathElems}
    (hclosed : Env.ClosedCycles Ω) (hlook : Ω.lookup i = some w0)
    (hwrite : Write w0 Pi nv w') (hnv : nv.ClosedCycles)
    (hsafe : w0.CycleFreePath Pi) : Env.ClosedCycles (Ω.update i w') := by
  have hw0 := hclosed.root hlook
  rw [Env.closedCycles_iff]
  intro k u hl
  by_cases hk : k = i
  · subst k
    rw [Env.lookup_update_self hlook] at hl
    have he := Option.some.inj hl
    exact he ▸ hw0.write hnv hwrite hsafe
  · rw [Env.lookup_update_ne (fun he => hk he.symm)] at hl
    exact hclosed.root hl

theorem Env.ClosedCycles.moveRelocate {Ω : Env} {w0 w' v nv : Value}
    {i : Nat} {Pi : PathElems}
    (hclosed : Env.ClosedCycles Ω) (hlook : Ω.lookup i = some w0)
    (hreadV : Read w0 Pi v) (hwrite : Write w0 Pi nv w')
    (hnv : nv.ClosedCycles) (hsafe : w0.CycleFreePath Pi) :
    Env.ClosedCycles (Env.consAnon v (Ω.update i w')) :=
  (hclosed.writeAt hlook hwrite hnv hsafe).consAnon
    ((hclosed.root hlook).read_without_cycle hreadV hsafe)

theorem Env.ClosedCycles.envWrite {Ω Ω' : Env} {nv : Value} {π : Path}
    (hclosed : Env.ClosedCycles Ω) (hwrite : EnvWrite Ω π nv Ω')
    (hnv : nv.ClosedCycles) (hsafe : Ω.CycleFreePath π) : Env.ClosedCycles Ω' := by
  cases hwrite with
  | base hl hw he =>
      subst Ω'
      exact hclosed.writeAt hl hw hnv (hsafe _ hl)

def shiftPath : Path → Path
  | ⟨i, P⟩ => ⟨i + 1, P⟩

@[simp] theorem shiftPath_append (π : Path) (e : PathElem) :
    shiftPath (π ++ [e]) = shiftPath π ++ [e] := by
  obtain ⟨i, P⟩ := π
  rfl

theorem PlaceEval.consAnon {Γ : BC.LftCtx} {Ω : Env} {v₀ v v' : Value}
    {π π' : Path} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ (Env.consAnon v₀ Ω) (shiftPath π) v P k v' (shiftPath π') :=
  h.mapEnv shiftPath shiftPath_append
    (fun hr => (consAnon_envRead_succ (v := v₀)).mpr hr)
    (fun hr => (consAnon_envRead_succ (v := v₀)).mpr hr)
    (fun hr => (consAnon_envRead_succ (v := v₀)).mpr hr)

end BorrowCheck.LLBCA

end
