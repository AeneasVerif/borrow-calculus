module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LocalCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.BC.Proofs.Basic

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
    (hcyclic : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) →
      EnvRead Ω' (f π) (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v))
    (hreserved : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) →
      EnvRead Ω' (f π) (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v))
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
  | derefPinnedMutBorrow hv hP hk hi ih =>
      apply PlaceEval.derefPinnedMutBorrow hv hP hk
      simpa only [happend] using ih
  | derefMutBorrowDerefCapa hv hP hk hle hi ih =>
      apply PlaceEval.derefMutBorrowDerefCapa hv hP hk hle
      simpa only [happend] using ih
  | derefShrBorrow hv hr hk hi ih =>
      apply PlaceEval.derefShrBorrow hv (hloan hr) hk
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
  | enterDeadMutBorrow hv hi ih =>
      apply PlaceEval.enterDeadMutBorrow hv
      simpa only [happend] using ih
  | enterDeadShrBorrow hv hi ih =>
      apply PlaceEval.enterDeadShrBorrow hv
      simpa only [happend] using ih
  | fieldTuple hv hg hP hi ih =>
      apply PlaceEval.fieldTuple hv hg hP
      simpa only [happend] using ih
  | fieldAdt hv hg hP hi ih =>
      apply PlaceEval.fieldAdt hv hg hP
      simpa only [happend] using ih
  | fieldVariants hv hg hP hi ih =>
      apply PlaceEval.fieldVariants hv hg hP
      simpa only [happend] using ih

/-- Place evaluation only consults its lifetime context for the `γ ≤ α₀` side conditions of a
    `deref γ` capability, so it moves to any context that keeps those inclusions. -/
theorem PlaceEval.changeCtx {Γ Γ' : BC.LftCtx} {Ω : Env} {k : Capa}
    (hle : ∀ {γ : Lifetime} {a b : Option Lifetime}, k = .deref γ →
      BC.LftLe Γ a b → BC.LftLe Γ' a b)
    {π π' : Path} {v v' : Value} {P : Projs}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ' Ω π v P k v' π' := by
  induction h with
  | base hP hv => exact .base hP hv
  | ifThenElse hv _ ih => exact .ifThenElse hv (ih hle)
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hle)
  | derefMutBorrow hv hP hk _ ih => exact .derefMutBorrow hv hP hk (ih hle)
  | derefPinnedMutBorrow hv hP hk _ ih =>
      refine .derefPinnedMutBorrow hv hP ?_ (ih hle)
      rcases hk with hk | ⟨γ, hk, hγ⟩
      · exact .inl hk
      · exact .inr ⟨γ, hk, hle hk hγ⟩
  | derefMutBorrowDerefCapa hv hP hk hγ _ ih =>
      exact .derefMutBorrowDerefCapa hv hP hk (hle hk hγ) (ih hle)
  | derefShrBorrow hv hr hk _ ih =>
      refine .derefShrBorrow hv hr ?_ (ih hle)
      rcases hk with hk | ⟨γ, hk, hγ⟩
      · exact .inl hk
      · exact .inr ⟨γ, hk, hle hk hγ⟩
  | enterSharedLoan hv hk _ ih => exact .enterSharedLoan hv hk (ih hle)
  | enterVirtualMutLoan hv hk _ ih => exact .enterVirtualMutLoan hv hk (ih hle)
  | enterFakeMutLoan hv _ ih => exact .enterFakeMutLoan hv (ih hle)
  | cyclicMutLoan hv hr _ ih => exact .cyclicMutLoan hv hr (ih hle)
  | enterReservedLoan hv hk _ ih =>
      refine .enterReservedLoan hv ?_ (ih hle)
      rcases hk with hk | hk | hk | ⟨γ, hk, hγ⟩
      · exact .inl hk
      · exact .inr (.inl hk)
      · exact .inr (.inr (.inl hk))
      · exact .inr (.inr (.inr ⟨γ, hk, hle hk hγ⟩))
  | enterActivatedResLoan hv _ ih => exact .enterActivatedResLoan hv (ih hle)
  | enterActivatedResBorrow hv _ ih => exact .enterActivatedResBorrow hv (ih hle)
  | cyclicResBorrow hv hP hk hr _ ih =>
      refine .cyclicResBorrow hv hP ?_ hr (ih hle)
      rcases hk with hk | hk | hk | ⟨γ, hk, hγ⟩
      · exact .inl hk
      · exact .inr (.inl hk)
      · exact .inr (.inr (.inl hk))
      · exact .inr (.inr (.inr ⟨γ, hk, hle hk hγ⟩))
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv (ih hle)
  | enterDeadMutBorrow hv _ ih => exact .enterDeadMutBorrow hv (ih hle)
  | enterDeadShrBorrow hv _ ih => exact .enterDeadShrBorrow hv (ih hle)
  | fieldTuple hv hg hP _ ih => exact .fieldTuple hv hg hP (ih hle)
  | fieldVariants hv hg hP _ ih => exact .fieldVariants hv hg hP (ih hle)
  | fieldAdt hv hg hP _ ih => exact .fieldAdt hv hg hP (ih hle)

/-- `PlaceEval.changeCtx` for a capability other than `deref γ`. -/
theorem PlaceEval.changeCtx_of_ne_deref {Γ Γ' : BC.LftCtx} {Ω : Env} {k : Capa}
    (hk : ∀ γ, k ≠ .deref γ) {π π' : Path} {v v' : Value} {P : Projs}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ' Ω π v P k v' π' :=
  h.changeCtx fun he _ => (hk _ he).elim

/-- Place evaluation transported backwards along a path relation `R old new`
    compatible with extension: every jump target of the new environment is
    related to a jump target of the old one. -/
theorem PlaceEval.mapEnvRel {Γ : BC.LftCtx} {Ω Ω' : Env} (R : Path → Path → Prop)
    (happend : ∀ {π₀ π : Path} (e : PathElem), R π₀ π → R (π₀ ++ [e]) (π ++ [e]))
    (hloan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value},
      EnvRead Ω' π (.shrLoan vis ℓ α v) →
      ∃ π₀, R π₀ π ∧ EnvRead Ω π₀ (.shrLoan vis ℓ α v))
    (hcyclic : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value},
      EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) →
      ∃ π₀, R π₀ π ∧ EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v))
    (hreserved : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value},
      EnvRead Ω' π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) →
      ∃ π₀, R π₀ π ∧ EnvRead Ω π₀ (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v))
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω' π v P k v' π') :
    ∀ {π₀ : Path}, R π₀ π → ∃ π₀', R π₀' π' ∧ PlaceEval Γ Ω π₀ v P k v' π₀' := by
  induction h with
  | base hP hv =>
      intro π₀ hπ
      exact ⟨π₀, hπ, .base hP hv⟩
  | ifThenElse hv hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.ifThenElse) hπ)
      exact ⟨q, hq, .ifThenElse hv hp⟩
  | derefBox hv hP hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.deref) hπ)
      exact ⟨q, hq, .derefBox hv hP hp⟩
  | derefMutBorrow hv hP hk hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.deref) hπ)
      exact ⟨q, hq, .derefMutBorrow hv hP hk hp⟩
  | derefPinnedMutBorrow hv hP hk hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.deref) hπ)
      exact ⟨q, hq, .derefPinnedMutBorrow hv hP hk hp⟩
  | derefMutBorrowDerefCapa hv hP hk hle hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.deref) hπ)
      exact ⟨q, hq, .derefMutBorrowDerefCapa hv hP hk hle hp⟩
  | derefShrBorrow hv hr hk hi ih =>
      intro π₀ _
      obtain ⟨ρ, hρ, hr₀⟩ := hloan hr
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.loan) hρ)
      exact ⟨q, hq, .derefShrBorrow hv hr₀ hk hp⟩
  | enterSharedLoan hv hk hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.loan) hπ)
      exact ⟨q, hq, .enterSharedLoan hv hk hp⟩
  | enterVirtualMutLoan hv hk hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.loan) hπ)
      exact ⟨q, hq, .enterVirtualMutLoan hv hk hp⟩
  | enterFakeMutLoan hv hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.loan) hπ)
      exact ⟨q, hq, .enterFakeMutLoan hv hp⟩
  | cyclicMutLoan hv hr hi ih =>
      intro π₀ _
      obtain ⟨ρ, hρ, hr₀⟩ := hcyclic hr
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.cycle) hρ)
      exact ⟨q, hq, .cyclicMutLoan hv hr₀ hp⟩
  | enterReservedLoan hv hk hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.loan) hπ)
      exact ⟨q, hq, .enterReservedLoan hv hk hp⟩
  | enterActivatedResLoan hv hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.loan) hπ)
      exact ⟨q, hq, .enterActivatedResLoan hv hp⟩
  | enterActivatedResBorrow hv hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.loan) hπ)
      exact ⟨q, hq, .enterActivatedResBorrow hv hp⟩
  | cyclicResBorrow hv hP hk hr hi ih =>
      intro π₀ _
      obtain ⟨ρ, hρ, hr₀⟩ := hreserved hr
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.loan) hρ)
      exact ⟨q, hq, .cyclicResBorrow hv hP hk hr₀ hp⟩
  | enterVirtualBottom hv hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.bot) hπ)
      exact ⟨q, hq, .enterVirtualBottom hv hp⟩
  | enterDeadMutBorrow hv hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.bot) hπ)
      exact ⟨q, hq, .enterDeadMutBorrow hv hp⟩
  | enterDeadShrBorrow hv hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.bot) hπ)
      exact ⟨q, hq, .enterDeadShrBorrow hv hp⟩
  | fieldTuple hv hg hP hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.field _) hπ)
      exact ⟨q, hq, .fieldTuple hv hg hP hp⟩
  | fieldAdt hv hg hP hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.field _) hπ)
      exact ⟨q, hq, .fieldAdt hv hg hP hp⟩
  | fieldVariants hv hg hP hi ih =>
      intro π₀ hπ
      obtain ⟨q, hq, hp⟩ := ih (happend (PathElem.field _) hπ)
      exact ⟨q, hq, .fieldVariants hv hg hP hp⟩

/-- The shared content read below a visible shared loan. -/
theorem EnvRead.shrLoan_content {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v : Value} (h : EnvRead Ω π (.shrLoan vis ℓ α v)) :
    EnvRead Ω (π ++ [PathElem.loan]) v :=
  h.append (.shrLoan rfl rfl (.base rfl rfl))

private theorem Env.closedCycles_iff {Ω : Env} :
    Env.ClosedCycles Ω ↔
      ∀ {i : Nat} {v : Value}, Ω.lookup i = some v → v.ClosedCycles := by
  constructor
  · intro h i v hlook
    constructor
    · intro Q vis ℓ Α_c α f ts hr
      obtain ⟨π_b, β, p₀, p, c₀, c, inner, hb, hpos, hpre⟩ :=
        h.1 (EnvRead.base (π := ⟨i, Q⟩) hlook hr)
      obtain ⟨pos, P⟩ := π_b
      change pos = i at hpos
      subst pos
      cases hb with
      | base hlook' hr' =>
          have he : _ = v := Option.some.inj (hlook'.symm.trans hlook)
          subst he
          exact ⟨P, β, p₀, p, c₀, c, inner, hr', hpre⟩
    · intro Q ℓ Α_c β₀ β f₀ f p ts hr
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
    · intro π vis ℓ Α_c α f ts hr
      cases hr with
      | base hl hi =>
          obtain ⟨P, β, p₀, p, c₀, c, inner, hb, hpre⟩ := (h hl).1 hi
          exact ⟨⟨π.pos, P⟩, β, p₀, p, c₀, c, inner, .base hl hb, rfl, hpre⟩
    · intro π ℓ Α_c β₀ β f₀ f p ts hr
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

/-- **Descent coverage along a `deref γ` walk.** Start inside a visible shared
    loan, with `γ` live, at a place whose descent index
    `Ω.alphaAt` holds some lifetime `≥ γ`. Every step of a `deref γ` place
    evaluation keeps that property: syntactic steps either keep the index,
    insert a visible loan's lifetime, or filter it by a lifetime `≥ γ` (the side
    condition of the step); a shared-borrow jump lands in its loan, which is
    either visible (`≥ γ` by `sbToSl`) or hidden and then subsumed by the index
    (well-formedness); a cyclic jump resets the index to the stored set, which
    covers `γ` by the hypothesis `hjump` applied to the walk so far. -/
theorem PlaceEval.deref_covered {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {γ : Lifetime} (hlive : BC.LftLive Γ γ)
    {π_s : Path} {ℓ_s : LoanId} {g' : Lifetime} {v_s : Value}
    (hs : EnvRead Ω π_s (.shrLoan true ℓ_s (some g') v_s))
    (hjump :
      (∀ {π_a : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
          {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {Q : Projs} {w : Value},
          EnvRead Ω π_a (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
          PlaceEval (Env.hctx Γ Ω) Ω (π_s ++ [PathElem.loan]) v_s Q (.deref γ) w π_a →
          ∃ g'' : Lifetime, some g'' ∈ Α_c ∧ BC.LftLe (Env.hctx Γ Ω) (some γ) (some g'')) ∧
      (∀ {π_a : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
          {β_b : Option Lifetime} {τ_f_b₀ τ_f_b τ_p : BC.Ty} {τ_s_b : List BC.Ty}
          {Q : Projs} {w : Value},
          EnvRead Ω π_a (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b₀ τ_f_b τ_p τ_s_b) →
          PlaceEval (Env.hctx Γ Ω) Ω (π_s ++ [PathElem.loan]) v_s Q (.deref γ) w π_a →
          ∃ g'' : Lifetime, some g'' ∈ Α_c ∧ BC.LftLe (Env.hctx Γ Ω) (some γ) (some g'')))
    {π π' : Path} {v w : Value} {P : Projs} {k : Capa}
    (h : PlaceEval (Env.hctx Γ Ω) Ω π v P k w π') (hk : k = .deref γ)
    (hpre : ∃ Q, PlaceEval (Env.hctx Γ Ω) Ω (π_s ++ [PathElem.loan]) v_s Q (.deref γ) v π)
    (hcov : ∃ x ∈ Ω.alphaAt (Env.hctx Γ Ω) π, BC.LftLe (Env.hctx Γ Ω) (some γ) x) :
    ∃ x ∈ Ω.alphaAt (Env.hctx Γ Ω) π', BC.LftLe (Env.hctx Γ Ω) (some γ) x := by
  have hsl : EnvRead Ω (π_s ++ [PathElem.loan]) v_s :=
    PlaceEval.read_endpoint (Γ := Γ) (P := []) (k := .immut)
      (.enterSharedLoan rfl (fun hm => by cases hm) (.base rfl rfl)) hs
  have hliveH : BC.LftLive (Env.hctx Γ Ω) γ := (Env.hctx_live_mem_iff Γ Ω γ).mpr (Or.inl hlive)
  have hnotDead : ∀ {x : Option Lifetime}, BC.LftLe (Env.hctx Γ Ω) (some γ) x →
      ¬ BC.LftDead (Env.hctx Γ Ω) x :=
    fun hx hd => (hd.leDead hx).not_live hliveH
  have hfilter : ∀ {α₀ : Lifetime} {Α : BC.LftSet},
      BC.LftLe (Env.hctx Γ Ω) (some γ) (some α₀) →
      (∃ x ∈ Α, BC.LftLe (Env.hctx Γ Ω) (some γ) x) →
      ∃ x ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) (some α₀) Α,
        BC.LftLe (Env.hctx Γ Ω) (some γ) x := by
    intro α₀ Α hα₀ ⟨x, hx, hγx⟩
    exact ⟨some γ, BC.LftSet.mem_filterLe.mpr ⟨hliveH, hα₀, x, hx, hγx⟩,
      BC.LftLe.refl⟩
  induction h with
  | base hP hv =>
      exact hcov
  | ifThenElse hv _ ih =>
      subst hv
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.ifThenElse rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hcov
  | derefBox hv hP _ ih =>
      subst hv hP
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.derefBox rfl rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hcov
  | derefMutBorrow hv hP hallow _ ih =>
      subst hk
      rcases hallow with hm | hm | hm
      · cases hm
      · cases hm
      · cases hm
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      subst hv hP hk
      rcases hallow with hm | ⟨γ', hγ', hle'⟩
      · cases hm
      · injection hγ' with hγ'
        subst hγ'
        obtain ⟨Q, hQ⟩ := hpre
        have hr := hQ.read_endpoint hsl
        refine ih rfl ⟨_, hQ.then
          (.derefPinnedMutBorrow rfl rfl (.inr ⟨γ, rfl, hle'⟩) (.base rfl rfl))⟩ ?_
        rw [Env.alphaAt_append hr]
        exact hfilter hle' hcov
  | derefMutBorrowDerefCapa hv hP hk' hle' _ ih =>
      subst hv hP hk
      injection hk' with hγ
      subst hγ
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih rfl ⟨_, hQ.then
        (.derefMutBorrowDerefCapa rfl rfl rfl hle' (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hfilter hle' hcov
  | derefShrBorrow hv hread hallow _ ih =>
      subst hv hk
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih rfl ⟨_, hQ.then
        (.derefShrBorrow rfl hread hallow (.base rfl rfl))⟩ ?_
      obtain ⟨π_l, vis', β', v_l', hl', hα₀β, -⟩ := hwf.sbToSlH hr
      have hγβ : BC.LftLe (Env.hctx Γ Ω) (some γ) β' := by
        rcases hallow with hm | ⟨γ', hγ', hle''⟩
        · cases hm
        · injection hγ' with hγ'
          subst hγ'
          exact BC.LftLe.trans hle'' hα₀β
      obtain rfl := hwf.loanUnique hread hl' rfl rfl
      cases vis' with
      | true =>
          cases EnvRead.det hl' hread
          rw [Env.alphaAt_append hl']
          exact ⟨_, Finset.mem_insert_self _ _, hγβ⟩
      | false =>
          cases EnvRead.det hl' hread
          rw [Env.alphaAt_append hl']
          have hwfl := Env.wellFormed_read_at hwf.bindingsWf hl' hwf.declsWf
          rcases hwfl.1 rfl with ⟨-, hd⟩ | ⟨x, hx, hβx, -⟩
          · exact (hnotDead hγβ hd).elim
          · exact ⟨x, hx, BC.LftLe.trans hγβ hβx⟩
  | enterSharedLoan hv hne _ ih =>
      subst hv
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.enterSharedLoan rfl (fun hm => by cases hm) (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      obtain ⟨x, hx, hγx⟩ := hcov
      rename_i vis _ _ _ _ _
      cases vis with
      | true => exact ⟨x, Finset.mem_insert_of_mem hx, hγx⟩
      | false => exact ⟨x, hx, hγx⟩
  | enterVirtualMutLoan hv hallow _ ih =>
      subst hv
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.enterVirtualMutLoan rfl (Or.inr ⟨γ, rfl⟩) (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hcov
  | enterFakeMutLoan hv _ ih =>
      subst hv
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.enterFakeMutLoan rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hcov
  | cyclicMutLoan hv hborrow _ ih =>
      subst hv hk
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih rfl ⟨_, hQ.then
        (.cyclicMutLoan rfl hborrow (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hborrow]
      obtain ⟨g'', hg'', hγg''⟩ := hjump.1 hr hQ
      exact ⟨some g'', hg'', hγg''⟩
  | enterVirtualBottom hv _ ih =>
      subst hv
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.enterVirtualBottom rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hcov
  | enterDeadMutBorrow hv _ ih =>
      subst hv
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.enterDeadMutBorrow rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hcov
  | enterDeadShrBorrow hv _ ih =>
      subst hv
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.enterDeadShrBorrow rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hcov
  | enterActivatedResBorrow hv _ ih =>
      subst hv
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.enterActivatedResBorrow rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hcov
  | cyclicResBorrow hv hP hk' hloan _ ih =>
      subst hv hP hk
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih rfl ⟨_, hQ.then
        (.cyclicResBorrow rfl rfl hk' hloan (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hloan]
      obtain ⟨g'', hg'', hγg''⟩ := hjump.2 hr hQ
      exact ⟨some g'', hg'', hγg''⟩
  | enterReservedLoan hv hk' _ ih =>
      subst hv hk
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih rfl ⟨_, hQ.then
        (.enterReservedLoan rfl hk' (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      rcases hk' with hm | hm | hm | ⟨γ', hγ', hle'⟩
      · cases hm
      · cases hm
      · cases hm
      · injection hγ' with hγ'
        subst hγ'
        exact hfilter hle' hcov
  | enterActivatedResLoan hv _ ih =>
      subst hv
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.enterActivatedResLoan rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      exact hcov
  | fieldTuple hv hlookup hP _ ih =>
      subst hv hP
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.fieldTuple rfl hlookup rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      simpa only [Value.alphaAt, hlookup] using hcov
  | fieldAdt hv hlookup hP _ ih =>
      subst hv hP
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.fieldAdt rfl hlookup rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      simpa only [Value.alphaAt, hlookup] using hcov
  | fieldVariants hv hlookup hP _ ih =>
      subst hv hP
      obtain ⟨Q, hQ⟩ := hpre
      have hr := hQ.read_endpoint hsl
      refine ih hk ⟨_, hQ.then
        (.fieldVariants rfl hlookup rfl (.base rfl rfl))⟩ ?_
      rw [Env.alphaAt_append hr]
      simpa only [Value.alphaAt, hlookup] using hcov

end BorrowCheck.LLBCA

end
