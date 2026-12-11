module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem WriteRead.derefBox_inv {v out : Value} {Pi : PathElems}
    (h : WriteRead (.box v) (.deref :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp_all
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | deadShrBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
  | fieldVariants hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.derefMutBorrow_inv
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v out : Value} {Pi : PathElems}
    (h : WriteRead (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) (.deref :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp_all
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | deadShrBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
  | fieldVariants hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.shrLoan_inv
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v out : Value} {Pi : PathElems}
    (h : WriteRead (.shrLoan vis ℓ α v) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp_all
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | deadShrBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
  | fieldVariants hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.fakeMutLoan_inv
    {α : Option Lifetime} {v out : Value} {Pi : PathElems}
    (h : WriteRead (.fakeMutLoan α v) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp_all
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | deadShrBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
  | fieldVariants hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.fieldTuple_inv
    {vs : List Value} {i : Nat} {v_i out : Value} {Pi : PathElems}
    (hlookup : vs[i]? = some v_i)
    (h : WriteRead (.tuple vs) (.field i :: Pi) out) :
    WriteRead v_i Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | deadShrBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup' hPi hinner => simp_all

  | fieldAdt hv hlookup' hPi hinner => simp only [reduceCtorEq] at *
  | fieldVariants hv hlookup' hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.resLoan_inv {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty}
    {v out : Value} {Pi : PathElems}
    (h : WriteRead (.resLoan res ℓ α₀ α p v vis β₀ β f ts) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv hp hi =>
      cases hv
      cases hp
      exact hi
  | base hp hv => cases hp
  | derefBox hv | derefMutBorrow hv | shrLoan hv | fakeMutLoan hv | virtualBottom hv | deadMutBorrow hv | deadShrBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv => cases hv

private theorem WriteRead.fieldAdt_inv
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {i : Nat} {v_i out : Value} {Pi : PathElems}
    (hlookup : vs[i]? = some v_i)
    (h : WriteRead (.adt T n cons αs τs vs ηs ζ φ) (.field i :: Pi) out) :
    WriteRead v_i Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | deadShrBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup' hPi hinner => simp only [reduceCtorEq] at *
  | fieldAdt hv hlookup' hPi hinner => simp_all
  | fieldVariants hv hlookup' hPi hinner => simp_all

private theorem ToBC.tuple_set {vs : List Value} {τs : List BC.Ty}
    {i : Nat} {v : Value} {τ : BC.Ty}
    (hlen : vs.length = τs.length)
    (htos : ∀ j (hj : j < vs.length), vs[j].toBC = τs[j])
    (hto : v.toBC = τ) :
    (Value.tuple (vs.set i v)).toBC = .tuple (τs.set i τ) := by
  simp only [Value.toBC, List.map_set, Values.toBC_map_eq hlen htos, hto]

private theorem ToBC.cons_set {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {μs : List BC.Ty}
    {i : Nat} {v : Value} {μ : BC.Ty}
    (hlen : vs.length = μs.length)
    (htos : ∀ j (hj : j < vs.length), vs[j].toBC = μs[j])
    (hto : v.toBC = μ) :
    (Value.adt T n true αs τs (vs.set i v) ηs ζ φ).toBC =
      .cons T n τs (μs.set i μ) := by
  simp only [Value.toBC, List.map_set, Values.toBC_map_eq hlen htos, hto]

/-! ### §2.4 — realising a BC path inside an LLBC^α value

`toBC`'s hidden-SL case erases a hidden shared loan from the BC view, so a BC
path carries no projection for it, while `Write-SharedLoan` and
`PlaceProj-Enter-SharedLoan` enter a shared loan whatever its visibility. A BC
path is therefore **not** followed verbatim by LLBC^α: each hidden shared loan
crossed contributes one `loan` projection BC never emitted.

`Value.RealizesPath` is the resulting correspondence: `v.RealizesPath Pi Pi_l`
says that `Pi_l` is `ι(Pi)` with a `loan` element inserted at every hidden
shared loan met on the way down. The insertions must be tied to the *value*: a
purely list-level "insert `loan` anywhere" relation would also let a BC `loan`
step be matched against a visible loan while the extra `loan` is spent
elsewhere, and the alignment theorems are false for such a pairing. That is why
`Value.RealizesPath.step` carries the "not a hidden shared loan" guard. -/

/-- `v.HiddenPeel Pi_h w`: `w` is `v` with its leading *hidden* shared loans
    stripped off, `Pi_h` recording the `loan` projections crossed. -/
inductive Value.HiddenPeel : Value → PathElems → Value → Prop where
  /-- The value is not a hidden shared loan: nothing to strip. -/
  | done : ∀ {v w : Value} {Pi_h : PathElems},
      (∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
        v ≠ .shrLoan false ℓ α u) →
      Pi_h = [] → w = v →
      Value.HiddenPeel v Pi_h w
  /-- Cross one hidden shared loan. -/
  | loan : ∀ {v u w : Value} {ℓ : LoanId} {α : Option Lifetime}
      {Pi_h Q : PathElems},
      v = .shrLoan false ℓ α u →
      Pi_h = PathElem.loan :: Q →
      Value.HiddenPeel u Q w →
      Value.HiddenPeel v Pi_h w

/-- Runtime children whose writes change the corresponding BC component.
    Opaque snapshots and activated wrapper payloads are deliberately excluded. -/
def Value.ImagePathStep : Value → PathElem → Prop
  | .box _, .deref | .mutBorrow .., .deref => True
  | .fakeMutLoan .., .loan | .shrLoan true .., .loan | .resLoan true .., .loan => True
  | .tuple _, .field _ | .adt _ _ true _ _ _ _ _ _, .field _ => True
  | _, _ => False

/-- `v.RealizesPath Pi Pi_l`: the LLBC^α path `Pi_l` *realises* the BC path
    `Pi` inside `v` — it is `ι(Pi)` with one `loan` element inserted at each
    hidden shared loan traversed. -/
inductive Value.RealizesPath : Value → BC.PathElems → PathElems → Prop where
  /-- A hidden shared loan is invisible to BC but still costs a projection. -/
  | hidden : ∀ {v u : Value} {ℓ : LoanId} {α : Option Lifetime}
      {Pi : BC.PathElems} {Pi_l Q : PathElems},
      v = .shrLoan false ℓ α u →
      Pi_l = PathElem.loan :: Q →
      Value.RealizesPath u Pi Q →
      Value.RealizesPath v Pi Pi_l
  /-- The BC path is exhausted. -/
  | nil : ∀ {v : Value} {Pi : BC.PathElems} {Pi_l : PathElems},
      Pi = [] → Pi_l = [] →
      Value.RealizesPath v Pi Pi_l
  /-- A genuine BC step, matched by its injection. -/
  | step : ∀ {v c : Value} {e : BC.PathElem}
      {Pi Pi₀ : BC.PathElems} {Pi_l Q : PathElems},
      (∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
        v ≠ .shrLoan false ℓ α u) →
      Pi = e :: Pi₀ →
      v.childAt e.toLLBCA = some c →
      Pi_l = e.toLLBCA :: Q →
      Value.RealizesPath c Pi₀ Q →
      v.ImagePathStep e.toLLBCA →
      Value.RealizesPath v Pi Pi_l

/-- The peeled value is not itself a hidden shared loan. -/
theorem Value.HiddenPeel.notHidden {v w : Value} {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w) :
    ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      w ≠ .shrLoan false ℓ α u := by
  induction h with
  | done hguard _ hw => subst hw; exact hguard
  | loan _ _ _ ih => exact ih

/-- Everything the peel crosses is a `loan` projection. -/
theorem Value.HiddenPeel.mem_loan {v w : Value} {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w) :
    ∀ e ∈ Pi_h, e = PathElem.loan := by
  induction h with
  | done _ hPi _ => subst hPi; simp
  | loan _ hPi _ ih =>
      subst hPi
      intro e he
      rcases List.mem_cons.mp he with he | he
      · exact he
      · exact ih e he

/-- A hidden shared loan is erased by `toBC`, so the peel preserves the BC
    image. -/
theorem ToBC.of_hiddenShrLoan {ℓ : LoanId} {α : Option Lifetime}
    {u : Value} {σ : BC.Ty}
    (h : (Value.shrLoan false ℓ α u).toBC = σ) : u.toBC = σ := by
  simpa only [Value.toBC] using h

/-- Rebuild a hidden shared loan around a value with the same BC image. -/
theorem ToBC.hiddenShrLoan {ℓ : LoanId} {α : Option Lifetime}
    {u : Value} {σ : BC.Ty} (h : u.toBC = σ) :
    (Value.shrLoan false ℓ α u).toBC = σ := by
  simpa only [Value.toBC] using h

theorem Value.HiddenPeel.toBC {v w : Value} {Pi_h : PathElems} {σ : BC.Ty}
    (h : Value.HiddenPeel v Pi_h w) (hto : v.toBC = σ) : w.toBC = σ := by
  induction h with
  | done _ _ hw => subst hw; exact hto
  | loan hv _ _ ih =>
      subst hv
      exact ih (ToBC.of_hiddenShrLoan hto)

theorem Value.HiddenPeel.wellFormed {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v w : Value} {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    w.WellFormed D Δ Γ Α allowDead := by
  induction h with
  | done _ _ hw => subst hw; exact hwf
  | loan hv _ _ ih =>
      subst hv
      simp only [Value.WellFormed, Bool.false_eq_true, if_false] at hwf
      exact ih hwf.2

theorem Value.HiddenPeel.allValidLifetimes {Γ : BC.LftCtx} {v w : Value}
    {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w) (hal : v.AllValidLifetimes Γ) :
    w.AllValidLifetimes Γ := by
  induction h with
  | done _ _ hw => subst hw; exact hal
  | loan hv _ _ ih =>
      subst hv
      exact ih hal.2

theorem Value.HiddenPeel.envRead {Ω : Env} {π : Path} {v w : Value}
    {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w) (hrd : EnvRead Ω π v) :
    EnvRead Ω ⟨π.pos, π.projs ++ Pi_h⟩ w := by
  induction h generalizing π with
  | done _ hPi hw =>
      subst hPi
      subst hw
      simpa using hrd
  | @loan v u w ℓ α _ Q hv hPi _ ih =>
      subst hv
      subst hPi
      have hstep :
          EnvRead Ω ⟨π.pos, π.projs ++ [PathElem.loan]⟩ u := by
        obtain ⟨pos, projs⟩ := π
        exact hrd.append (Read.shrLoan rfl rfl (.base rfl rfl))
      simpa [List.append_assoc] using ih hstep

theorem Value.HiddenPeel.unfoldedPath {v w : Value} {Pi_h Pi_l : PathElems}
    (h : Value.HiddenPeel v Pi_h w) (hup : w.UnfoldedPath Pi_l) :
    v.UnfoldedPath (Pi_h ++ Pi_l) := by
  induction h with
  | done _ hPi hw => subst hPi; subst hw; simpa using hup
  | loan hv hPi _ ih =>
      subst hv
      subst hPi
      exact Value.UnfoldedPath.step rfl (by simp [Value.childAt])
        (by simp) (ih hup)

theorem Value.HiddenPeel.realizesPath {v w : Value} {Pi_h Pi_l : PathElems}
    {Pi : BC.PathElems}
    (h : Value.HiddenPeel v Pi_h w) (hreal : w.RealizesPath Pi Pi_l) :
    v.RealizesPath Pi (Pi_h ++ Pi_l) := by
  induction h with
  | done _ hPi hw => subst hPi; subst hw; simpa using hreal
  | loan hv hPi _ ih =>
      subst hv
      subst hPi
      exact Value.RealizesPath.hidden rfl rfl (ih hreal)

theorem Value.HiddenPeel.placeEval {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v w v' : Value} {Pi_h : PathElems} {P : BC.Projs} {k : Capa}
    (h : Value.HiddenPeel v Pi_h w) (hk : k ≠ .mut)
    (hpe : PlaceEval Γ Ω ⟨π.pos, π.projs ++ Pi_h⟩ w P k v' π') :
    PlaceEval Γ Ω π v P k v' π' := by
  induction h generalizing π with
  | done _ hPi hw =>
      subst hPi
      subst hw
      simpa using hpe
  | loan hv hPi _ ih =>
      subst hv
      subst hPi
      refine PlaceEval.enterSharedLoan (π := π) rfl hk (ih ?_)
      simpa [List.append_assoc] using hpe

/-- Every element of a realising path is `loan` or the injection of a BC
    projection; in particular the LLBC^α-only projections never occur. -/
theorem Value.RealizesPath.mem_cases {v : Value} {Pi : BC.PathElems}
    {Pi_l : PathElems} (h : v.RealizesPath Pi Pi_l)
    {e : PathElem} (he : e ∈ Pi_l) :
    e = .deref ∨ e = .loan ∨ ∃ i, e = .field i := by
  induction h with
  | hidden _ hPi_l _ ih =>
      subst hPi_l
      rcases List.mem_cons.mp he with he | he
      · exact Or.inr (Or.inl he)
      · exact ih he
  | nil _ hPi_l => subst hPi_l; simp at he
  | @step v c e' Pi Pi₀ Pi_l Q hg hp hc hPi_l hi hs ih =>
      subst hPi_l
      rcases List.mem_cons.mp he with he | he
      · subst he
        cases e' with
        | deref => exact Or.inl rfl
        | loan => exact Or.inr (Or.inl rfl)
        | field i => exact Or.inr (Or.inr ⟨i, rfl⟩)
      · exact ih he

theorem Value.RealizesPath.bot_not_mem {v : Value} {Pi : BC.PathElems}
    {Pi_l : PathElems} (h : v.RealizesPath Pi Pi_l) :
    PathElem.bot ∉ Pi_l := by
  intro hmem
  rcases h.mem_cases hmem with he | he | ⟨i, he⟩
  · simp at he
  · simp at he
  · simp at he

theorem Value.RealizesPath.var_not_mem {v : Value} {Pi : BC.PathElems}
    {Pi_l : PathElems} (h : v.RealizesPath Pi Pi_l) :
    PathElem.var ∉ Pi_l := by
  intro hmem
  rcases h.mem_cases hmem with he | he | ⟨i, he⟩
  · simp at he
  · simp at he
  · simp at he

theorem Value.RealizesPath.cycle_not_mem {v : Value} {Pi : BC.PathElems}
    {Pi_l : PathElems} (h : v.RealizesPath Pi Pi_l) :
    PathElem.cycle ∉ Pi_l := by
  intro hmem
  rcases h.mem_cases hmem with he | he | ⟨i, he⟩
  · simp at he
  · simp at he
  · simp at he

/-- Inversion of `Value.RealizesPath` at an exhausted BC path. -/
theorem Value.RealizesPath.nil_inv {v : Value} {Pi_l : PathElems}
    (h : v.RealizesPath [] Pi_l)
    (hguard : ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      v ≠ .shrLoan false ℓ α u) :
    Pi_l = [] := by
  cases h with
  | hidden hv _ _ => exact absurd hv (hguard _ _ _)
  | nil _ hPi_l => exact hPi_l
  | step _ hPi _ _ _ => simp at hPi

/-- Inversion of `Value.RealizesPath` at a BC step. -/
theorem Value.RealizesPath.cons_inv {v : Value} {e : BC.PathElem}
    {Pi₀ : BC.PathElems} {Pi_l : PathElems}
    (h : v.RealizesPath (e :: Pi₀) Pi_l)
    (hguard : ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      v ≠ .shrLoan false ℓ α u) :
    ∃ (c : Value) (Q : PathElems),
      v.childAt e.toLLBCA = some c ∧ Pi_l = e.toLLBCA :: Q ∧
        c.RealizesPath Pi₀ Q := by
  cases h with
  | hidden hv _ _ => exact absurd hv (hguard _ _ _)
  | nil hPi _ => simp at hPi
  | step _ hPi hc' hPi_l hinner =>
      injection hPi with he hPi₀
      subst he
      subst hPi₀
      exact ⟨_, _, hc', hPi_l, hinner⟩

theorem Value.RealizesPath.imageStep {v : Value} {e : BC.PathElem}
    {Pi : BC.PathElems} {Pi_l : PathElems} (h : v.RealizesPath (e :: Pi) Pi_l)
    (hguard : ∀ ℓ α u, v ≠ .shrLoan false ℓ α u) :
    v.ImagePathStep e.toLLBCA := by
  cases h with
  | hidden hv hp hi => exact (hguard _ _ _ hv).elim
  | nil hp hq => cases hp
  | step hg hp hc hq hi hs =>
      injection hp
      subst_vars
      exact hs

/-- Inversion of `Value.RealizesPath` at a BC step, when the child is known. -/
theorem Value.RealizesPath.tail {v c : Value} {e : BC.PathElem}
    {Pi₀ : BC.PathElems} {Pi_l : PathElems}
    (h : v.RealizesPath (e :: Pi₀) Pi_l)
    (hguard : ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      v ≠ .shrLoan false ℓ α u)
    (hc : v.childAt e.toLLBCA = some c) :
    ∃ Q, Pi_l = e.toLLBCA :: Q ∧ c.RealizesPath Pi₀ Q := by
  obtain ⟨c', Q, hc', hPi_l, hinner⟩ := h.cons_inv hguard
  rw [hc'] at hc
  injection hc with hc
  subst hc
  exact ⟨Q, hPi_l, hinner⟩

/-- Every value has a hidden-loan peel. -/
theorem Value.exists_hiddenPeel (v : Value) :
    ∃ (Pi_h : PathElems) (w : Value), Value.HiddenPeel v Pi_h w := by
  generalize hn : sizeOf v = n
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
      by_cases hcase :
          ∃ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
            v = .shrLoan false ℓ α u
      · obtain ⟨ℓ, α, u, rfl⟩ := hcase
        obtain ⟨Pi_h, w, hpeel⟩ :=
          ih (sizeOf u) (by subst hn; simp; omega) u rfl
        exact ⟨_, w, Value.HiddenPeel.loan rfl rfl hpeel⟩
      · exact ⟨[], v,
          Value.HiddenPeel.done (fun ℓ α u hv => hcase ⟨ℓ, α, u, hv⟩) rfl rfl⟩

/-- The three hidden-loan alternatives of the `ToBC` inversions are all
    impossible once the leading hidden shared loans have been peeled off.

    No `WriteRead` rule has a mutable loan — concrete or cyclic — as its source,
    so the two hidden-ML alternatives of `toBC` are refuted outright; the
    third is refuted by the peel guard. -/
private theorem reserved_image_step {v : Value} {τ : BC.Ty} {e : PathElem}
    (hr : v.ReservedImage τ) (hs : v.ImagePathStep e) :
    ∃ α p c β f, τ = .resLoan α p c β f := by
  cases v with
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      cases res with
      | false =>
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.ImagePathStep] at hs
      | true =>
          exact ⟨α, p, c.toBC, β, latestFuture f ts,
            by simpa only [Value.toBC] using hr.1.symm⟩
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.ImagePathStep] at hs
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | variants | bot
  | ifThenElse | fnPtr =>
      simp [Value.ReservedImage] at hr

private theorem writeRead_hidden_elim {v out : Value} {τ : BC.Ty}
    {p : PathElem} {Pi : PathElems}
    (hguard : ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      v ≠ .shrLoan false ℓ α u)
    (hhidden : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ ∨ v.HiddenShrLoan τ ∨
      v.ReservedImage τ)
    (hread : WriteRead v (p :: Pi) out) (hs : v.ImagePathStep p)
    (hplain : match τ with | .resLoan .. => False | _ => True) :
    False := by
  rcases hhidden with hmut | hcyc | hshr | hres
  · obtain ⟨ℓ, α₀, α, τ_f, τs, rfl, -⟩ := hmut
    cases hread with
    | base hPi _ => simp at hPi
    | _ => simp only [reduceCtorEq] at *
  · obtain ⟨ℓ, Α_c, α, τ_f, τs, rfl, -⟩ := hcyc
    cases hread with
    | base hPi _ => simp at hPi
    | _ => simp only [reduceCtorEq] at *
  · obtain ⟨ℓ, α, w, hv, -⟩ := hshr
    exact hguard ℓ α w hv
  · obtain ⟨α, p, c, β, f, rfl⟩ := reserved_image_step hres hs
    exact hplain

private theorem imageStep_resLoan_inv {v : Value} {α β : Option BC.LftVar}
    {p c f : BC.Ty}
    (hs : v.ImagePathStep .loan) (hto : v.toBC = .resLoan α p c β f) :
    ∃ ℓ α₀ α_l v_c vis β₀ β_l f_l ts,
      v = .resLoan true ℓ α₀ α_l p v_c vis β₀ β_l f_l ts ∧ α = BC.LftVar.ofOpt α_l ∧
      β = BC.LftVar.ofOpt β_l ∧ v_c.toBC = c ∧ latestFuture f_l ts = f := by
  cases v with
  | resLoan res ℓ α₀ α_l p_l v_c vis β₀ β_l f_l ts =>
      cases res with
      | false => simp [Value.ImagePathStep] at hs
      | true =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt] at hto
          obtain ⟨rfl, rfl, hc, rfl, hf⟩ := hto
          exact ⟨ℓ, α₀, α_l, v_c, vis, β₀, β_l, f_l, ts, rfl, rfl, rfl, hc, hf⟩
  | fakeMutLoan => simp [Value.toBC] at hto
  | shrLoan vis =>
      cases vis with
      | false => simp [Value.ImagePathStep] at hs
      | true => simp [Value.toBC] at hto
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | box | adt | variants | bot | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse | fnPtr =>
      simp [Value.ImagePathStep] at hs

/-- **Peel the leading hidden shared loans off a write.**

    A hidden shared loan is erased by `toBC`'s hidden-SL case and rebuilt
    unchanged by `Write-SharedLoan`, so the whole alignment obligation is
    unaffected by it. This reduces `write_toBC_along_access` to the case where
    the source value is not a hidden shared loan, which is where the BC
    derivation can be inspected. -/
private theorem realizesPath_peel {nv : Value} {old_r new_r' : BC.Ty}
    {Pi : BC.PathElems}
    (hnil : Pi = [] → nv.toBC = new_r')
    (hstep : ∀ (o n r : Value) (Q : PathElems),
      (∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
        o ≠ .shrLoan false ℓ α u) →
      o.toBC = old_r → WriteRead o Q r → Write o Q nv n →
      o.RealizesPath Pi Q → n.toBC = new_r') :
    ∀ {old_l : Value} {Pi_l : PathElems}, old_l.RealizesPath Pi Pi_l →
      ∀ {new_l read_l : Value}, old_l.toBC = old_r →
        WriteRead old_l Pi_l read_l → Write old_l Pi_l nv new_l →
        new_l.toBC = new_r' := by
  intro old_l Pi_l hreal
  induction hreal with
  | @hidden v u ℓ α _ _ Q hv hPi_l _ ih =>
      intro new_l read_l hto hread hwl
      subst hv
      subst hPi_l
      cases hwl with
      | @shrLoan _ _ _ inner inner' vis ℓ' β _ _ hvl hpL hout hwl' =>
          injection hvl with hvis' hℓ' hβ hu
          subst hvis'
          subst hℓ'
          subst hβ
          subst hu
          injection hpL with _ hQ
          subst hQ
          subst hout
          exact ToBC.hiddenShrLoan
            (ih hnil hstep (ToBC.of_hiddenShrLoan hto) hread.shrLoan_inv hwl')
      | _ => simp only [reduceCtorEq] at *
  | nil hPi hPi_l =>
      intro new_l read_l _ _ hwl
      subst hPi_l
      cases hwl with
      | base _ hout => subst hout; exact hnil hPi
      | _ => simp only [reduceCtorEq] at *
  | @step v c e _ _ _ Q hguard hPi hc hPi_l hinner hs _ =>
      intro new_l read_l hto hread hwl
      exact hstep v new_l read_l _ hguard hto hread hwl
        (Value.RealizesPath.step hguard hPi hc hPi_l hinner hs)

/-- **A BC write is mirrored by the LLBC^α write along a realising path.**

    §2.4: the LLBC^α path is no longer pinned to `ι(Π)` — it only has to
    *realise* `Π` (`Value.RealizesPath`), i.e. be `ι(Π)` with a `loan` inserted
    at each hidden shared loan crossed. Those loans are erased by
    `toBC`'s hidden-SL case and rebuilt unchanged by `Write-SharedLoan`, so
    they do not disturb the correspondence. -/
theorem write_toBC_along_access {Γ : BC.LftCtx}
    {nv old_l new_l : Value} {nt old_r new_r new_r' : BC.Ty}
    {P : BC.Projs} {Pi : BC.PathElems} {Pi_l : PathElems}
    {k : BC.Capa} {read_l : Value}
    (hacc : BC.Ty.PlaceProj Γ old_r P k nt Pi)
    (hk : k = .mut ∨ k = .noDerefShr)
    (hto_old : old_l.toBC = old_r) (hto_new : nv.toBC = new_r)
    (hread : WriteRead old_l Pi_l read_l)
    (hwl : Write old_l Pi_l nv new_l)
    (hwr : BC.Ty.Write old_r Pi new_r new_r')
    (hreal : old_l.RealizesPath Pi Pi_l) :
    new_l.toBC = new_r' := by
  induction hacc generalizing old_l new_l new_r' read_l Pi_l with
  | enterResLoan hv hl hkne hP hPi hi ih =>
      subst hv; subst hP; subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hto_old hread hwl hreal
      have himage := hreal.imageStep hguard
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard
      obtain ⟨ℓ, α₀, α_l, v_c, vis, β₀, β_l, f_l, ts, rfl, hα, hβ, hto_c, hto_f⟩ :=
        imageStep_resLoan_inv himage hto_old
      rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα hβ
      subst hα hβ
      simp only [BC.PathElem.toLLBCA, Value.childAt, Option.some.injEq] at hchild
      subst hchild
      cases hwl with
      | resLoan hv hp ho hw =>
          cases hv; cases hp
          subst ho
          cases hwr with
          | resLoan hv hp ho hb =>
              injection hv with h1 h2 h3 h4 h5
              rw [BC.LftVar.monadLift_inj] at h1 h4
              subst h1 h2 h3 h4 h5
              cases hp
              subst ho
              have he := ih hk hto_c hread.resLoan_inv hw hb hrealInner
              simp only [Value.toBC, he, hto_f, BC.LftVar.monadLift_eq_ofOpt]
          | empty hp hv => cases hp
          | derefBox hv | mutBorrow hv | shrBorrow hv | mutLoan hv
          | shrLoan hv | fieldTuple hv | fieldCons hv => cases hv
      | base hp hv => cases hp
      | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | bot hv | deadShrBorrow hv | deadMutBorrow hv | shrLoan hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv
  | base hP hnt hPi =>
      subst hP
      subst hnt
      subst hPi
      have hnew : nv.toBC = new_r' := by
        cases hwr with
        | resLoan _ hp _ _ => simp at hp
        | empty _ hout =>
            subst hout
            exact hto_new
        | derefBox _ hp _ _ => simp at hp
        | mutBorrow _ hp _ _ => simp at hp
        | shrBorrow _ hp _ _ => simp at hp
        | mutLoan _ hp _ _ => simp at hp
        | shrLoan _ hp _ _ => simp at hp
        | fieldTuple _ _ hp _ _ => simp at hp
        | fieldCons _ _ hp _ _ => simp at hp
      refine realizesPath_peel (fun _ => hnew) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard _ _ hwl hreal
      obtain rfl := hreal.nil_inv hguard
      cases hwl with
      | base _ hout =>
          subst hout
          exact hnew
      | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hto_old hread hwl hreal
      have himage := hreal.imageStep hguard
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard
      simp only [BC.PathElem.toLLBCA] at hchild hread hwl
      obtain ⟨v_inner, rfl, hto_inner⟩ :=
        (toBC_box_inv (.of_childAt hchild) hto_old).resolve_right
          (fun hhidden => writeRead_hidden_elim hguard hhidden hread himage trivial)
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst hchild
      cases hwl with
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | ifThenElse hv => cases hv
      | var h _ _ _ => simp at h
      | derefBox hvl hpL hout hwl' =>
          injection hvl with hv
          subst hv
          injection hpL with _ hPi
          subst hPi
          subst hout
          cases hwr with
          | resLoan hv => cases hv
          | derefBox hvr hpr hout hwr' =>
              injection hvr with hτ
              subst hτ
              injection hpr with _ hPiR
              subst hPiR
              subst hout
              have he := ih hk hto_inner hread.derefBox_inv hwl' hwr' hrealInner
              simp only [Value.toBC, he]
          | empty hp _ => simp at hp
          | mutBorrow h _ _ _ => simp at h
          | shrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
          | fieldTuple h _ _ _ _ => simp at h
          | fieldCons h _ _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefMutBorrow h _ _ _ => simp at h
      | pinnedMutBorrow h _ _ _ => simp at h
      | cyclicMutBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | deadMutBorrow h _ _ _ => simp at h
      | deadShrBorrow h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h
      | fieldTuple h _ _ _ _ => simp at h
      | fieldAdt h _ _ _ _ => simp at h
      | fieldVariants h _ _ _ _ => simp at h
  | enterMutLoan hv hdead hP hPi hinner ih =>
      subst hv
      subst hP
      subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hto_old hread hwl hreal
      have himage := hreal.imageStep hguard
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard
      simp only [BC.PathElem.toLLBCA] at hchild hread hwl
      rcases toBC_mutLoan_inv (.of_childAt hchild) hto_old with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, -, hlatest⟩ |
        ⟨ℓ, Α_c, α, τ_f, τs, rfl, -, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, -, hlatest⟩ |
        ⟨α', v_inner, rfl, hα', hto_inner⟩ | hhidden
      · cases hread with
        | ifThenElse hv => cases hv
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv => cases hv
        | base hPi hout => simp at *
        | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
        | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
        | deadMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | deadShrBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldVariants hv hlookup hPi hinner => simp only [reduceCtorEq] at *
      · cases hread with
        | ifThenElse hv => cases hv
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv => cases hv
        | base hPi hout => simp at *
        | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
        | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
        | deadMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | deadShrBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldVariants hv hlookup hPi hinner => simp only [reduceCtorEq] at *
      · cases hread with
        | ifThenElse hv => cases hv
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv => cases hv
        | base hPi hout => simp at *
        | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
        | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
        | deadMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | deadShrBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldVariants hv hlookup hPi hinner => simp only [reduceCtorEq] at *
      · rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα'
        subst hα'
        simp only [Value.childAt, Option.some.injEq] at hchild
        subst hchild
        cases hwl with
        | fakeMutLoan hvl hpL hout hwl' =>
            injection hvl with hα hv
            subst hα
            subst hv
            injection hpL with _ hPi
            subst hPi
            subst hout
            cases hwr with
            | mutLoan hvr hpR hout hwr' =>
                injection hvr with hα hτ
                rw [BC.LftVar.monadLift_inj] at hα
                subst hα
                subst hτ
                injection hpR with _ hPiR
                subst hPiR
                subst hout
                have he := ih hk hto_inner hread.fakeMutLoan_inv hwl' hwr' hrealInner
                simp only [Value.toBC, he, BC.LftVar.monadLift_eq_ofOpt]
            | _ => simp only [reduceCtorEq] at *
        | _ => simp at *
      · /- `toBC`'s hidden-ML case: the source is a hidden mutable loan, which no
           `WriteRead` rule can enter. -/
        exact (writeRead_hidden_elim hguard hhidden hread himage trivial).elim
  | derefMutBorrow hv hP hPi _ _ ih =>
      subst hv
      subst hP
      subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hto_old hread hwl hreal
      have himage := hreal.imageStep hguard
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard
      simp only [BC.PathElem.toLLBCA] at hchild hread hwl
      rcases toBC_mutBorrow_inv (α := some _) (.of_childAt hchild) hto_old with
        ⟨ℓ, α₀, τ_p₀, v_cur, rfl, hto_cur⟩ | ⟨τ_p_0, τ_c_0, v?, rfl⟩ | ⟨ℓ, Α_c, τ_p_0, τ_c_0, v_c, rfl⟩ | hhidden
      · simp only [Value.childAt, Option.some.injEq] at hchild
        subst hchild
        cases hwl with
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
        | ifThenElse hv => cases hv
        | var h _ _ _ => simp at h
        | derefMutBorrow hvl hpL hout hwl' =>
            injection hvl with hℓ hα₀ hα hτ₀ hτ hcur
            subst hℓ
            subst hα₀
            subst hα
            subst hτ₀
            subst hτ
            subst hcur
            injection hpL with _ hPi
            subst hPi
            subst hout
            cases hwr with
            | resLoan hv => cases hv
            | mutBorrow hvr hpr hout hwr' =>
                injection hvr with hαR hpR hcR
                rw [BC.LftVar.some_free_eq_monadLift] at hαR
                subst hαR
                subst hpR
                subst hcR
                injection hpr with _ hPiR
                subst hPiR
                subst hout
                have he := ih hk hto_cur hread.derefMutBorrow_inv hwl' hwr' hrealInner
                simp only [Value.toBC, he, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]
            | empty hp _ => simp at hp
            | derefBox h _ _ _ => simp at h
            | shrBorrow h _ _ _ => simp at h
            | mutLoan h _ _ _ => simp at h
            | shrLoan h _ _ _ => simp at h
            | fieldTuple h _ _ _ _ => simp at h
            | fieldCons h _ _ _ _ => simp at h
        | pinnedMutBorrow hvl _ _ _ => cases hvl
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | cyclicMutBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | deadMutBorrow h _ _ _ => simp at h
        | deadShrBorrow h _ _ _ => simp at h
        | shrLoan h _ _ _ => simp at h
        | fieldTuple h _ _ _ _ => simp at h
        | fieldAdt h _ _ _ _ => simp at h
        | fieldVariants h _ _ _ _ => simp at h
      · cases hwl with
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
        | ifThenElse hv => cases hv
        | var h _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | derefMutBorrow h _ _ _ => simp at h
        | pinnedMutBorrow h _ _ _ => simp at h
        | cyclicMutBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | deadMutBorrow _ hp _ _ => simp at hp
        | deadShrBorrow _ hp _ _ => simp at hp
        | shrLoan h _ _ _ => simp at h
        | fieldTuple h _ _ _ _ => simp at h
        | fieldAdt h _ _ _ _ => simp at h
        | fieldVariants h _ _ _ _ => simp at h
      · /- A cyclic mutable borrow has ended, so no `Write` enters it through a
           `deref`; only a `cycle` projection can, and BC has none. -/
        cases hwl with
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
        | ifThenElse hv => cases hv
        | base => simp_all
        | var => simp_all
        | derefBox => simp_all
        | derefMutBorrow => simp_all
        | pinnedMutBorrow => simp_all
        | cyclicMutBorrow => simp_all
        | virtualMutLoan => simp_all
        | fakeMutLoan => simp_all
        | bot => simp_all
        | deadMutBorrow => simp_all
        | deadShrBorrow => simp_all
        | shrLoan => simp_all
        | fieldTuple => simp_all
        | fieldAdt => simp_all
        | fieldVariants => simp_all
      · /- `toBC`'s hidden-ML case: the source is a hidden mutable loan, which no
           `WriteRead` rule can enter. -/
        rcases hhidden with ⟨_, _, _, _, rfl⟩ | hhidden
        · /- No `WriteRead` rule enters a pinned mutable borrow. -/
          cases hread with
          | base h _ => simp at h
          | ifThenElse h _ _ | derefBox h _ _ | derefMutBorrow h _ _ | shrLoan h _ _
          | fakeMutLoan h _ _ | resLoan h _ _ | activatedResLoan h _ _
          | activatedResBorrow h _ _ | virtualBottom h _ _ => simp at h
          | deadMutBorrow h _ _ | deadShrBorrow h _ _ => simp at h
          | fieldTuple h _ _ _ | fieldAdt h _ _ _ | fieldVariants h _ _ _ => simp at h
        exact (writeRead_hidden_elim hguard hhidden hread himage trivial).elim
  | derefShrBorrow _ _ _ hallow _ _ =>
      rcases hk with hk | hk
      · subst hk
        rcases hallow with h | ⟨β, h, _⟩
        · cases h
        · cases h
      · subst hk
        rcases hallow with h | ⟨β, h, _⟩
        · cases h
        · cases h
  | enterShrLoan hv hkne hP hPi _ ih =>
      rcases hk with hk | hk
      · exact absurd hk hkne
      · subst hv
        subst hP
        subst hPi
        refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
        clear hreal hto_old hread hwl old_l new_l read_l Pi_l
        intro old_l new_l read_l Pi_l hguard hto_old hread hwl hreal
        have himage := hreal.imageStep hguard
        obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard
        simp only [BC.PathElem.toLLBCA] at hchild hread hwl
        obtain ⟨α', hα', ℓ, v_inner, rfl, hto_inner⟩ :=
          (toBC_shrLoan_inv_lftVar (.of_childAt hchild) hto_old).resolve_right
            (fun hhidden => writeRead_hidden_elim hguard hhidden hread himage trivial)
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα'
        subst hα'
        simp only [Value.childAt, Option.some.injEq] at hchild
        subst hchild
        cases hwl with
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
        | ifThenElse hv => cases hv
        | var h _ _ _ => simp at h
        | shrLoan hvl hpL hout hwl' =>
            injection hvl with hvisEq hℓ hα hv
            subst hvisEq
            subst hℓ
            subst hα
            subst hv
            injection hpL with _ hPi
            subst hPi
            subst hout
            cases hwr with
            | resLoan hv => cases hv
            | shrLoan hvr hpR hout hwr' =>
                injection hvr with hα hτ
                rw [BC.LftVar.monadLift_inj] at hα
                subst hα
                subst hτ
                injection hpR with _ hPiR
                subst hPiR
                subst hout
                have he := ih (Or.inr hk) hto_inner hread.shrLoan_inv hwl' hwr' hrealInner
                simp only [Value.toBC, he, BC.LftVar.monadLift_eq_ofOpt]
            | empty hp _ => simp at hp
            | derefBox h _ _ _ => simp at h
            | mutBorrow h _ _ _ => simp at h
            | shrBorrow h _ _ _ => simp at h
            | mutLoan h _ _ _ => simp at h
            | fieldTuple h _ _ _ _ => simp at h
            | fieldCons h _ _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | derefMutBorrow h _ _ _ => simp at h
        | pinnedMutBorrow h _ _ _ => simp at h
        | cyclicMutBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | deadMutBorrow h _ _ _ => simp at h
        | deadShrBorrow h _ _ _ => simp at h
        | fieldTuple h _ _ _ _ => simp at h
        | fieldAdt h _ _ _ _ => simp at h
        | fieldVariants h _ _ _ _ => simp at h
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      subst hv
      subst hP
      subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hto_old hread hwl hreal
      have himage := hreal.imageStep hguard
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard
      simp only [BC.PathElem.toLLBCA] at hchild hread hwl
      obtain ⟨vs, rfl, hlen, htos⟩ :=
        (toBC_tuple_inv (.of_childAt hchild) hto_old).resolve_right
          (fun hhidden => writeRead_hidden_elim hguard hhidden hread himage trivial)
      simp only [Value.childAt] at hchild
      obtain ⟨hiType, hgetType⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hiValue : component < vs.length := by omega
      have htoComponent := htos component hiValue hiType
      rw [hgetType] at htoComponent
      cases hwl with
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | ifThenElse hv => cases hv
      | var h _ _ _ => simp at h
      | fieldAdt h _ _ _ _ => simp at h
      | fieldVariants h _ _ _ _ => simp at h
      | @fieldTuple _ _ _ vi vi' sourceValues sourceIndex
          _ innerPath hvl hlookupL hpL hout hwl' =>
          injection hvl with hvalues
          subst sourceValues
          injection hpL with hheadL hpathL
          injection hheadL with hiL
          subst innerPath
          subst new_l
          cases hwr with
          | resLoan hv => cases hv
          | fieldCons h _ _ _ _ => simp at h
          | @fieldTuple _ _ _ targetComponent targetOut
              targetTypes targetIndex _ targetPath
              hvr hlookupR hpr hout hwr' =>
              injection hvr with htypes
              subst targetTypes
              injection hpr with hheadR hpathR
              injection hheadR with hiR
              subst targetPath
              subst new_r'
              rw [← hiL] at hlookupL
              rw [← hiR] at hlookupR
              obtain ⟨_, hgetR⟩ :=
                List.getElem?_eq_some_iff.mp hlookupR
              have hcomponentEq := hgetR.symm.trans hgetType
              subst targetComponent
              rw [hgetType] at hwr'
              obtain ⟨hiValue', hgetValue⟩ :=
                List.getElem?_eq_some_iff.mp hlookupL
              rw [hgetValue] at htoComponent
              obtain rfl : c = vi :=
                Option.some.inj (hchild.symm.trans hlookupL)
              have hcomponent :=
                ih hk htoComponent
                  (hread.fieldTuple_inv hlookupL)
                  hwl' hwr' hrealInner
              simpa [← hiL, ← hiR] using ToBC.tuple_set hlen
                (fun j hj => htos j hj (by omega))
                hcomponent
          | empty hp _ => simp at hp
          | derefBox h _ _ _ => simp at h
          | mutBorrow h _ _ _ => simp at h
          | shrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefBox h _ _ _ => simp at h
      | derefMutBorrow h _ _ _ => simp at h
      | pinnedMutBorrow h _ _ _ => simp at h
      | cyclicMutBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | deadMutBorrow h _ _ _ => simp at h
      | deadShrBorrow h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h

  | @fieldCons _ _ _ _ _ _ fieldTypes fieldIndex _ innerP _ innerPi _
      hv hlookup hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hto_old hread hwl hreal
      have himage := hreal.imageStep hguard
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard
      simp only [BC.PathElem.toLLBCA] at hchild hread hwl
      obtain ⟨αs?, vs, ηs, ζ, φ, rfl, hlen, htos⟩ :=
        (toBC_cons_inv (.of_childAt hchild) hto_old).resolve_right
          (fun hhidden => writeRead_hidden_elim hguard hhidden hread himage trivial)
      simp only [Value.childAt] at hchild
      obtain ⟨hiType, hgetType⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hiValue : fieldIndex < vs.length := by omega
      have htoComponent := htos fieldIndex hiValue hiType
      rw [hgetType] at htoComponent
      cases hwl with
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | ifThenElse hv => cases hv
      | var h _ _ _ => simp at h
      | fieldTuple h _ _ _ _ => simp at h
      | @fieldAdt _ _ _ vi vi' _ _ _ _ _ sourceValues _ _ _ sourceIndex
          _ innerPath hvl hlookupL hpL hout hwl' =>
          injection hvl with hT hn hcons hαs hτs hvalues
          injection hpL with hheadL hpathL
          injection hheadL with hiL
          subst_vars
          cases hwr with
          | resLoan hv => cases hv
          | fieldTuple h _ _ _ _ => simp at h
          | @fieldCons _ _ _ targetComponent targetOut _ _ _
              targetTypes targetIndex _ targetPath
              hvr hlookupR hpr hout hwr' =>
              injection hvr with hTr hnr hτsr htypes
              injection hpr with hheadR hpathR
              injection hheadR with hiR
              subst_vars
              obtain ⟨_, hgetR⟩ :=
                List.getElem?_eq_some_iff.mp hlookupR
              subst targetComponent
              obtain ⟨hiValue', hgetValue⟩ :=
                List.getElem?_eq_some_iff.mp hlookupL
              rw [hgetValue] at htoComponent
              obtain rfl : c = vi :=
                Option.some.inj (hchild.symm.trans hlookupL)
              have hcomponent :=
                ih hk htoComponent
                  (hread.fieldAdt_inv hlookupL)
                  hwl' hwr' hrealInner
              exact ToBC.cons_set hlen
                (fun j hj => htos j hj (by omega))
                hcomponent
          | empty hp _ => simp at hp
          | derefBox h _ _ _ => simp at h
          | mutBorrow h _ _ _ => simp at h
          | shrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
      | fieldVariants h _ _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefBox h _ _ _ => simp at h
      | derefMutBorrow h _ _ _ => simp at h
      | pinnedMutBorrow h _ _ _ => simp at h
      | cyclicMutBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | deadMutBorrow h _ _ _ => simp at h
      | deadShrBorrow h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h

/-- Build a realising path one BC step at a time, given that the LLBC^α path is
    the injection of *some* BC path. -/
private theorem realizesPath_cons_of_toLLBCA {v c : Value} {e : PathElem}
    {Pi : BC.PathElems} {Pi_l : PathElems}
    (hguard : ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      v ≠ .shrLoan false ℓ α u)
    (hchild : v.childAt e = some c)
    (himage : v.ImagePathStep e)
    (hPi : BC.PathElems.toLLBCA Pi = e :: Pi_l)
    (hinner : ∀ Pi₀ : BC.PathElems,
      BC.PathElems.toLLBCA Pi₀ = Pi_l → c.RealizesPath Pi₀ Pi_l) :
    v.RealizesPath Pi (e :: Pi_l) := by
  cases Pi with
  | nil => simp [BC.PathElems.toLLBCA] at hPi
  | cons e' Pi₀ =>
      simp only [BC.PathElems.toLLBCA, List.map_cons, List.cons.injEq] at hPi
      obtain ⟨he, hrest⟩ := hPi
      subst he
      exact Value.RealizesPath.step hguard rfl hchild rfl (hinner Pi₀ hrest) himage

/-- `bot` is not in the image of `ι`, so no BC path is injected to a path
    starting with it. -/
private theorem toLLBCA_ne_bot {Pi : BC.PathElems} {Pi_l : PathElems}
    (hPi : BC.PathElems.toLLBCA Pi = PathElem.bot :: Pi_l) : False := by
  cases Pi with
  | nil => simp [BC.PathElems.toLLBCA] at hPi
  | cons e' Pi₀ =>
      simp only [BC.PathElems.toLLBCA, List.map_cons, List.cons.injEq] at hPi
      obtain ⟨he, _⟩ := hPi
      cases e' with
      | deref => simp [BC.PathElem.toLLBCA] at he
      | loan => simp [BC.PathElem.toLLBCA] at he
      | field i => simp [BC.PathElem.toLLBCA] at he

/-- **A `mut` place evaluation walks a shared-loan-free path.**

    `PlaceProj-Enter-SharedLoan` is the only rule that enters a shared loan and
    it requires `k ≠ mut`, so a `mut` place evaluation never meets one — in
    particular never a *hidden* one. Its path therefore *realises* (§2.4) every
    BC path it is the injection of, which is what `write_toBC_along_access`
    needs. -/
private theorem MutRead.realizesPath {v v' : Value} {Pi_l : PathElems}
    (h : MutRead v Pi_l v') (hu : v.UnfoldedPath Pi_l) :
    WriteRead v Pi_l v' ∧
      ∀ Pi : BC.PathElems, BC.PathElems.toLLBCA Pi = Pi_l → v.RealizesPath Pi Pi_l := by
  induction h with
  | base hp hv =>
      subst hp; subst hv
      refine ⟨.base rfl rfl, ?_⟩
      intro Pi hPi
      exact .nil (by simpa [BC.PathElems.toLLBCA] using hPi) rfl
  | derefBox hv hp hi ih =>
      subst hv; subst hp
      obtain ⟨hr, hreal⟩ := ih (hu.tail rfl)
      refine ⟨.derefBox rfl rfl hr, ?_⟩
      intro Pi hPi
      exact realizesPath_cons_of_toLLBCA (by simp) rfl trivial hPi hreal
  | derefMutBorrow hv hp hi ih =>
      subst hv; subst hp
      obtain ⟨hr, hreal⟩ := ih (hu.tail rfl)
      refine ⟨.derefMutBorrow rfl rfl hr, ?_⟩
      intro Pi hPi
      exact realizesPath_cons_of_toLLBCA (by simp) rfl trivial hPi hreal
  | fakeMutLoan hv hp hi ih =>
      subst hv; subst hp
      obtain ⟨hr, hreal⟩ := ih (hu.tail rfl)
      refine ⟨.fakeMutLoan rfl rfl hr, ?_⟩
      intro Pi hPi
      exact realizesPath_cons_of_toLLBCA (by simp) rfl trivial hPi hreal
  | resLoan hv hp hi ih =>
      subst hv; subst hp
      obtain ⟨hr, hreal⟩ := ih (hu.tail rfl)
      refine ⟨.resLoan rfl rfl hr, ?_⟩
      intro Pi hPi
      exact realizesPath_cons_of_toLLBCA (by simp) rfl trivial hPi hreal
  | virtualBottom hv hp hi ih =>
      subst hv; subst hp
      obtain ⟨hr, hreal⟩ := ih (hu.tail rfl)
      refine ⟨.virtualBottom rfl rfl hr, ?_⟩
      intro Pi hPi
      exact (toLLBCA_ne_bot hPi).elim
  | @fieldTuple source child out vs i P Q hv hg hp hi ih =>
      subst hv; subst hp
      have hc : (Value.tuple vs).childAt (.field i) = some child := by
        simpa only [Value.childAt] using hg
      obtain ⟨hr, hreal⟩ := ih (hu.tail hc)
      refine ⟨.fieldTuple rfl hg rfl hr, ?_⟩
      intro Pi hPi
      exact realizesPath_cons_of_toLLBCA (by simp) hc trivial hPi hreal
  | @fieldAdt source child out T n cons αs ts vs i P Q ηs ζ φ hv hg hp hi ih =>
      subst hv; subst hp
      have hcons := hu.adt_cons
      subst hcons
      have hc : (Value.adt T n true αs ts vs ηs ζ φ).childAt (.field i) = some child := by
        simpa only [Value.childAt] using hg
      obtain ⟨hr, hreal⟩ := ih (hu.tail hc)
      refine ⟨.fieldAdt rfl hg rfl hr, ?_⟩
      intro Pi hPi
      exact realizesPath_cons_of_toLLBCA (by simp) hc trivial hPi hreal
theorem envWrite_toBC {Ω Ω_l' : Env} {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : BC.PathElems} {v nv : Value}
    {τ nt : BC.Ty}
    (hpl : Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩)
    (hwl : EnvWrite Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ nv Ω_l')
    (hwr : BC.Env.Write Ω.toBC ⟨i_r, Pi⟩ nt Ω_r')
    (hto_new : nv.toBC = nt)
    (hclosed : Env.ClosedCycles Ω)
    (hmut : Env.MutablePath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ v)
    (hu : Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩) :
    Ω_l'.toBC = Ω_r' := by
  cases hacc with
  | @base i_r0 σ Pi0 hfind_r hlook_r hacc_inner hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨hir, hPi⟩ := hpath
      subst hir
      subst hPi
      obtain ⟨i, w, hfind, hlook, hto_eq⟩ :=
        Ω.toBC_resolve hfind_r hlook_r
      have hfindOut := hpl.findVarPos_of_closed hclosed
      cases hpl with
      | @base i_l source hfind_l hlook_l hpe =>
          have he := Option.some.inj (hfind_l.symm.trans hfindOut)
          subst he
          have hi : i = i_l :=
            Option.some.inj (hfind.symm.trans hfind_l)
          subst i
          have hsource : source = w :=
            Option.some.inj (hlook_l.symm.trans hlook)
          subst source
          obtain ⟨hread_l, hreal_l⟩ := (hmut w hlook).realizesPath (hu w hlook)
          cases hwl with
          | @base old_l out_l hlook_wl hwrite_l hΩl =>
              have hold_l : w = old_l :=
                Option.some.inj (hlook.symm.trans hlook_wl)
              subst old_l
              cases hwr with
              | @base old_r out_r hlook_wr hwrite_r hΩr =>
                  subst hΩl
                  subst hΩr
                  have hσ :=
                    Option.some.inj (hlook_r.symm.trans hlook_wr)
                  subst old_r
                  have hto_old : w.toBC = σ := hto_eq
                  have hto_out :=
                    write_toBC_along_access hacc_inner (Or.inl rfl)
                      hto_old hto_new hread_l hwrite_l hwrite_r
                      (hreal_l Pi rfl)
                  obtain ⟨b_l, hget_l, hbval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wl
                  obtain ⟨b_r, hget_r, hbrval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wr
                  obtain ⟨x_r, old_r⟩ := b_r
                  subst hbval
                  subst hbrval
                  have hx : x_r = p.var := by
                    rw [BC.Env.pos,
                      List.findIdx?_eq_some_iff_getElem] at hfind_r
                    obtain ⟨hlt, hp, _⟩ := hfind_r
                    have hget :
                        Ω.toBC.bindings[i_r] = (x_r, old_r) :=
                      Option.some.inj
                        ((List.getElem?_eq_getElem hlt).symm.trans hget_r)
                    rw [hget] at hp
                    simpa using hp
                  subst x_r
                  have hlt_l : i_l < Ω.curFrame.bindings.length := by
                    have hf := hfind_l
                    rw [Env.findVarPos,
                      List.findIdx?_eq_some_iff_getElem] at hf
                    exact hf.1
                  have hget_lc : Ω.curFrame.bindings[i_l]? = some b_l := by
                    rw [Env.curFrame_bindings_getElem? hlt_l]
                    exact hget_l
                  have hupd := bindingsToBC_update hto_out
                    hfind_l hget_lc hfind_r hget_r
                  have hget_r' :
                      (bindingsToBC Ω.curFrame.bindings)[i_r]? =
                        some (p.var, old_r) := hget_r
                  unfold Env.toBC BC.Env.update
                  rw [Env.curFrame_bindings_update Ω i_l out_l hget_lc]
                  simp only [hget_r']
                  exact congrArg BC.Env.mk hupd

end BorrowCheck.LLBCA

end
