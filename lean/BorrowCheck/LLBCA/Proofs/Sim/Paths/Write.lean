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
  | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp_all
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.derefMutBorrow_inv
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v out : Value} {Pi : PathElems}
    (h : WriteRead (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) (.deref :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp_all
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.shrLoan_inv
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v out : Value} {Pi : PathElems}
    (h : WriteRead (.shrLoan vis ℓ α v) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp_all
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.ghost_inv {ηs : List Lifetime} {v out : Value} {Pi : PathElems}
    (h : WriteRead (.ghost v ηs) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | ghost hv hPi hinner =>
      injection hv with hv' _
      subst hv'
      injection hPi with _ hQ
      subst hQ
      exact hinner
  | base hPi hout => simp only [reduceCtorEq] at *
  | _ => simp only [reduceCtorEq] at *

private theorem WriteRead.fakeMutLoan_inv
    {α : Option Lifetime} {v out : Value} {Pi : PathElems}
    (h : WriteRead (.fakeMutLoan α v) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp_all
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.fieldTuple_inv
    {vs : List Value} {i : Nat} {v_i out : Value} {Pi : PathElems}
    (hlookup : vs[i]? = some v_i)
    (h : WriteRead (.tuple vs) (.field i :: Pi) out) :
    WriteRead v_i Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup' hPi hinner => simp_all

  | fieldAdt hv hlookup' hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.resLoan_inv {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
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
  | derefBox hv | derefMutBorrow hv | shrLoan hv | fakeMutLoan hv | virtualBottom hv
  | activatedResLoan hv | ghost hv | activatedResBorrow hv | fieldTuple hv | fieldAdt hv => cases hv

private theorem WriteRead.fieldAdt_inv
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat} {v_i out : Value} {Pi : PathElems}
    (hlookup : vs[i]? = some v_i)
    (h : WriteRead (.adt T n cons αs τs vs ηs) (.field i :: Pi) out) :
    WriteRead v_i Pi out := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv => cases hv
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup' hPi hinner => simp only [reduceCtorEq] at *
  | fieldAdt hv hlookup' hPi hinner => simp_all

private theorem ToBC.tuple_set {vs : List Value} {τs : List BC.Value}
    {i : Nat} {v : Value} {τ : BC.Value}
    (hlen : vs.length = τs.length)
    (htos : ∀ j (hj : j < vs.length), vs[j].toBC = τs[j])
    (hto : v.toBC = τ) :
    (Value.tuple (vs.set i v)).toBC = .tuple (τs.set i τ) := by
  simp only [Value.toBC, List.map_set, Values.toBC_map_eq hlen htos, hto]

private theorem ToBC.cons_set {T : String} {n : Nat}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {μs : List BC.Value}
    {i : Nat} {v : Value} {μ : BC.Value}
    (hlen : vs.length = μs.length)
    (htos : ∀ j (hj : j < vs.length), vs[j].toBC = μs[j])
    (hto : v.toBC = μ) :
    (Value.adt T n true αs τs (vs.set i v) ηs).toBC =
      .cons T n τs (μs.set i μ) := by
  simp only [Value.toBC, List.map_set, Values.toBC_map_eq hlen htos, hto]

/-- `v.HiddenPeel Pi_h w`: `w` is `v` with its leading *hidden* shared loans and ghost
    holders (both invisible to BC) stripped off, `Pi_h` recording the `loan` projections
    crossed. -/
inductive Value.HiddenPeel : Value → PathElems → Value → Prop where
  /-- The value is neither a hidden shared loan nor a ghost holder: nothing to strip. -/
  | done : ∀ {v w : Value} {Pi_h : PathElems},
      (∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
        v ≠ .shrLoan false ℓ α u) →
      (∀ (u : Value) (ηs : List Lifetime), v ≠ .ghost u ηs) →
      Pi_h = [] → w = v →
      Value.HiddenPeel v Pi_h w
  /-- Cross one ghost holder. -/
  | ghost : ∀ {v u w : Value} {ηs : List Lifetime} {Pi_h Q : PathElems},
      v = .ghost u ηs →
      Pi_h = PathElem.loan :: Q →
      Value.HiddenPeel u Q w →
      Value.HiddenPeel v Pi_h w
  /-- Cross one hidden shared loan. -/
  | loan : ∀ {v u w : Value} {ℓ : LoanId} {α : Option Lifetime}
      {Pi_h Q : PathElems},
      v = .shrLoan false ℓ α u →
      Pi_h = PathElem.loan :: Q →
      Value.HiddenPeel u Q w →
      Value.HiddenPeel v Pi_h w

/-- The peeled value is not itself a hidden shared loan. -/
theorem Value.HiddenPeel.notHidden {v w : Value} {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w) :
    ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      w ≠ .shrLoan false ℓ α u := by
  induction h with
  | done hguard _ _ hw => subst hw; exact hguard
  | loan _ _ _ ih => exact ih
  | ghost _ _ _ ih => exact ih

/-- The peeled value is not a ghost holder. -/
theorem Value.HiddenPeel.notGhost {v w : Value} {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w) :
    ∀ (u : Value) (ηs : List Lifetime), w ≠ .ghost u ηs := by
  induction h with
  | done _ hgh _ hw => subst hw; exact hgh
  | loan _ _ _ ih => exact ih
  | ghost _ _ _ ih => exact ih

/-- Everything the peel crosses is a `loan` projection. -/
theorem Value.HiddenPeel.mem_loan {v w : Value} {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w) :
    ∀ e ∈ Pi_h, e = PathElem.loan := by
  induction h with
  | done _ _ hPi _ => subst hPi; simp
  | loan _ hPi _ ih =>
      subst hPi
      intro e he
      rcases List.mem_cons.mp he with he | he
      · exact he
      · exact ih e he
  | ghost _ hPi _ ih =>
      subst hPi
      intro e he
      rcases List.mem_cons.mp he with he | he
      · exact he
      · exact ih e he

/-- A hidden shared loan is erased by `toBC`, so the peel preserves the BC
    image. -/
theorem ToBC.of_hiddenShrLoan {ℓ : LoanId} {α : Option Lifetime}
    {u : Value} {σ : BC.Value}
    (h : (Value.shrLoan false ℓ α u).toBC = σ) : u.toBC = σ := by
  simpa only [Value.toBC] using h

/-- Rebuild a hidden shared loan around a value with the same BC image. -/
theorem ToBC.hiddenShrLoan {ℓ : LoanId} {α : Option Lifetime}
    {u : Value} {σ : BC.Value} (h : u.toBC = σ) :
    (Value.shrLoan false ℓ α u).toBC = σ := by
  simpa only [Value.toBC] using h

theorem Value.HiddenPeel.toBC {v w : Value} {Pi_h : PathElems} {σ : BC.Value}
    (h : Value.HiddenPeel v Pi_h w) (hto : v.toBC = σ) : w.toBC = σ := by
  induction h with
  | done _ _ _ hw => subst hw; exact hto
  | loan hv _ _ ih =>
      subst hv
      exact ih (ToBC.of_hiddenShrLoan hto)
  | ghost hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.toBC] using hto)

theorem Value.HiddenPeel.wellFormed {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v w : Value} {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    w.WellFormed D Δ Γ Α allowDead := by
  induction h with
  | done _ _ _ hw => subst hw; exact hwf
  | loan hv _ _ ih =>
      subst hv
      simp only [Value.WellFormed, Bool.false_eq_true, if_false] at hwf
      exact ih hwf.2
  | ghost hv _ _ ih =>
      subst hv
      exact ih hwf

theorem Value.HiddenPeel.allValidLifetimes {Γ : BC.LftCtx} {v w : Value}
    {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w) (hal : v.AllValidLifetimes Γ) :
    w.AllValidLifetimes Γ := by
  induction h with
  | done _ _ _ hw => subst hw; exact hal
  | loan hv _ _ ih =>
      subst hv
      exact ih hal.2
  | ghost hv _ _ ih =>
      subst hv
      exact ih hal

theorem Value.HiddenPeel.envRead {Ω : Env} {π : Path} {v w : Value}
    {Pi_h : PathElems}
    (h : Value.HiddenPeel v Pi_h w) (hrd : EnvRead Ω π v) :
    EnvRead Ω ⟨π.pos, π.projs ++ Pi_h⟩ w := by
  induction h generalizing π with
  | done _ _ hPi hw =>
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
  | @ghost v u w ηs _ Q hv hPi _ ih =>
      subst hv
      subst hPi
      have hstep :
          EnvRead Ω ⟨π.pos, π.projs ++ [PathElem.loan]⟩ u := by
        obtain ⟨pos, projs⟩ := π
        exact hrd.append (Read.ghost rfl rfl (.base rfl rfl))
      simpa [List.append_assoc] using ih hstep

theorem Value.HiddenPeel.unfoldedPath {v w : Value} {Pi_h Pi_l : PathElems}
    (h : Value.HiddenPeel v Pi_h w) (hup : w.UnfoldedPath Pi_l) :
    v.UnfoldedPath (Pi_h ++ Pi_l) := by
  induction h with
  | done _ _ hPi hw => subst hPi; subst hw; simpa using hup
  | loan hv hPi _ ih =>
      subst hv
      subst hPi
      exact Value.UnfoldedPath.step rfl (by simp [Value.childAt])
        (by simp) (ih hup)
  | ghost hv hPi _ ih =>
      subst hv
      subst hPi
      exact Value.UnfoldedPath.step rfl (by simp [Value.childAt])
        (by simp) (ih hup)

theorem Value.HiddenPeel.realizesPath {v w : Value} {Pi_h Pi_l : PathElems}
    {Pi : BC.PathElems}
    (h : Value.HiddenPeel v Pi_h w) (hreal : w.RealizesPath Pi Pi_l) :
    v.RealizesPath Pi (Pi_h ++ Pi_l) := by
  induction h with
  | done _ _ hPi hw => subst hPi; subst hw; simpa using hreal
  | loan hv hPi _ ih =>
      subst hv
      subst hPi
      exact Value.RealizesPath.hidden rfl rfl (ih hreal)
  | ghost hv hPi _ ih =>
      subst hv
      subst hPi
      exact Value.RealizesPath.ghost rfl rfl (ih hreal)

theorem Value.HiddenPeel.placeEval {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v w v' : Value} {Pi_h : PathElems} {P : BC.Projs} {k : Capa}
    (h : Value.HiddenPeel v Pi_h w) (hk : k ≠ .mut)
    (hpe : PlaceEval Γ Ω ⟨π.pos, π.projs ++ Pi_h⟩ w P k v' π') :
    PlaceEval Γ Ω π v P k v' π' := by
  induction h generalizing π with
  | done _ _ hPi hw =>
      subst hPi
      subst hw
      simpa using hpe
  | loan hv hPi _ ih =>
      subst hv
      subst hPi
      refine PlaceEval.enterSharedLoan (π := π) rfl hk (ih ?_)
      simpa [List.append_assoc] using hpe
  | ghost hv hPi _ ih =>
      subst hv
      subst hPi
      refine PlaceEval.enterGhost (π := π) rfl (ih ?_)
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
  | ghost _ hPi_l _ ih =>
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

/-- A path realising a BC path from the root binding never mentions `bot`. -/
theorem Value.RealizesPath.env_bot_not_mem {Ω : Env} {i : Nat} {Pi : BC.PathElems}
    {Pi_l : PathElems} {v : Value}
    (hreal : ∀ root, Ω.lookup i = some root → root.RealizesPath Pi Pi_l)
    (hr : EnvRead Ω ⟨i, Pi_l⟩ v) : PathElem.bot ∉ Pi_l := by
  cases hr with
  | base hl _ => exact (hreal _ hl).bot_not_mem

/-- A path realising a BC path from the root binding never mentions `cycle`. -/
theorem Value.RealizesPath.env_cycle_not_mem {Ω : Env} {i : Nat} {Pi : BC.PathElems}
    {Pi_l : PathElems} {v : Value}
    (hreal : ∀ root, Ω.lookup i = some root → root.RealizesPath Pi Pi_l)
    (hr : EnvRead Ω ⟨i, Pi_l⟩ v) : PathElem.cycle ∉ Pi_l := by
  cases hr with
  | base hl _ => exact (hreal _ hl).cycle_not_mem

/-! ### Peeling trailing ghost holders at a BC-reachable place

`toBC` is transparent for `GH(v, η⃗)`, so a BC access may end *at* a ghost holder while its BC
image is the content's. The callers that invert the BC image of the accessed value therefore
first cross the trailing ghost holders with `PlaceProj-Enter-Ghost`; the realised path then gains
one `loan` projection per holder crossed. -/

/-- A realising path extends by one `loan` projection across a ghost holder at its end. -/
theorem Value.RealizesPath.snoc_ghost {v u : Value} {ηs : List Lifetime}
    {Pi : BC.PathElems} {Pi_l : PathElems}
    (h : v.RealizesPath Pi Pi_l) (hr : Read v Pi_l (.ghost u ηs)) :
    v.RealizesPath Pi (Pi_l ++ [PathElem.loan]) := by
  induction h with
  | hidden hv hp hi ih =>
      subst hv; subst hp
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst c
      exact .hidden rfl rfl (ih hr')
  | ghost hv hp hi ih =>
      subst hv; subst hp
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst c
      exact .ghost rfl rfl (ih hr')
  | nil hp hq =>
      subst hp; subst hq
      have he := hr.det (.base rfl rfl)
      subst he
      exact .ghost rfl rfl (.nil rfl rfl)
  | step hg hp hc hq hi hs ih =>
      subst hq
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      have he := Option.some.inj (hc.symm.trans hc')
      subst he
      exact .step hg hp hc rfl (ih hr') hs

/-- A mutable read extends by one `loan` projection across a ghost holder at its end. -/
theorem MutRead.snoc_ghost {v w u : Value} {ηs : List Lifetime} {P : PathElems}
    (h : MutRead v P w) (hw : w = .ghost u ηs) :
    MutRead v (P ++ [PathElem.loan]) u := by
  induction h with
  | base hp hv =>
      subst hp
      exact .ghost (hv.symm.trans hw) rfl (.base rfl rfl)
  | derefBox hv hp hi ih => subst hp; exact .derefBox hv rfl (ih hw)
  | derefMutBorrow hv hp hi ih => subst hp; exact .derefMutBorrow hv rfl (ih hw)
  | fakeMutLoan hv hp hi ih => subst hp; exact .fakeMutLoan hv rfl (ih hw)
  | resLoan hv hp hi ih => subst hp; exact .resLoan hv rfl (ih hw)
  | virtualBottom hv hp hi ih => subst hp; exact .virtualBottom hv rfl (ih hw)
  | ghost hv hp hi ih => subst hp; exact .ghost hv rfl (ih hw)
  | fieldTuple hv hg hp hi ih => subst hp; exact .fieldTuple hv hg rfl (ih hw)
  | fieldAdt hv hg hp hi ih => subst hp; exact .fieldAdt hv hg rfl (ih hw)

/-- An unfolded path extends by one `loan` projection across a ghost holder at its end. -/
theorem Value.UnfoldedPath.snoc_ghost {v u : Value} {ηs : List Lifetime} {P : PathElems}
    (h : v.UnfoldedPath P) (hr : Read v P (.ghost u ηs)) :
    v.UnfoldedPath (P ++ [PathElem.loan]) := by
  induction h with
  | nil hp =>
      subst hp
      have he := hr.det (.base rfl rfl)
      subst he
      exact .step rfl rfl (fun hv _ => by cases hv) (.nil rfl)
  | step hp hc hadt hi ih =>
      subst hp
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      have he := Option.some.inj (hc.symm.trans hc')
      subst he
      exact .step rfl hc hadt (ih hr')

/-- **Peel the trailing ghost holders of a BC-reachable mutable place.** The peeled value has
    the same BC image and is not a ghost holder; every path fact of the place is kept. -/
theorem Place.peelGhost {Γ : LftCtx} {Ω : Env} {p : BC.Place} {v : Value}
    {i_l : Nat} {Pi : BC.PathElems} {Pi_l : PathElems}
    (hp : Place Γ Ω p .mut v ⟨i_l, Pi_l⟩)
    (hu : Env.UnfoldedPath Ω ⟨i_l, Pi_l⟩) (hm : Env.MutablePath Ω ⟨i_l, Pi_l⟩ v)
    (hreal : ∀ root, Ω.lookup i_l = some root → root.RealizesPath Pi Pi_l) :
    ∃ w Q, Place Γ Ω p .mut w ⟨i_l, Pi_l ++ Q⟩ ∧ w.toBC = v.toBC ∧
      (∀ u ηs, w ≠ .ghost u ηs) ∧
      Env.UnfoldedPath Ω ⟨i_l, Pi_l ++ Q⟩ ∧ Env.MutablePath Ω ⟨i_l, Pi_l ++ Q⟩ w ∧
      (∀ root, Ω.lookup i_l = some root → root.RealizesPath Pi (Pi_l ++ Q)) ∧
      (∀ {Γ' : BC.LftCtx}, v.AllValidLifetimes Γ' → w.AllValidLifetimes Γ') := by
  induction hsz : sizeOf v using Nat.strong_induction_on generalizing v Pi_l with
  | _ n ih =>
    by_cases hg : ∃ u ηs, v = .ghost u ηs
    · obtain ⟨u, ηs, rfl⟩ := hg
      have hp' : Place Γ Ω p .mut u ⟨i_l, Pi_l ++ [PathElem.loan]⟩ := by
        cases hp with
        | base hf hl hpe => exact .base hf hl (hpe.then_empty (.enterGhost rfl (.base rfl rfl)))
      obtain ⟨w, Q, hpw, hto, hng, huw, hmw, hrw, hal⟩ :=
        ih (sizeOf u) (by subst hsz; simp; omega) hp'
          (fun root hl => (hu root hl).snoc_ghost (hm root hl).toRead)
          (fun root hl => (hm root hl).snoc_ghost rfl)
          (fun root hl => (hreal root hl).snoc_ghost (hm root hl).toRead) rfl
      refine ⟨w, PathElem.loan :: Q, by simpa [List.append_assoc] using hpw,
        by simpa only [Value.toBC] using hto, hng,
        fun root hl => by simpa [List.append_assoc] using huw root hl,
        fun root hl => by simpa [List.append_assoc] using hmw root hl,
        fun root hl => by simpa [List.append_assoc] using hrw root hl,
        fun h => hal (by simpa only [Value.AllValidLifetimes] using h)⟩
    · exact ⟨v, [], by simpa using hp, rfl, fun u ηs h => hg ⟨u, ηs, h⟩,
        fun root hl => by simpa using hu root hl, fun root hl => by simpa using hm root hl,
        fun root hl => by simpa using hreal root hl, fun h => h⟩

/-- Inversion of `Value.RealizesPath` at an exhausted BC path. -/
theorem Value.RealizesPath.nil_inv {v : Value} {Pi_l : PathElems}
    (h : v.RealizesPath [] Pi_l)
    (hguard : ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      v ≠ .shrLoan false ℓ α u)
    (hgh : ∀ (u : Value) (ηs : List Lifetime), v ≠ .ghost u ηs) :
    Pi_l = [] := by
  cases h with
  | hidden hv _ _ => exact absurd hv (hguard _ _ _)
  | ghost hv _ _ => exact absurd hv (hgh _ _)
  | nil _ hPi_l => exact hPi_l
  | step _ hPi _ _ _ => simp at hPi

/-- Inversion of `Value.RealizesPath` at a BC step. -/
theorem Value.RealizesPath.cons_inv {v : Value} {e : BC.PathElem}
    {Pi₀ : BC.PathElems} {Pi_l : PathElems}
    (h : v.RealizesPath (e :: Pi₀) Pi_l)
    (hguard : ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      v ≠ .shrLoan false ℓ α u)
    (hgh : ∀ (u : Value) (ηs : List Lifetime), v ≠ .ghost u ηs) :
    ∃ (c : Value) (Q : PathElems),
      v.childAt e.toLLBCA = some c ∧ Pi_l = e.toLLBCA :: Q ∧
        c.RealizesPath Pi₀ Q := by
  cases h with
  | hidden hv _ _ => exact absurd hv (hguard _ _ _)
  | ghost hv _ _ => exact absurd hv (hgh _ _)
  | nil hPi _ => simp at hPi
  | step _ hPi hc' hPi_l hinner =>
      injection hPi with he hPi₀
      subst he
      subst hPi₀
      exact ⟨_, _, hc', hPi_l, hinner⟩

theorem Value.RealizesPath.imageStep {v : Value} {e : BC.PathElem}
    {Pi : BC.PathElems} {Pi_l : PathElems} (h : v.RealizesPath (e :: Pi) Pi_l)
    (hguard : ∀ ℓ α u, v ≠ .shrLoan false ℓ α u)
    (hgh : ∀ (u : Value) (ηs : List Lifetime), v ≠ .ghost u ηs) :
    v.ImagePathStep e.toLLBCA := by
  cases h with
  | hidden hv hp hi => exact (hguard _ _ _ hv).elim
  | ghost hv hp hi => exact (hgh _ _ hv).elim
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
    (hgh : ∀ (u : Value) (ηs : List Lifetime), v ≠ .ghost u ηs)
    (hc : v.childAt e.toLLBCA = some c) :
    ∃ Q, Pi_l = e.toLLBCA :: Q ∧ c.RealizesPath Pi₀ Q := by
  obtain ⟨c', Q, hc', hPi_l, hinner⟩ := h.cons_inv hguard hgh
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
      · by_cases hg : ∃ (u : Value) (ηs : List Lifetime), v = .ghost u ηs
        · obtain ⟨u, ηs, rfl⟩ := hg
          obtain ⟨Pi_h, w, hpeel⟩ :=
            ih (sizeOf u) (by subst hn; simp; omega) u rfl
          exact ⟨_, w, Value.HiddenPeel.ghost rfl rfl hpeel⟩
        · exact ⟨[], v,
            Value.HiddenPeel.done (fun ℓ α u hv => hcase ⟨ℓ, α, u, hv⟩)
              (fun u ηs hv => hg ⟨u, ηs, hv⟩) rfl rfl⟩

/-- The three hidden-loan alternatives of the `ToBC` inversions are all
    impossible once the leading hidden shared loans have been peeled off.

    No `WriteRead` rule has a mutable loan — concrete or cyclic — as its source,
    so the two hidden-ML alternatives of `toBC` are refuted outright; the
    third is refuted by the peel guard. -/
private theorem reserved_image_step {v : Value} {τ : BC.Value} {e : PathElem}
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
  | resBorrow | activatedResLoan | ghost | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.ImagePathStep] at hs
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | bot
  | ifThenElse | fnPtr =>
      simp [Value.ReservedImage] at hr

private theorem writeRead_hidden_elim {v out : Value} {τ : BC.Value}
    {p : PathElem} {Pi : PathElems}
    (hguard : ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      v ≠ .shrLoan false ℓ α u)
    (hhidden : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ ∨ v.HiddenShrLoan τ ∨
      v.ReservedImage τ ∨ v.GhostImage τ)
    (hread : WriteRead v (p :: Pi) out) (hs : v.ImagePathStep p)
    (hplain : match τ with | .resLoan .. => False | _ => True) :
    False := by
  rcases hhidden with hmut | hcyc | hshr | hres | hgh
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
  · obtain ⟨w, ηs, rfl, -⟩ := hgh
    simp [Value.ImagePathStep] at hs

private theorem imageStep_resLoan_inv {v : Value} {α β : Option BC.LftVar}
    {p c f : BC.Value}
    (hs : v.ImagePathStep .loan) (hto : v.toBC = .resLoan α p c β f) :
    ∃ ℓ α₀ α_l v_c vis β₀ β_l f_l ts,
      v = .resLoan true ℓ α₀ α_l p v_c vis β₀ β_l f_l ts ∧ α = BC.LftVar.ofOpt α_l ∧
      β = BC.LftVar.ofOpt β_l ∧ v_c.toBC = c ∧ latestFuture f_l ts = f := by
  cases v with
  | resLoan res ℓ α₀ α_l p_l v_c vis β₀ β_l f_l ts =>
      cases res with
      | false => simp [Value.ImagePathStep] at hs
      | true =>
          simp only [Value.toBC, BC.Value.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt] at hto
          obtain ⟨rfl, rfl, hc, rfl, hf⟩ := hto
          exact ⟨ℓ, α₀, α_l, v_c, vis, β₀, β_l, f_l, ts, rfl, rfl, rfl, hc, hf⟩
  | fakeMutLoan => simp [Value.toBC] at hto
  | shrLoan vis =>
      cases vis with
      | false => simp [Value.ImagePathStep] at hs
      | true => simp [Value.toBC] at hto
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | box | adt | bot | resBorrow | activatedResLoan | ghost
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse | fnPtr =>
      simp [Value.ImagePathStep] at hs

/-- **Peel the leading hidden shared loans off a write.**

    A hidden shared loan is erased by `toBC`'s hidden-SL case and rebuilt
    unchanged by `Write-SharedLoan`, so the whole alignment obligation is
    unaffected by it. This reduces `write_toBC_along_access` to the case where
    the source value is not a hidden shared loan, which is where the BC
    derivation can be inspected. -/
private theorem realizesPath_peel {nv : Value} {old_r new_r' : BC.Value}
    {Pi : BC.PathElems}
    (hnil : Pi = [] → nv.toBC = new_r')
    (hstep : ∀ (o n r : Value) (Q : PathElems),
      (∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
        o ≠ .shrLoan false ℓ α u) →
      (∀ (u : Value) (ηs : List Lifetime), o ≠ .ghost u ηs) →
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
  | @ghost v u ηs _ _ Q hv hPi_l _ ih =>
      intro new_l read_l hto hread hwl
      subst hv
      subst hPi_l
      cases hwl with
      | ghost hvl hpL hout hwl' =>
          injection hvl with hu hη
          subst hu
          subst hη
          injection hpL with _ hQ
          subst hQ
          subst hout
          simp only [Value.toBC] at hto ⊢
          exact ih hnil hstep hto hread.ghost_inv hwl'
      | _ => simp only [reduceCtorEq] at *
  | nil hPi hPi_l =>
      intro new_l read_l _ _ hwl
      subst hPi_l
      cases hwl with
      | base _ hout => subst hout; exact hnil hPi
      | _ => simp only [reduceCtorEq] at *
  | @step v c e _ _ _ Q hguard hPi hc hPi_l hinner hs _ =>
      intro new_l read_l hto hread hwl
      have hgh : ∀ (u : Value) (ηs : List Lifetime), v ≠ .ghost u ηs := by
        intro u ηs hv
        subst hv
        simp [Value.ImagePathStep] at hs
      exact hstep v new_l read_l _ hguard hgh hto hread hwl
        (Value.RealizesPath.step hguard hPi hc hPi_l hinner hs)

/-- **A BC write is mirrored by the LLBC^α write along a realising path.**

    §2.4: the LLBC^α path is no longer pinned to `ι(Π)` — it only has to
    *realise* `Π` (`Value.RealizesPath`), i.e. be `ι(Π)` with a `loan` inserted
    at each hidden shared loan crossed. Those loans are erased by
    `toBC`'s hidden-SL case and rebuilt unchanged by `Write-SharedLoan`, so
    they do not disturb the correspondence. -/
theorem write_toBC_along_access {Γ : LftCtx}
    {nv old_l new_l : Value} {nt old_r new_r new_r' : BC.Value}
    {P : BC.Projs} {Pi : BC.PathElems} {Pi_l : PathElems}
    {k : BC.Capa} {read_l : Value}
    (hacc : BC.Access Γ old_r P k nt Pi)
    (hk : k = .mut ∨ k = .noShrDeref)
    (hto_old : old_l.toBC = old_r) (hto_new : nv.toBC = new_r)
    (hread : WriteRead old_l Pi_l read_l)
    (hwl : Write old_l Pi_l nv new_l)
    (hwr : BC.Write old_r Pi new_r new_r')
    (hreal : old_l.RealizesPath Pi Pi_l) :
    new_l.toBC = new_r' := by
  induction hacc generalizing old_l new_l new_r' read_l Pi_l with
  | enterReservedLoan hv hl hkne hP hPi hi ih =>
      subst hv; subst hP; subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hgh hto_old hread hwl hreal
      have himage := hreal.imageStep hguard hgh
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard hgh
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
          | base hp hv => cases hp
          | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | mutLoan hv
          | shrLoan hv | fieldTuple hv | fieldCons hv => cases hv
      | base hp hv => cases hp
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | bot hv | shrLoan hv
      | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
      | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv
  | base hP hnt hPi =>
      subst hP
      subst hnt
      subst hPi
      have hnew : nv.toBC = new_r' := by
        cases hwr with
        | resLoan _ hp _ _ => simp at hp
        | base _ hout =>
            subst hout
            exact hto_new
        | derefBox _ hp _ _ => simp at hp
        | derefMutBorrow _ hp _ _ => simp at hp
        | derefShrBorrow _ hp _ _ => simp at hp
        | mutLoan _ hp _ _ => simp at hp
        | shrLoan _ hp _ _ => simp at hp
        | fieldTuple _ _ hp _ _ => simp at hp
        | fieldCons _ _ hp _ _ => simp at hp
      refine realizesPath_peel (fun _ => hnew) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hgh _ _ hwl hreal
      obtain rfl := hreal.nil_inv hguard hgh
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
      intro old_l new_l read_l Pi_l hguard hgh hto_old hread hwl hreal
      have himage := hreal.imageStep hguard hgh
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard hgh
      simp only [BC.PathElem.toLLBCA] at hchild hread hwl
      obtain ⟨v_inner, rfl, hto_inner⟩ :=
        (toBC_box_inv (.of_childAt hchild) hto_old).resolve_right
          (fun hhidden => writeRead_hidden_elim hguard hhidden hread himage trivial)
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst hchild
      cases hwl with
      | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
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
          | base hp _ => simp at hp
          | derefMutBorrow h _ _ _ => simp at h
          | derefShrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
          | fieldTuple h _ _ _ _ => simp at h
          | fieldCons h _ _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefMutBorrow h _ _ _ => simp at h
      | cyclicMutBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h
      | fieldTuple h _ _ _ _ => simp at h
      | fieldAdt h _ _ _ _ => simp at h
  | enterMutableLoan hv hdead hP hPi hinner ih =>
      subst hv
      subst hP
      subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hgh hto_old hread hwl hreal
      have himage := hreal.imageStep hguard hgh
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard hgh
      simp only [BC.PathElem.toLLBCA] at hchild hread hwl
      rcases toBC_mutLoan_inv (.of_childAt hchild) hto_old with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, -, hlatest⟩ |
        ⟨ℓ, Α_c, α, τ_f, τs, rfl, -, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, -, hlatest⟩ |
        ⟨α', v_inner, rfl, hα', hto_inner⟩ | hhidden
      · cases hread with
        | ifThenElse hv => cases hv
        | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv => cases hv
        | base hPi hout => simp at *
        | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
        | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
        | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
      · cases hread with
        | ifThenElse hv => cases hv
        | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv => cases hv
        | base hPi hout => simp at *
        | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
        | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
        | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
      · cases hread with
        | ifThenElse hv => cases hv
        | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv => cases hv
        | base hPi hout => simp at *
        | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
        | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
        | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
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
      intro old_l new_l read_l Pi_l hguard hgh hto_old hread hwl hreal
      have himage := hreal.imageStep hguard hgh
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard hgh
      simp only [BC.PathElem.toLLBCA] at hchild hread hwl
      rcases toBC_mutBorrow_inv (α := some _) (.of_childAt hchild) hto_old with
        ⟨ℓ, α₀, τ_p₀, v_cur, rfl, hto_cur⟩ | ⟨τ_p_0, τ_c_0, ηs, rfl⟩ | ⟨ℓ, Α_c, τ_p_0, τ_c_0, v_c, rfl⟩ | hhidden
      · simp only [Value.childAt, Option.some.injEq] at hchild
        subst hchild
        cases hwl with
        | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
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
            | derefMutBorrow hvr hpr hout hwr' =>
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
            | base hp _ => simp at hp
            | derefBox h _ _ _ => simp at h
            | derefShrBorrow h _ _ _ => simp at h
            | mutLoan h _ _ _ => simp at h
            | shrLoan h _ _ _ => simp at h
            | fieldTuple h _ _ _ _ => simp at h
            | fieldCons h _ _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | cyclicMutBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | shrLoan h _ _ _ => simp at h
        | fieldTuple h _ _ _ _ => simp at h
        | fieldAdt h _ _ _ _ => simp at h
      · cases hwl with
        | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
        | ifThenElse hv => cases hv
        | var h _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | derefMutBorrow h _ _ _ => simp at h
        | cyclicMutBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | shrLoan h _ _ _ => simp at h
        | fieldTuple h _ _ _ _ => simp at h
        | fieldAdt h _ _ _ _ => simp at h
      · /- A cyclic mutable borrow has ended, so no `Write` enters it through a
           `deref`; only a `cycle` projection can, and BC has none. -/
        cases hwl with
        | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
        | ifThenElse hv => cases hv
        | base => simp_all
        | var => simp_all
        | derefBox => simp_all
        | derefMutBorrow => simp_all
        | cyclicMutBorrow => simp_all
        | virtualMutLoan => simp_all
        | fakeMutLoan => simp_all
        | bot => simp_all
        | shrLoan => simp_all
        | fieldTuple => simp_all
        | fieldAdt => simp_all
      · /- `toBC`'s hidden-ML case: the source is a hidden mutable loan, which no
           `WriteRead` rule can enter. -/
        exact (writeRead_hidden_elim hguard hhidden hread himage trivial).elim
  | derefSharedBorrow _ _ _ hallow _ _ =>
      rcases hk with hk | hk
      · subst hk
        rcases hallow with h | ⟨β, h, _⟩
        · cases h
        · cases h
      · subst hk
        rcases hallow with h | ⟨β, h, _⟩
        · cases h
        · cases h
  | enterSharedLoan hv hkne hP hPi _ ih =>
      rcases hk with hk | hk
      · exact absurd hk hkne
      · subst hv
        subst hP
        subst hPi
        refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
        clear hreal hto_old hread hwl old_l new_l read_l Pi_l
        intro old_l new_l read_l Pi_l hguard hgh hto_old hread hwl hreal
        have himage := hreal.imageStep hguard hgh
        obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard hgh
        simp only [BC.PathElem.toLLBCA] at hchild hread hwl
        obtain ⟨α', hα', ℓ, v_inner, rfl, hto_inner⟩ :=
          (toBC_shrLoan_inv_lftVar (.of_childAt hchild) hto_old).resolve_right
            (fun hhidden => writeRead_hidden_elim hguard hhidden hread himage trivial)
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα'
        subst hα'
        simp only [Value.childAt, Option.some.injEq] at hchild
        subst hchild
        cases hwl with
        | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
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
            | base hp _ => simp at hp
            | derefBox h _ _ _ => simp at h
            | derefMutBorrow h _ _ _ => simp at h
            | derefShrBorrow h _ _ _ => simp at h
            | mutLoan h _ _ _ => simp at h
            | fieldTuple h _ _ _ _ => simp at h
            | fieldCons h _ _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | derefMutBorrow h _ _ _ => simp at h
        | cyclicMutBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | fieldTuple h _ _ _ _ => simp at h
        | fieldAdt h _ _ _ _ => simp at h
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      subst hv
      subst hP
      subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hgh hto_old hread hwl hreal
      have himage := hreal.imageStep hguard hgh
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard hgh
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
      | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
      | ifThenElse hv => cases hv
      | var h _ _ _ => simp at h
      | fieldAdt h _ _ _ _ => simp at h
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
          | base hp _ => simp at hp
          | derefBox h _ _ _ => simp at h
          | derefMutBorrow h _ _ _ => simp at h
          | derefShrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefBox h _ _ _ => simp at h
      | derefMutBorrow h _ _ _ => simp at h
      | cyclicMutBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h

  | @fieldCons _ _ _ _ _ _ fieldTypes fieldIndex _ innerP _ innerPi _
      hv hlookup hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      refine realizesPath_peel (fun h => by simp at h) ?_ hreal hto_old hread hwl
      clear hreal hto_old hread hwl old_l new_l read_l Pi_l
      intro old_l new_l read_l Pi_l hguard hgh hto_old hread hwl hreal
      have himage := hreal.imageStep hguard hgh
      obtain ⟨c, Q, hchild, rfl, hrealInner⟩ := hreal.cons_inv hguard hgh
      simp only [BC.PathElem.toLLBCA] at hchild hread hwl
      obtain ⟨αs?, vs, ηs, rfl, hlen, htos⟩ :=
        (toBC_cons_inv (.of_childAt hchild) hto_old).resolve_right
          (fun hhidden => writeRead_hidden_elim hguard hhidden hread himage trivial)
      simp only [Value.childAt] at hchild
      obtain ⟨hiType, hgetType⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hiValue : fieldIndex < vs.length := by omega
      have htoComponent := htos fieldIndex hiValue hiType
      rw [hgetType] at htoComponent
      cases hwl with
      | resLoan hv | activatedResLoan hv | ghost hv | activatedResBorrow hv | cyclicResLoan hv
      | ifThenElse hv => cases hv
      | var h _ _ _ => simp at h
      | fieldTuple h _ _ _ _ => simp at h
      | @fieldAdt _ _ _ vi vi' _ _ _ _ _ sourceValues _ sourceIndex
          _ innerPath hvl hlookupL hpL hout hwl' =>
          injection hvl with hT hn hcons hαs hτs hvalues hηs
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
          | base hp _ => simp at hp
          | derefBox h _ _ _ => simp at h
          | derefMutBorrow h _ _ _ => simp at h
          | derefShrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefBox h _ _ _ => simp at h
      | derefMutBorrow h _ _ _ => simp at h
      | cyclicMutBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h

/-- **A `mut` place evaluation walks a shared-loan-free path.**

    `PlaceProj-Enter-SharedLoan` is the only rule that enters a shared loan and
    it requires `k ≠ mut`, so a `mut` place evaluation never meets one, and its
    path is a `WriteRead` path; the BC path it realises is supplied separately
    (`access_toBC_mut_supported`). -/
private theorem MutRead.writeRead {v v' : Value} {Pi_l : PathElems}
    (h : MutRead v Pi_l v') (hu : v.UnfoldedPath Pi_l) :
    WriteRead v Pi_l v' := by
  induction h with
  | base hp hv =>
      subst hp; subst hv
      exact .base rfl rfl
  | derefBox hv hp hi ih =>
      subst hv; subst hp
      exact .derefBox rfl rfl (ih (hu.tail rfl))
  | derefMutBorrow hv hp hi ih =>
      subst hv; subst hp
      exact .derefMutBorrow rfl rfl (ih (hu.tail rfl))
  | fakeMutLoan hv hp hi ih =>
      subst hv; subst hp
      exact .fakeMutLoan rfl rfl (ih (hu.tail rfl))
  | resLoan hv hp hi ih =>
      subst hv; subst hp
      exact .resLoan rfl rfl (ih (hu.tail rfl))
  | virtualBottom hv hp hi ih =>
      subst hv; subst hp
      exact .virtualBottom rfl rfl (ih (hu.tail rfl))
  | ghost hv hp hi ih =>
      subst hv; subst hp
      exact .ghost rfl rfl (ih (hu.tail rfl))
  | @fieldTuple source child out vs i P Q hv hg hp hi ih =>
      subst hv; subst hp
      have hc : (Value.tuple vs).childAt (.field i) = some child := by
        simpa only [Value.childAt] using hg
      exact .fieldTuple rfl hg rfl (ih (hu.tail hc))
  | @fieldAdt source child out T n cons αs ts vs ηs i P Q hv hg hp hi ih =>
      subst hv; subst hp
      have hcons := hu.adt_cons
      subst hcons
      have hc : (Value.adt T n true αs ts vs ηs).childAt (.field i) = some child := by
        simpa only [Value.childAt] using hg
      exact .fieldAdt rfl hg rfl (ih (hu.tail hc))

theorem envWrite_toBC {Ω Ω_l' : Env} {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : BC.PathElems} {v nv : Value}
    {τ nt : BC.Value}
    {Pi_l : PathElems}
    (hpl : Place Γ Ω p .mut v ⟨i_l, Pi_l⟩)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩)
    (hwl : EnvWrite Ω ⟨i_l, Pi_l⟩ nv Ω_l')
    (hwr : BC.EnvWrite Ω.toBC ⟨i_r, Pi⟩ nt Ω_r')
    (hto_new : nv.toBC = nt)
    (hclosed : Env.ClosedCycles Ω)
    (hmut : Env.MutablePath Ω ⟨i_l, Pi_l⟩ v)
    (hu : Env.UnfoldedPath Ω ⟨i_l, Pi_l⟩)
    (hreal : ∀ root, Ω.lookup i_l = some root → root.RealizesPath Pi Pi_l) :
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
          have hread_l := (hmut w hlook).writeRead (hu w hlook)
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
                      (hreal w hlook)
                  obtain ⟨b_l, hget_l, hbval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wl
                  obtain ⟨b_r, hget_r, hbrval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wr
                  obtain ⟨x_r, old_r⟩ := b_r
                  subst hbval
                  subst hbrval
                  have hx : x_r = p.var := by
                    rw [BC.Env.findVarPos,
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
