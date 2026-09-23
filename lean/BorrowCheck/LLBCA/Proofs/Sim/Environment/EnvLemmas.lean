/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas — Reusable lemmas about `Env.consAnon` and reads.

  `Env.consAnon v Ω` prepends an anonymous binding `_ ↦ v`, shifting every existing position by
  one. These lemmas characterize `Env.lookup` / `EnvRead` on the extended environment, which is
  what the `WellFormedVal (v, Ω)` obligations reduce to.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Path

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp]
theorem consAnon_lookup_zero (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).lookup 0 = some v := rfl

@[simp]
theorem consAnon_lookup_succ (v : Value) (Ω : Env) (i : Nat) :
    (Env.consAnon v Ω).lookup (i + 1) = Ω.lookup i := rfl

/-- Reading the extended environment at a shifted position is reading the original. -/
theorem consAnon_envRead_succ {v : Value} {Ω : Env} {projs : PathElems} {i : Nat} {r : Value} :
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
theorem consAnon_envRead_zero {v : Value} {Ω : Env} {projs : PathElems} {r : Value} :
    EnvRead (Env.consAnon v Ω) ⟨0, projs⟩ r ↔ Read v projs r := by
  constructor
  · intro h
    cases h with
    | base hl hread =>
        simp only [consAnon_lookup_zero, Option.some.injEq] at hl
        subst hl; exact hread
  · intro h
    exact EnvRead.base (by simp) h

theorem PlaceEval.mapEnv {Γ : BC.LftCtx} {Ω Ω' : Env} (f : Path → Path)
    (happend : ∀ (π : Path) (e : PathElem),
      f (π ++ [e]) = f π ++ [e])
    (hloan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) →
      EnvRead Ω' (f π) (.shrLoan vis ℓ α v))
    (hcyclic : ∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {v : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c v) →
      EnvRead Ω' (f π) (.cyclicMutBorrow ℓ β τ_p τ_c v))
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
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
  | cyclicMutLoan hv hread _ ih =>
      /- `PlaceProj-CyclicMutableLoan` is the second environment jump besides
         `PlaceProj-Deref-SharedBorrow`: it re-reads the matching cyclic mutable
         borrow, so the transport needs its own read hypothesis. -/
      apply PlaceEval.cyclicMutLoan hv (hcyclic hread)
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

/-! ### WF-CYCLE is a per-binding property

`Env.ClosedCycles` requires the matching cyclic mutable borrow to sit at a path
of which the loan's path is an *extension* — in particular at the same binding
position. So the predicate never relates two bindings, and it is equivalent to
a purely value-local statement about every bound value. That equivalence is
what makes the `Env.consAnon` / `Env.consAnonList` bookkeeping of operand
evaluation trivial. -/

/-- Value-level WF-CYCLE: every cyclic mutable loan inside `v` sits behind the
    `cycle` step of a cyclic mutable borrow that is itself inside `v`. -/
def Value.ClosedCycles (v : Value) : Prop :=
  ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value},
    Read v Q (.cyclicMutLoan vis ℓ α τ_f τs) →
    ∃ (Q_b : PathElems) (β : Option Lifetime) (τ_p τ_c : BC.Value)
      (v_c : Value),
      Read v Q_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) ∧
      Q_b ++ [PathElem.cycle] <+: Q

private theorem Env.closedCycles_iff {Ω : Env} :
    Env.ClosedCycles Ω ↔
      ∀ {i : Nat} {v : Value}, Ω.lookup i = some v → Value.ClosedCycles v := by
  constructor
  · intro h i v hlook Q vis ℓ α τ_f τs hread
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, hpos, hprojs⟩ :=
      h (EnvRead.base (π := ⟨i, Q⟩) hlook hread)
    obtain ⟨pos_b, projs_b⟩ := π_b
    have hpos' : pos_b = i := hpos
    subst hpos'
    have hprojs' : projs_b ++ [PathElem.cycle] <+: Q := hprojs
    cases hborrow with
    | base hlook' hread' =>
        simp only at hlook'
        rw [hlook] at hlook'
        injection hlook' with heq
        subst heq
        exact ⟨projs_b, β, τ_p, τ_c, v_c, hread', hprojs'⟩
  · intro h π_l vis ℓ α τ_f τs hread
    cases hread with
    | base hlook hread =>
        obtain ⟨Q_b, β, τ_p, τ_c, v_c, hborrow, hprefix⟩ := h hlook hread
        exact ⟨⟨π_l.pos, Q_b⟩, β, τ_p, τ_c, v_c,
          EnvRead.base hlook hborrow, rfl, hprefix⟩

theorem Value.ClosedCycles.of_noCyclicMutLoan {v : Value}
    (h : ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      ¬ Read v Q (.cyclicMutLoan vis ℓ α τ_f τs)) :
    Value.ClosedCycles v := fun hread => absurd hread h

theorem Value.ClosedCycles.lit {lv : Literal} :
    Value.ClosedCycles (.lit lv) :=
  Value.ClosedCycles.of_noCyclicMutLoan (by
    intro Q vis ℓ α τ_f τs hread
    cases hread with
    | base _ hv => simp at hv
    | _ => simp_all)

theorem Value.ClosedCycles.bot {v? : Option Value} {τ : BC.Value}
    (h : ∀ w, v? = some w → Value.ClosedCycles w) :
    Value.ClosedCycles (.bot v? τ) := by
  intro Q vis ℓ α τ_f τs hread
  cases hread with
  | base _ hv => simp at hv
  | bot hv hQ hinner =>
      injection hv with hvw hτ
      subst hvw
      subst hτ
      subst hQ
      obtain ⟨Q_b, β, τ_p, τ_c, v_c, hborrow, hprefix⟩ := h _ rfl hinner
      exact ⟨PathElem.bot :: Q_b, β, τ_p, τ_c, v_c,
        Read.bot rfl rfl hborrow, by simpa using hprefix⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.ClosedCycles.box {v : Value} (h : Value.ClosedCycles v) :
    Value.ClosedCycles (.box v) := by
  intro Q vis ℓ α τ_f τs hread
  cases hread with
  | base _ hv => simp at hv
  | derefBox hv hQ hinner =>
      injection hv with hv'
      subst hv'
      subst hQ
      obtain ⟨Q_b, β, τ_p, τ_c, v_c, hborrow, hprefix⟩ := h hinner
      exact ⟨PathElem.deref :: Q_b, β, τ_p, τ_c, v_c,
        Read.derefBox rfl rfl hborrow, by simpa using hprefix⟩
  | _ => simp only [reduceCtorEq] at *

/-- The converse of `Value.ClosedCycles.box`: a box is transparent, so its
    content closes its own cycles as soon as the box does. `Eval-Free` needs this
    direction — it keeps `v`, not `□ v`. -/
theorem Value.ClosedCycles.unbox {v : Value}
    (h : Value.ClosedCycles (.box v)) : Value.ClosedCycles v := by
  intro Q vis ℓ α τ_f τs hread
  obtain ⟨Q_b, β, τ_p, τ_c, v_c, hborrow, hprefix⟩ :=
    h (Read.derefBox rfl rfl hread)
  cases Q_b with
  | nil => simp [List.cons_prefix_cons] at hprefix
  | cons e Q_b =>
      simp only [List.cons_append, List.cons_prefix_cons] at hprefix
      obtain ⟨rfl, hprefix⟩ := hprefix
      cases hborrow with
      | base _ hv => simp at hv
      | derefBox hv hQ hinner =>
          injection hv with hv'
          subst hv'
          simp only [List.cons.injEq] at hQ
          obtain ⟨-, rfl⟩ := hQ
          exact ⟨Q_b, β, τ_p, τ_c, v_c, hinner, hprefix⟩
      | _ => simp only [reduceCtorEq] at *

theorem Value.ClosedCycles.mutBorrow {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (h : Value.ClosedCycles v) :
    Value.ClosedCycles (.mutBorrow ℓ α₀ α τ_p v) := by
  intro Q vis ℓ' α' τ_f τs hread
  cases hread with
  | base _ hv => simp at hv
  | derefMutBorrow hv hQ hinner =>
      injection hv with _ _ _ _ hv'
      subst hv'
      subst hQ
      obtain ⟨Q_b, β, τ_p', τ_c, v_c, hborrow, hprefix⟩ := h hinner
      exact ⟨PathElem.deref :: Q_b, β, τ_p', τ_c, v_c,
        Read.derefMutBorrow rfl rfl hborrow, by simpa using hprefix⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.ClosedCycles.shrLoan {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime}
    {v : Value} (h : Value.ClosedCycles v) :
    Value.ClosedCycles (.shrLoan vis ℓ α v) := by
  intro Q vis' ℓ' α' τ_f τs hread
  cases hread with
  | base _ hv => simp at hv
  | shrLoan hv hQ hinner =>
      injection hv with _ _ _ hv'
      subst hv'
      subst hQ
      obtain ⟨Q_b, β, τ_p, τ_c, v_c, hborrow, hprefix⟩ := h hinner
      exact ⟨PathElem.loan :: Q_b, β, τ_p, τ_c, v_c,
        Read.shrLoan rfl rfl hborrow, by simpa using hprefix⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.ClosedCycles.mutLoan {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} :
    Value.ClosedCycles (.mutLoan vis ℓ α₀ α τ_f τs) :=
  Value.ClosedCycles.of_noCyclicMutLoan (by
    intro Q vis ℓ α τ_f τs hread
    cases hread with
    | base _ hv => simp at hv
    | _ => simp_all)

theorem Value.ClosedCycles.shrBorrow {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value} :
    Value.ClosedCycles (.shrBorrow ℓ P α₀ τ₀ α τ) :=
  Value.ClosedCycles.of_noCyclicMutLoan (by
    intro Q vis ℓ α τ_f τs hread
    cases hread with
    | base _ hv => simp at hv
    | _ => simp_all)

private theorem Value.ClosedCycles.var {name : String} {v : Value}
    (h : Value.ClosedCycles v) : Value.ClosedCycles (.var name v) := by
  intro Q vis ℓ α τ_f τs hread
  cases hread with
  | base _ hv => simp at hv
  | var hv hQ hinner =>
      injection hv with _ hv'
      subst hv'
      subst hQ
      obtain ⟨Q_b, β, τ_p, τ_c, v_c, hb, hpre⟩ := h hinner
      exact ⟨PathElem.var :: Q_b, β, τ_p, τ_c, v_c,
        Read.var rfl rfl hb, by simpa using hpre⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.ClosedCycles.deadMutBorrow {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {v? : Option Value}
    (h : ∀ w, v? = some w → Value.ClosedCycles w) :
    Value.ClosedCycles (.deadMutBorrow α τ_p τ_c v?) := by
  intro Q vis ℓ α' τ_f τs hread
  cases hread with
  | base _ hv => simp at hv
  | deadMutBorrow hv hQ hinner =>
      injection hv with _ _ _ hv'
      subst hv'
      subst hQ
      obtain ⟨Q_b, β, σ_p, σ_c, v_c, hb, hpre⟩ := h _ rfl hinner
      exact ⟨PathElem.bot :: Q_b, β, σ_p, σ_c, v_c,
        Read.deadMutBorrow rfl rfl hb, by simpa using hpre⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.ClosedCycles.deadShrBorrow {α : Option Lifetime}
    {τ : BC.Value} {v? : Option Value}
    (h : ∀ w, v? = some w → Value.ClosedCycles w) :
    Value.ClosedCycles (.deadShrBorrow α τ v?) := by
  intro Q vis ℓ α' τ_f τs hread
  cases hread with
  | base _ hv => simp at hv
  | deadShrBorrow hv hQ hinner =>
      injection hv with _ _ hv'
      subst hv'
      subst hQ
      obtain ⟨Q_b, β, σ_p, σ_c, v_c, hb, hpre⟩ := h _ rfl hinner
      exact ⟨PathElem.bot :: Q_b, β, σ_p, σ_c, v_c,
        Read.deadShrBorrow rfl rfl hb, by simpa using hpre⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.ClosedCycles.virtualMutLoan {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Value.ClosedCycles v) :
    Value.ClosedCycles (.virtualMutLoan α₀ α v τ_f τs) := by
  intro Q vis ℓ α' τ_f' τs' hread
  cases hread with
  | base _ hv => simp at hv
  | virtualMutLoan hv hQ hinner =>
      injection hv with _ _ hv'
      subst hv'
      subst hQ
      obtain ⟨Q_b, β, σ_p, σ_c, v_c, hb, hpre⟩ := h hinner
      exact ⟨PathElem.loan :: Q_b, β, σ_p, σ_c, v_c,
        Read.virtualMutLoan rfl rfl hb, by simpa using hpre⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.ClosedCycles.fakeMutLoan {α : Option Lifetime} {v : Value}
    (h : Value.ClosedCycles v) :
    Value.ClosedCycles (.fakeMutLoan α v) := by
  intro Q vis ℓ α' τ_f τs hread
  cases hread with
  | base _ hv => simp at hv
  | fakeMutLoan hv hQ hinner =>
      injection hv with _ hv'
      subst hv'
      subst hQ
      obtain ⟨Q_b, β, σ_p, σ_c, v_c, hb, hpre⟩ := h hinner
      exact ⟨PathElem.loan :: Q_b, β, σ_p, σ_c, v_c,
        Read.fakeMutLoan rfl rfl hb, by simpa using hpre⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.ClosedCycles.tuple {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.ClosedCycles vs[i]) :
    Value.ClosedCycles (.tuple vs) := by
  intro Q vis ℓ α τ_f τs hread
  cases hread with
  | base _ hv => simp at hv
  | @fieldTuple _ _ v_i vs' i _ _ hv hlookup hQ hinner =>
      injection hv with hvs
      subst hvs
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      subst hQ
      obtain ⟨Q_b, β, τ_p, τ_c, v_c, hb, hpre⟩ := h i hi hinner
      exact ⟨PathElem.field i :: Q_b, β, τ_p, τ_c, v_c,
        Read.fieldTuple rfl hlookup rfl hb, by simpa using hpre⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.ClosedCycles.adt {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.ClosedCycles vs[i]) :
    Value.ClosedCycles (.adt T n cons αs τs vs) := by
  intro Q vis ℓ α τ_f τ_s hread
  cases hread with
  | base _ hv => simp at hv
  | @fieldAdt _ _ υ_f _ _ _ _ _ υs f _ _ hv hlookup hQ hinner =>
      injection hv with _ _ _ _ _ hvs
      subst hvs
      obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      subst hQ
      obtain ⟨Q_b, β, τ_p, τ_c, v_c, hb, hpre⟩ := h f hf hinner
      exact ⟨PathElem.field f :: Q_b, β, τ_p, τ_c, v_c,
        Read.fieldAdt rfl hlookup rfl hb, by simpa using hpre⟩
  | _ => simp only [reduceCtorEq] at *

/-- A cyclic mutable loan is never closed on its own: WF-CYCLE demands a
    matching cyclic mutable borrow *strictly above* it. -/
private theorem Value.ClosedCycles.cyclicMutLoan_elim {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Value.ClosedCycles (.cyclicMutLoan vis ℓ α τ_f τs)) : False := by
  obtain ⟨Q_b, β, τ_p, τ_c, v_c, hb, hpre⟩ := h (Read.base rfl rfl)
  simp at hpre

/-- WF-CYCLE of a cyclic mutable borrow depends only on its loan identifier and
    on the retained value, both of which `Subtype-CyclicMutableBorrow` fixes. -/
private theorem Value.ClosedCycles.cyclicMutBorrow_congr {ℓ : LoanId}
    {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : BC.Value} {v : Value}
    (h : Value.ClosedCycles (.cyclicMutBorrow ℓ α τ_p τ_c v)) :
    Value.ClosedCycles (.cyclicMutBorrow ℓ β τ'_p τ'_c v) := by
  intro Q vis ℓ' γ σ_f σs hread
  cases hread with
  | base _ hv => simp at hv
  | cyclicMutBorrow hv hQ hinner =>
      injection hv with _ _ _ _ hv'
      subst hv'
      subst hQ
      obtain ⟨Q_b, δ, ρ_p, ρ_c, w_c, hb, hpre⟩ :=
        h (Read.cyclicMutBorrow rfl rfl hinner)
      cases hb with
      | base hQb hval =>
          subst hQb
          injection hval with hℓ _ _ _ hw
          subst hℓ
          subst hw
          exact ⟨[], β, τ'_p, τ'_c, w_c, Read.base rfl rfl, by simp⟩
      | @cyclicMutBorrow _ _ _ _ _ _ _ _ Q_b' hv' hQb hinnerB =>
          subst hQb
          injection hv' with _ _ _ _ hvv
          subst hvv
          exact ⟨PathElem.cycle :: Q_b', δ, ρ_p, ρ_c, w_c,
            Read.cyclicMutBorrow rfl rfl hinnerB, hpre⟩
      | _ => simp only [reduceCtorEq] at *
  | _ => simp only [reduceCtorEq] at *

theorem Env.ClosedCycles.consAnon {Ω : Env} {w : Value}
    (h : Env.ClosedCycles Ω) (hw : Value.ClosedCycles w) :
    Env.ClosedCycles (Env.consAnon w Ω) := by
  rw [Env.closedCycles_iff]
  intro i v hlook
  cases i with
  | zero =>
      rw [consAnon_lookup_zero] at hlook
      injection hlook with heq
      exact heq ▸ hw
  | succ k =>
      rw [consAnon_lookup_succ] at hlook
      exact Env.closedCycles_iff.mp h hlook

theorem Env.ClosedCycles.tail_consAnon {Ω : Env} {w : Value}
    (h : Env.ClosedCycles (Env.consAnon w Ω)) : Env.ClosedCycles Ω := by
  rw [Env.closedCycles_iff] at h ⊢
  intro i v hlook
  exact h (i := i + 1) (by rw [consAnon_lookup_succ]; exact hlook)

theorem Env.ClosedCycles.head_consAnon {Ω : Env} {w : Value}
    (h : Env.ClosedCycles (Env.consAnon w Ω)) : Value.ClosedCycles w :=
  Env.closedCycles_iff.mp h (i := 0) rfl

theorem Env.ClosedCycles.consAnonList {Ω : Env} : ∀ {held : List Value},
    Env.ClosedCycles Ω → (∀ w ∈ held, Value.ClosedCycles w) →
    Env.ClosedCycles (Env.consAnonList held Ω)
  | [], h, _ => h
  | w :: ws, h, hall =>
      Env.ClosedCycles.consAnon
        (Env.ClosedCycles.consAnonList (held := ws) h
          (fun u hu => hall u (List.mem_cons_of_mem _ hu)))
        (hall w (List.mem_cons_self ..))

theorem Env.ClosedCycles.tail_consAnonList {Ω : Env} : ∀ {held : List Value},
    Env.ClosedCycles (Env.consAnonList held Ω) → Env.ClosedCycles Ω
  | [], h => h
  | _ :: ws, h =>
      Env.ClosedCycles.tail_consAnonList (held := ws) h.tail_consAnon

/-- **Reading after a write**, in general position: the read is either disjoint
    from the written path (and so unaffected), or it goes through the written
    path (and lands inside the new value), or it stops strictly above it (and so
    sees the rewritten ancestor). `writeBot_readI` in `Sim/Move/MoveReloc.lean` is
    the `⊥`-specialised version of this. -/
private theorem Value.write_readI {w nv w' r : Value} {Pi R : PathElems}
    (hwrite : Write w Pi nv w') (hread : Read w' R r) :
    (PathElems.Disjoint Pi R ∧ Read w R r) ∨
    (∃ S, R = Pi ++ S ∧ Read nv S r) ∨
    (∃ S, Pi = R ++ S ∧ S ≠ [] ∧
      ∃ mid, Read w R mid ∧ Write mid S nv r) := by
  rcases Classical.em (Pi <+: R) with hprefix | hprefix
  · obtain ⟨S, rfl⟩ := hprefix
    refine Or.inr (Or.inl ⟨S, rfl, ?_⟩)
    obtain ⟨mid, hmid, hrest⟩ := hread.split
    have hmidEq : mid = nv := Read.det hmid (Write.readback hwrite)
    subst mid
    exact hrest
  · rcases Classical.em (R <+: Pi) with hprefix' | hprefix'
    · obtain ⟨S, rfl⟩ := hprefix'
      have hS : S ≠ [] := by
        rintro rfl
        exact hprefix (by simp)
      obtain ⟨mid, mid', hreadMid, hwriteMid, hwriteOuter⟩ := Write.split hwrite
      refine Or.inr (Or.inr ⟨S, rfl, hS, mid, hreadMid, ?_⟩)
      have hreadBack : Read w' R mid' := Write.readback hwriteOuter
      have heq := Read.det hread hreadBack
      subst mid'
      exact hwriteMid
    · exact Or.inl
        ⟨⟨hprefix, hprefix'⟩,
          (Write.read_disjoint_value hwrite ⟨hprefix, hprefix'⟩).mp hread⟩

/-! ### Reading and writing preserve WF-CYCLE away from `cycle` steps

A cyclic mutable borrow's retained value can only be entered through a `cycle`
projection, so a path that never mentions `cycle` neither escapes from nor
enters a cyclic pair. Both lemmas below are consequences of that single fact,
packaged as the prefix arithmetic of `cycleFree_prefix`. -/

/-- If `A ++ [cycle]` sits inside `Pi ++ Q` and `Pi` mentions no `cycle`, then
    `Pi` is a prefix of `A`: the `cycle` step has to come at or after the end of
    `Pi`. -/
private theorem cycleFree_prefix {A Pi Q : PathElems}
    (h : A ++ [PathElem.cycle] <+: Pi ++ Q)
    (hnc : PathElem.cycle ∉ Pi) : Pi <+: A := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append Pi Q) with
    hle | hge
  · exact absurd (hle.subset (by simp)) hnc
  · rcases List.prefix_or_prefix_of_prefix hge
      (List.prefix_append A [PathElem.cycle]) with hle' | hge'
    · exact hle'
    · obtain ⟨R, hR⟩ := hge'
      have hRcycle : R <+: [PathElem.cycle] := by
        refine (List.prefix_append_right_inj A).mp ?_
        rw [hR]
        exact hge
      cases R with
      | nil => exact (by simpa using hR.symm) ▸ List.prefix_refl A
      | cons x t =>
          obtain ⟨u, hu⟩ := hRcycle
          simp only [List.cons_append, List.cons.injEq] at hu
          obtain ⟨rfl, _⟩ := hu
          exact absurd (hR ▸ List.mem_append_right A (by simp)) hnc

/-- A sub-value reached without crossing a `cycle` step inherits WF-CYCLE. -/
private theorem Value.ClosedCycles.read {w v : Value} {Pi : PathElems}
    (h : Value.ClosedCycles w) (hread : Read w Pi v)
    (hnc : PathElem.cycle ∉ Pi) : Value.ClosedCycles v := by
  intro Q vis ℓ α τ_f τs hloan
  obtain ⟨Q_b, β, τ_p, τ_c, v_c, hborrow, hpre⟩ := h (hread.append hloan)
  obtain ⟨Q_b', rfl⟩ := cycleFree_prefix hpre hnc
  obtain ⟨mid, hleft, hright⟩ := hborrow.split
  have := Read.det hleft hread
  subst this
  refine ⟨Q_b', β, τ_p, τ_c, v_c, hright, ?_⟩
  have : Pi ++ (Q_b' ++ [PathElem.cycle]) <+: Pi ++ Q := by
    simpa [List.append_assoc] using hpre
  exact (List.prefix_append_right_inj Pi).mp this

/-- Writing a value that itself satisfies WF-CYCLE at a `cycle`-free path
    preserves WF-CYCLE. -/
private theorem Value.ClosedCycles.write {w nv out : Value} {Pi : PathElems}
    (h : Value.ClosedCycles w) (hnv : Value.ClosedCycles nv)
    (hwrite : Write w Pi nv out) (hnc : PathElem.cycle ∉ Pi) :
    Value.ClosedCycles out := by
  intro Q vis ℓ α τ_f τs hloan
  rcases Value.write_readI hwrite hloan with
    ⟨hdisj, hsource⟩ | ⟨S, rfl, hinner⟩ | ⟨S, hPi, hS, mid, hmid, hwriteMid⟩
  · obtain ⟨Q_b, β, τ_p, τ_c, v_c, hborrow, hpre⟩ := h hsource
    have hQbQ : Q_b <+: Q :=
      (List.prefix_append Q_b [PathElem.cycle]).trans hpre
    have hdisjB : PathElems.Disjoint Pi Q_b := by
      refine ⟨fun hp => hdisj.1 (hp.trans hQbQ), fun hp => ?_⟩
      by_cases hEq : Q_b = Pi
      · exact hdisj.1 (hEq ▸ hQbQ)
      · obtain ⟨S, rfl⟩ := hp
        have hS : S ≠ [] := by rintro rfl; exact hEq (by simp)
        obtain ⟨mid, mid', hreadMid, hwriteMid, _⟩ := Write.split hwrite
        have := Read.det hreadMid hborrow
        subst this
        cases S with
        | nil => exact absurd rfl hS
        | cons e S' =>
            cases hwriteMid with
            | cyclicMutBorrow hv hP hout hinner =>
                injection hP with he
                subst he
                exact hnc (List.mem_append_right _ (by simp))
            | _ => simp only [reduceCtorEq] at *
    exact ⟨Q_b, β, τ_p, τ_c, v_c,
      (Write.read_disjoint_value hwrite hdisjB).mpr hborrow, hpre⟩
  · obtain ⟨S_b, β, τ_p, τ_c, v_c, hborrow, hpre⟩ := hnv hinner
    refine ⟨Pi ++ S_b, β, τ_p, τ_c, v_c,
      (Write.readback hwrite).append hborrow, ?_⟩
    have : Pi ++ (S_b ++ [PathElem.cycle]) <+: Pi ++ S :=
      (List.prefix_append_right_inj Pi).mpr hpre
    simpa [List.append_assoc] using this
  · cases S with
    | nil => exact absurd rfl hS
    | cons e S' =>
        cases hwriteMid with
        | base => simp_all
        | var => simp_all
        | derefBox => simp_all
        | derefMutBorrow => simp_all
        | deadMutBorrow => simp_all
        | deadShrBorrow => simp_all
        | cyclicMutBorrow => simp_all
        | virtualMutLoan => simp_all
        | fakeMutLoan => simp_all
        | bot => simp_all
        | shrLoan => simp_all
        | fieldTuple => simp_all
        | fieldAdt => simp_all

/-- A value read from a WF-CYCLE environment at a `cycle`-free path satisfies
    value-level WF-CYCLE. -/
theorem Env.ClosedCycles.envRead {Ω : Env} {π : Path} {v : Value}
    (h : Env.ClosedCycles Ω) (hread : EnvRead Ω π v)
    (hnc : PathElem.cycle ∉ π.projs) : Value.ClosedCycles v := by
  cases hread with
  | base hlook hrd =>
      exact Value.ClosedCycles.read (Env.closedCycles_iff.mp h hlook) hrd hnc

/-- **WF-CYCLE survives retargeting.**  `Subtype-CyclicMutableLoan` preserves
    the loan identifier and `Subtype-CyclicMutableBorrow` preserves both the loan
    identifier *and* the retained value, so every cyclic pair inside a value is
    carried across a subtyping step at the same position. -/
theorem Subtype.closedCycles {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    Value.ClosedCycles v → Value.ClosedCycles v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ _ source target _ =>
      Value.ClosedCycles source → Value.ClosedCycles target)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Α Λ source target heq hcc
    exact heq ▸ hcc
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hcc
    exact ih₁₂ (ih₀₁ hcc)
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p τ'_p v_c v'_c
      hsource htarget hle hp hcur ih hcc
    subst source
    subst target
    exact Value.ClosedCycles.mutBorrow
      (ih (Value.ClosedCycles.read hcc (Read.derefMutBorrow rfl rfl (.base rfl rfl)) (by simp)))
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc hcc
    subst source
    subst target
    exact Value.ClosedCycles.deadMutBorrow (fun w hw => by
      subst hw
      exact Value.ClosedCycles.read hcc (Read.deadMutBorrow rfl rfl (.base rfl rfl)) (by simp))
  case shrBorrow =>
    intro Α Λ source target ℓ P α₀ τ₀ α β τ τ' hsource htarget hle hshared hcc
    subst target
    exact Value.ClosedCycles.shrBorrow
  case deadShrBorrow =>
    intro Α Λ source target α β τ τ' inner hsource htarget hle hshared hcc
    subst source
    subst target
    exact Value.ClosedCycles.deadShrBorrow (fun w hw => by
      subst hw
      exact Value.ClosedCycles.read hcc (Read.deadShrBorrow rfl rfl (.base rfl rfl)) (by simp))
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hcc
    subst target
    exact Value.ClosedCycles.mutLoan
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih _ hcc
    subst source
    subst target
    exact Value.ClosedCycles.virtualMutLoan
      (ih (Value.ClosedCycles.read hcc (Read.virtualMutLoan rfl rfl (.base rfl rfl)) (by simp)))
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih hcc
    subst source
    subst target
    exact Value.ClosedCycles.fakeMutLoan
      (ih (Value.ClosedCycles.read hcc (Read.fakeMutLoan rfl rfl (.base rfl rfl)) (by simp)))
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih hcc
    subst source
    have hinner : Value.ClosedCycles inner :=
      Value.ClosedCycles.read hcc
        (Read.virtualMutLoan rfl rfl (.base rfl rfl)) (by simp)
    have hchain : ∀ i (hi : i < vl.length), Value.ClosedCycles vl[i] := by
      intro i
      induction i with
      | zero =>
          intro hi
          have heq : vl[0] = inner := hfirst
          rw [heq]
          intro Q vis ℓ' β σ_f σs hr
          exact hinner hr
      | succ k ihk =>
          intro hi
          exact ih k (by omega) (ihk (by omega))
    have heqL : vl[(τ_f :: τs).length] = target := hlast
    rw [← heqL]
    intro Q vis ℓ' β σ_f σs hr
    exact hchain (τ_f :: τs).length (by omega) hr
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih hcc
    subst source
    exact ih (Value.ClosedCycles.read hcc (Read.fakeMutLoan rfl rfl (.base rfl rfl)) (by simp))
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih hcc
    subst source
    subst target
    exact Value.ClosedCycles.shrLoan
      (ih (Value.ClosedCycles.read hcc (Read.shrLoan rfl rfl (.base rfl rfl)) (by simp)))
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α hsource hdead hinner ih hcc
    subst source
    exact ih (Value.ClosedCycles.read hcc (Read.shrLoan rfl rfl (.base rfl rfl)) (by simp))
  case box =>
    intro Α Λ source target inner inner' hsource htarget hinner ih hcc
    subst source
    subst target
    exact Value.ClosedCycles.box
      (ih (Value.ClosedCycles.read hcc (Read.derefBox rfl rfl (.base rfl rfl)) (by simp)))
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen hcomponents ih hcc
    subst source
    subst target
    refine Value.ClosedCycles.tuple (fun i hi => ?_)
    have hiS : i < vs.length := by omega
    intro Q vis ℓ β σ_f σs hr
    exact ih i hiS
      (Value.ClosedCycles.read hcc (Read.fieldTuple rfl (List.getElem?_eq_getElem hiS) rfl
        (.base rfl rfl)) (by simp)) hr
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hlen hcomponents hfields ih hcc
    subst source
    subst target
    refine Value.ClosedCycles.adt (fun i hi => ?_)
    have hiS : i < vs.length := by omega
    intro Q vis ℓ β σ_f σs hr
    exact ih i hiS
      (Value.ClosedCycles.read hcc (Read.fieldAdt rfl (List.getElem?_eq_getElem hiS) rfl
        (.base rfl rfl)) (by simp)) hr
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _ hcc
    subst source
    subst target
    exact Value.ClosedCycles.bot (fun w hw => by
      injection hw with hw'
      subst hw'
      exact ih hcc)
  case botBotEmpty =>
    intro Α Λ source target τ τ' hsource htarget hcompat hcc
    subst target
    exact Value.ClosedCycles.bot (by simp)
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _ hcc
    subst source
    subst target
    exact Value.ClosedCycles.bot (fun w hw => by
      injection hw with hw'
      subst hw'
      exact ih (Value.ClosedCycles.read hcc (Read.bot rfl rfl (.base rfl rfl)) (by simp)))
  case mutBorrowDeadRight =>
    intro Α Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _ hcc
    subst target
    exact Value.ClosedCycles.deadMutBorrow (fun w hw => by
      injection hw with hw'
      subst hw'
      exact hcc)
  case shrBorrowDeadRight =>
    intro Α Λ source target α τ
      htarget hdead hforget htype _ hcc
    subst target
    exact Value.ClosedCycles.deadShrBorrow (fun w hw => by
      injection hw with hw'
      subst hw'
      exact hcc)
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih _ hcc
    subst source
    subst target
    exact Value.ClosedCycles.virtualMutLoan (ih hcc)
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih hcc
    subst source
    subst target
    exact Value.ClosedCycles.fakeMutLoan (ih hcc)
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih hcc
    subst source
    subst target
    exact Value.ClosedCycles.shrLoan (ih hcc)
  case cyclicMutBorrow =>
    intro Α Λ source target ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc hcc
    subst source
    subst target
    exact Value.ClosedCycles.cyclicMutBorrow_congr hcc
  case cyclicMutLoan =>
    intro Α Λ source target vis vis' ℓ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hcc
    subst source
    exact (Value.ClosedCycles.cyclicMutLoan_elim hcc).elim
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial

/-- **WF-CYCLE survives a move.**  The moved value is read at a `cycle`-free
    path (it comes from a BC access, which has no `cycle` rule), so every cyclic
    mutable loan inside it keeps its matching borrow inside it, and the ⊥ left
    behind carries no cycle of its own. -/
theorem Env.ClosedCycles.moveRelocate {Ω : Env} {w0 w' v nv : Value}
    {i : Nat} {Pi : PathElems}
    (hclosed : Env.ClosedCycles Ω)
    (hlook : Ω.lookup i = some w0)
    (hreadV : Read w0 Pi v)
    (hwrite : Write w0 Pi nv w')
    (hnv : Value.ClosedCycles nv)
    (hnc : PathElem.cycle ∉ Pi) :
    Env.ClosedCycles (Env.consAnon v (Ω.update i w')) := by
  have hw0 : Value.ClosedCycles w0 := Env.closedCycles_iff.mp hclosed hlook
  have htail : Env.ClosedCycles (Ω.update i w') := by
    rw [Env.closedCycles_iff]
    intro k u hlookk
    by_cases hk : k = i
    · subst hk
      rw [Env.lookup_update_self hlook] at hlookk
      injection hlookk with heq
      exact heq ▸ hw0.write hnv hwrite hnc
    · rw [Env.lookup_update_ne (fun h => hk h.symm)] at hlookk
      exact Env.closedCycles_iff.mp hclosed hlookk
  intro π_l vis ℓ α τ_f τs hread
  exact Env.ClosedCycles.consAnon htail (hw0.read hreadV hnc) hread

/-- WF-CYCLE survives an in-place write at a `cycle`-free path. -/
theorem Env.ClosedCycles.writeAt {Ω : Env} {w0 w' nv : Value}
    {i : Nat} {Pi : PathElems}
    (hclosed : Env.ClosedCycles Ω)
    (hlook : Ω.lookup i = some w0)
    (hwrite : Write w0 Pi nv w')
    (hnv : Value.ClosedCycles nv)
    (hnc : PathElem.cycle ∉ Pi) :
    Env.ClosedCycles (Ω.update i w') := by
  have hw0 : Value.ClosedCycles w0 := Env.closedCycles_iff.mp hclosed hlook
  rw [Env.closedCycles_iff]
  intro k u hlookk
  by_cases hk : k = i
  · subst hk
    rw [Env.lookup_update_self hlook] at hlookk
    injection hlookk with heq
    exact heq ▸ hw0.write hnv hwrite hnc
  · rw [Env.lookup_update_ne (fun h => hk h.symm)] at hlookk
    exact Env.closedCycles_iff.mp hclosed hlookk

/-- The environment-level form of `Env.ClosedCycles.writeAt`. -/
theorem Env.ClosedCycles.envWrite {Ω Ω' : Env} {nv : Value} {π : Path}
    (hclosed : Env.ClosedCycles Ω)
    (hwrite : EnvWrite Ω π nv Ω')
    (hnv : Value.ClosedCycles nv)
    (hnc : PathElem.cycle ∉ π.projs) :
    Env.ClosedCycles Ω' := by
  cases hwrite with
  | base hlook hw hΩ =>
      subst hΩ
      exact hclosed.writeAt hlook hw hnv hnc

def shiftPath : Path → Path
  | ⟨i, P⟩ => ⟨i + 1, P⟩

@[simp]
theorem shiftPath_append (π : Path) (e : PathElem) :
    shiftPath (π ++ [e]) = shiftPath π ++ [e] := by
  obtain ⟨i, P⟩ := π
  rfl

theorem PlaceEval.consAnon {Γ : BC.LftCtx} {Ω : Env} {v₀ v v' : Value}
    {π π' : Path} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ (Env.consAnon v₀ Ω) (shiftPath π) v P k v'
      (shiftPath π') :=
  h.mapEnv shiftPath shiftPath_append
    (fun hread => (consAnon_envRead_succ (v := v₀)).mpr hread)
    (fun hread => (consAnon_envRead_succ (v := v₀)).mpr hread)

/-- Reading without entering a cyclic borrow keeps each cyclic pair together. -/
theorem Value.ClosedCycles.read_without_cycle {v w : Value} {P : PathElems}
    (h : v.ClosedCycles) (hr : Read v P w) (hnc : PathElem.cycle ∉ P) :
    w.ClosedCycles :=
  h.read hr hnc

end BorrowCheck.LLBCA

end
