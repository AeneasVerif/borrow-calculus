module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformDissolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveValue
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenReadTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation

@[expose] public section

/-! # The shared layer of the transport family for `ReorgEnd-CyclicMutableBorrow`

This module provides, for the *dissolve*, the counterpart of the pair
`Value.SharedTransform` / `Env.SharedTransform` that the give-back uses. It
cannot reuse them: `Value.SharedTransform.placeDeref` is *provably*
unsatisfiable at the dissolved cyclic mutable loan, because
`PlaceProj-CyclicMutableLoan` needs the partner cyclic mutable borrow, which the
dissolve has just destroyed.

The construction is built on the *total rewriting function* `Value.dissolveAt`
(`DissolveValue.lean`). Because it is a function, the two obligations
that the give-back discharges with one combinator per constructor become one
induction each. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}

/-! ## 1 — the value correspondence carried across a dissolve -/

/-- Two regimes, switched exactly once, at `PlaceProj-CyclicMutableLoan` on the
    dissolved identifier:

    * `outer` — everywhere reachable from the environment roots, the target
      value is the `dissolveAt` image of the source;
    * `inner` — strictly inside the retained value `v_c`, whose image is the
      restored value `v_f`, the two are related by the subtyping sequence.

    The two locality premises of `inner` are **required**. Without the first,
    `inner .refl` relates a dissolved `.cyclicMutLoan ℓ₀` to itself and the
    design is inconsistent with `cml_no_placeEval_of_no_cmb`. The second is
    what lets `PlaceEval.dissolveCorr_lift` reduce the `inner` regime to the
    `outer` one through `Value.dissolveAt_id`. -/
inductive Value.DissolveCorr (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (ℓ₀ : LoanId) (v_f : Value) : Value → Value → Prop where
  | outer {v v' : Value} :
      v' = Value.dissolveAt ℓ₀ v_f v →
      Value.DissolveCorr D Δ Γ ℓ₀ v_f v v'
  | inner {v v' : Value} :
      (∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
        {τ'_f : BC.Value} {τ's : List BC.Value},
        ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's)) →
      (∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
        {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {w : Value},
        ¬ Read v Q (.cyclicMutBorrow ℓ₀ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c w)) →
      SubtypeSteps D Δ Γ v v' →
      Value.DissolveCorr D Δ Γ ℓ₀ v_f v v'

/-- A value satisfying `inner`'s locality premises is fixed by the rewriting. -/
private theorem Value.DissolveCorr.inner_dissolveAt_id
    {ℓ₀ : LoanId} {v_f v : Value}
    (hloan : ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
      {τ'_f : BC.Value} {τ's : List BC.Value},
      ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's))
    (hborrow : ∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {w : Value},
      ¬ Read v Q (.cyclicMutBorrow ℓ₀ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c w)) :
    Value.dissolveAt ℓ₀ v_f v = v :=
  Value.dissolveAt_id hloan hborrow

/-- The environment-level half of the correspondence: the shared loans and the
    surviving cyclic mutable borrows of `Ω` are found again in `Ω₂`, with their
    values related by `Value.DissolveCorr`, and every shared borrow of `Ω₂`
    comes from one of `Ω`. -/
structure Env.DissolveCorrEnv (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (ℓ₀ : LoanId) (v_f : Value) (Ω Ω₂ : Env) : Prop where
  sharedLoanTarget : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {inner : Value},
    EnvRead Ω π (.shrLoan vis ℓ α inner) →
    UsableSharedLifetime Γ α →
    ∃ π' vis' β inner',
      EnvRead Ω₂ π' (.shrLoan vis' ℓ β inner') ∧
      BC.LftLe Γ α β ∧
      Value.DissolveCorr D Δ Γ ℓ₀ v_f inner inner'
  sharedBorrowOrigin : ∀ {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value},
    EnvRead Ω₂ π (.shrBorrow ℓ α₀ τ₀ β τ') →
    ∃ π₀ α τ,
      EnvRead Ω π₀ (.shrBorrow ℓ α₀ τ₀ α τ) ∧
      BC.LftLe Γ β α ∧
      SharedViewSteps D Δ Γ τ τ'
  cyclicMutBorrowTarget : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
    ℓ ≠ ℓ₀ →
    EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) →
    ∃ π' β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c,
      EnvRead Ω₂ π' (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
      Value.DissolveCorr D Δ Γ ℓ₀ v_f v_c v'_c
  cyclicResLoanTarget : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {f : BC.Value} {ts : List BC.Value} {current : Value},
    EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β f ts current) →
    ∃ π' vis' β' ts' current',
      EnvRead Ω₂ π' (.cyclicResLoan vis' ℓ Α_c β₀ β' f ts' current') ∧
      Value.DissolveCorr D Δ Γ ℓ₀ v_f current current'

/-! ## 2 — the rewriting commutes with a write

The analogue of `Value.sharedTransform_write`
(`TransformGiveBackSharedWrite.lean`, the head of 2131 lines of combinators).
Because `Value.dissolveAt` is a *function*, it is one induction on the write. -/

/-- Setting a list component to the rewriting of the component that is already
    there changes nothing. Used by the `fieldTuple` and `fieldAdt` cases
    below. -/
private theorem Values.set_dissolveAt_self {ℓ₀ : LoanId} {v_f : Value}
    {vs : List Value} {i : Nat} {v_i : Value} (hget : vs[i]? = some v_i) :
    (List.map (Value.dissolveAt ℓ₀ v_f) vs).set i
        (Value.dissolveAt ℓ₀ v_f v_i)
      = List.map (Value.dissolveAt ℓ₀ v_f) vs := by
  induction vs generalizing i with
  | nil => simp at hget
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simp
      | succ n =>
          simp only [List.getElem?_cons_succ] at hget
          simp [ih hget]

/-- Writing, at a path that does not pass strictly through a dissolved cyclic
    mutable borrow, a value whose dissolve image is the dissolve image of what
    was there, does not change the dissolve image of the whole value. -/
private theorem Value.dissolveAt_write_image {ℓ₀ : LoanId} {v_f : Value}
    {v new v' : Value} {S : PathElems}
    (hwrite : Write v S new v')
    (himage : ∀ {old : Value}, Read v S old →
      Value.dissolveAt ℓ₀ v_f new = Value.dissolveAt ℓ₀ v_f old)
    (hthrough : ∀ {R : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {w : Value},
      Read v R (.cyclicMutBorrow ℓ₀ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c w) → R <+: S → R = S) :
    Value.dissolveAt ℓ₀ v_f v' = Value.dissolveAt ℓ₀ v_f v := by
  induction hwrite with
  | ifThenElse hv hp ht hw ih =>
      subst_vars
      have he := ih (fun hr => himage (.ifThenElse rfl rfl hr))
        (fun hr hpre => (List.cons_eq_cons.mp
          (hthrough (.ifThenElse rfl rfl hr) (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))).2)
      simp only [Value.dissolveAt, he]
  | resLoan hv hp ht hw ih =>
      subst_vars
      have he := ih (fun hr => himage (.resLoan rfl rfl hr))
        (fun hr hpre => (List.cons_eq_cons.mp
          (hthrough (.resLoan rfl rfl hr) (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))).2)
      simp only [Value.dissolveAt, he]
  | cyclicResLoan hv hp ht hw ih =>
      subst_vars
      have he := ih (fun hr => himage (.cyclicResLoan rfl rfl hr))
        (fun hr hpre => (List.cons_eq_cons.mp
          (hthrough (.cyclicResLoan rfl rfl hr) (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))).2)
      simp only [Value.dissolveAt, he]
  | activatedResLoan hv hp ht hw ih =>
      subst_vars
      have he := ih (fun hr => himage (.activatedResLoan rfl rfl hr))
        (fun hr hpre => (List.cons_eq_cons.mp
          (hthrough (.activatedResLoan rfl rfl hr) (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))).2)
      simp only [Value.dissolveAt, he]
  | ghost hv hp ht hw ih =>
      subst_vars
      have he := ih (fun hr => himage (.ghost rfl rfl hr))
        (fun hr hpre => (List.cons_eq_cons.mp
          (hthrough (.ghost rfl rfl hr) (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))).2)
      simp only [Value.dissolveAt, he]
  | activatedResBorrow hv hp ht hw ih =>
      subst_vars
      have he := ih (fun hr => himage (.activatedResBorrow rfl rfl hr))
        (fun hr hpre => (List.cons_eq_cons.mp
          (hthrough (.activatedResBorrow rfl rfl hr) (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))).2)
      simp only [Value.dissolveAt, he]
  | base hS hout =>
      subst hout
      exact himage (.base hS rfl)
  | @var v v_n out v_inner out' name projs Pi hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.var rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.var rfl rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp [Value.dissolveAt, hstep]
  | @derefBox v v_n out v₀ out' projs Pi hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.derefBox rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.derefBox rfl rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp [Value.dissolveAt, hstep]
  | @derefMutBorrow v v_n out ℓ α₀ α τ_p_0 τ_p v_cur v'_cur projs Pi
      hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.derefMutBorrow rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.derefMutBorrow rfl rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp [Value.dissolveAt, hstep]
  | @cyclicMutBorrow v v_n out v_c v'_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c projs Pi
      hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hne : ℓ ≠ ℓ₀ := by
        rintro rfl
        have := hthrough (.base rfl rfl) (List.nil_prefix)
        exact List.cons_ne_nil _ _ this.symm
      have hstep := ih
        (fun hread => himage (.cyclicMutBorrow rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.cyclicMutBorrow rfl rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp [Value.dissolveAt, hne, hstep]
  | @virtualMutLoan v v_n out v_inner out' α₀ α τ_f τ_seq projs Pi
      hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.virtualMutLoan rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.virtualMutLoan rfl rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp [Value.dissolveAt, hstep]
  | @fakeMutLoan v v_n out v_inner out' α projs Pi
      hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.fakeMutLoan rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.fakeMutLoan rfl rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp [Value.dissolveAt, hstep]
  | @bot v v_n out v_inner out' τ projs Pi hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.bot rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.bot rfl rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp [Value.dissolveAt, hstep]
  | @shrLoan v v_n out v_inner out' vis ℓ α projs Pi
      hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.shrLoan rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.shrLoan rfl rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp [Value.dissolveAt, hstep]
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi
      hv hlookup hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.fieldTuple rfl hlookup rfl hread))
        (fun hread hpre => by
          have := hthrough (.fieldTuple rfl hlookup rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map,
        List.map_set, hstep, Values.set_dissolveAt_self hlookup]
  | @fieldAdt v v_n out υ_f υ' T n? cons αs τs υs ηs f projs Pi
      hv hlookup hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.fieldAdt rfl hlookup rfl hread))
        (fun hread hpre => by
          have := hthrough (.fieldAdt rfl hlookup rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map,
        List.map_set, hstep, Values.set_dissolveAt_self hlookup]

/-! ## 3 — the outer regime: reads outside the dissolved borrow

Outside the retained value, the environment after the dissolve holds exactly the
`dissolveAt` image of what the environment before it held. -/

/-- The environment-level form of `Value.dissolveAt_write_image`. -/
private theorem EnvWrite.dissolveAt_image_outside
    {ℓ₀ : LoanId} {v_f : Value} {Ω Ω' : Env} {p q : Path} {new v : Value}
    (hwrite : EnvWrite Ω p new Ω')
    (himage : ∀ {old : Value}, EnvRead Ω p old →
      Value.dissolveAt ℓ₀ v_f new = Value.dissolveAt ℓ₀ v_f old)
    (hthrough : ∀ {ρ : Path} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {w : Value},
      EnvRead Ω ρ (.cyclicMutBorrow ℓ₀ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c w) → ρ = p)
    (hread : EnvRead Ω q v)
    (hnotInside : ¬ Path.IsPrefix p q) :
    ∃ v', EnvRead Ω' q v' ∧
      Value.dissolveAt ℓ₀ v_f v' = Value.dissolveAt ℓ₀ v_f v := by
  rcases Classical.em (Path.IsPrefix q p) with hancestor | hancestor
  · obtain ⟨S, hprojs⟩ := hancestor.2
    have hpeq : p = ⟨q.pos, q.projs ++ S⟩ := by
      have hpos : p.pos = q.pos := hancestor.1.symm
      cases p
      simp_all
    subst hpeq
    have hq : (⟨q.pos, q.projs⟩ : Path) = q := by cases q; rfl
    obtain ⟨v₁, v₁', hread₁, hwrite₁, hwrite₀⟩ := EnvWrite.split hwrite
    rw [hq] at hread₁ hwrite₀
    have hv₁ := EnvRead.det hread₁ hread
    subst hv₁
    refine ⟨v₁', hwrite₀.read_written, ?_⟩
    refine Value.dissolveAt_write_image hwrite₁ ?_ ?_
    · intro old hold
      exact himage (hread₁.append hold)
    · intro R A β τ'_p_0 τ'_p τ'_c_0 τ'_c w hinner hpre
      have hposEq : (⟨q.pos, q.projs ++ R⟩ : Path) = ⟨q.pos, q.projs ++ S⟩ :=
        hthrough (hread₁.append hinner)
      have := congrArg Path.projs hposEq
      simpa using this
  · exact ⟨v, (EnvWrite.read_disjoint hwrite ⟨hnotInside, hancestor⟩).mpr hread,
      rfl⟩

/-- The restored value carries neither half of the dissolved pair, so the
    rewriting fixes it. This is what makes the write at the loan's path an
    image-preserving write. -/
private theorem Env.dissolve_restored_id {allowDead : Bool}
    {Ω : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f) :
    Value.dissolveAt ℓ₀ v_f v_f = v_f := by
  refine Value.dissolveAt_id ?_ ?_
  · intro Q vis A α τ'_f τ's hinner
    obtain ⟨Q₀, vis₀', δ, τs₀, hsource, _⟩ :=
      hlinks.cyclicLinks.loanOrigin hinner
    have hpath := hwf.cmlUnique hloan
      (hborrow.append (.cyclicMutBorrow rfl rfl hsource))
    apply hdisj.2
    rw [← hpath]
    exact ⟨rfl, ⟨.cycle :: Q₀, rfl⟩⟩
  · intro Q A β τ'_p_0 τ'_p τ'_c_0 τ'_c w hinner
    obtain ⟨Q₀, δ, _, σ_p, _, σ_c, _, hsource, -, -⟩ :=
      hlinks.cyclicLinks.borrowOrigin hinner
    have hpath := hwf.cmbUnique hborrow
      (hborrow.append (.cyclicMutBorrow rfl rfl hsource))
    have := congrArg Path.projs hpath
    simp at this

/-- The dissolved cyclic mutable borrow is already gone after the *first* write,
    so the second write cannot pass through one. -/
private theorem Env.dissolve_mid_no_cyclicMutBorrow {allowDead : Bool}
    {Ω Ω₁ : Env} {π_b ρ : Path}
    {ℓ₀ : LoanId} {β_b : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁) Ω₁)
    {Α'_c : BC.LftSet} {β : Option Lifetime} {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {w : Value}
    (hread : EnvRead Ω₁ ρ (.cyclicMutBorrow ℓ₀ Α'_c β τ'_p_0 τ'_p τ'_c_0 τ'_c w)) :
    False := by
  rcases hwrite_b.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hρ, hnew⟩ |
    ⟨S, hρ, hS, old, hold, hwriteOld⟩
  · have hpath := hwf.cmbUnique hborrow hsource
    subst hpath
    exact hdisj.1 ⟨rfl, List.prefix_rfl⟩
  · have := (Read.deadMutBorrow_none_eq hnew).2
    simp at this
  · obtain ⟨R, v₀, hSeq, holdEq, hinnerWrite⟩ :=
      Write.cyclicMutBorrow_ancestor hS hwriteOld
    subst holdEq
    have hpath := hwf.cmbUnique hborrow hold
    subst hpath
    refine hS ?_
    have hp := congrArg Path.projs hρ
    simpa using hp

/-- **The outer regime.**  A value read outside the dissolved borrow's retained
    value is found again after the dissolve, rewritten by `Value.dissolveAt`. -/
private theorem Env.dissolve_outer_target {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v_c.hiddenOf.toList) Ω₁)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis₀ then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {v : Value}
    (hread : EnvRead Ω π v)
    (hnotInside : ¬ Path.IsPrefix π_b π) :
    EnvRead Ω₂ π (Value.dissolveAt ℓ₀ v_f v) := by
  have hfId : Value.dissolveAt ℓ₀ v_f v_f = v_f :=
    Env.dissolve_restored_id hwf hborrow hloan hdisj hlinks
  by_cases hπl : π = π_l
  · subst hπl
    have hv := EnvRead.det hread hloan
    subst hv
    have hnew : Value.dissolveAt ℓ₀ v_f
        (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs)
        = if vis₀ then Value.fakeMutLoan α_l v_f else v_f := by
      simp [Value.dissolveAt]
    rw [hnew]
    exact hwrite_l.read_written
  · obtain ⟨v₁, hread₁, himg₁⟩ :=
      hwrite_b.dissolveAt_image_outside (v_f := v_f)
        (fun hold => by
          have hv := EnvRead.det hold hborrow
          subst hv
          simp [Value.dissolveAt])
        (fun hcmb => hwf.cmbUnique hborrow hcmb)
        hread hnotInside
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoan : ¬ Path.IsPrefix π_l π := by
      intro hp
      exact hπl (hloan₁.cyclicMutLoan_prefix_eq hread₁ hp).1
    obtain ⟨v₂, hread₂, himg₂⟩ :=
      hwrite_l.dissolveAt_image_outside (v_f := v_f)
        (fun hold => by
          have hv := EnvRead.det hold hloan₁
          subst hv
          cases vis₀ with
          | true => simp [Value.dissolveAt, hfId]
          | false => simp [Value.dissolveAt, hfId])
        (fun hcmb =>
          (Env.dissolve_mid_no_cyclicMutBorrow hwf hborrow hwrite_b hcmb).elim)
        hread₁ hnotLoan
    have hfix : Value.dissolveAt ℓ₀ v_f v₂ = v₂ := by
      refine Value.dissolveAt_id ?_ ?_
      · intro Q vis A α τ'_f τ's hinner
        exact Env.dissolve_no_outer_cyclicMutLoan hwf hborrow hloan hdisj
          hwrite_b hwrite_l hlinks (hread₂.append hinner)
      · intro Q A β τ'_p_0 τ'_p τ'_c_0 τ'_c w hinner
        exact Env.dissolve_no_outer_cyclicMutBorrow hwf hborrow hdisj
          hwrite_b hwrite_l hlinks (hread₂.append hinner)
    rw [← himg₁, ← himg₂, hfix]
    exact hread₂

/-! ## 4 — the environment correspondence built from the rule's two writes -/

/-- No cyclic mutable *loan* named `ℓ₀` is reachable inside the retained value:
    the only one is at `π_l`, which the rule keeps disjoint from `π_b`. -/
private theorem Env.dissolve_retained_noLoan {allowDead : Bool}
    {Ω : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    {R : PathElems} {u : Value} (hroot : Read v_c R u) :
    ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
      {τ'_f : BC.Value} {τ's : List BC.Value},
      ¬ Read u Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's) := by
  intro Q vis A α τ'_f τ's hinner
  have hpath := hwf.cmlUnique hloan
    (hborrow.append (.cyclicMutBorrow rfl rfl (hroot.append hinner)))
  apply hdisj.2
  rw [← hpath]
  exact ⟨rfl, ⟨.cycle :: (R ++ Q), rfl⟩⟩

/-- No cyclic mutable *borrow* named `ℓ₀` is reachable inside the retained
    value: the only one is the dissolved borrow itself, strictly above it. -/
private theorem Env.dissolve_retained_noBorrow {allowDead : Bool}
    {Ω : Env} {π_b : Path}
    {ℓ₀ : LoanId} {β_b : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    {R : PathElems} {u : Value} (hroot : Read v_c R u) :
    ∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {w : Value},
      ¬ Read u Q (.cyclicMutBorrow ℓ₀ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c w) := by
  intro Q A β τ'_p_0 τ'_p τ'_c_0 τ'_c w hinner
  have hpath := hwf.cmbUnique hborrow
    (hborrow.append (.cyclicMutBorrow rfl rfl (hroot.append hinner)))
  have hp := congrArg Path.projs hpath
  simp at hp

/-- **W5 (shared layer), the correspondence.**  The analogue of
    `Env.SharedTransform.giveBack` for `ReorgEnd-CyclicMutableBorrow`. -/
theorem Env.DissolveCorrEnv.dissolve {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α_l β_b : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v_c.hiddenOf.toList) Ω₁)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis₀ then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f) :
    Env.DissolveCorrEnv D Δ Γ ℓ₀ v_f Ω Ω₂ := {
  cyclicResLoanTarget := by
    intro π vis ℓ Α_c' β₀ β f ts current hr
    by_cases hp : Path.IsPrefix π_b π
    · have hn : π ≠ π_b := by
        intro he
        subst π
        have hv := hborrow.det hr
        cases hv
      obtain ⟨R, hpath, hi⟩ := hborrow.cyclicMutBorrow_prefix_inner hr hp hn
      obtain ⟨Q, vis', β', ts', current', ht, -⟩ := hlinks.cyclicResLoanTarget hi
      refine ⟨π_l ++ (if vis₀ then PathElem.loan :: Q else Q), vis', β', ts', current',
        hwrite_l.read_written.append (Read.givenBack_inner_intro ht), ?_⟩
      -- TODO(exadt-w3): the retargeted loan's content `current'` is the subtyped content
      -- (`ContentSteps current current'`, Subtype-CyclicReservedLoan); the `.inner` relation was
      -- built for the very same content (`.refl`), and needs the no-loan / no-borrow facts and
      -- the relation transported along the content subtyping steps.
      sorry
    · have ht := Env.dissolve_outer_target hwf hborrow hloan hdisj
        hwrite_b hwrite_l hlinks hr hp
      exact ⟨π, vis, β, ts, Value.dissolveAt ℓ₀ v_f current,
        by simpa only [Value.dissolveAt] using ht, .outer rfl⟩
  sharedLoanTarget := by
    intro π vis ℓ α inner hread husable
    by_cases hprefix : Path.IsPrefix π_b π
    · have hneq : π ≠ π_b := by
        intro heq
        subst π
        have hvalue := EnvRead.det hborrow hread
        simp at hvalue
      obtain ⟨R, hpath, hinnerRead⟩ :=
        hborrow.cyclicMutBorrow_prefix_inner hread hprefix hneq
      obtain ⟨R', vis', γ, inner', htarget, hbranches, hle, hsteps⟩ :=
        hlinks.sharedLoanTargets.read hinnerRead husable
      have hinside : Read v_c (R ++ [PathElem.loan]) inner :=
        hinnerRead.append (.shrLoan rfl rfl (.base rfl rfl))
      exact ⟨π_l ++ (if vis₀ then PathElem.loan :: R' else R'),
        vis', γ, inner',
        hwrite_l.read_written.append
          (Read.givenBack_inner_intro htarget),
        hle,
        .inner
          (Env.dissolve_retained_noLoan hwf hborrow hloan hdisj hinside)
          (Env.dissolve_retained_noBorrow hwf hborrow hinside)
          hsteps⟩
    · have htarget :=
        Env.dissolve_outer_target hwf hborrow hloan hdisj
          hwrite_b hwrite_l hlinks hread hprefix
      rw [show Value.dissolveAt ℓ₀ v_f (.shrLoan vis ℓ α inner)
            = .shrLoan vis ℓ α (Value.dissolveAt ℓ₀ v_f inner) from by
          simp [Value.dissolveAt]] at htarget
      exact ⟨π, vis, α, Value.dissolveAt ℓ₀ v_f inner, htarget,
        .refl rfl, .outer rfl⟩
  sharedBorrowOrigin := by
    intro π ℓ α₀ τ₀ β τ' hread
    obtain ⟨π₀, δ, σ, hsource, hle, hsub, _⟩ :=
      Env.dissolve_shrBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
    exact ⟨π₀, δ, σ, hsource, hle, hsub⟩
  cyclicMutBorrowTarget := by
    intro π ℓ Α_c' α σ_p_0 σ_p σ_c_0 σ_c w_c hne hread
    by_cases hprefix : Path.IsPrefix π_b π
    · have hneq : π ≠ π_b := by
        intro heq
        subst π
        have hvalue := EnvRead.det hborrow hread
        injection hvalue with hℓ
        exact hne hℓ.symm
      obtain ⟨R, hpath, hinnerRead⟩ :=
        hborrow.cyclicMutBorrow_prefix_inner hread hprefix hneq
      obtain ⟨R', β', θ_p_0, θ_p, θ_c_0, θ_c, w'_c, htarget, -, -⟩ :=
        hlinks.cyclicLinks.borrowTarget hinnerRead
      refine ⟨π_l ++ (if vis₀ then PathElem.loan :: R' else R'),
        β', θ_p_0, θ_p, θ_c_0, θ_c, w'_c,
        hwrite_l.read_written.append
          (Read.givenBack_inner_intro htarget), ?_⟩
      -- TODO(exadt-w3): the retargeted borrow's content `w'_c` is the subtyped content
      -- (`ContentRel w_c w'_c`, Subtype-CyclicMutableBorrow); the `.inner` relation was built for
      -- the very same content (`.refl`), and needs the no-loan / no-borrow facts and the
      -- relation transported along the content subtyping steps.
      sorry
    · have htarget :=
        Env.dissolve_outer_target hwf hborrow hloan hdisj
          hwrite_b hwrite_l hlinks hread hprefix
      rw [show Value.dissolveAt ℓ₀ v_f (.cyclicMutBorrow ℓ Α_c' α σ_p_0 σ_p σ_c_0 σ_c w_c)
            = .cyclicMutBorrow ℓ Α_c' α σ_p_0 σ_p σ_c_0 σ_c (Value.dissolveAt ℓ₀ v_f w_c) from by
          simp [Value.dissolveAt, hne]] at htarget
      exact ⟨π, α, σ_p_0, σ_p, σ_c_0, σ_c, Value.dissolveAt ℓ₀ v_f w_c, htarget, .outer rfl⟩
}

/-! ## 5 — occurrences of the dissolved loan -/

/-- Every cyclic mutable loan named `ℓ₀` in the environment is the dissolved
    one, so it carries the dissolved loan's stored views — **and** sits at the
    dissolved loan's own index, `Env.alphaAt Γ π_l`, which is what
    `Value.DissolveData.restoredWf` is stated at.

    The index half is an *equality*, not a subsumption: `Env.alphaAt_append`
    says the descent index composes along the read, and `cmlUnique` says the
    composed path is `π_l`. -/
private theorem Env.dissolve_occ_of_read {allowDead : Bool}
    {Ω : Env} {π_l ρ : Path} {vis₀ : Bool} {ℓ₀ : LoanId}
    {α_l : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hroot : EnvRead Ω ρ v) :
    Value.DissolveOcc Γ ℓ₀ τ_f τs (Ω.alphaAt Γ π_l) (Ω.alphaAt Γ ρ) v := by
  intro Q Α_c' vis α τ'_f τ's hread
  have hread' := hroot.append hread
  have hpath := hwf.cmlUnique hloan hread'
  have hindex : Value.alphaAt Γ (Ω.alphaAt Γ ρ) v Q = Ω.alphaAt Γ π_l := by
    rw [← Env.alphaAt_append (Q := Q) hroot]
    exact congrArg (Ω.alphaAt Γ) hpath
  rw [hpath] at hread'
  have hvalue := EnvRead.det hloan hread'
  injection hvalue with hvis hℓ hA hα hτf hτs
  refine ⟨hτf.symm, hτs.symm, fun β hβ => Or.inr ?_⟩
  rw [hindex]
  exact hβ

/-! ## 5b — reads below a dissolved value along paths with no cyclic entry -/

/-- Off the `cycle` entry of a cyclic mutable borrow, the children of `dissolveAt v` are the
    dissolved children of `v`. -/
private theorem Value.childAt_dissolveAt {ℓ₀ : LoanId} {v_f : Value} {v c : Value}
    {e : PathElem} (hc : v.childAt e = some c)
    (hcmb : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, e = .cycle →
      v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) :
    (Value.dissolveAt ℓ₀ v_f v).childAt e = some (Value.dissolveAt ℓ₀ v_f c) := by
  cases v with
  | cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c =>
      cases e with
      | cycle => exact (hcmb ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c rfl rfl).elim
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simp only [Value.dissolveAt, Value.childAt, Values.dissolveAt_eq_map,
            List.getElem?_map, hc, Option.map_some]
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | adt T n cons αs τs vs ηs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simp only [Value.dissolveAt, Value.childAt, Values.dissolveAt_eq_map,
            List.getElem?_map, hc, Option.map_some]
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none => cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp [Value.dissolveAt, Value.childAt]
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | fnPtr | resBorrow | cyclicResBorrow | mutLoan | deadMutBorrow | shrBorrow
  | deadShrBorrow | cyclicMutLoan =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | resLoan | activatedResLoan | activatedResBorrow | ghost | cyclicResLoan | var | mutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | box | ifThenElse =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse =>
          revert hc
          simp only [Value.childAt, Value.dissolveAt, Option.some.injEq, reduceCtorEq,
            IsEmpty.forall_iff]
          first
          | done
          | (intro heq; rw [heq])

/-- The head condition of a path entering a child of `x` holds at `dissolveAt x`. -/
private theorem HiddenHeadCond.dissolveAt {Γ : BC.LftCtx} {«λ» : Lifetime} {ℓ₀ : LoanId}
    {v_f x c : Value} {e : PathElem} (h : HiddenHeadCond Γ «λ» x e)
    (hc : x.childAt e = some c) :
    HiddenHeadCond Γ «λ» (Value.dissolveAt ℓ₀ v_f x) e := by
  cases x with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      simp only [Value.dissolveAt]
      exact h.mutBorrow
  | resLoan res ℓ a₀ α p v vis b₀ β f ts =>
      simp only [Value.dissolveAt]
      exact h.resLoan
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      cases e with
      | cycle => exact (h.1 ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v rfl rfl).elim
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan vis ℓ Α_c b₀ β f ts v =>
      cases e with
      | loan => exact (h.2.1 vis ℓ Α_c b₀ β f ts v rfl rfl).elim
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutLoan =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          exact HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by simp [Value.dissolveAt] at h)
            (fun _ _ _ _ _ _ _ _ h => by simp [Value.dissolveAt] at h)
            (fun _ _ _ _ _ _ h => by simp [Value.dissolveAt] at h)
            (fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [Value.dissolveAt] at h)
  | lit | fnPtr | resBorrow | cyclicResBorrow | mutLoan | deadMutBorrow | shrBorrow
  | deadShrBorrow | activatedResLoan | activatedResBorrow | ghost | var | tuple
  | virtualMutLoan | fakeMutLoan | shrLoan | box | adt | ifThenElse =>
      exact HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by simp [Value.dissolveAt] at h)
        (fun _ _ _ _ _ _ _ _ h => by simp [Value.dissolveAt] at h)
        (fun _ _ _ _ _ _ h => by simp [Value.dissolveAt] at h)
        (fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [Value.dissolveAt] at h)

/-- A read below `v` along a path whose segment conditions hold is a read below
    `dissolveAt v` (of the dissolved value), along which the conditions still hold. -/
private theorem HiddenPathConds.dissolveAt {Γ : BC.LftCtx} {«λ» : Lifetime} {ℓ₀ : LoanId}
    {v_f : Value} : ∀ {P : PathElems} {v w : Value}, Read v P w →
      HiddenPathConds Γ «λ» v P →
      HiddenPathConds Γ «λ» (Value.dissolveAt ℓ₀ v_f v) P ∧
        Read (Value.dissolveAt ℓ₀ v_f v) P (Value.dissolveAt ℓ₀ v_f w) := by
  intro P
  induction P with
  | nil =>
      intro v w hr _
      have hw := Read.det hr (.base rfl rfl)
      subst hw
      exact ⟨ShcPath.nil, .base rfl rfl⟩
  | cons e Q ih =>
      intro v w hr h
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hh := ShcPath.head h
      have hc' := Value.childAt_dissolveAt (ℓ₀ := ℓ₀) (v_f := v_f) hc hh.1
      obtain ⟨hcond, hread⟩ := ih hrc (ShcPath.tail hc h)
      have hh' := hh.dissolveAt (ℓ₀ := ℓ₀) (v_f := v_f) hc
      exact ⟨ShcPath.step hc' hh'.1 hh'.2.1 hh'.2.2.1 hh'.2.2.2 hcond,
        Read.cons_iff.mpr ⟨_, hc', hread⟩⟩

/-! ## 6 — the deliverable: `sbToSl` for the post-dissolve environment

This replaces `Env.SharedTransform.sbToSl` outright. `Env.SharedTransform` is
**not** mentioned and **not** changed, so `CyclicPair.lean` and
`EndShrBorrowsEnv.lean` stay untouched. -/

theorem Env.dissolve_sbToSl {Ω Ω₂ : Env} {allowDead : Bool}
    {π_l : Path} {vis₀ : Bool} {ℓ₀ : LoanId}
    {α_l : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcorr : Env.DissolveCorrEnv D Δ Γ ℓ₀ v_f Ω Ω₂)
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    {π_b₀ : Path} {β_b : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    (hborrow : EnvRead Ω π_b₀ (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b₀)
    (hloanUnique₂ : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω₂ π v → EnvRead Ω₂ π' v' → v.loanId = some ℓ → v'.loanId = some ℓ → π' = π)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f (Ω.alphaAt Γ π_l) allowDead)
    {Γv : LftCtx} (hval : Env.AllValidLifetimes Γv Ω) (hvf : v_f.AllValidLifetimes Γv)
    (hnodup₂ : Ω₂.hiddenAdtM.Nodup)
    (hlive : ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α α' : Option Lifetime} {τ τ' : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      EnvRead Ω₂ π' (.shrBorrow ℓ α₀ τ₀ α' τ') →
      BC.LftLive Γ α₀) :
    ∀ {π_b' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ' : BC.Value},
      EnvRead Ω₂ π_b' (.shrBorrow ℓ α₀ τ₀ α' τ') →
      ∃ (π_l' : Path) (vis' : Bool) (β' : Option Lifetime) (v_l' : Value),
        EnvRead Ω₂ π_l' (.shrLoan vis' ℓ β' v_l') ∧
        BC.LftLe Γ (some α₀) β' ∧
        ∃ U : List (Option Lifetime), (∀ u ∈ U, BC.LftLe Γ (some α₀) u) ∧
          Value.BoundAtLoan Ω₂ U (.shrLoan vis' ℓ β' v_l') ∧
          SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v_l' τ₀ := by
  intro π_b' ℓ α₀ τ₀ α' τ' hborrow'
  obtain ⟨π_s, α, τ, hsource, hα'α, hττ'⟩ :=
    hcorr.sharedBorrowOrigin hborrow'
  obtain ⟨π_ls, vis_s, β, v_l, hloans, hα₀β, U, hαU, hU, hshared⟩ :=
    hwf.sbToSl hsource
  have hα₀Live : BC.LftLive Γ α₀ := hlive hsource hborrow'
  have husable : UsableSharedLifetime Γ β := ⟨α₀, hα₀Live, hα₀β⟩
  obtain ⟨π_l', vis_t, γ, v_l', hloan', hβγ, hvcorr⟩ :=
    hcorr.sharedLoanTarget hloans husable
  have hrootLoan := hloans.append (.shrLoan rfl rfl (.base rfl rfl))
  have hwfl := Env.wellFormed_read_at hwf.bindingsWf hrootLoan hwf.declsWf
  have hshared' : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v_l' τ₀ := by
    cases hvcorr with
    | outer heq =>
        subst heq
        have hresult := Value.dissolveAt_result hwf.declsWf hdata (fun _ => rfl) hwfl
          (Env.dissolve_occ_of_read hwf hloan hrootLoan)
          (Multiset.nodup_of_le (hloan'.append (.shrLoan rfl rfl (.base rfl rfl))).hiddenAdtM_le
            hnodup₂)
          hvf (hval.read hrootLoan)
        exact hshared.transport hαU hU.toBoundAt.boundsVisible
          (fun hle hs => hresult.satBelow_rev hle hs)
          (fun hle hs => Value.SatBelowBound.rev_of_satBelow
            (fun ht => hresult.satBelow_rev hle ht) hs)
          (fun hm hle _ hsat' hview => hresult.sharedView hm hle hsat' hview)
    | inner _ _ hsteps' =>
        exact hshared.subtypeSteps hsteps' hwf.declsWf ⟨_, hwfl⟩ hαU hU.toBoundAt.boundsVisible
  obtain ⟨x, u₀, hu₀, hx, hU'⟩ : ∃ x u₀, u₀ ∈ U ∧ BC.LftLe Γ u₀ x ∧
      Value.BoundAtLoan Ω₂ (x :: U) (.shrLoan vis_t ℓ γ v_l') := by
    -- the contents are related positionally (`dissolveAt`), or by live segments when they hold
    -- no part of the dissolved pair; the jump through the dissolved cyclic mutable loan becomes
    -- the read of the restored value `v_f` at its place
    let R : Value → Value → Prop := fun v v' => (∃ π, EnvRead Ω π v) ∧
      (v' = Value.dissolveAt ℓ₀ v_f v ∨
        (Value.SegLive Γ v v' ∧ ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool}
          {α : Option Lifetime} {τ'_f : BC.Value} {τ's : List BC.Value},
          ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's)))
    have hcorrR : ∀ {π : Path} {v v' : Value}, EnvRead Ω π v →
        Value.DissolveCorr D Δ Γ ℓ₀ v_f v v' → R v v' := by
      intro π v v' hv hc
      cases hc with
      | outer heq => exact ⟨⟨π, hv⟩, Or.inl heq⟩
      | inner hnoL _ hsteps => exact ⟨⟨π, hv⟩, Or.inr ⟨hsteps.segLive, hnoL⟩⟩
    have hβ : ¬ BC.LftDead Γ β := by
      intro hd
      obtain ⟨b, rfl, hb⟩ := BC.LftLe.live_of_live hα₀Live hα₀β
      cases hd with
      | mem hn => exact hn hb
    refine Value.BoundAtLoan.relocateLive hα₀Live hαU R ?_ ?_ (fun hl hl' => hloanUnique₂ hl hl' rfl rfl) hβ hloan' hU
    · intro π_o vis_o ℓ_o ρ_o w hro hρo
      obtain ⟨π_o', vis_o', x, w', hro', hρx, hc⟩ :=
        hcorr.sharedLoanTarget hro ⟨α₀, hα₀Live, hαU ρ_o hρo⟩
      exact ⟨π_o', vis_o', x, w', hro', hρx,
        hcorrR (hro.append (.shrLoan rfl rfl (.base rfl rfl))) hc⟩
    · intro Γ' Γs ρ ρs π w w' vis₁ α₁ c₁ hconds _ hR hnd hlog
      have hc₁ : ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γs (some ρs) (some y) →
          BC.LftLe Γ' (some ρ) (some y) := fun y hy hle => (hconds y hy hle).1
      have hc₂ : ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γs (some ρs) (some y) →
          BC.LftLe Γ (some α₀) (some y) := fun y hy hle => (hconds y hy hle).2
      refine (fun htk => ?_) (hlog.transportK (Γ' := Γ') (Ω' := Ω₂) (μ := ρ) R
        (fun _ b => ∃ vis₂ α₂ c₂, b = .shrLoan vis₂ ℓ α₂ c₂)
        (fun a => a = .shrLoan vis₁ ℓ α₁ c₁) ?fin ?cml ?crb rfl hR)
      · obtain ⟨w₂, hw₂, vis₂, α₂, c₂, rfl⟩ := htk
        exact ⟨vis₂, α₂, c₂, hw₂⟩
      case fin =>
        intro v v' a P hRv hr hP ha
        subst ha
        obtain ⟨⟨πv, hv⟩, hout | ⟨hseg, -⟩⟩ := hRv
        · subst hout
          obtain ⟨hP', hr'⟩ := HiddenPathConds.dissolveAt (ℓ₀ := ℓ₀) (v_f := v_f) hr
            (hP.restrict hv hc₁)
          exact ⟨_, .read hr' hP', vis₁, α₁, Value.dissolveAt ℓ₀ v_f c₁, by
            simp only [Value.dissolveAt]⟩
        · obtain ⟨P', a', hr', hk', hcP⟩ := hseg.read (ℓk := ℓ) hα₀Live (hP.restrict hv hc₂) hr
            ⟨rfl, hnd, vis₁, α₁, c₁, rfl, .refl rfl⟩ (fun _ _ _ _ _ _ _ _ heq => by cases heq)
          obtain ⟨-, -, vis₂, α₂, c₂, rfl, -⟩ := hk'
          exact ⟨_, .read hr' (hcP Γ' ρ (hP.restrict hv hc₁)), vis₂, α₂, c₂, rfl⟩
      case cml =>
        intro v v' P vis ℓ' Α Α' α b₁ f₁ p₀₁ p₁ c₀₁ cc₁ ts₁ π_b v_c' hRv hr hP hb
        obtain ⟨⟨πv, hv⟩, hout | ⟨hseg, hnoL⟩⟩ := hRv
        · subst hout
          obtain ⟨hP', hr'⟩ := HiddenPathConds.dissolveAt (ℓ₀ := ℓ₀) (v_f := v_f) hr
            (hP.restrict hv hc₁)
          by_cases hℓ : ℓ' = ℓ₀
          · subst hℓ
            -- the dissolved pair: the content is the retained value, restored at the loan
            have hπ : π_b = π_b₀ := hwf.borrowUnique hborrow hb rfl rfl
            subst hπ
            have hvc := EnvRead.det hb hborrow
            injection hvc with _ _ _ _ _ _ _ hvc
            subst hvc
            refine ⟨v_f, ⟨⟨π_b ++ [PathElem.cycle], hb.append
                (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))⟩,
              Or.inr ⟨hdata.sequence.subtypeSteps.segLive, ?_⟩⟩, ?_⟩
            · exact fun hr₀ => Env.dissolve_retained_noLoan hwf hborrow hloan hdisj
                (.base rfl rfl) hr₀
            · intro x hx
              simp only [Value.dissolveAt] at hr'
              cases vis with
              | false => exact HiddenLogicalRead.prepend hr' hP' hx
              | true =>
                  refine HiddenLogicalRead.prepend hr' hP' ?_
                  exact HiddenLogicalRead.prepend (Q := [.loan])
                    (Read.cons_iff.mpr ⟨v_f, rfl, .base rfl rfl⟩)
                    (ShcPath.step rfl (fun _ _ _ _ _ _ _ _ _ h => by cases h)
                      (fun _ _ _ _ _ _ _ _ _ h => by cases h)
                      (fun _ _ _ _ _ _ _ h => by cases h)
                      (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) ShcPath.nil) hx
          · obtain ⟨π', b₂, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hb', hcc⟩ :=
              hcorr.cyclicMutBorrowTarget hℓ hb
            refine ⟨v'_c, hcorrR (hb.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl)))
              hcc, fun x hx => ?_⟩
            simp only [Value.dissolveAt, if_neg hℓ] at hr'
            exact .cml hr' hP' hb' hx
        · have hℓ : ℓ' ≠ ℓ₀ := by
            rintro rfl
            exact hnoL hr
          obtain ⟨P', a', hr', hk', hcP⟩ := hseg.read (ℓk := ℓ) hα₀Live (hP.restrict hv hc₂) hr
            ⟨vis, Α, α, f₁, ts₁, rfl⟩ (fun _ _ _ _ _ _ _ _ heq => by cases heq)
          obtain ⟨vis₃, Α₃, α₃, f₃, ts₃, rfl⟩ := hk'
          obtain ⟨π', b₂, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hb', hcc⟩ :=
            hcorr.cyclicMutBorrowTarget hℓ hb
          exact ⟨v'_c, hcorrR (hb.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))) hcc,
            fun x hx => .cml hr' (hcP Γ' ρ (hP.restrict hv hc₁)) hb' hx⟩
      case crb =>
        intro v v' P vis ℓ' Α Α' b₀ b₁ b₂ f₀ f₁ p₁ f₂ ts₁ ts₂ π_r v_c' hRv hr hP hl hβ₀
        have hβmem := hl.cyclicResLoan_mem_lifetimesNL
        obtain ⟨⟨πv, hv⟩, hout | ⟨hseg, -⟩⟩ := hRv
        · subst hout
          obtain ⟨hP', hr'⟩ := HiddenPathConds.dissolveAt (ℓ₀ := ℓ₀) (v_f := v_f) hr
            (hP.restrict hv hc₁)
          obtain ⟨π', vis', b₃, ts₃, current', hl', hcc⟩ := hcorr.cyclicResLoanTarget hl
          refine ⟨current', hcorrR (hl.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl)))
            hcc, fun x hx => ?_⟩
          simp only [Value.dissolveAt] at hr'
          exact .crb hr' hP' hl' (hc₁ _ hβmem hβ₀) hx
        · obtain ⟨b, hb, hblive⟩ := BC.LftLe.live_of_live hα₀Live (hc₂ _ hβmem hβ₀)
          cases hb
          obtain ⟨P', a', hr', hk', hcP⟩ := hseg.read (ℓk := ℓ) hα₀Live (hP.restrict hv hc₂) hr
            ⟨Α, b₂, f₀, f₁, p₁, ts₁, rfl⟩
            (fun _ _ _ _ _ _ _ _ heq => by cases heq; exact hblive)
          obtain ⟨Α₃, b₃, f₀₃, f₃, p₃, ts₃, rfl⟩ := hk'
          obtain ⟨π', vis', b₄, ts₄, current', hl', hcc⟩ := hcorr.cyclicResLoanTarget hl
          exact ⟨current', hcorrR (hl.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl)))
            hcc, fun x hx => .crb hr' (hcP Γ' ρ (hP.restrict hv hc₁)) hl' (hc₁ _ hβmem hβ₀) hx⟩
  exact ⟨π_l', vis_t, γ, v_l', hloan', .trans hα₀β hβγ, x :: U,
    lftLe_bounds_cons hαU hu₀ hx, hU', hshared'.addBound hu₀ hx⟩

end BorrowCheck.LLBCA

end
