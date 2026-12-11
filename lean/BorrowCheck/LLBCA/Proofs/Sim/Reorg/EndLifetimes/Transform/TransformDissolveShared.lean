module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformDissolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveValue
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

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

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Λ : Finset LoanId}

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
inductive Value.DissolveCorr (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (ℓ₀ : LoanId) (v_f : Value) : Value → Value → Prop where
  | outer {v v' : Value} :
      v' = Value.dissolveAt ℓ₀ v_f v →
      Value.DissolveCorr D Δ Γ ℓ₀ v_f v v'
  | inner {v v' : Value} :
      (∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
        {τ'_f : BC.Ty} {τ's : List BC.Ty},
        ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's)) →
      (∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
        {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty} {w : Value},
        ¬ Read v Q (.cyclicMutBorrow ℓ₀ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c w)) →
      SubtypeSteps D Δ Γ v v' →
      Value.DissolveCorr D Δ Γ ℓ₀ v_f v v'

/-- A value satisfying `inner`'s locality premises is fixed by the rewriting. -/
private theorem Value.DissolveCorr.inner_dissolveAt_id
    {ℓ₀ : LoanId} {v_f v : Value}
    (hloan : ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
      {τ'_f : BC.Ty} {τ's : List BC.Ty},
      ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's))
    (hborrow : ∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty} {w : Value},
      ¬ Read v Q (.cyclicMutBorrow ℓ₀ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c w)) :
    Value.dissolveAt ℓ₀ v_f v = v :=
  Value.dissolveAt_id hloan hborrow

/-- The environment-level half of the correspondence: the shared loans and the
    surviving cyclic mutable borrows of `Ω` are found again in `Ω₂`, with their
    values related by `Value.DissolveCorr`, and every shared borrow of `Ω₂`
    comes from one of `Ω`. -/
structure Env.DissolveCorrEnv (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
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
    {α₀ : Lifetime} {τ₀ : BC.Ty}
    {β : Option Lifetime} {τ' : BC.Ty},
    EnvRead Ω₂ π (.shrBorrow ℓ α₀ τ₀ β τ') →
    ∃ π₀ α τ,
      EnvRead Ω π₀ (.shrBorrow ℓ α₀ τ₀ α τ) ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ'
  cyclicMutBorrowTarget : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value},
    ℓ ≠ ℓ₀ →
    EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) →
    ∃ π' β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c,
      EnvRead Ω₂ π' (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
      Value.DissolveCorr D Δ Γ ℓ₀ v_f v_c v'_c
  cyclicResLoanTarget : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {f : BC.Ty} {ts : List BC.Ty} {current : Value},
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
      {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty} {w : Value},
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
  | @pinnedMutBorrow v v_n out v_cur v'_cur ℓ α₀ β_c τ_p_0 τ_p τ_c projs Pi
      hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.pinnedMutBorrow rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.pinnedMutBorrow rfl rfl hread)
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
  | deadMutBorrow hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.deadMutBorrow rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.deadMutBorrow rfl rfl hread)
            (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
          exact (List.cons_eq_cons.mp this).2)
      simp [Value.dissolveAt, hstep]
  | deadShrBorrow hv hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.deadShrBorrow rfl rfl hread))
        (fun hread hpre => by
          have := hthrough (.deadShrBorrow rfl rfl hread)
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
  | @fieldAdt v v_n out υ_f υ' T n? cons αs τs υs _ _ _ f projs Pi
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
  | @fieldVariants v v_n out υ_f υ' T n? τs υs V f projs Pi
      hv hlookup hprojs hout hinner ih =>
      subst hv
      subst hprojs
      subst hout
      have hstep := ih
        (fun hread => himage (.fieldVariants rfl hlookup rfl hread))
        (fun hread hpre => by
          have := hthrough (.fieldVariants rfl hlookup rfl hread)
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
      {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty} {w : Value},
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
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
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
    obtain ⟨Q₀, δ, _, σ_p, _, σ_c, hsource, htrace⟩ :=
      hlinks.cyclicLinks.borrowOrigin hinner
    clear htrace
    have hpath := hwf.cmbUnique hborrow
      (hborrow.append (.cyclicMutBorrow rfl rfl hsource))
    have := congrArg Path.projs hpath
    simp at this

/-- The dissolved cyclic mutable borrow is already gone after the *first* write,
    so the second write cannot pass through one. -/
private theorem Env.dissolve_mid_no_cyclicMutBorrow {allowDead : Bool}
    {Ω Ω₁ : Env} {π_b ρ : Path}
    {ℓ₀ : LoanId} {β_b : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    {Α'_c : BC.LftSet} {β : Option Lifetime} {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty} {w : Value}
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
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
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
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    {R : PathElems} {u : Value} (hroot : Read v_c R u) :
    ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
      {τ'_f : BC.Ty} {τ's : List BC.Ty},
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
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    {R : PathElems} {u : Value} (hroot : Read v_c R u) :
    ∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty} {w : Value},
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
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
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
      obtain ⟨Q, vis', β', ts', ht⟩ := hlinks.cyclicResLoanTarget hi
      have hc := hi.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))
      exact ⟨π_l ++ (if vis₀ then PathElem.loan :: Q else Q), vis', β', ts', current,
        hwrite_l.read_written.append (Read.givenBack_inner_intro ht),
        .inner (Env.dissolve_retained_noLoan hwf hborrow hloan hdisj hc)
          (Env.dissolve_retained_noBorrow hwf hborrow hc) .refl⟩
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
        .refl, .outer rfl⟩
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
      obtain ⟨R', β', θ_p_0, θ_p, θ_c_0, θ_c, htarget, htrace⟩ :=
        hlinks.cyclicLinks.borrowTarget hinnerRead
      have hinside : Read v_c (R ++ [PathElem.cycle]) w_c :=
        hinnerRead.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      exact ⟨π_l ++ (if vis₀ then PathElem.loan :: R' else R'),
        β', θ_p_0, θ_p, θ_c_0, θ_c, w_c,
        hwrite_l.read_written.append
          (Read.givenBack_inner_intro htarget),
        .inner
          (Env.dissolve_retained_noLoan hwf hborrow hloan hdisj hinside)
          (Env.dissolve_retained_noBorrow hwf hborrow hinside)
          .refl⟩
    · have htarget :=
        Env.dissolve_outer_target hwf hborrow hloan hdisj
          hwrite_b hwrite_l hlinks hread hprefix
      rw [show Value.dissolveAt ℓ₀ v_f (.cyclicMutBorrow ℓ Α_c' α σ_p_0 σ_p σ_c_0 σ_c w_c)
            = .cyclicMutBorrow ℓ Α_c' α σ_p_0 σ_p σ_c_0 σ_c (Value.dissolveAt ℓ₀ v_f w_c) from by
          simp [Value.dissolveAt, hne]] at htarget
      exact ⟨π, α, σ_p_0, σ_p, σ_c_0, σ_c, Value.dissolveAt ℓ₀ v_f w_c, htarget, .outer rfl⟩
}

/-! ## 5 — the replay

`PlaceEval.dissolveReplay` replaces the pair
`PlaceEval.retargetSharedEnv` ∘ `Value.SharedTransform.placeDeref`: it moves the
environment **and** the value in one induction. -/

/-- Every cyclic mutable loan named `ℓ₀` in the environment is the dissolved
    one, so it carries the dissolved loan's stored views — **and** sits at the
    dissolved loan's own index, `Env.alphaAt Γ π_l`, which is what
    `Value.DissolveData.restoredWf` is stated at.

    The index half is an *equality*, not a subsumption: `Env.alphaAt_append`
    says the descent index composes along the read, and `cmlUnique` says the
    composed path is `π_l`. -/
private theorem Env.dissolve_occ_of_read {allowDead : Bool}
    {Ω : Env} {π_l ρ : Path} {vis₀ : Bool} {ℓ₀ : LoanId}
    {α_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value}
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
  refine ⟨hτf.symm, hτs.symm, fun β hβ => Or.inr ⟨β, ?_, BC.LftLe.refl⟩⟩
  rw [hindex]
  exact hβ

mutual
/-- `Value.dissolveAt` only adds the hidden lifetimes of the restored value. -/
private theorem Value.dissolveAt_hiddenLive {ℓ₀ : LoanId} {v_f : Value}
    (hf : v_f.HiddenLive Γ) : ∀ {v : Value}, v.HiddenLive Γ →
      (Value.dissolveAt ℓ₀ v_f v).HiddenLive Γ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := c) h
  | .resBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ v, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .activatedResBorrow _ _ _ _ v, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ c, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := c) h
  | .cyclicResBorrow .., h => h
  | .var _ v, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .tuple vs, h => by
      simp only [Value.dissolveAt]; exact Values.dissolveAt_hiddenLive hf (vs := vs) h
  | .mutLoan .., h => h
  | .mutBorrow _ _ _ _ _ v, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .pinnedMutBorrow _ _ _ _ _ _ v, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some v), h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .cyclicMutLoan vis ℓ _ _ _ _, h => by
      simp only [Value.dissolveAt]
      split
      · cases vis
        · exact hf
        · exact hf
      · exact h
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ v, h => by
      simp only [Value.dissolveAt]
      split
      · intro η hη; simp [Value.hidden] at hη
      · exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .virtualMutLoan _ _ v _ _, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .fakeMutLoan _ v, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .shrLoan _ _ _ v, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .shrBorrow .., h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some v), h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .box v, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .adt _ _ _ _ _ vs _ _ _, h => by
      simp only [Value.dissolveAt]
      exact List.forall_mem_append.mpr ⟨(List.forall_mem_append.mp h).1,
        Values.dissolveAt_hiddenLive hf (vs := vs) (List.forall_mem_append.mp h).2⟩
  | .variants _ _ _ vs _, h => by
      simp only [Value.dissolveAt]; exact Values.dissolveAt_hiddenLive hf (vs := vs) h
  | .bot none _, h => h
  | .bot (some v) _, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h
  | .ifThenElse _ _ v _ _, h => by
      simp only [Value.dissolveAt]; exact Value.dissolveAt_hiddenLive hf (v := v) h

private theorem Values.dissolveAt_hiddenLive {ℓ₀ : LoanId} {v_f : Value}
    (hf : v_f.HiddenLive Γ) : ∀ {vs : List Value}, (∀ η ∈ Values.hidden vs, η ∈ Γ.live) →
      ∀ η ∈ Values.hidden (Values.dissolveAt ℓ₀ v_f vs), η ∈ Γ.live
  | [], h => h
  | v :: vs, h => by
      simp only [Values.dissolveAt, Values.hidden]
      exact List.forall_mem_append.mpr
        ⟨Value.dissolveAt_hiddenLive hf (v := v) (List.forall_mem_append.mp h).1,
          Values.dissolveAt_hiddenLive hf (vs := vs) (List.forall_mem_append.mp h).2⟩
end

/-- The `inner` regime of `Value.DissolveCorr` reduces to the `outer` one: a
    value satisfying both locality premises is fixed by `Value.dissolveAt`, and
    `SubtypeSteps.placeEval_sameEnv` then moves the replay from it to the
    subtype-transported value **inside `Ω₂`**. This is what makes the two
    regimes cost one lemma instead of a `SubtypeSteps` head inversion per
    `PlaceEval` constructor. -/
private theorem PlaceEval.dissolveCorr_lift {allowDead : Bool}
    {Ω₂ : Env} {ℓ₀ : LoanId} {v_f v v' out : Value}
    {Α_l : BC.LftSet} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hvv' : Value.DissolveCorr D Δ Γ ℓ₀ v_f v v')
    {pre' : Path} {P : Projs} {capa : Capa}
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (houter : ∃ out' π',
      PlaceEval Γ Ω₂ pre' (Value.dissolveAt ℓ₀ v_f v) P capa out' π' ∧
      ((∃ Α : BC.LftSet, out.WellFormed D Δ Γ Α allowDead ∧
          Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α out) → out.HiddenLive Γ →
        (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧ out'.HiddenLive Γ ∧
        ∀ {τ : BC.Ty},
          SharedSubtypeVT D Δ Γ out τ →
          SharedSubtypeVT D Δ Γ out' τ)) :
    ∃ out' π',
      PlaceEval Γ Ω₂ pre' v' P capa out' π' ∧
      ((∃ Α : BC.LftSet, out.WellFormed D Δ Γ Α allowDead ∧
          Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α out) → out.HiddenLive Γ →
        (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧ out'.HiddenLive Γ ∧
        ∀ {τ : BC.Ty},
          SharedSubtypeVT D Δ Γ out τ →
          SharedSubtypeVT D Δ Γ out' τ) := by
  obtain ⟨out₁, π₁, hpe₁, hpres₁⟩ := houter
  cases hvv' with
  | outer heq =>
      subst heq
      exact ⟨out₁, π₁, hpe₁, hpres₁⟩
  | inner hlocL hlocB hsubsteps =>
      rw [Value.dissolveAt_id hlocL hlocB] at hpe₁
      obtain ⟨out', π', hpe', hstepsOut⟩ :=
        hsubsteps.placeEval_sameEnv hpe₁ hcap pre'
      refine ⟨out', π', hpe', fun hwfOut hHL => ?_⟩
      obtain ⟨hwfMid, hHLMid, hviews⟩ := hpres₁ hwfOut hHL
      exact ⟨hstepsOut.wellFormed_of_hiddenLive hD hwfMid hHLMid,
        fun η hη => hHLMid η (hstepsOut.hidden_subset η hη),
        fun hview => hstepsOut.sharedSubtype_of_hiddenLive hD hwfMid hHLMid (hviews hview)⟩

/-- **W5 (shared layer), the replay.**  The single induction that replaces
    `PlaceEval.retargetSharedEnv ∘ Value.SharedTransform.placeDeref`: it changes
    the environment **and** the value at once, which is what the dissolve needs
    and what the two-step factorisation cannot express. -/
private theorem PlaceEval.dissolveReplay {Ω Ω₂ : Env} {allowDead : Bool}
    {π_b π_l : Path} {vis₀ : Bool} {ℓ₀ : LoanId}
    {β_b α_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcorr : Env.DissolveCorrEnv D Δ Γ ℓ₀ v_f Ω Ω₂)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f (Ω.alphaAt Γ π_l) allowDead)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω) (hvf : v_f.AllValidLifetimes Γv)
    (hsteps : SubtypeSteps D Δ Γ v_c v_f)
    {π π_out ρ : Path} {v v' out : Value} {P : Projs} {δ : Lifetime}
    (hpe : PlaceEval Γ Ω π v P (.deref δ) out π_out)
    (hroot : EnvRead Ω ρ v)
    (hδ : BC.LftLive Γ δ)
    (hvv' : Value.DissolveCorr D Δ Γ ℓ₀ v_f v v')
    (hhidLive : ∀ x ∈ Ω.hidden, x ∈ Γ.live)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (pre' : Path) :
    ∃ out' π',
      PlaceEval Γ Ω₂ pre' v' P (.deref δ) out' π' ∧
      ((∃ Α : BC.LftSet, out.WellFormed D Δ Γ Α true ∧
          Value.DissolveOcc Γ ℓ₀ τ_f τs (Ω.alphaAt Γ π_l) Α out) → out.HiddenLive Γ →
        (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧ out'.HiddenLive Γ ∧
        ∀ {τ : BC.Ty},
          SharedSubtypeVT D Δ Γ out τ →
          SharedSubtypeVT D Δ Γ out' τ) := by
  generalize hcapa : Capa.deref δ = capa at hpe
  induction hpe generalizing ρ v' pre' with
  | ifThenElse hv hi ih =>
      subst hv
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', he', hp⟩ := ih
        (hroot.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (.outer rfl) (pre' ++ [PathElem.ifThenElse]) hcapa
      refine ⟨out', π', ?_, hp⟩
      simp only [Value.dissolveAt]
      exact .ifThenElse rfl he'
  | enterReservedLoan hv hk hi ih =>
      subst hv
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', he', hp⟩ := ih
        (hroot.append (.resLoan rfl rfl (.base rfl rfl)))
        (.outer rfl) (pre' ++ [PathElem.loan]) hcapa
      refine ⟨out', π', ?_, hp⟩
      simp only [Value.dissolveAt]
      exact .enterReservedLoan rfl hk he'
  | enterActivatedResLoan hv hi ih =>
      subst hv
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', he', hp⟩ := ih
        (hroot.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (.outer rfl) (pre' ++ [PathElem.loan]) hcapa
      refine ⟨out', π', ?_, hp⟩
      simp only [Value.dissolveAt]
      exact .enterActivatedResLoan rfl he'
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', he', hp⟩ := ih
        (hroot.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (.outer rfl) (pre' ++ [PathElem.loan]) hcapa
      refine ⟨out', π', ?_, hp⟩
      simp only [Value.dissolveAt]
      exact .enterActivatedResBorrow rfl he'
  | cyclicResBorrow hv hP hk hl hi ih =>
      subst hv
      obtain ⟨π_l', vis', β', ts', current', hl', hc⟩ := hcorr.cyclicResLoanTarget hl
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', he', hp⟩ := ih
        (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
        hc (π_l' ++ [PathElem.loan]) hcapa
      refine ⟨out', π', ?_, hp⟩
      simp only [Value.dissolveAt]
      exact .cyclicResBorrow rfl hP hk hl' he'
  | base hP hout =>
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      refine ⟨_, pre', .base hP rfl, fun hwfOut hHLOut => ?_⟩
      subst hout
      obtain ⟨Α_out, hwfOut, hoccOut⟩ := hwfOut
      have hresult :=
        Value.dissolveAt_result hwf.declsWf hdata (fun _ => rfl) hwfOut hoccOut
          (hvf.monoLive fun _ h => (BC.LftCtx.extend_nil_live _ _ _).2 (Or.inl h))
          (hval.read hroot) (fun η h => hhidLive η (hroot.hidden_subset η h))
      exact ⟨⟨_, hresult.wellFormed.to_allowDead hwf.declsWf⟩,
        Value.dissolveAt_hiddenLive hdata.restoredHL hHLOut,
        fun hview => hresult.sharedView (BC.Ctx.Le.refl Γ) hview⟩
  | derefBox hsource hP hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.derefBox rfl rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.deref]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      exact .derefBox rfl hP hpe'
  | derefMutBorrow hsource hP hallow hinner ih =>
      rcases hallow with hmut | himmut | hnoShr
      · rw [hmut] at hcapa
        cases hcapa
      · rw [himmut] at hcapa
        cases hcapa
      · rw [hnoShr] at hcapa
        cases hcapa
  | derefPinnedMutBorrow hsource hP hallow hinner ih =>
      subst hsource
      rcases hallow with himmut | ⟨γ, hk, hle⟩
      · rw [himmut] at hcapa
        cases hcapa
      · subst hk
        have heq : Capa.deref δ = Capa.deref _ := hcapa
        injection heq with hγ
        subst hγ
        refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
          (Or.inr ⟨_, hcapa.symm⟩) ?_
        obtain ⟨out', π', hpe', hpres⟩ :=
          ih (hroot.append (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
            (.outer rfl) (pre' ++ [PathElem.deref]) hcapa
        refine ⟨out', π', ?_, hpres⟩
        simp only [Value.dissolveAt]
        exact .derefPinnedMutBorrow rfl hP (Or.inr ⟨_, rfl, hle⟩) hpe'
  | derefMutBorrowDerefCapa hsource hP hk hle hinner ih =>
      subst hsource
      subst hk
      have heq : Capa.deref δ = Capa.deref _ := hcapa
      injection heq with hγ
      subst hγ
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.deref]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      exact .derefMutBorrowDerefCapa rfl hP rfl hle hpe'
  | @derefShrBorrow πc π_outc π_innerc vc v_lc outc
      ℓc α₀c τ₀c αc βc τc visc P'c capac
      hsource hloanc hallow hinner ih =>
      subst hsource
      obtain ⟨π_lc, vis_lc, β₀c, v_l₀, hloan₀, hα₀β₀, -⟩ :=
        hwf.sbToSl_le hcl hroot
      have hloanPath : π_outc = π_lc := hwf.slUnique hloan₀ hloanc
      subst π_outc
      have hloanValue := EnvRead.det hloan₀ hloanc
      injection hloanValue with _ _ _ hvc
      subst hvc
      have hα₀Live : BC.LftLive Γ α₀c := by
        rcases hallow with himmut | ⟨γ₀, hk, hle⟩
        · rw [himmut] at hcapa
          cases hcapa
        · have heq : Capa.deref δ = Capa.deref γ₀ := hcapa.trans hk
          injection heq with hγ
          subst hγ
          exact hle.live hδ
      have husable : UsableSharedLifetime Γ β₀c := ⟨α₀c, hα₀Live, hα₀β₀⟩
      obtain ⟨π_l', vis_l', γ, v_l', hloan', hβγ, hvcorr⟩ :=
        hcorr.sharedLoanTarget hloan₀ husable
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hloan₀.append (.shrLoan rfl rfl (.base rfl rfl)))
          hvcorr (π_l' ++ [PathElem.loan]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      exact .derefShrBorrow rfl hloan' hallow hpe'
  | enterSharedLoan hsource hk hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.shrLoan rfl rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.loan]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      exact .enterSharedLoan rfl hk hpe'
  | enterVirtualMutLoan hsource hallow hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.loan]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      exact .enterVirtualMutLoan rfl hallow hpe'
  | enterFakeMutLoan hsource hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.loan]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      exact .enterFakeMutLoan rfl hpe'
  | @cyclicMutLoan πc π_bc π'c vc v_cc v'c visc ℓc Α_cc αc βc
      τ_pc_0 τ_pc τ_bcc_0 τ_bcc τ_fc τ_seqc Pc capac hsource hborrowc hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      by_cases hne : ℓc = ℓ₀
      · subst hne
        have hbpath := hwf.cmbUnique hborrow hborrowc
        subst hbpath
        have hbvalue := EnvRead.det hborrow hborrowc
        injection hbvalue with _ _ _ _ _ _ _ hvcb
        subst hvcb
        obtain ⟨out', π', hpe', hpres⟩ :=
          ih (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
            (.inner
              (Env.dissolve_retained_noLoan hwf hborrow hloan hdisj
                (Read.base rfl rfl))
              (Env.dissolve_retained_noBorrow hwf hborrow
                (Read.base rfl rfl))
              hsteps)
            (if visc then pre' ++ [PathElem.loan] else pre') hcapa
        refine ⟨out', π', ?_, hpres⟩
        rw [show Value.dissolveAt ℓc v_f
              (Value.cyclicMutLoan visc ℓc Α_cc αc τ_fc τ_seqc)
            = (if visc then Value.fakeMutLoan αc v_f else v_f) from by
          simp [Value.dissolveAt]]
        cases visc with
        | true =>
            simp only [if_true] at hpe' ⊢
            exact .enterFakeMutLoan rfl hpe'
        | false =>
            simp only [Bool.false_eq_true, if_false] at hpe' ⊢
            exact hpe'
      · obtain ⟨π_b', β', θ_p_0, θ_p, θ_c_0, θ_c, w'_c, hborrow', hvcorr⟩ :=
          hcorr.cyclicMutBorrowTarget hne hborrowc
        obtain ⟨out', π', hpe', hpres⟩ :=
          ih (hborrowc.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
            hvcorr (π_b' ++ [PathElem.cycle]) hcapa
        refine ⟨out', π', ?_, hpres⟩
        rw [show Value.dissolveAt ℓ₀ v_f
              (Value.cyclicMutLoan visc ℓc Α_cc αc τ_fc τ_seqc)
            = Value.cyclicMutLoan visc ℓc Α_cc αc τ_fc τ_seqc from by
          simp [Value.dissolveAt, hne]]
        exact .cyclicMutLoan rfl hborrow' hpe'
  | enterVirtualBottom hsource hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.bot rfl rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.bot]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      exact .enterVirtualBottom rfl hpe'
  | enterDeadMutBorrow hsource hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.bot]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      exact .enterDeadMutBorrow rfl hpe'
  | enterDeadShrBorrow hsource hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.bot]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      exact .enterDeadShrBorrow rfl hpe'
  | @fieldTuple πc π'c vc v_ic v'c vs i Pc Qc capac
      hsource hlookup hP hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.fieldTuple rfl hlookup rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.field i]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      refine .fieldTuple rfl ?_ hP hpe'
      simp [Values.dissolveAt_eq_map, List.getElem?_map, hlookup]
  | @fieldAdt πc π'c vc υ_fc v'c T n? cons αs τsc υs _ _ _ fi Pc Qc capac
      hsource hlookup hP hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.fieldAdt rfl hlookup rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.field fi]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      refine .fieldAdt rfl ?_ hP hpe'
      simp [Values.dissolveAt_eq_map, List.getElem?_map, hlookup]
  | @fieldVariants πc π'c vc υ_fc v'c T n? τsc υs V fi Pc Qc capac
      hsource hlookup hP hinner ih =>
      subst hsource
      refine PlaceEval.dissolveCorr_lift hwf.declsWf hvv'
        (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih (hroot.append (.fieldVariants rfl hlookup rfl (.base rfl rfl)))
          (.outer rfl) (pre' ++ [PathElem.field fi]) hcapa
      refine ⟨out', π', ?_, hpres⟩
      simp only [Value.dissolveAt]
      refine .fieldVariants rfl ?_ hP hpe'
      simp [Values.dissolveAt_eq_map, List.getElem?_map, hlookup]

/-! ## 6 — the deliverable: `sbToSl` for the post-dissolve environment

This replaces `Env.SharedTransform.sbToSl` outright. `Env.SharedTransform` is
**not** mentioned and **not** changed, so `CyclicPair.lean` and
`EndShrBorrowsEnv.lean` stay untouched. -/

theorem Env.dissolve_sbToSl {Ω Ω₂ : Env} {allowDead : Bool}
    {π_l : Path} {vis₀ : Bool} {ℓ₀ : LoanId}
    {α_l : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcorr : Env.DissolveCorrEnv D Δ Γ ℓ₀ v_f Ω Ω₂)
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis₀ ℓ₀ Α_c α_l τ_f τs))
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f (Ω.alphaAt Γ π_l) allowDead)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω) (hvf : v_f.AllValidLifetimes Γv)
    (hlive : ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α α' : Option Lifetime} {τ τ' : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      EnvRead Ω₂ π' (.shrBorrow ℓ α₀ τ₀ α' τ') →
      BC.LftLive Γ α₀)
    (hcl : Env.hctx Γ Ω = Γ) :
    ∀ {π_b' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α' : Option Lifetime} {τ' : BC.Ty},
      EnvRead Ω₂ π_b' (.shrBorrow ℓ α₀ τ₀ α' τ') →
      ∃ (π_l' : Path) (vis' : Bool) (β' : Option Lifetime) (v_l' : Value),
        EnvRead Ω₂ π_l' (.shrLoan vis' ℓ β' v_l') ∧
        BC.LftLe Γ (some α₀) β' ∧
        SharedSubtypeVT D Δ Γ v_l' τ₀ := by
  intro π_b' ℓ α₀ τ₀ α' τ' hborrow'
  have hhidLive : ∀ x ∈ Ω.hidden, x ∈ Γ.live := fun x hx => by
    have h := (Env.hctx_live_mem_iff Γ Ω x).2 (Or.inr hx)
    simpa only [hcl] using h
  obtain ⟨π_s, α, τ, hsource, hα'α, hττ'⟩ :=
    hcorr.sharedBorrowOrigin hborrow'
  obtain ⟨π_ls, vis_s, β, v_l, hloans, hα₀β, hshared⟩ :=
    hwf.sbToSl_le (Env.hctx_le_of_eq hcl) hsource
  have hα₀Live : BC.LftLive Γ α₀ := hlive hsource hborrow'
  have husable : UsableSharedLifetime Γ β := ⟨α₀, hα₀Live, hα₀β⟩
  obtain ⟨π_l', vis_t, γ, v_l', hloan', hβγ, hvcorr⟩ :=
    hcorr.sharedLoanTarget hloans husable
  have hrootLoan := hloans.append (.shrLoan rfl rfl (.base rfl rfl))
  have hwfl := Env.wellFormed_read_at hwf.bindingsWf hrootLoan hwf.declsWf
  simp only [hcl] at hwfl
  refine ⟨π_l', vis_t, γ, v_l', hloan', .trans hα₀β hβγ, ?_⟩
  cases hvcorr with
  | outer heq =>
      subst heq
      have hresult := Value.dissolveAt_result hwf.declsWf hdata (fun _ => rfl) hwfl
        (Env.dissolve_occ_of_read hwf hloan hrootLoan)
        (hvf.monoLive fun _ h => (BC.LftCtx.extend_nil_live _ _ _).2 (Or.inl h))
        (hval.read hrootLoan) (fun η h => hhidLive η (hrootLoan.hidden_subset η h))
      exact hresult.sharedView (BC.Ctx.Le.refl Γ) hshared
  | inner _ _ hsteps' =>
      exact hsteps'.sharedSubtype_of_hiddenLive hwf.declsWf ⟨_, hwfl⟩
        (fun η h => hhidLive η (hrootLoan.hidden_subset η h)) hshared

end BorrowCheck.LLBCA

end
