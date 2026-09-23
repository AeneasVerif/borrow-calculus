/-
  BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate — the simulation lemmas behind
  `Eval-Match-Adt`'s checked environment refinement.

  See `doc/Proofs/llbca.typ` (§ Environment refinement) and
  `doc/BC/13-statements.typ` (`Eval-Match-Adt`) for the BC rule they mirror.

  `Eval-Match-Adt` is the only rule of either system that writes through a place
  taken at capability `immut`, and the two systems reach that place differently:
  BC's `PlaceProj-Deref-SharedBorrow` stays *inside* the borrow and
  `Write-SharedBorrow` rewrites the type it stores, whereas LLBC^α's place
  evaluation jumps to the matching shared loan. Checked refinement can prepare
  intermediate initial views before changing the current BC view. The legacy
  `UpdateView` construction below still identifies sound physical retargets;
  no universal invariant-preserving `UpdateViewPlace` contract is assumed.

  Four lemmas are needed by `Sim/Statement.lean`:

  * `matchPlace_cons` — an existing BC constructor view yields an actual
    concrete place with exactly the same constructor index;
  * `matchPlace_adt` — the place a `match` accesses evaluates, in LLBC^α, to a
    concrete constructor application `Τ.C_c⟨…⟩(v̄)`, whose index `c` is a
    constructor of `Τ`;
  * `matchPlace_constructor_view` — the actual endpoint has the selected
    constructor's shared view, without requiring exact conversion;
  * `refinePlace_sim` — the checked refinement target, with the re-established
    simulation invariant and exact agreement `Ω_l.toBC = Ω_c`.
    Its proof is in `Sim/Refinement/RefinePlace.lean`, above the finite shared-preparation
    modules that depend on the construction layer below.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue
public import BorrowCheck.LLBCA.Proofs.CheckedViewUpdate
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Acyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.PlaceAgreement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePhysical
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorView
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicSharedObservation

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Cyclic mutable loans are out of BC's reach

`UpdateView` has no rule for a cyclic mutable loan, where LLBC^α place
evaluation has `PlaceProj-CyclicMutableLoan`. It does not need one: BC cannot
reach such a loan. WF-CYCLE (`Env.ClosedCycles`) puts every cyclic mutable loan
*inside* its partner cyclic mutable borrow, behind a `cycle` path step, and
`toBC`'s CMB case shows BC only the borrow's two *stored* types — so BC's
`Access` would have to cross the borrow with `PlaceProj-Deref-MutableBorrow`,
which needs a `some` lifetime, while a cyclic mutable borrow's lifetime is both
dead (`Value.WellFormed`) and live (`Value.AllValidLifetimes`), hence `∅`.

The property below is the fragment of WF-CYCLE the view-update descent needs,
and unlike `Value.ClosedCycles` it is preserved by descending into *any* child
other than a `cycle` one. -/

/-- No cyclic mutable loan sits inside `v` at a path that avoids `cycle`. -/
def Value.NoBareCyclicMutLoan (v : Value) : Prop :=
  ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value},
    Read v Q (.cyclicMutLoan vis ℓ α τ_f τs) → PathElem.cycle ∈ Q

/-- WF-CYCLE implies it: the partner borrow's `cycle` step is a prefix of the
    loan's path. -/
theorem Value.NoBareCyclicMutLoan.of_closedCycles {v : Value}
    (h : v.ClosedCycles) : v.NoBareCyclicMutLoan := by
  intro Q vis ℓ α τ_f τs hread
  obtain ⟨Q_b, _, _, _, _, -, hpre⟩ := h hread
  exact hpre.subset (by simp)

/-- The root of a value with no bare cyclic mutable loan is not one. -/
theorem Value.NoBareCyclicMutLoan.ne_cyclicMutLoan {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : (Value.cyclicMutLoan vis ℓ α τ_f τs).NoBareCyclicMutLoan) : False := by
  simpa using h (Q := []) (Read.base rfl rfl)

/-- Descending along any path element other than `cycle` preserves it. -/
theorem Value.NoBareCyclicMutLoan.child {v w : Value} {e : PathElem}
    (h : v.NoBareCyclicMutLoan) (he : e ≠ .cycle)
    (hstep : ∀ {Q : PathElems} {r : Value}, Read w Q r → Read v (e :: Q) r) :
    w.NoBareCyclicMutLoan := by
  intro Q vis ℓ α τ_f τs hread
  have := h (hstep hread)
  simpa [Ne.symm he] using this

/-! ### The `Eval-Match-Adt` lemmas -/

/-- A value is a shared loan, a fake mutable loan, or neither — the trichotomy
    `UpdateView-Base`'s side conditions split on. -/
private theorem value_loan_cases (v : Value) :
    (∃ (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (w : Value),
      v = .shrLoan vis ℓ α w) ∨
    (∃ (α : Option Lifetime) (w : Value), v = .fakeMutLoan α w) ∨
    (¬ v.IsSharedLoan ∧ ¬ v.IsFakeMutLoan) := by
  cases v with
  | shrLoan vis ℓ α w => exact Or.inl ⟨vis, ℓ, α, w, rfl⟩
  | fakeMutLoan α w => exact Or.inr (Or.inl ⟨α, w, rfl⟩)
  | _ =>
      exact Or.inr (Or.inr
        ⟨by simp [Value.IsSharedLoan], by simp [Value.IsFakeMutLoan]⟩)

/-- A hidden shared loan has its payload's total image. -/
private theorem toBC_shrLoan_hidden_inv {ℓ : LoanId} {α : Option Lifetime}
    {w : Value} {τ : BC.Value} (h : (Value.shrLoan false ℓ α w).toBC = τ) :
    w.toBC = τ := by
  simpa only [Value.toBC] using h

/-- A visible shared loan preserves its wrapper in the total image. -/
private theorem toBC_shrLoan_visible_inv {ℓ : LoanId} {α : Option Lifetime}
    {w : Value} {τ : BC.Value} (h : (Value.shrLoan true ℓ α w).toBC = τ) :
    ∃ σ : BC.Value, w.toBC = σ ∧ τ = .shrLoan α σ := by
  exact ⟨w.toBC, rfl, by simpa only [Value.toBC] using h.symm⟩

/-- A fake mutable loan preserves its wrapper in the total image. -/
private theorem toBC_fakeMutLoan_inv {α : Option Lifetime} {w : Value}
    {τ : BC.Value} (h : (Value.fakeMutLoan α w).toBC = τ) :
    ∃ σ : BC.Value, w.toBC = σ ∧ τ = .mutLoan α σ := by
  exact ⟨w.toBC, rfl, by simpa only [Value.toBC] using h.symm⟩

/-- A list element is smaller than the list. -/
private theorem sizeOf_getElem_lt {vs : List Value} {i : Nat} (hi : i < vs.length) :
    sizeOf vs[i] < sizeOf vs :=
  List.sizeOf_lt_of_mem (List.getElem_mem hi)

private theorem bcAccess_adt_paths {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa} {τ : BC.Value}
    (h : BC.Access Γ (.adt T αs τs) P k τ Pi) : P = [] ∧ Pi = [] := by
  cases h with
  | base hP hτ hPi => exact ⟨hP, hPi⟩
  | derefBox hv hP hPi h | derefMutBorrow hv hP hPi hk h
  | derefSharedBorrow hv hP hPi hk h | enterMutableLoan hv hd hP hPi h
  | enterSharedLoan hv hk hP hPi h | fieldTuple hv hi hP hPi h
  | fieldCons hv hi hP hPi h => cases hv

/-- A BC write at the empty path replaces the whole value. -/
private theorem bcWrite_nil_inv {σ τ_n σ' : BC.Value}
    (h : BC.Write σ [] τ_n σ') : σ' = τ_n := by
  cases h with
  | base _ hout => exact hout
  | _ => grind

/-- `Write-Box` inversion. -/
private theorem bcWrite_box_inv {σ τ_n out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.box σ) (.deref :: Pi) τ_n out) :
    ∃ σ' : BC.Value, out = .box σ' ∧ BC.Write σ Pi τ_n σ' := by
  cases h with
  | derefBox hv hprojs hout hinner =>
      injection hv with hσ
      subst hσ
      injection hprojs with _ hPi
      subst hPi
      exact ⟨_, hout, hinner⟩
  | _ => grind

/-- `Write-MutableBorrow` inversion. -/
private theorem bcWrite_mutBorrow_inv {α : Option Lifetime}
    {τ_p σ τ_n out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.mutBorrow α τ_p σ) (.deref :: Pi) τ_n out) :
    ∃ σ' : BC.Value, out = .mutBorrow α τ_p σ' ∧ BC.Write σ Pi τ_n σ' := by
  cases h with
  | derefMutBorrow hv hprojs hout hinner =>
      injection hv with hα hτp hσ
      subst hα; subst hτp; subst hσ
      injection hprojs with _ hPi
      subst hPi
      exact ⟨_, hout, hinner⟩
  | _ => grind

/-- `Write-SharedBorrow` inversion. -/
private theorem bcWrite_shrBorrow_inv {α : Option Lifetime}
    {σ τ_n out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.shrBorrow α σ) (.deref :: Pi) τ_n out) :
    ∃ σ' : BC.Value, out = .shrBorrow α σ' ∧ BC.Write σ Pi τ_n σ' := by
  cases h with
  | derefShrBorrow hv hprojs hout hinner =>
      injection hv with hα hσ
      subst hα; subst hσ
      injection hprojs with _ hPi
      subst hPi
      exact ⟨_, hout, hinner⟩
  | _ => grind

/-- `Write-MutableLoan` inversion. -/
private theorem bcWrite_mutLoan_inv {α : Option Lifetime}
    {σ τ_n out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.mutLoan α σ) (.loan :: Pi) τ_n out) :
    ∃ σ' : BC.Value, out = .mutLoan α σ' ∧ BC.Write σ Pi τ_n σ' := by
  cases h with
  | mutLoan hv hprojs hout hinner =>
      injection hv with hα hσ
      subst hα; subst hσ
      injection hprojs with _ hPi
      subst hPi
      exact ⟨_, hout, hinner⟩
  | _ => grind

/-- `Write-SharedLoan` inversion. -/
private theorem bcWrite_shrLoan_inv {α : Option Lifetime}
    {σ τ_n out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.shrLoan α σ) (.loan :: Pi) τ_n out) :
    ∃ σ' : BC.Value, out = .shrLoan α σ' ∧ BC.Write σ Pi τ_n σ' := by
  cases h with
  | shrLoan hv hprojs hout hinner =>
      injection hv with hα hσ
      subst hα; subst hσ
      injection hprojs with _ hPi
      subst hPi
      exact ⟨_, hout, hinner⟩
  | _ => grind

/-- `Write-Tuple` inversion. -/
private theorem bcWrite_tuple_inv {τs : List BC.Value} {i : Nat}
    {τ_n out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.tuple τs) (.field i :: Pi) τ_n out) :
    ∃ σ σ' : BC.Value,
      τs[i]? = some σ ∧ out = .tuple (τs.set i σ') ∧ BC.Write σ Pi τ_n σ' := by
  cases h with
  | fieldTuple hv hlookup hprojs hout hinner =>
      injection hv with hτs
      subst hτs
      injection hprojs with hi hPi
      injection hi with hi'
      subst hi'; subst hPi
      exact ⟨_, _, hlookup, hout, hinner⟩
  | _ => grind

/-- `Write-Cons` inversion. -/
private theorem bcWrite_cons_inv {T : String} {n : Nat}
    {τs υs : List BC.Value} {f : Nat}
    {τ_n out : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write (.cons T n τs υs) (.field f :: Pi) τ_n out) :
    ∃ σ σ' : BC.Value,
      υs[f]? = some σ ∧ out = .cons T n τs (υs.set f σ') ∧
      BC.Write σ Pi τ_n σ' := by
  cases h with
  | fieldCons hv hlookup hprojs hout hinner =>
      injection hv with hT hn hτs hυs
      subst hT; subst hn; subst hτs; subst hυs
      injection hprojs with hf hPi
      injection hf with hf'
      subst hf'; subst hPi
      exact ⟨_, _, hlookup, hout, hinner⟩
  | _ => grind

/-- **The place a `match` accesses evaluates to a constructor application.**

    BC's `Eval-Match-Adt` accesses exactly `Τ⟨ᾱ?, τ̄⟩` at `immut`.
    `access_shared` (`Sim/Rvalue/SharedAccess.lean`) mirrors that access and
    relates the two by `SharedSubtypeVT`; this lemma normalizes the value it
    returns to the ADT underneath, which `Value.WellFormed` forces to carry a
    constructor index.

    The physical-input formulation also retains `.deref α₀`, so initial-view
    preparation can normalize the existing loan-link witness rather than
    replace it by an unrelated immutable access. The recorded evaluation
    prefix need not be the physical path witnessing the input value.

    The measure is `|Ω.loanSet| - |V|`, exactly as in
    `Place.normalize_sharedBorrow` (`Sim/Rvalue/SharedNormalize.lean`): only
    `SharedSubtype-CyclicMutableLoan` consumes nothing on the BC side, and
    `Env.ZeroReach` together with `Env.BorrowDepAcyclic` forbid revisiting a
    cyclic loan. -/
theorem PlaceEval.normalize_adt_aux {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {pre ρ : Path} {root : Value} {P : Projs} {k : Capa}
      {v : Value} {π : Path} {T : String} {T_d : BC.TypeDecl}
      {αs : List (Option Lifetime)} {τs : List BC.Value},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    D.HasTypeDecl T T_d →
    (k = .immut ∨ ∃ γ, k = .deref γ) →
    EnvRead Ω ρ root →
    PlaceEval Γ Ω pre root P k v π →
    SharedSubtypeVT D Δ Γ v (.adt T αs τs) →
    Value.AllValidLifetimes Γ v →
    Env.ZeroReach Ω V v →
    ∃ (c : Nat) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (π_v : Path),
      c < T_d.constructors.length ∧
      PlaceEval Γ Ω pre root P k (.adt T c cons αs₀ τs₀ vs) π_v ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αs₀ τs₀ vs)
        (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
  intro Γ Ω V pre ρ root P k v π T T_d αs τs hwf hacyc hVsub hVcard hT hcap hroot hpl hrel hal hzr
  generalize htarget : BC.Value.adt T αs τs = target at hrel
  induction hrel generalizing pre ρ root P k π with
  | adt hv hτ hT' hlenα hlenτ hcompat hm' hfields hlen htyping ih =>
      subst hv
      injection (htarget.trans hτ) with hTT hα hτs
      subst hTT
      cases hα
      cases hτs
      obtain rfl := BC.DeclCtx.HasTypeDecl.unique hT' hT
      refine ⟨_, _, _, _, _, π, hm', hpl,
        .cons rfl rfl hlenτ hcompat ?_ ?_⟩
      · simpa [hfields] using hlen
      · intro k hk
        simpa [hfields] using htyping k hk (by omega)
  | botEnter hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal
        (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) htarget
  | shrLoanLeft hv _ ih =>
      subst hv
      have hnotMut : k ≠ .mut := by
        rcases hcap with rfl | ⟨γ, rfl⟩
        · decide
        · simp
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2
        (hzr.elem (Read.shrLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadMutBorrowSkip hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterDeadMutBorrow rfl hcap (.base rfl rfl))) hal.2.2.2
        (hzr.elem (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadShrBorrowSkip hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterDeadShrBorrow rfl hcap (.base rfl rfl))) hal.2.2
        (hzr.elem (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | virtualMutLoanSkip hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterVirtualMutLoan rfl hcap (.base rfl rfl))) hal.2.2.1
        (hzr.elem (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | fakeMutLoanSkip hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl))) hal.2
        (hzr.elem (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | mutLoan hv hle hmem hshared =>
      /- A concrete mutable loan is anchored at its *initial* lifetime `α₀`,
         which `Value.AllValidLifetimes` keeps live, so the loan's BC image
         cannot be dropped by `SharedSubtype-MutableLoan-Dead-Left` — and every
         other shape `mutLoan_source_inv` leaves is not an ADT. -/
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead ⟨_, hal.1, hle⟩
      rw [← htarget] at hshared
      rcases hshared.mutLoan_source_inv with
        ⟨_, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨_, hσ⟩ |
        ⟨_, _, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨hdead, _⟩
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hdead hnotDead
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead ⟨_, hal.1, hle⟩
      rw [← htarget] at hshared
      rcases hshared.mutLoan_source_inv with
        ⟨_, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨_, hσ⟩ |
        ⟨_, _, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨hdead, _⟩
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hdead hnotDead
  | @cyclicMutLoan _ _ _ vis ℓ α β_v τ_f τ_view τ_seq hv hmem hshared =>
      /- A *cyclic* mutable loan has no live anchor, so
         `SharedSubtype-MutableLoan-Dead-Left` survives and forces the
         `PlaceProj-CyclicMutableLoan` jump, which consumes nothing on the BC
         side. `Env.ZeroReach` plus `Env.BorrowDepAcyclic` pay for it. -/
      subst hv
      rw [← htarget] at hshared
      rcases hshared.mutLoan_source_inv with
        ⟨_, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨_, hσ⟩ |
        ⟨_, _, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨-, hsub⟩
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      · exact absurd hσ (by simp)
      have hloanId :
          (Value.cyclicMutLoan vis ℓ α τ_f τ_seq).toMutOrCyclicLoan = some ℓ :=
        rfl
      obtain ⟨ρ_l, hread_l⟩ := hpl.outputEnvRead hroot
      obtain ⟨_, hcmlWf⟩ := hwf.wellFormed_of_envRead hread_l
      obtain ⟨π_b, β_b, τ_bp, τ_bc, v_c, hborrow, hty⟩ :=
        hwf.cmlToCmb hread_l
      have hreadC := hborrow.append
        (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ β_b τ_bp τ_bc v_c)
          rfl rfl (Read.base rfl rfl))
      have halC := hwf.allLive_read hreadC
      obtain ⟨_, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
      have hviewC :=
        HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hcmlWf.2.1 hmem hty
      have hrelC := SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub
      have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
      have hmemΩ : ℓ ∈ Ω.loanSet :=
        hread_l.loanSet_subset
          (by simpa [Value.loanSet] using
            Value.toMutOrCyclicLoan_mem_loans hloanId)
      exact decrV _ (lt_of_lt_of_le
          (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
        hwf hacyc (Env.ZeroReach.insert_subset hVsub hread_l hloanId)
        (le_refl _) hT hcap hroot
        (hpl.then_empty (.cyclicMutLoan rfl hborrow (.base rfl rfl)))
        hrelC halC
        (Env.ZeroReach.jump hzr hborrow rfl hloanId)
  | _ =>
      clear decrV
      grind [BC.Literal.Val.toType]

/-- Lift physical-input ADT normalization to a named place. -/
private theorem Place.normalize_adt_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId} {p : BC.Place}
    {v : Value} {π : Path} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hVsub : V ⊆ Ω.loanSet)
    (hVcard : Ω.loanSet.card - V.card ≤ m)
    (hT : D.HasTypeDecl T T_d) (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT D Δ Γ v (.adt T αs τs))
    (hal : v.AllValidLifetimes Γ) (hzr : Env.ZeroReach Ω V v) :
    ∃ (c : Nat) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αs₀ τs₀ vs)
        (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  cases hpl with
  | @base i root hfind hlook hpe =>
      have hroot : EnvRead Ω ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨c, cons, αs₀, τs₀, vs, π_v, hc, hpe', hview⟩ :=
        hpe.normalize_adt_aux m hwf hacyc hVsub hVcard hT (Or.inl rfl) hroot hrel hal hzr
      exact ⟨c, cons, αs₀, τs₀, vs, π_v, hc, .base hfind hlook hpe', hview⟩

/-- Specializing a folded initial header at the ACTUAL reached constructor
    retains source linkage. Normalize the existing pointer witness at its
    initial header and original dereference capability; ADT agreement fixes c.
    This supplies the substantive source-link guard for an initial step. -/
theorem Env.WellFormedAndLive.shared_borrow_constructor_link
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π_b pre π : Path} {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {cons : Bool} {αs : List (Option Lifetime)}
    {αs_a : Option (List (Option Lifetime))}
    {τs τs_a : List BC.Value} {vs : List Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hT : D.HasTypeDecl T T_d)
    (hread : EnvRead Ω π_b (.shrBorrow ℓ P_b α₀ (.adt T αs τs) α σ))
    (hselected : PlaceEval Γ Ω pre (.shrBorrow ℓ P_b α₀ (.adt T αs τs) α σ)
      [.deref] .immut (.adt T c cons αs_a τs_a vs) π) :
    (Value.shrBorrow ℓ P_b α₀
      (.cons T c τs (T_d.fieldTypes c αs τs)) α σ).SharedBorrowLinked D Δ Γ Ω := by
  obtain ⟨π_l, π₀, vis, β, v_l, v₀, hloan, hle, hpe, hview⟩ := hwf.sbToSl hread
  have hroot := hloan.append (Read.shrLoan rfl rfl (.base rfl rfl))
  obtain ⟨ρ₀, hr₀⟩ := hpe.outputEnvRead hroot
  obtain ⟨c', cons', αs', τs', vs', π', hc', hpe', hview'⟩ :=
    hpe.normalize_adt_aux Ω.loanSet.card hwf hacyc
      (Finset.empty_subset _) (by simp) hT (Or.inr ⟨α₀, rfl⟩)
      hroot hview (hwf.allLive_of_envRead hr₀) Env.ZeroReach.empty
  have houter : PlaceEval Γ Ω pre
      (.shrBorrow ℓ P_b α₀ (.adt T αs τs) α σ) [.deref] .immut
      (.adt T c' cons' αs' τs' vs') π' :=
    .derefShrBorrow rfl hloan (by simp) (Or.inl rfl) hpe'.deref_to_immut
  obtain ⟨heq, -⟩ := houter.adt_agree hwf.toWellFormed hselected
  cases heq
  intro Q k P β₀ τ₀ γ τ hr
  obtain ⟨hp, heq⟩ := hr.shrBorrow_eq
  cases heq
  exact ⟨_, _, _, _, _, _, hloan, hle, hpe', hview'⟩

/-- A named root shared borrow with folded ADT initial/current views admits
    finite preparation: specialize its own initial header first, then install
    the selected current constructor. This includes unequal phantom arguments.
    Both steps are checked against their source and preserve the full invariant. -/
theorem shared_root_constructor_refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {i : Nat} {x : String} {pre π : Path} {ℓ : LoanId} {P_b : Projs}
    {α₀ : Lifetime} {α : Option Lifetime} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {cons : Bool}
    {αs₀ αs : List (Option Lifetime)} {αs_a : Option (List (Option Lifetime))}
    {τs₀ τs τs_a : List BC.Value}
    {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some i)
    (hlook : Ω.lookup i = some
      (.shrBorrow ℓ P_b α₀ (.adt T αs₀ τs₀) α (.adt T αs τs)))
    (hnonempty : α ≠ none)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hselected : PlaceEval Γ Ω pre
      (.shrBorrow ℓ P_b α₀ (.adt T αs₀ τs₀) α (.adt T αs τs))
      [.deref] .immut (.adt T c cons αs_a τs_a vs) π) :
    let out := Ω.update i (.shrBorrow ℓ P_b α₀
      (.cons T c τs₀ (T_d.fieldTypes c αs₀ τs₀)) α
      (.cons T c τs (T_d.fieldTypes c αs τs)))
    Refine D Δ Γ Ω out ∧ Env.SimInvariant D Δ Γ [] out := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hread : EnvRead Ω ⟨i, []⟩
      (.shrBorrow ℓ P_b α₀ (.adt T αs₀ τs₀) α (.adt T αs τs)) :=
    .base hlook (.base rfl rfl)
  have hs := Env.wellFormed_read_at hwf.bindingsWf hread
  have hal := hwf.allLive_of_envRead hread
  obtain ⟨hbelow, hprepared, hvalid⟩ :=
    hs.2.1.constructor_common_refinement_of_subtype hwf.declsWf hT hc hs.2.2.1
  let η := BC.Value.cons T c τs₀ (T_d.fieldTypes c αs₀ τs₀)
  let mid := Value.shrBorrow ℓ P_b α₀ η α (.adt T αs τs)
  let final := Value.shrBorrow ℓ P_b α₀ η α
    (.cons T c τs (T_d.fieldTypes c αs τs))
  have hηwf : η.WellFormed D Δ.toBC := (hbelow.wellFormed_iff hwf.declsWf).mpr hs.2.2.1
  have hcurrent : BC.SharedSubtype D Δ.toBC Γ η (.adt T αs τs) :=
    BC.SharedSubtype.trans hwf.declsWf hηwf hbelow hs.2.1
  have hmidwf : mid.WellFormed D Δ Γ ∅ :=
    ⟨hs.1, hcurrent, hηwf, hs.2.2.2⟩
  have hmidlive : mid.AllValidLifetimes Γ := ⟨hal.1, hvalid Γ hal.2.1, hal.2.2⟩
  have hmidmb : mid.MutBorrowLinked D Δ Γ Ω := by
    intro Q k β₀ β τ_p v_c hr
    obtain ⟨hp, heq⟩ := hr.shrBorrow_eq
    cases heq
  have hmidsb : mid.SharedBorrowLinked D Δ Γ Ω :=
    hwf.shared_borrow_constructor_link hinv.borrowDepAcyclic hT hread hselected
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have hcheck : CheckBinding D Δ Γ Ω i mid := by
    refine ⟨b, _, hget, hmidwf, hmidlive, hmidmb, hmidsb, ?_, ?_⟩
    · intro hAnon
      rw [Env.binder_of_findVarPos hfind hget] at hAnon
      cases hAnon
    · intro houter
      exact (Nat.not_le_of_gt (Env.lt_curFrame_length_of_findVarPos hfind) houter).elim
  have hwrite : EnvWrite Ω ⟨i, []⟩ mid (Ω.update i mid) :=
    .base hlook (.base rfl rfl) rfl
  have hstep : DirectRefine D Δ Γ Ω (Ω.update i mid) :=
    .initial hlook (.base rfl rfl) hbelow hcurrent (.base rfl rfl) hcheck hwrite
  have hfirst : Refine D Δ Γ Ω (Ω.update i mid) := .step hstep (.refl rfl)
  have hinv₁ := hfirst.preserves hinv
  have henv := hwrite.initialViews hlook
    (InitialViews.of_write (.base rfl rfl) hbelow (.base rfl rfl))
  have hfind₁ : (Ω.update i mid).findVarPos x = some i :=
    (henv.findVarPos_eq (Env.curFrame_bindings_length_update Ω i mid) x).trans hfind
  have hlook₁ : (Ω.update i mid).lookup i = some mid := Env.lookup_update_self hlook
  have hread₁ : EnvRead (Ω.update i mid) ⟨i, []⟩ mid := .base hlook₁ (.base rfl rfl)
  have hspine₁ : ∀ root, (Ω.update i mid).lookup i = some root →
      CurrentViewSpine Γ root [] mid := by
    intro root hroot
    exact Option.some.inj (hroot.symm.trans hlook₁)
  have hwrite₁ : EnvWrite (Ω.update i mid) ⟨i, []⟩ final
      ((Ω.update i mid).update i final) := .base hlook₁ (.base rfl rfl) rfl
  obtain ⟨hsecond, hinv₂⟩ :=
    hwrite₁.current_constructor_refines hinv₁ hfind₁ hread₁ hspine₁ hnonempty
      hprepared (.base rfl rfl rfl) hT hc (.base rfl rfl)
  have href : Refine D Δ Γ Ω ((Ω.update i mid).update i final) := .step hstep hsecond
  rw [Env.update_overwrite] at href hinv₂
  exact ⟨href, hinv₂⟩

private theorem bcSharedSubtype_mutLoan_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {c : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α σ) (.cons T c τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ.toBC Γ σ (.cons T c τs fields) :=
  ⟨h.mutLoan_cons_dead, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

/-- Normalize a shared constructor view without changing its constructor index.
    Cyclic redirection uses the existing zero-reach budget and acyclicity. -/
theorem PlaceEval.normalize_cons_aux {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {pre ρ : Path} {root : Value} {P : Projs} {k : Capa}
      {v : Value} {π : Path} {T : String} {c : Nat}
      {τs fields : List BC.Value},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    (k = .immut ∨ ∃ γ, k = .deref γ) →
    EnvRead Ω ρ root →
    PlaceEval Γ Ω pre root P k v π →
    SharedSubtypeVT D Δ Γ v (.cons T c τs fields) →
    Value.AllValidLifetimes Γ v →
    Env.ZeroReach Ω V v →
    ∃ (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (π_v : Path),
      PlaceEval Γ Ω pre root P k (.adt T c cons αs₀ τs₀ vs) π_v := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
    intro Γ Ω V pre ρ root P k v π T c τs fields
      hwf hacyc hVsub hVcard hcap hroot hpl hrel hal hzr
    generalize htarget : BC.Value.cons T c τs fields = target at hrel
    induction hrel generalizing pre ρ root P k π with
    | cons hv ht hlenτ hc hlen hfields ih =>
        subst hv
        cases htarget.trans ht
        exact ⟨_, _, _, _, π, hpl⟩
    | botEnter hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal
          (hzr.elem (Read.bot rfl rfl (.base rfl rfl)) rfl) htarget
    | shrLoanLeft hv h ih =>
        subst hv
        have hnotMut : k ≠ .mut := by
          rcases hcap with rfl | ⟨γ, rfl⟩
          · decide
          · simp
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2
          (hzr.elem (Read.shrLoan rfl rfl (.base rfl rfl)) rfl) htarget
    | deadMutBorrowSkip hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterDeadMutBorrow rfl hcap (.base rfl rfl))) hal.2.2.2
          (hzr.elem (Read.deadMutBorrow rfl rfl (.base rfl rfl)) rfl) htarget
    | deadShrBorrowSkip hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterDeadShrBorrow rfl hcap (.base rfl rfl))) hal.2.2
          (hzr.elem (Read.deadShrBorrow rfl rfl (.base rfl rfl)) rfl) htarget
    | virtualMutLoanSkip hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterVirtualMutLoan rfl hcap (.base rfl rfl))) hal.2.2.1
          (hzr.elem (Read.virtualMutLoan rfl rfl (.base rfl rfl)) rfl) htarget
    | fakeMutLoanSkip hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl))) hal.2
          (hzr.elem (Read.fakeMutLoan rfl rfl (.base rfl rfl)) rfl) htarget
    | mutLoan hv hle hmem hs =>
        subst hv
        have hn : ¬ BC.LftDead _ _ :=
          UsableSharedLifetime.not_dead ⟨_, hal.1, hle⟩
        rw [← htarget] at hs
        exact (hn (bcSharedSubtype_mutLoan_cons hs).1).elim
    | virtualMutLoan hv hle hmem hs =>
        subst hv
        have hn : ¬ BC.LftDead _ _ :=
          UsableSharedLifetime.not_dead ⟨_, hal.1, hle⟩
        rw [← htarget] at hs
        exact (hn (bcSharedSubtype_mutLoan_cons hs).1).elim
    | @cyclicMutLoan Γ v target vis ℓ α β_v τ_f τ_view τ_seq hv hmem hs =>
        subst v
        rw [← htarget] at hs
        have hsub := (bcSharedSubtype_mutLoan_cons hs).2
        have hloanId :
            (Value.cyclicMutLoan vis ℓ α τ_f τ_seq).toMutOrCyclicLoan = some ℓ := rfl
        obtain ⟨ρ_l, hread_l⟩ := hpl.outputEnvRead hroot
        obtain ⟨Α, hcmlWf⟩ := hwf.wellFormed_of_envRead hread_l
        obtain ⟨π_b, β_b, τ_bp, τ_bc, v_c, hborrow, hty⟩ :=
          hwf.cmlToCmb hread_l
        have hreadC := hborrow.append
          (Read.cyclicMutBorrow
            (v := Value.cyclicMutBorrow ℓ β_b τ_bp τ_bc v_c) rfl rfl (.base rfl rfl))
        have halC := hwf.allLive_read hreadC
        obtain ⟨Α_c, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
        have hviewC :=
          HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hcmlWf.2.1 hmem hty
        have hrelC := SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread_l.loanSet_subset
            (by simpa [Value.loanSet] using Value.toMutOrCyclicLoan_mem_loans hloanId)
        exact decrV _ (lt_of_lt_of_le
            (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
          hwf hacyc (Env.ZeroReach.insert_subset hVsub hread_l hloanId)
          (le_refl _) hcap hroot
          (hpl.then_empty (.cyclicMutLoan rfl hborrow (.base rfl rfl)))
          hrelC halC (Env.ZeroReach.jump hzr hborrow rfl hloanId)
    | lit =>
        clear decrV
        grind [BC.Literal.Val.toType]
    | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
    | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt
    | bot | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
        simp_all only [reduceCtorEq]

/-- Existing BC constructor access realizes the same concrete constructor
    under the source simulation's existing well-formedness and acyclicity. -/
theorem matchPlace_cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {π : BC.Path} {T : String} {c : Nat}
    {τs fields : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.cons T c τs fields) π) :
    ∃ (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (π_v : Path),
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨v, π_v, ρ', hpl, hrel, hread, hal⟩ := access_shared hwf hacyc hacc
  cases hpl with
  | @base i root hfind hlook hp =>
      have hroot : EnvRead Ω ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨cons, αs₀, τs₀, vs, π_v, hp⟩ :=
        hp.normalize_cons_aux Ω.loanSet.card hwf hacyc
          (Finset.empty_subset _) (by simp) (Or.inl rfl) hroot hrel hal Env.ZeroReach.empty
      exact ⟨cons, αs₀, τs₀, vs, π_v, .base hfind hlook hp⟩

theorem matchPlace_adt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {π : BC.Path} {T : String}
    {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d) :
    ∃ (c : Nat) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v := by
  obtain ⟨⟨hwf, -, -⟩, -, hacyc⟩ := hinv
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v, π_v, ρ', hpl, hrel, hread, hal⟩ := access_shared hwf hacyc hacc
  obtain ⟨c, cons, αs₀, τs₀, vs, π_v, hc, hpl, -⟩ :=
    Place.normalize_adt_aux Ω.loanSet.card (V := ∅) hwf hacyc
    (Finset.empty_subset _) (by simp) hT hpl
    hrel hal Env.ZeroReach.empty
  exact ⟨c, cons, αs₀, τs₀, vs, π_v, hc, hpl⟩

/-- Exact folded access supplies the selected constructor's shared view to
    any ADT-valued derivation of the same place. Agreement fixes its value,
    arguments, fields, and constructor index; no ordinary header transport
    or exact conversion is asserted. -/
theorem matchPlace_constructor_view {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {π : BC.Path} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {cons : Bool} {αs : List (Option Lifetime)}
    {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value} {vs : List Value} {π_v : Path}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v) :
    SharedSubtypeVT D Δ Γ (.adt T c cons αs₀ τs₀ vs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  obtain ⟨⟨hwf, -, -⟩, -, hacyc⟩ := hinv
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v, π₀, ρ', hpl₀, hrel, hread, hal⟩ := access_shared hwf hacyc hacc
  obtain ⟨c', cons', αs₀', τs₀', vs', π_v', hc', hpl', hshared⟩ :=
    Place.normalize_adt_aux Ω.loanSet.card (V := ∅) hwf hacyc
      (Finset.empty_subset _) (by simp) hT hpl₀ hrel hal Env.ZeroReach.empty
  obtain ⟨heq, -⟩ := hpl.adt_agree hwf.toWellFormed hpl'
  cases heq
  exact hshared

/-! ### The refined initial view of a shared borrow

`UpdateView-Deref-SharedBorrow` stores a new initial view `τ'₀`, subject to
`τ'₀ ⊑^& τ₀` and `τ'₀ ⊑^& τ'`. The construction below asks for those bounds
only at the one borrow actually reached. The rule has no recursive premise,
so at most one shared borrow is crossed. Preserving the environment invariant
additionally requires retaining an actual loan witness shared-typed by `τ'₀`;
the two type bounds alone do not establish that linkage. -/

/-- The result of the view-update construction: either the descent ends at a
    physical leaf and asks for exact conversion, or it stops at a shared borrow, reached
    at `Read v R (SB ℓ P_b α₀ τ₀ α? σ)`, whose current view BC accessed at `Q`
    and wrote `τ_n` into, giving `σ'` — and a refined initial view for *that*
    borrow completes the derivation. -/
private def UpdateViewOutcome (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : BC.LftSet) (Λ : Finset LoanId) (τ_p τ_n : BC.Value)
    (v : Value) (P : Projs) (τ' : BC.Value) : Prop :=
  (∃ (R : PathElems) (Α_w : BC.LftSet) (w : Value),
    WriteRead v R w ∧ Α_w = Value.alphaAt Α v R ∧
    w.WellFormed D Δ Γ Α_w ∧ w.AllValidLifetimes Γ ∧
    w.NoBareCyclicMutLoan ∧ w.toBC = τ_p ∧
    ¬ w.IsSharedLoan ∧ ¬ w.IsFakeMutLoan ∧
    (∀ Ω pre, ∃ π, PlaceEval Γ Ω pre v P .immut w π) ∧
    ∀ w', Subtype D Δ Γ Α_w Λ w w' → w'.toBC = τ_n →
      ∃ v', UpdateView D Δ Γ Α Λ v P τ_n v' ∧ v'.toBC = τ' ∧ Write v R w' v') ∨
  (∃ (R : PathElems) (ℓ : LoanId) (P_b : Projs) (α₀ : Lifetime)
     (τ₀ : BC.Value) (α : Option Lifetime) (σ σ' : BC.Value) (Q : Projs)
     (Pi_b : BC.PathElems),
    WriteRead v R (.shrBorrow ℓ P_b α₀ τ₀ α σ) ∧
    CurrentViewSpine Γ v R (.shrBorrow ℓ P_b α₀ τ₀ α σ) ∧ α ≠ none ∧
    BC.Access Γ σ Q .immut τ_p Pi_b ∧
    BC.Write σ Pi_b τ_n σ' ∧
    (∀ Ω pre w π, PlaceEval Γ Ω (pre ++ R)
      (.shrBorrow ℓ P_b α₀ τ₀ α σ) (.deref :: Q) .immut w π →
      PlaceEval Γ Ω pre v P .immut w π) ∧
    ∀ τ'₀ : BC.Value,
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ σ' →
      ∃ v', UpdateView D Δ Γ Α Λ v P τ_n v' ∧ v'.toBC = τ' ∧
        Write v R (.shrBorrow ℓ P_b α₀ τ'₀ α σ') v')

/-- Wrap an outcome obtained at a child `w`, reached from `v` through the path
    element `e`, into an outcome at `v`: the completed derivation is rebuilt by
    `f`, and a pending borrow keeps its data with `e` prefixed to its read path
    and `f` composed into its continuation. -/
private theorem UpdateViewOutcome.map {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α Α' : BC.LftSet} {Λ : Finset LoanId}
    {τ_p τ_n : BC.Value} {v w : Value} {P P' : Projs}
    {τ' τ'' : BC.Value} (e : PathElem)
    (hstep : ∀ {R : PathElems} {r : Value}, WriteRead w R r → WriteRead v (e :: R) r)
    (hspine : ∀ {R : PathElems} {r : Value},
      CurrentViewSpine Γ w R r → CurrentViewSpine Γ v (e :: R) r)
    (hplace : ∀ {Ω pre r π}, PlaceEval Γ Ω (pre ++ [e]) w P' .immut r π →
      PlaceEval Γ Ω pre v P .immut r π)
    (hindex : ∀ R, Value.alphaAt Α v (e :: R) = Value.alphaAt Α' w R)
    (f : ∀ w' : Value, UpdateView D Δ Γ Α' Λ w P' τ_n w' → w'.toBC = τ'' →
      ∃ v', UpdateView D Δ Γ Α Λ v P τ_n v' ∧ v'.toBC = τ' ∧
        ∀ {R a}, Write w R a w' → Write v (e :: R) a v')
    (h : UpdateViewOutcome D Δ Γ Α' Λ τ_p τ_n w P' τ'') :
    UpdateViewOutcome D Δ Γ Α Λ τ_p τ_n v P τ' := by
  rcases h with ⟨R, Α_w, u, hr, hΑ, hwf, hal, hcyc, hto, hnsl, hnfml, hp, hcont⟩ |
    ⟨R, ℓ, P_b, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hread, hcurrent, hnonempty, haccb, hwrb, hlift, hcont⟩
  · refine Or.inl ⟨e :: R, Α_w, u, hstep hr, hΑ.trans (hindex R).symm,
      hwf, hal, hcyc, hto,
      hnsl, hnfml, ?_, ?_⟩
    · intro Ω pre
      obtain ⟨π, heval⟩ := hp Ω (pre ++ [e])
      exact ⟨π, hplace heval⟩
    · intro u' hsub hto'
      obtain ⟨w', huv, htow, hwrite⟩ := hcont u' hsub hto'
      obtain ⟨v', huv', htov, hmap⟩ := f w' huv htow
      exact ⟨v', huv', htov, hmap hwrite⟩
  · refine Or.inr ⟨e :: R, ℓ, P_b, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hstep hread, hspine hcurrent, hnonempty, haccb, hwrb, ?_, ?_⟩
    · intro Ω pre u π hp
      apply hplace
      apply hlift Ω (pre ++ [e]) u π
      have heq : ((pre ++ [e]) ++ R : Path) = pre ++ (e :: R) := by
        change Path.mk pre.pos ((pre.projs ++ [e]) ++ R) =
          Path.mk pre.pos (pre.projs ++ (e :: R))
        simp only [List.append_assoc, List.singleton_append]
      rw [heq]
      exact hp
    · intro τ'₀ h₁ h₂
      obtain ⟨w', huv, htow, hwrite⟩ := hcont τ'₀ h₁ h₂
      obtain ⟨v', huv', htov, hmap⟩ := f w' huv htow
      exact ⟨v', huv', htov, hmap hwrite⟩

/-- **`UpdateView` mirrors BC's `immut` access, step for step.**

    The descent used by `refinePlace_sim`: given the LLBC^α value `v`
    whose BC image `τ` is the one BC accessed and wrote into, `UpdateView`
    rebuilds `v` so that its image is exactly what BC's `Write` left.

    The induction is on the *size of the value*, not on the BC derivation: a
    hidden shared loan is invisible to BC, so `UpdateView-Enter-SharedLoan` has
    to peel it while BC stays on the same `Access` step. Every other step
    consumes one `Access` rule and one strictly smaller value.

    Three of BC's shapes have LLBC^α sources `UpdateView` has no rule for, and
    each is refuted rather than matched:

    * a *hidden mutable* loan (`Value.HiddenMutLoan.absurd`) — its current
      lifetime is dead by `Value.WellFormed` and live by
      `Value.AllValidLifetimes`;
    * a *cyclic* mutable loan, visible or hidden
      (`Value.NoBareCyclicMutLoan`) — WF-CYCLE puts it behind the `cycle` step
      of its partner borrow, which BC cannot cross;
    * a dead mutable borrow, a dead shared borrow and a cyclic mutable borrow —
      all three have lifetime `∅` (`…_lifetime_eq_none`, and deadness against
      validity for the cyclic one), while `PlaceProj-Deref-MutableBorrow` and
      `PlaceProj-Deref-SharedBorrow` both demand a `some` lifetime.

    Exact folded ADT access rules out stopping on visible loan wrappers.
    The physical continuation asks for exact conversion only at its leaf;
    the shared-borrow continuation uses the independently supplied type. -/
private theorem updateView_of_access {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Value} :
    ∀ (n : Nat) {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
      {τ τ' τ_n : BC.Value} {P : Projs} {Pi : BC.PathElems},
    sizeOf v ≤ n →
    D.WellFormed →
    v.WellFormed D Δ Γ Α →
    v.AllValidLifetimes Γ →
    v.NoBareCyclicMutLoan →
    v.toBC = τ →
    BC.Access Γ τ P .immut (.adt T αs τs) Pi →
    BC.Write τ Pi τ_n τ' →
    UpdateViewOutcome D Δ Γ Α Λ (.adt T αs τs) τ_n v P τ' := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro Α Λ v τ τ' τ_n P Pi hsize hD hwf hal hcyc hto hacc hwr
  have hnotHM : ∀ {σ : BC.Value}, ¬ v.HiddenMutLoan σ :=
    fun h => (h.absurd hwf hal).elim
  have hnotHC : ∀ {σ : BC.Value}, ¬ v.HiddenCyclicMutLoan σ := by
    rintro σ ⟨ℓ, α, τ_f, τ_seq, rfl, -⟩
    exact hcyc.ne_cyclicMutLoan
  have peel : ∀ {ℓ : LoanId} {α : Option Lifetime} {w : Value},
      v = .shrLoan false ℓ α w → w.toBC = τ →
      UpdateViewOutcome D Δ Γ Α Λ (.adt T αs τs) τ_n v P τ' := by
    rintro ℓ α w rfl htw
    refine UpdateViewOutcome.map .loan (fun hr => WriteRead.shrLoan rfl rfl hr)
      (fun hs => hs)
      (fun hp => .enterSharedLoan rfl (by simp) hp)
      (fun R => rfl)
      (fun w' huv htow => ⟨.shrLoan false ℓ α w', .enterShrLoan rfl huv rfl,
        by simpa only [Value.toBC] using htow, fun hwr => .shrLoan rfl rfl rfl hwr⟩) ?_
    exact ih (sizeOf w)
      (by simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
      le_rfl hD hwf.2 hal.2
      (hcyc.child (e := .loan) (by simp) fun hr => Read.shrLoan rfl rfl hr)
      htw hacc hwr
  cases hacc with
  | base hP hτp hPi =>
      subst hP; subst hτp; subst hPi
      have hτ' : τ' = τ_n := bcWrite_nil_inv hwr
      subst hτ'
      rcases value_loan_cases v with
        ⟨vis, ℓ, α, w, rfl⟩ | ⟨α, w, rfl⟩ | ⟨hnsl, hnfml⟩
      · cases vis with
        | false => exact peel rfl (toBC_shrLoan_hidden_inv hto)
        | true =>
            obtain ⟨σ, htw, heq⟩ := toBC_shrLoan_visible_inv hto
            cases heq
      · obtain ⟨σ, htw, heq⟩ := toBC_fakeMutLoan_inv hto
        cases heq
      · exact Or.inl ⟨[], Α, v, .base rfl rfl, rfl, hwf, hal, hcyc, hto,
          hnsl, hnfml, fun Ω pre => ⟨pre, .base rfl rfl⟩,
          fun w hsub hto_n =>
            ⟨w, .base rfl hnsl hnfml hsub hto_n, hto_n, .base rfl rfl⟩⟩
  | derefBox hv hps hps' hinner =>
      subst hv; subst hps; subst hps'
      obtain ⟨σ', rfl, hwr'⟩ := bcWrite_box_inv hwr
      rcases toBC_box_inv hto with
        ⟨w, rfl, htw⟩ | hhm | hhc | ⟨ℓ, α, w, rfl, htw⟩
      · refine UpdateViewOutcome.map (τ'' := σ') .deref
          (fun hr => WriteRead.derefBox rfl rfl hr)
          (fun hs => hs)
          (fun hp => .derefBox rfl rfl hp)
          (fun R => rfl)
          (fun w' huv htow =>
            ⟨.box w', .derefBox rfl rfl huv rfl, by simp only [Value.toBC, htow],
              fun hwr => .derefBox rfl rfl rfl hwr⟩) ?_
        exact ih (sizeOf w)
          (by simp only [Value.box.sizeOf_spec] at hsize; omega)
          le_rfl hD hwf hal
          (hcyc.child (e := .deref) (by simp) fun hr =>
            Read.derefBox rfl rfl hr)
          htw hinner hwr'
      · exact absurd hhm hnotHM
      · exact absurd hhc hnotHC
      · exact peel rfl htw
  | derefMutBorrow hv hps hps' _ hinner =>
      subst hv; subst hps; subst hps'
      obtain ⟨σ', rfl, hwr'⟩ := bcWrite_mutBorrow_inv hwr
      rcases toBC_mutBorrow_inv hto with
        ⟨ℓ, α₀, v_cur, rfl, htw⟩ | ⟨v_inner, rfl⟩ | ⟨ℓ, v_c, rfl⟩ |
        hhm | hhc | ⟨ℓ, α, w, rfl, htw⟩
      · refine UpdateViewOutcome.map (τ'' := σ') .deref
          (fun hr => WriteRead.derefMutBorrow rfl rfl hr)
          (fun hs => hs)
          (fun hp => .derefMutBorrow rfl rfl (Or.inr (Or.inl rfl)) hp)
          (fun R => rfl)
          (fun w' huv htow => ⟨.mutBorrow ℓ α₀ _ _ w',
            .derefMutBorrow rfl rfl huv rfl, by simp only [Value.toBC, htow],
            fun hwr => .derefMutBorrow rfl rfl rfl hwr⟩) ?_
        exact ih (sizeOf v_cur)
          (by simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega)
          le_rfl hD hwf.2.2.1 hal.2.2.2
          (hcyc.child (e := .deref) (by simp) fun hr =>
            Read.derefMutBorrow rfl rfl hr)
          htw hinner hwr'
      · exact absurd (Value.WellFormed.deadMutBorrow_lifetime_eq_none hwf hal)
          (by simp)
      · exact absurd hal.1 hwf.2.1.not_live
      · exact absurd hhm hnotHM
      · exact absurd hhc hnotHC
      · exact peel rfl htw
  | derefSharedBorrow hv hps hps' _ hinner =>
      subst hv; subst hps; subst hps'
      obtain ⟨σ', rfl, hwr'⟩ := bcWrite_shrBorrow_inv hwr
      rcases toBC_shrBorrow_inv hto with
        ⟨ℓ, P_b, α₀, τ₀, rfl⟩ | ⟨v_inner, rfl⟩ | hhm | hhc | ⟨ℓ, α, w, rfl, htw⟩
      · /- The one rule with content, and the leaf of the construction: BC
           stays inside the borrow and rewrites the view it stores, so LLBC^α
           refines *both* stored views. The refined initial view is handed back
           to the caller together with this borrow's data. -/
        exact Or.inr ⟨[], ℓ, P_b, α₀, τ₀, _, _, σ', _, _,
          WriteRead.base rfl rfl, rfl, by simp, hinner, hwr',
          (by
            intro Ω pre w π hp
            have heq : (pre ++ ([] : PathElems) : Path) = pre := by
              cases pre with
              | mk pos projs =>
                  change Path.mk pos (projs ++ []) = Path.mk pos projs
                  rw [List.append_nil]
            rwa [heq] at hp),
          fun τ'₀ hss₀ hss' => ⟨.shrBorrow ℓ P_b α₀ τ'₀ _ σ',
            .derefShrBorrow rfl rfl (by simp) hinner hwr' hss₀ hss' rfl,
            by simp only [Value.toBC], .base rfl rfl⟩⟩
      · exact absurd (Value.WellFormed.deadShrBorrow_lifetime_eq_none hwf hal)
          (by simp)
      · exact absurd hhm hnotHM
      · exact absurd hhc hnotHC
      · exact peel rfl htw
  | enterMutableLoan hv hdead hps hps' hinner =>
      subst hv; subst hps; subst hps'
      obtain ⟨σ', rfl, hwr'⟩ := bcWrite_mutLoan_inv hwr
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α₀, α', τ_f, τ_seq, rfl, rfl, hlatest⟩ |
        ⟨ℓ, α', τ_f, τ_seq, rfl, rfl, hlatest⟩ |
        ⟨α₀, α', v_inner, τ_f, τ_seq, rfl, rfl, hlatest⟩ |
        ⟨w, rfl, htw⟩ | hhm | hhc | ⟨ℓ, α, w, rfl, htw⟩
      · exact absurd hal.2.1 hdead.not_live
      · exact hcyc.ne_cyclicMutLoan.elim
      · exact absurd hal.2.1 hdead.not_live
      · refine UpdateViewOutcome.map (τ'' := σ') .loan
          (fun hr => WriteRead.fakeMutLoan rfl rfl hr)
          (fun hs => ⟨hdead, hs⟩)
          (fun hp => .enterFakeMutLoan rfl hp)
          (fun R => rfl)
          (fun w' huv htow => ⟨.fakeMutLoan _ w',
            .enterFakeMutLoan rfl hdead huv rfl, by simp only [Value.toBC, htow],
            fun hwr => .fakeMutLoan rfl rfl rfl hwr⟩) ?_
        exact ih (sizeOf w)
          (by simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
          le_rfl hD hwf hal.2
          (hcyc.child (e := .loan) (by simp) fun hr =>
            Read.fakeMutLoan rfl rfl hr)
          htw hinner hwr'
      · exact absurd hhm hnotHM
      · exact absurd hhc hnotHC
      · exact peel rfl htw
  | enterSharedLoan hv _ hps hps' hinner =>
      subst hv; subst hps; subst hps'
      obtain ⟨σ', rfl, hwr'⟩ := bcWrite_shrLoan_inv hwr
      rcases toBC_shrLoan_inv hto with
        ⟨ℓ, w, rfl, htw⟩ | hhm | hhc | ⟨ℓ, α, w, rfl, htw⟩
      · refine UpdateViewOutcome.map (τ'' := σ') .loan
          (fun hr => WriteRead.shrLoan rfl rfl hr)
          (fun hs => hs)
          (fun hp => .enterSharedLoan rfl (by simp) hp)
          (fun R => rfl)
          (fun w' huv htow => ⟨.shrLoan true ℓ _ w',
            .enterShrLoan rfl huv rfl, by simp only [Value.toBC, htow],
            fun hwr => .shrLoan rfl rfl rfl hwr⟩) ?_
        exact ih (sizeOf w)
          (by simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
          le_rfl hD hwf.2 hal.2
          (hcyc.child (e := .loan) (by simp) fun hr =>
            Read.shrLoan rfl rfl hr)
          htw hinner hwr'
      · exact absurd hhm hnotHM
      · exact absurd hhc hnotHC
      · exact peel rfl htw
  | fieldTuple hv hlookup hps hps' hinner =>
      rename_i σ_i τs_bc i P_i Pi_i
      subst hv; subst hps; subst hps'
      obtain ⟨σ, σ', hlk, rfl, hwr'⟩ := bcWrite_tuple_inv hwr
      have hσ : σ_i = σ := Option.some.inj (hlookup.symm.trans hlk)
      subst hσ
      rcases toBC_tuple_inv hto with
        ⟨vs, rfl, hlen, hcomp⟩ | hhm | hhc | ⟨ℓ, α, w, rfl, htw⟩
      · obtain ⟨hi', -⟩ := List.getElem?_eq_some_iff.mp hlk
        have hi : i < vs.length := by omega
        have hσv : τs_bc[i] = σ_i :=
          Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hlk)
        have hout := ih (Λ := Λ) (sizeOf (vs[i]'hi))
          (by
            simp only [Value.tuple.sizeOf_spec] at hsize
            have := sizeOf_getElem_lt hi
            omega)
          le_rfl hD (Values.WellFormed.get hwf i hi)
          (Values.AllValidLifetimes.get hal i hi)
          (hcyc.child (e := .field i) (by simp) fun hr =>
            Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr)
          (hσv ▸ hcomp i hi hi') hinner hwr'
        refine UpdateViewOutcome.map (.field i)
          (fun hr => WriteRead.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr)
          (fun hs => ⟨hi, hs⟩)
          (fun hp => .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hp)
          (fun R => by simp only [Value.alphaAt, List.getElem?_eq_getElem hi])
          (fun w' huv htow => ⟨.tuple (vs.set i w'),
            .fieldTuple rfl rfl (List.getElem?_eq_getElem hi) huv rfl,
            (by
              simp only [Value.toBC]
              apply congrArg BC.Value.tuple
              apply Values.toBC_map_eq (by simp [hlen])
              intro k hk
              have hklen : k < vs.length := by simpa using hk
              by_cases hki : k = i
              · subst hki
                simpa [List.getElem_set_self] using htow
              · simpa [List.getElem_set, Ne.symm hki] using
                  hcomp k hklen (by omega)),
            fun hwr => .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl rfl hwr⟩) hout
      · exact absurd hhm hnotHM
      · exact absurd hhc hnotHC
      · exact peel rfl htw
  | fieldCons hv hlookup hps hps' hinner =>
      rename_i υ_f T_c n_c τs_c υs f P_i Pi_i
      subst hv; subst hps; subst hps'
      obtain ⟨σ, σ', hlk, rfl, hwr'⟩ := bcWrite_cons_inv hwr
      have hσ : υ_f = σ := Option.some.inj (hlookup.symm.trans hlk)
      subst hσ
      rcases toBC_cons_inv hto with
        ⟨αs_c, vs, rfl, hlen, hcomp⟩ | hhm | hhc | ⟨ℓ, α, w, rfl, htw⟩
      · have hnone : αs_c = none := by
          obtain ⟨Td, hd, hshape, _⟩ := hwf.1
          exact hshape.mp rfl
        subst αs_c
        obtain ⟨hf', -⟩ := List.getElem?_eq_some_iff.mp hlk
        have hf : f < vs.length := by omega
        have hσv : υs[f] = υ_f :=
          Option.some.inj ((List.getElem?_eq_getElem hf').symm.trans hlk)
        have hout := ih (Λ := Λ) (sizeOf (vs[f]'hf))
          (by
            simp only [Value.adt.sizeOf_spec] at hsize
            have := sizeOf_getElem_lt hf
            omega)
          le_rfl hD (Values.WellFormed.get hwf.2.1 f hf)
          (Values.AllValidLifetimes.get hal f hf)
          (hcyc.child (e := .field f) (by simp) fun hr =>
            Read.fieldAdt rfl (List.getElem?_eq_getElem hf) rfl hr)
          (hσv ▸ hcomp f hf hf') hinner hwr'
        refine UpdateViewOutcome.map (.field f)
          (fun hr => WriteRead.fieldAdt rfl (List.getElem?_eq_getElem hf) rfl hr)
          (fun hs => ⟨hf, hs⟩)
          (fun hp => .fieldAdt rfl (List.getElem?_eq_getElem hf) rfl hp)
          (fun R => by simp only [Value.alphaAt, List.getElem?_eq_getElem hf])
          (fun w' huv htow =>
            ⟨.adt T_c n_c true none τs_c (vs.set f w'),
              .fieldAdt rfl rfl (List.getElem?_eq_getElem hf) huv rfl,
              (by
                simp only [Value.toBC]
                apply congrArg (BC.Value.cons T_c n_c τs_c)
                apply Values.toBC_map_eq (by simp [hlen])
                intro k hk
                have hklen : k < vs.length := by simpa using hk
                by_cases hkf : k = f
                · subst hkf
                  simpa [List.getElem_set_self] using htow
                · simpa [List.getElem_set, Ne.symm hkf] using
                    hcomp k hklen (by omega)),
              fun hwr => .fieldAdt rfl (List.getElem?_eq_getElem hf) rfl rfl hwr⟩) hout
      · exact absurd hhm hnotHM
      · exact absurd hhc hnotHC
      · exact peel rfl htw

/-- WF-CYCLE at a binding is exactly the fragment the view-update descent
    needs: a cyclic mutable loan reached without a `cycle` step would have its
    partner borrow's `cycle` step as a path prefix. -/
private theorem noBareCyclicMutLoan_of_closedCycles {Ω : Env} {i : Nat}
    {v : Value} (h : Env.ClosedCycles Ω) (hlook : Ω.lookup i = some v) :
    v.NoBareCyclicMutLoan := by
  intro Q vis ℓ α τ_f τs hread
  obtain ⟨π_b, β, τ_p, τ_c, v_c, -, -, hprojs⟩ :=
    h (EnvRead.base (π := ⟨i, Q⟩) hlook hread)
  exact hprojs.subset (by simp)

/-- The specific shared borrow reached by an update descent, together with
    the continuation that writes a chosen initial view at that same node.
    Invariant preservation additionally requires actual linkage of that view. -/
def SharedViewUpdatePlaceOutcome (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (p : BC.Place) (τ_p τ_n : BC.Value) (Ω_c : BC.Env) : Prop :=
  ∃ (π_b : Path) (ℓ : LoanId) (P_b : Projs) (α₀ : Lifetime)
      (τ₀ : BC.Value) (α : Option Lifetime) (σ σ' : BC.Value) (Q : Projs)
      (Pi_b : BC.PathElems),
    EnvRead Ω π_b (.shrBorrow ℓ P_b α₀ τ₀ α σ) ∧
    Ω.findVarPos p.var = some π_b.pos ∧
    (∀ root, Ω.lookup π_b.pos = some root →
      WriteRead root π_b.projs (.shrBorrow ℓ P_b α₀ τ₀ α σ)) ∧
    (∀ root, Ω.lookup π_b.pos = some root →
      CurrentViewSpine Γ root π_b.projs (.shrBorrow ℓ P_b α₀ τ₀ α σ)) ∧
    α ≠ none ∧
    BC.Access Γ σ Q .immut τ_p Pi_b ∧
    BC.Write σ Pi_b τ_n σ' ∧
    (∀ w π, PlaceEval Γ Ω π_b (.shrBorrow ℓ P_b α₀ τ₀ α σ)
      (.deref :: Q) .immut w π → Place Γ Ω p .immut w π) ∧
    ∀ τ'₀,
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ σ' →
      ∃ Ω_l, UpdateViewPlace D Δ Γ Ω p τ_n Ω_l ∧ Ω_l.toBC = Ω_c ∧
        EnvWrite Ω π_b (.shrBorrow ℓ P_b α₀ τ'₀ α σ') Ω_l

/-- The descent records either a physical leaf at its actual enclosing index,
    or a shared leaf. Both continuations identify the exact environment write,
    so later preservation proofs can retain the chosen leaf's properties. -/
def UpdateViewPlaceOutcome (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (p : BC.Place) (τ_p τ_n : BC.Value) (Ω_c : BC.Env) : Prop :=
  (∃ (π_w : Path) (Α_w : BC.LftSet) (w : Value),
    EnvRead Ω π_w w ∧
    Ω.findVarPos p.var = some π_w.pos ∧
    (∀ root, Ω.lookup π_w.pos = some root → WriteRead root π_w.projs w) ∧
    Α_w = Ω.alphaAt π_w ∧
    w.WellFormed D Δ Γ Α_w ∧ w.AllValidLifetimes Γ ∧
    w.NoBareCyclicMutLoan ∧ w.toBC = τ_p ∧
    ¬ w.IsSharedLoan ∧ ¬ w.IsFakeMutLoan ∧
    (∃ π, Place Γ Ω p .immut w π) ∧
    ∀ w', Subtype D Δ Γ Α_w Ω.loanSet w w' → w'.toBC = τ_n →
      ∃ Ω_l, UpdateViewPlace D Δ Γ Ω p τ_n Ω_l ∧ Ω_l.toBC = Ω_c ∧
        EnvWrite Ω π_w w' Ω_l) ∨
  SharedViewUpdatePlaceOutcome D Δ Γ Ω p τ_p τ_n Ω_c

/-- Lift the value descent to the containing binding, preserving exact
    conversion without requiring a physical conversion at a shared leaf. -/
theorem updateViewPlace_of_access {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    {τ_n : BC.Value}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hwr : BC.EnvWrite Ω.toBC π τ_n Ω_c) :
    UpdateViewPlaceOutcome D Δ Γ Ω p (.adt T αs τs) τ_n Ω_c := by
  have hwfE : Env.WellFormedAndLive D Δ Γ Ω := by
    have h := hinv.core.wellFormedAndLive
    rwa [Env.consAnonList_nil] at h
  have hccE : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  cases hacc with
  | @base i_r σ Pi_r hfind_r hlook_r hacc_inner hpath =>
      subst hpath
      obtain ⟨i_l, v_b, hfind_l, hlook_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind_r hlook_r
      cases hwr with
      | @base old_r out_r hlook_wr hwrite_r hΩc =>
          have hσ : σ = old_r := Option.some.inj (hlook_r.symm.trans hlook_wr)
          subst hσ
          obtain ⟨b_l, hmem_l⟩ := Env.mem_bindings_of_lookup hlook_l
          have hwf_b : v_b.WellFormed D Δ Γ ∅ :=
            hwfE.bindingsWf (b_l, v_b) hmem_l
          have hal_b : v_b.AllValidLifetimes Γ := hwfE.allLive (b_l, v_b) hmem_l
          have hout := (show UpdateViewOutcome D Δ Γ ∅ Ω.loanSet
              (.adt T αs τs) τ_n v_b p.elems out_r from
            updateView_of_access (sizeOf v_b) le_rfl hD hwf_b hal_b
              (noBareCyclicMutLoan_of_closedCycles hccE hlook_l)
              hto_eq hacc_inner hwrite_r)
          have finish : ∀ {R w}, (∃ v_new,
              UpdateView D Δ Γ ∅ Ω.loanSet v_b p.elems τ_n v_new ∧
                v_new.toBC = out_r ∧ Write v_b R w v_new) →
              ∃ Ω_l, UpdateViewPlace D Δ Γ Ω p τ_n Ω_l ∧ Ω_l.toBC = Ω_c ∧
                EnvWrite Ω ⟨i_l, R⟩ w Ω_l := by
            rintro R w ⟨v_new, huv, hto_new, hwrite⟩
            have hupd : UpdateViewPlace D Δ Γ Ω p τ_n (Ω.update i_l v_new) :=
            .place hfind_l hlook_l huv
              (EnvWrite.base hlook_l (Write.base rfl rfl) rfl)
            refine ⟨Ω.update i_l v_new, hupd, ?_, .base hlook_l hwrite rfl⟩
            subst hΩc
            obtain ⟨b_r, hget_r, hbrval⟩ := Option.map_eq_some_iff.mp hlook_wr
            obtain ⟨x_r, old_r'⟩ := b_r
            obtain ⟨b_lp, hget_l, hbval⟩ := Option.map_eq_some_iff.mp hlook_l
            subst hbval
            subst hbrval
            have hx : x_r = p.var := by
              rw [BC.Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind_r
              obtain ⟨hlt, hp, -⟩ := hfind_r
              have hget : Ω.toBC.bindings[i_r] = (x_r, old_r') :=
                Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget_r)
              rw [hget] at hp
              simpa using hp
            subst hx
            have hlt_l : i_l < Ω.curFrame.bindings.length := by
              have hf := hfind_l
              rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hf
              exact hf.1
            have hget_lc : Ω.curFrame.bindings[i_l]? = some b_lp := by
              rw [Env.curFrame_bindings_getElem? hlt_l]
              exact hget_l
            have hupdb := bindingsToBC_update hto_new
              hfind_l hget_lc hfind_r hget_r
            have hget_r' :
                (bindingsToBC Ω.curFrame.bindings)[i_r]? =
                  some (p.var, old_r') := hget_r
            unfold Env.toBC BC.Env.update
            rw [Env.curFrame_bindings_update Ω i_l v_new hget_lc]
            simp only [hget_r']
            exact congrArg BC.Env.mk hupdb
          rcases hout with
            ⟨R, Α_w, w, hr, hΑ, hwf, hal, hcyc, hto, hnsl, hnfml, hp, hdone⟩ |
            ⟨R, ℓ, P_b, α₀, τ₀, α, σ_b, σ_b', Q, Pi_b,
              hread_b, hspine_b, hnonempty_b, hacc_b, hwr_b, hlift, hcont⟩
          · obtain ⟨π_w, hp_w⟩ := hp Ω ⟨i_l, []⟩
            refine Or.inl ⟨⟨i_l, R⟩, Α_w, w, .base hlook_l hr.toRead,
              hfind_l, ?_,
              by simpa only [Env.alphaAt, hlook_l] using hΑ,
              hwf, hal, hcyc, hto, hnsl, hnfml,
              ⟨π_w, .base hfind_l hlook_l hp_w⟩,
              fun w' hsub hto => finish (hdone w' hsub hto)⟩
            intro root hlook
            have heq := Option.some.inj (hlook_l.symm.trans hlook)
            subst root
            exact hr
          · refine Or.inr ⟨⟨i_l, R⟩, ℓ, P_b, α₀, τ₀, α, σ_b, σ_b', Q,
              Pi_b, EnvRead.base hlook_l hread_b.toRead, hfind_l, ?_, ?_,
              hnonempty_b, hacc_b, hwr_b,
              (fun w π hp => .base hfind_l hlook_l (hlift Ω ⟨i_l, []⟩ w π hp)),
              fun τ'₀ hss₀ hss' => finish (hcont τ'₀ hss₀ hss')⟩
            · intro root hlook
              have heq := Option.some.inj (hlook_l.symm.trans hlook)
              subst root
              exact hread_b
            · intro root hlook
              have heq := Option.some.inj (hlook_l.symm.trans hlook)
              subst root
              exact hspine_b

/-- A completed physical construction, retaining the local retargeting
    properties and the precise write that installs that same witness.
    This is not a claim that arbitrary allowed updates preserve invariants. -/
def PhysicalViewUpdatePlaceResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (p : BC.Place) (v : Value) (τ_p τ_n : BC.Value) (Ω_c : BC.Env) : Prop :=
  ∃ (π_w : Path) (w : Value) (Ω_l : Env),
    EnvRead Ω π_w v ∧
    Ω.findVarPos p.var = some π_w.pos ∧
    (∀ root, Ω.lookup π_w.pos = some root → WriteRead root π_w.projs v) ∧
    v.WellFormed D Δ Γ (Ω.alphaAt π_w) ∧ v.toBC = τ_p ∧
    Subtype D Δ Γ (Ω.alphaAt π_w) Ω.loanSet v w ∧ w.toBC = τ_n ∧
    w.AllValidLifetimes Γ ∧ w.WellFormed D Δ Γ (Ω.alphaAt π_w) ∧
    w.MutLoanLinked D Δ Γ ∧ w.MutBorrowLinked D Δ Γ Ω ∧
    w.SharedBorrowLinked D Δ Γ Ω ∧
    UpdateViewPlace D Δ Γ Ω p τ_n Ω_l ∧ EnvWrite Ω π_w w Ω_l ∧ Ω_l.toBC = Ω_c

/-- Discharge the physical branch of exact-ADT update construction. ADT
    agreement identifies its actual leaf with the selected endpoint, including
    its constructor and header. Its ordinary retargeting is performed at the
    recorded enclosing index and retained with the concrete write. The only
    alternative is a refinement request at the particular shared borrow reached
    by this same place, with an evaluation lift back to the original place. -/
theorem updateViewPlace_construction {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    PhysicalViewUpdatePlaceResult D Δ Γ Ω p
      (.adt T c cons αs₀ τs₀ vs) (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c ∨
    SharedViewUpdatePlaceOutcome D Δ Γ Ω p (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  rcases updateViewPlace_of_access hD hinv hacc hwr with
    ⟨π_w, Α_w, w, hr, hfind, hphysical, hΑ, hwf, hal, hcyc, hto, hnsl, hnfml,
      ⟨π', hp⟩, hcont⟩ |
    hshared
  · subst Α_w
    apply Value.toBC_cases hto
    case adt =>
        intros
        rename_i hv hτ
        cases hτ
        subst w
        obtain ⟨heq, -⟩ := hp.adt_agree hΩ.toWellFormed hpl
        cases heq
        have hsome : ∃ as, αs₀ = some as := by
          cases αs₀ with
          | none =>
              obtain ⟨_, _, hshape, _⟩ := hwf.1
              cases hshape.mpr rfl
          | some as => exact ⟨as, rfl⟩
        obtain ⟨as, rfl⟩ := hsome
        obtain ⟨w', hsub, hto, hal', hwf', hml, hmb, hsb⟩ :=
          Value.retargetFoldedAdt hD hΩ hT hr hwf
        obtain ⟨Ω_l, hupd, hbc, hwrite⟩ := hcont w' hsub hto
        exact Or.inl ⟨π_w, w', Ω_l, hr, hfind, hphysical, hwf, by simp only [Value.toBC, Option.getD_some],
          hsub, hto, hal', hwf', hml, hmb, hsb, hupd, hwrite, hbc⟩
    case mutLoanHidden =>
        intros
        rename_i hv hτ
        have hh : w.HiddenMutLoan (.adt T αs τs) := ⟨_, _, _, _, _, hv, hτ.symm⟩
        exact (hh.absurd hwf hal).elim
    case cyclicMutLoanHidden =>
        intros
        rename_i hv hτ
        subst w
        exact hcyc.ne_cyclicMutLoan.elim
    case shrLoanHidden =>
        intros
        rename_i hv hinner hτ
        subst w
        exact (hnsl (by simp [Value.IsSharedLoan])).elim
    case lit =>
        intros
        rename_i hv hτ
        simp [BC.Literal.Val.toType] at hτ
    case tuple =>
        intros
        rename_i hv hτ hlen hfields
        cases hτ
    case var | box | mutLoanVisible | cyclicMutLoanVisible | mutBorrow
        | deadMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
        | shrLoanVisible | shrBorrow | deadShrBorrow | cons | bot =>
        intros
        rename_i hτ
        cases hτ
  · exact Or.inr hshared

/-- A completed physical branch is a checked refinement preserving the full
    invariant and counted acyclicity. The legacy update witness is retained. -/
theorem PhysicalViewUpdatePlaceResult.refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l,
      UpdateViewPlace D Δ Γ Ω p (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_l ∧
      Refine D Δ Γ Ω Ω_l ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.toBC = Ω_c := by
  obtain ⟨π_w, w, Ω_l, hr, hfind, hphysical, hwf, hto, hsub, htow,
    halw, hwfw, hml, hmb, hsb, huv, hwrite, hbc⟩ := h
  have hwfBC := hwfw.toBC
  rw [htow] at hwfBC
  obtain ⟨T_d', hT', hlenτ, hc, hlen, hfields⟩ := (BC.Value.WellFormed.cons_iff.mp hwfBC).2.1
  have hdecl := hT'.unique hT
  subst T_d'
  have hαarity : αs.length = T_d.lifetimes.length := by
    have hsrc := hwf.toBC
    rw [hto] at hsrc
    obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := BC.Value.WellFormed.adt_iff.mp hsrc
    obtain rfl := hT.unique hd
    exact ha.symm
  have hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' w.toBC v.toBC := by
    intro Γ' Α'
    rw [htow, hto]
    exact .consAdt rfl rfl hT hαarity rfl (fun _ _ => .refl rfl)
      hc rfl rfl (fun i hi => .refl rfl)
  have hinv' :=
    hwrite.retarget_preserves hinv hfind hphysical hsub hback hwfw halw hmb hsb
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have href := hwrite.physicalRefine hwfΩ hfind hphysical hsub hback hwfw halw hmb hsb
  exact ⟨Ω_l, huv, href, hinv', hbc⟩

/-- The legacy physical update retains its invariant-preservation contract. -/
theorem PhysicalViewUpdatePlaceResult.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l,
      UpdateViewPlace D Δ Γ Ω p (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_l ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.toBC = Ω_c := by
  obtain ⟨Ω_l, hu, hr, hi, he⟩ := h.refines hT hinv
  exact ⟨Ω_l, hu, hi, he⟩

end BorrowCheck.LLBCA

end
