/-
  BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate — the simulation lemmas behind
  `Eval-Match-Adt`'s checked environment refinement.

  See `doc/Proofs/llbca.typ` (§ Environment refinement) and
  `doc/BC/14-statements.typ` (`Eval-Match-Adt`) for the BC rule they mirror.

  `Eval-Match-Adt` is the only rule of either system that writes through a place
  taken at capability `immut`, and the two systems reach that place differently:
  BC's `PlaceProj-Deref-SharedBorrow` stays *inside* the borrow and
  `Write-SharedBorrow` rewrites the type it stores, whereas LLBC^α's place
  evaluation jumps to the matching shared loan. Checked refinement can prepare
  intermediate initial views before changing the current BC view. The
  construction below identifies exact physical writes, including visible
  reserved currents. Their checked refinements do not require the legacy
  `UpdateView` or `UpdateViewPlace` judgements.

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
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.PlaceAgreementVariants
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePhysical
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorView
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicSharedObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.VisibleViewSpine
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Cyclic mutable loans are out of BC's reach

`UpdateView` has no rule for a cyclic mutable loan, where LLBC^α place
evaluation has `PlaceProj-CyclicMutableLoan`. It does not need one: BC cannot
reach such a loan. WF-CYCLE (`Env.ClosedCycles`) puts every cyclic mutable loan
*inside* its partner cyclic mutable borrow, behind a `cycle` path step, and
`toBC`'s CMB case shows BC only the borrow's two *stored* types — so BC's
`Ty.PlaceProj` would have to cross the borrow with `PlaceProj-Deref-MutableBorrow`,
which needs a `some` lifetime, while a cyclic mutable borrow's lifetime is both
dead (`Value.WellFormed`) and live (`Value.AllValidLifetimes`), hence `∅`.

The property below is the fragment of WF-CYCLE the view-update descent needs,
and unlike `Value.ClosedCycles` it is preserved by descending into *any* child
other than a `cycle` one. -/

/-- No cyclic mutable loan sits inside `v` at a path that avoids `cycle`. -/
def Value.NoBareCyclicMutLoan (v : Value) : Prop :=
  ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty},
    Read v Q (.cyclicMutLoan vis ℓ Α_c α τ_f τs) → PathElem.cycle ∈ Q

/-- WF-CYCLE implies it: the partner borrow's `cycle` step is a prefix of the
    loan's path. -/
theorem Value.NoBareCyclicMutLoan.of_closedCycles {v : Value}
    (h : v.ClosedCycles) : v.NoBareCyclicMutLoan := by
  intro Q vis ℓ Α_c α τ_f τs hread
  obtain ⟨Q_b, _, _, _, _, _, _, -, hpre⟩ := h.1 hread
  exact hpre.subset (by simp)

/-- The root of a value with no bare cyclic mutable loan is not one. -/
theorem Value.NoBareCyclicMutLoan.ne_cyclicMutLoan {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).NoBareCyclicMutLoan) : False := by
  simpa using h (Q := []) (Read.base rfl rfl)

/-- Descending along any path element other than `cycle` preserves it. -/
theorem Value.NoBareCyclicMutLoan.child {v w : Value} {e : PathElem}
    (h : v.NoBareCyclicMutLoan) (he : e ≠ .cycle)
    (hstep : ∀ {Q : PathElems} {r : Value}, Read w Q r → Read v (e :: Q) r) :
    w.NoBareCyclicMutLoan := by
  intro Q vis ℓ Α_c α τ_f τs hread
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
    {w : Value} {τ : BC.Ty} (h : (Value.shrLoan false ℓ α w).toBC = τ) :
    w.toBC = τ := by
  simpa only [Value.toBC] using h

/-- A visible shared loan preserves its wrapper in the total image. -/
private theorem toBC_shrLoan_visible_inv {ℓ : LoanId} {α : Option Lifetime}
    {w : Value} {τ : BC.Ty} (h : (Value.shrLoan true ℓ α w).toBC = τ) :
    ∃ σ : BC.Ty, w.toBC = σ ∧ τ = .shrLoan α σ := by
  exact ⟨w.toBC, rfl, by simpa only [Value.toBC] using h.symm⟩

/-- A fake mutable loan preserves its wrapper in the total image. -/
private theorem toBC_fakeMutLoan_inv {α : Option Lifetime} {w : Value}
    {τ : BC.Ty} (h : (Value.fakeMutLoan α w).toBC = τ) :
    ∃ σ : BC.Ty, w.toBC = σ ∧ τ = .mutLoan α σ := by
  exact ⟨w.toBC, rfl, by simpa only [Value.toBC] using h.symm⟩

/-- A list element is smaller than the list. -/
private theorem sizeOf_getElem_lt {vs : List Value} {i : Nat} (hi : i < vs.length) :
    sizeOf vs[i] < sizeOf vs :=
  List.sizeOf_lt_of_mem (List.getElem_mem hi)

private theorem bcAccess_adt_paths {Γ : LftCtx} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa} {τ : BC.Ty}
    (h : BC.Ty.PlaceProj Γ (.adt T αs τs) P k τ Pi) : P = [] ∧ Pi = [] := by
  cases h with
  | base hP hτ hPi => exact ⟨hP, hPi⟩
  | derefBox hv hP hPi h | derefMutBorrow hv hP hPi hk h
  | derefShrBorrow hv hP hPi hk h | enterMutLoan hv hd hP hPi h
  | enterShrLoan hv hk hP hPi h | fieldTuple hv hi hP hPi h
  | fieldCons hv hi hP hPi h | enterResLoan hv hl hk hP hPi hi => cases hv

/-- A BC write at the empty path replaces the whole value. -/
private theorem bcWrite_nil_inv {σ τ_n σ' : BC.Ty}
    (h : BC.Ty.Write σ [] τ_n σ') : σ' = τ_n := by
  cases h with
  | empty _ hout => exact hout
  | _ => grind

/-- `Write-Box` inversion. -/
private theorem bcWrite_box_inv {σ τ_n out : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.box σ) (.deref :: Pi) τ_n out) :
    ∃ σ' : BC.Ty, out = .box σ' ∧ BC.Ty.Write σ Pi τ_n σ' := by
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
    {τ_p σ τ_n out : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.mutBorrow α τ_p σ) (.deref :: Pi) τ_n out) :
    ∃ σ' : BC.Ty, out = .mutBorrow α τ_p σ' ∧ BC.Ty.Write σ Pi τ_n σ' := by
  cases h with
  | mutBorrow hv hprojs hout hinner =>
      injection hv with hα hτp hσ
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτp hσ
      injection hprojs with _ hPi
      subst hPi
      exact ⟨_, hout, hinner⟩
  | _ => grind

/-- `Write-SharedBorrow` inversion. -/
private theorem bcWrite_shrBorrow_inv {α : Option Lifetime}
    {σ τ_n out : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.shrBorrow α σ) (.deref :: Pi) τ_n out) :
    ∃ σ' : BC.Ty, out = .shrBorrow α σ' ∧ BC.Ty.Write σ Pi τ_n σ' := by
  cases h with
  | shrBorrow hv hprojs hout hinner =>
      injection hv with hα hσ
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hσ
      injection hprojs with _ hPi
      subst hPi
      exact ⟨_, hout, hinner⟩
  | _ => grind

/-- `Write-MutableLoan` inversion. -/
private theorem bcWrite_mutLoan_inv {α : Option Lifetime}
    {σ τ_n out : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.mutLoan α σ) (.loan :: Pi) τ_n out) :
    ∃ σ' : BC.Ty, out = .mutLoan α σ' ∧ BC.Ty.Write σ Pi τ_n σ' := by
  cases h with
  | mutLoan hv hprojs hout hinner =>
      injection hv with hα hσ
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hσ
      injection hprojs with _ hPi
      subst hPi
      exact ⟨_, hout, hinner⟩
  | _ => grind

/-- `Write-SharedLoan` inversion. -/
private theorem bcWrite_shrLoan_inv {α : Option Lifetime}
    {σ τ_n out : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.shrLoan α σ) (.loan :: Pi) τ_n out) :
    ∃ σ' : BC.Ty, out = .shrLoan α σ' ∧ BC.Ty.Write σ Pi τ_n σ' := by
  cases h with
  | shrLoan hv hprojs hout hinner =>
      injection hv with hα hσ
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hσ
      injection hprojs with _ hPi
      subst hPi
      exact ⟨_, hout, hinner⟩
  | _ => grind

/-- `Write-Tuple` inversion. -/
private theorem bcWrite_tuple_inv {τs : List BC.Ty} {i : Nat}
    {τ_n out : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.tuple τs) (.field i :: Pi) τ_n out) :
    ∃ σ σ' : BC.Ty,
      τs[i]? = some σ ∧ out = .tuple (τs.set i σ') ∧ BC.Ty.Write σ Pi τ_n σ' := by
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
    {τs υs : List BC.Ty} {f : Nat}
    {τ_n out : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.cons T n τs υs) (.field f :: Pi) τ_n out) :
    ∃ σ σ' : BC.Ty,
      υs[f]? = some σ ∧ out = .cons T n τs (υs.set f σ') ∧
      BC.Ty.Write σ Pi τ_n σ' := by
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
      {αs : List (Option Lifetime)} {τs : List BC.Ty},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    D.HasTypeDecl T T_d →
    (k = .immut ∨ ∃ γ, k = .deref γ) →
    EnvRead Ω ρ root →
    PlaceEval Γ Ω pre root P k v π →
    SharedSubtypeVT D Δ Γ v (.adt T αs τs) →
    Value.AllValidLifetimes Γ v →
    Env.ZeroReach Ω V v →
    (∃ (c : Nat) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Ty) (vs : List Value) (π_v : Path),
      c < T_d.constructors.length ∧
      PlaceEval Γ Ω pre root P k (.adt T c cons αs₀ τs₀ vs) π_v ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αs₀ τs₀ vs)
        (.cons T c τs (T_d.fieldTypes c αs τs))) ∨
    (∃ (c : Nat) (τs₀ : List BC.Ty) (vs : List Value)
      (V : List (Option (List BC.Ty))) (π_v : Path),
      c < T_d.constructors.length ∧
      PlaceEval Γ Ω pre root P k (.variants T c τs₀ vs V) π_v ∧
      SharedSubtypeVT D Δ Γ (.variants T c τs₀ vs V)
        (.cons T c τs (T_d.fieldTypes c αs τs))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
  intro Γ Ω V pre ρ root P k v π T T_d αs τs hwf hacyc hVsub hVcard hT hcap hroot hpl hrel hal hzr
  generalize htarget : BC.Ty.adt T αs τs = target at hrel
  rw [coeLft_eq_map] at htarget
  induction hrel generalizing pre ρ root P k π with
  | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
      cases htarget.trans ht
  | adt hv hτ hT' hlenα hlenτ hcompat hm' hfields hlen htyping ih =>
      subst hv
      injection (htarget.trans hτ) with hTT hα hτs
      rw [BC.LftVar.map_ofOpt_inj] at hα
      subst hTT hα
      cases hτs
      obtain rfl := BC.DeclCtx.HasTypeDecl.unique hT' hT
      obtain ⟨hlen', htyping'⟩ := SharedSubtypeVT.adt_fieldsOld hfields hlen htyping
      refine Or.inl ⟨_, _, _, _, _, π, hm', hpl,
        .cons rfl rfl hlenτ hcompat hlen' ?_⟩
      intro k hk
      exact htyping' k hk (by omega)
  | variantsAdt hv hτ hT' hlenα hlenτ hcompat hm' hfields hlen htyping ih =>
      subst hv
      injection (htarget.trans hτ) with hTT hα hτs
      rw [BC.LftVar.map_ofOpt_inj] at hα
      subst hTT hα
      cases hτs
      obtain rfl := BC.DeclCtx.HasTypeDecl.unique hT' hT
      obtain ⟨hlen', htyping'⟩ := SharedSubtypeVT.adt_fieldsOld hfields hlen htyping
      refine Or.inr ⟨_, _, _, _, π, hm', hpl,
        .variantsCons rfl rfl hlenτ hcompat hlen' ?_⟩
      intro k hk
      exact htyping' k hk (by omega)
  | botEnter hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal
        (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadShrBorrowEnter hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterDeadShrBorrow rfl (.base rfl rfl))) hal.2.2.2
        (hzr.elem (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadMutBorrowEnter hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterDeadMutBorrow rfl (.base rfl rfl))) hal.2.2.2.2.2
        (hzr.elem (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | shrBorrowDeadRight ht | mutBorrowDeadRight ht =>
      cases htarget.trans ht
  | shrLoanLeft hv _ ih =>
      subst hv
      have hnotMut : k ≠ .mut := by
        rcases hcap with rfl | ⟨γ, rfl⟩
        · decide
        · simp
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2
        (hzr.elem (Read.shrLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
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
  | activatedResLoanSkip hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl))) hal.2.2.1
        (hzr.elem (Read.activatedResLoan rfl rfl (.base rfl rfl)) rfl) htarget
  | activatedResBorrowSkip hv _ ih =>
      subst hv
      exact ih hwf hcap hroot
        (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl))) hal.2.2.1
        (hzr.elem (Read.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) htarget
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      rw [← htarget] at hs
      have hf : False := SharedReservedRoot.resLoan
        (fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1) hs
      exact hf.elim
  | cyclicResLoan hv hb hm hs =>
      subst hv
      rw [← htarget] at hs
      exact ((BC.LftDead.leDead hs.mutLoan_adt_dead hb).not_live hal.1).elim
  | resBorrow hv ha hb hm hf hs =>
      rw [← htarget] at hs
      have hh := hs.toShape
      simp only [BC.Ty.shape, reduceCtorEq] at hh
  | mutLoan hv hle hmem hshared =>
      /- A concrete mutable loan is anchored at its *initial* lifetime `α₀`,
         which `Value.AllValidLifetimes` keeps live, so the loan's BC image
         cannot be dropped by `SharedSubtype-MutableLoan-Dead-Left` — and every
         other shape `mutLoan_source_inv` leaves is not an ADT. -/
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        not_dead_of_live_le hal.1 hle
      rw [← htarget] at hshared
      exact (hnotDead hshared.mutLoan_adt_dead).elim
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        not_dead_of_live_le hal.1 hle
      rw [← htarget] at hshared
      exact (hnotDead hshared.mutLoan_adt_dead).elim
  | @cyclicMutLoan _ _ _ vis ℓ Α_c α β_v τ_f τ_view τ_seq hv hmem hshared =>
      /- A *cyclic* mutable loan has no live anchor, so
         `SharedSubtype-MutableLoan-Dead-Left` survives and forces the
         `PlaceProj-CyclicMutableLoan` jump, which consumes nothing on the BC
         side. `Env.ZeroReach` plus `Env.BorrowDepAcyclic` pay for it. -/
      subst hv
      rw [← htarget] at hshared
      have hsub := hshared.mutLoan_adt_inv.2
      have hloanId :
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq).toMutOrCyclicLoan = some ℓ :=
        rfl
      obtain ⟨ρ_l, hread_l⟩ := hpl.outputEnvRead hroot
      obtain ⟨_, hcmlWf⟩ := hwf.wellFormed_of_envRead hread_l
      obtain ⟨π_b, β_b, τ_bp_0, τ_bp, τ_bc_0, τ_bc, v_c, hborrow, hty⟩ :=
        hwf.cmlToCmb hread_l
      have hreadC := hborrow.append
        (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_bp_0 τ_bp τ_bc_0 τ_bc v_c)
          rfl rfl (Read.base rfl rfl))
      have halC := hwf.allLive_read hreadC
      obtain ⟨_, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
      have hviewC :=
        HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hmem hty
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
        (by rw [coeLft_eq_map]; exact hrelC) halC
        (Env.ZeroReach.jump hzr hborrow rfl hloanId)
  | activatedResLoan | activatedResBorrow | cyclicResBorrow
  | resLoanDeadRight | resBorrowRight =>
      simp_all only [reduceCtorEq]
  | fnPtr hv hτ' =>
      rw [← htarget] at hτ'
      cases hτ'
  | _ =>
      clear decrV
      grind [BC.Literal.Val.toType]

/-- Lift physical-input ADT normalization to a named place. -/
private theorem Place.normalize_adt_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId} {p : BC.Place}
    {v : Value} {π : Path} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hVsub : V ⊆ Ω.loanSet)
    (hVcard : Ω.loanSet.card - V.card ≤ m)
    (hT : D.HasTypeDecl T T_d) (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT D Δ Γ v (.adt T αs τs))
    (hal : v.AllValidLifetimes Γ) (hzr : Env.ZeroReach Ω V v) :
    (∃ (c : Nat) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Ty) (vs : List Value) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αs₀ τs₀ vs)
        (.cons T c τs (T_d.fieldTypes c αs τs))) ∨
    (∃ (c : Nat) (τs₀ : List BC.Ty) (vs : List Value)
      (V : List (Option (List BC.Ty))) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ Ω p .immut (.variants T c τs₀ vs V) π_v ∧
      SharedSubtypeVT D Δ Γ (.variants T c τs₀ vs V)
        (.cons T c τs (T_d.fieldTypes c αs τs))) := by
  cases hpl with
  | @base i root hfind hlook hpe =>
      have hroot : EnvRead Ω ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      rcases hpe.normalize_adt_aux m hwf hacyc hVsub hVcard hT (Or.inl rfl) hroot hrel hal hzr
        with ⟨c, cons, αs₀, τs₀, vs, π_v, hc, hpe', hview⟩ | ⟨c, τs₀, vs, V, π_v, hc, hpe', hview⟩
      · exact Or.inl ⟨c, cons, αs₀, τs₀, vs, π_v, hc, .base hfind hlook hpe', hview⟩
      · exact Or.inr ⟨c, τs₀, vs, V, π_v, hc, .base hfind hlook hpe', hview⟩

private theorem bcSharedSubtype_mutLoan_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {σ : BC.Ty} {T : String} {c : Nat}
    {τs fields : List BC.Ty}
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α σ) (.cons T c τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ.toBC Γ σ (.cons T c τs fields) :=
  ⟨h.mutLoan_cons_dead, BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩

/-- Normalize a shared constructor view without changing its constructor index.
    Cyclic redirection uses the existing zero-reach budget and acyclicity. -/
theorem PlaceEval.normalize_cons_aux {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {pre ρ : Path} {root : Value} {P : Projs} {k : Capa}
      {v : Value} {π : Path} {T : String} {c : Nat}
      {τs fields : List BC.Ty},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    (k = .immut ∨ ∃ γ, k = .deref γ) →
    EnvRead Ω ρ root →
    PlaceEval Γ Ω pre root P k v π →
    SharedSubtypeVT D Δ Γ v (.cons T c τs fields) →
    Value.AllValidLifetimes Γ v →
    Env.ZeroReach Ω V v →
    (∃ (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Ty) (vs : List Value) (π_v : Path),
      PlaceEval Γ Ω pre root P k (.adt T c cons αs₀ τs₀ vs) π_v) ∨
    (∃ (τs₀ : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty)))
      (π_v : Path), PlaceEval Γ Ω pre root P k (.variants T c τs₀ vs V) π_v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
    intro Γ Ω V pre ρ root P k v π T c τs fields
      hwf hacyc hVsub hVcard hcap hroot hpl hrel hal hzr
    generalize htarget : BC.Ty.cons T c τs fields = target at hrel
    induction hrel generalizing pre ρ root P k π with
    | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
        cases htarget.trans ht
    | cons hv ht hlenτ hc hlen hfields ih =>
        subst hv
        cases htarget.trans ht
        exact Or.inl ⟨_, _, _, _, π, hpl⟩
    | variantsCons hv ht hlenτ hc hlen hfields ih =>
        subst hv
        cases htarget.trans ht
        exact Or.inr ⟨_, _, _, π, hpl⟩
    | botEnter hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal
          (hzr.elem (Read.bot rfl rfl (.base rfl rfl)) rfl) htarget
    | deadShrBorrowEnter hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterDeadShrBorrow rfl (.base rfl rfl))) hal.2.2.2
          (hzr.elem (Read.deadShrBorrow rfl rfl (.base rfl rfl)) rfl) htarget
    | deadMutBorrowEnter hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterDeadMutBorrow rfl (.base rfl rfl))) hal.2.2.2.2.2
          (hzr.elem (Read.deadMutBorrow rfl rfl (.base rfl rfl)) rfl) htarget
    | shrBorrowDeadRight ht | mutBorrowDeadRight ht =>
        cases htarget.trans ht
    | shrLoanLeft hv h ih =>
        subst hv
        have hnotMut : k ≠ .mut := by
          rcases hcap with rfl | ⟨γ, rfl⟩
          · decide
          · simp
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2
          (hzr.elem (Read.shrLoan rfl rfl (.base rfl rfl)) rfl) htarget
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
    | activatedResLoanSkip hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl))) hal.2.2.1
          (hzr.elem (Read.activatedResLoan rfl rfl (.base rfl rfl)) rfl) htarget
    | activatedResBorrowSkip hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl))) hal.2.2.1
          (hzr.elem (Read.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) htarget
    | resLoan hv ha hb hp hc hm hs ih =>
        subst hv
        rw [← htarget] at hs
        have hf : False := SharedReservedRoot.resLoan
          (fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1) hs
        exact hf.elim
    | cyclicResLoan hv hb hm hs =>
        subst hv
        rw [← htarget] at hs
        exact ((BC.LftDead.leDead hs.mutLoan_cons_dead hb).not_live hal.1).elim
    | resBorrow hv ha hb hm hf hs =>
        rw [← htarget] at hs
        have hh := hs.toShape
        simp only [BC.Ty.shape, reduceCtorEq] at hh
    | activatedResLoan | activatedResBorrow | cyclicResBorrow
    | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
    | mutLoan hv hle hmem hs =>
        subst hv
        have hn : ¬ BC.LftDead _ _ :=
          not_dead_of_live_le hal.1 hle
        rw [← htarget] at hs
        exact (hn (bcSharedSubtype_mutLoan_cons hs).1).elim
    | virtualMutLoan hv hle hmem hs =>
        subst hv
        have hn : ¬ BC.LftDead _ _ :=
          not_dead_of_live_le hal.1 hle
        rw [← htarget] at hs
        exact (hn (bcSharedSubtype_mutLoan_cons hs).1).elim
    | @cyclicMutLoan Γ v target vis ℓ Α_c α β_v τ_f τ_view τ_seq hv hmem hs =>
        subst v
        rw [← htarget] at hs
        have hsub := (bcSharedSubtype_mutLoan_cons hs).2
        have hloanId :
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq).toMutOrCyclicLoan = some ℓ := rfl
        obtain ⟨ρ_l, hread_l⟩ := hpl.outputEnvRead hroot
        obtain ⟨Α, hcmlWf⟩ := hwf.wellFormed_of_envRead hread_l
        obtain ⟨π_b, β_b, τ_bp_0, τ_bp, τ_bc_0, τ_bc, v_c, hborrow, hty⟩ :=
          hwf.cmlToCmb hread_l
        have hreadC := hborrow.append
          (Read.cyclicMutBorrow
            (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_bp_0 τ_bp τ_bc_0 τ_bc v_c) rfl rfl (.base rfl rfl))
        have halC := hwf.allLive_read hreadC
        obtain ⟨Α_c, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
        have hviewC :=
          HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hmem hty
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
    | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | variants
    | consVariants | variantsAdt | bot | mutLoanRight | shrLoanRight =>
        simp_all only [reduceCtorEq]
    | fnPtr hv hτ' =>
        rw [← htarget] at hτ'
        cases hτ'

/-- Existing BC constructor access realizes the same concrete constructor
    under the source simulation's existing well-formedness and acyclicity. -/
theorem matchPlace_cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {π : BC.Path} {T : String} {c : Nat}
    {τs fields : List BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.cons T c τs fields) π) :
    (∃ (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Ty) (vs : List Value) (π_v : Path),
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v) ∨
    (∃ (τs₀ : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty)))
      (π_v : Path), Place Γ Ω p .immut (.variants T c τs₀ vs V) π_v) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨v, π_v, ρ', hpl, hrel, hread, hal⟩ := access_shared hwf hacyc hacc
  cases hpl with
  | @base i root hfind hlook hp =>
      have hroot : EnvRead Ω ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      rcases hp.normalize_cons_aux Ω.loanSet.card hwf hacyc
          (Finset.empty_subset _) (by simp) (Or.inl rfl) hroot hrel hal Env.ZeroReach.empty with
        ⟨cons, αs₀, τs₀, vs, π_v, hp⟩ | ⟨τs₀, vs, V, π_v, hp⟩
      · exact Or.inl ⟨cons, αs₀, τs₀, vs, π_v, .base hfind hlook hp⟩
      · exact Or.inr ⟨τs₀, vs, V, π_v, .base hfind hlook hp⟩

theorem matchPlace_adt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {π : BC.Path} {T : String}
    {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d) :
    (∃ (c : Nat) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Ty) (vs : List Value) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v) ∨
    (∃ (c : Nat) (τs₀ : List BC.Ty) (vs : List Value)
      (V : List (Option (List BC.Ty))) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ Ω p .immut (.variants T c τs₀ vs V) π_v ∧
      SharedSubtypeVT D Δ Γ (.variants T c τs₀ vs V)
        (.cons T c τs (T_d.fieldTypes c αs τs))) := by
  obtain ⟨⟨hwf, -, -⟩, -, hacyc⟩ := hinv
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v, π_v, ρ', hpl, hrel, hread, hal⟩ := access_shared hwf hacyc hacc
  rcases Place.normalize_adt_aux Ω.loanSet.card (V := ∅) hwf hacyc
      (Finset.empty_subset _) (by simp) hT hpl hrel hal Env.ZeroReach.empty with
    ⟨c, cons, αs₀, τs₀, vs, π_v, hc, hpl, -⟩ | hvariants
  · exact Or.inl ⟨c, cons, αs₀, τs₀, vs, π_v, hc, hpl⟩
  · exact Or.inr hvariants

/-- Exact folded access supplies the selected constructor's shared view to
    any ADT-valued derivation of the same place. Agreement fixes its value,
    arguments, fields, and constructor index; no ordinary header transport
    or exact conversion is asserted. -/
theorem matchPlace_constructor_view {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {π : BC.Path} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {cons : Bool} {αs : List (Option Lifetime)}
    {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Ty} {vs : List Value} {π_v : Path}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v) :
    SharedSubtypeVT D Δ Γ (.adt T c cons αs₀ τs₀ vs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  obtain ⟨⟨hwf, -, -⟩, -, hacyc⟩ := hinv
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v, π₀, ρ', hpl₀, hrel, hread, hal⟩ := access_shared hwf hacyc hacc
  rcases Place.normalize_adt_aux Ω.loanSet.card (V := ∅) hwf hacyc
      (Finset.empty_subset _) (by simp) hT hpl₀ hrel hal Env.ZeroReach.empty with
    ⟨c', cons', αs₀', τs₀', vs', π_v', hc', hpl', hshared⟩ |
    ⟨c', τs₀', vs', V', π_v', hc', hpl', hshared⟩
  · obtain ⟨heq, -⟩ := hpl.adt_agree hwf.toWellFormed hpl'
    cases heq
    exact hshared
  · exact (hpl.adt_variants_absurd hwf.toWellFormed hpl').elim

private theorem bcSharedSubtype_mutLoan_variants
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {σ : BC.Ty} {T : String} {τs : List BC.Ty}
    {W : List (Option (List BC.Ty))}
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α σ) (.variants T τs W)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ.toBC Γ σ (.variants T τs W) := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ σ = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq, BC.LftVar.toFree?_monadLift]
      using hh
  exact ⟨ht.1, BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩

/-- Normalize a shared view that is a set of variants `W` (`Eval-Match-Variants`):
    the place holds a constructor `c` of `W`, as an ADT value or as a set of
    variants, whose shared view is the constructor `T.C_c⟨τs⟩ W(c)`. -/
theorem PlaceEval.normalize_variants_aux {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {pre ρ : Path} {root : Value} {P : Projs} {k : Capa}
      {v : Value} {π : Path} {T : String} {τs : List BC.Ty}
      {W : List (Option (List BC.Ty))},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    (k = .immut ∨ ∃ γ, k = .deref γ) →
    EnvRead Ω ρ root →
    PlaceEval Γ Ω pre root P k v π →
    SharedSubtypeVT D Δ Γ v (.variants T τs W) →
    Value.AllValidLifetimes Γ v →
    Env.ZeroReach Ω V v →
    (∃ (c : Nat) (μs : List BC.Ty) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Ty) (vs : List Value) (π_v : Path),
      BC.Variants.lookup W c = some μs ∧
      PlaceEval Γ Ω pre root P k (.adt T c cons αs₀ τs₀ vs) π_v ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αs₀ τs₀ vs) (.cons T c τs μs)) ∨
    (∃ (c : Nat) (μs : List BC.Ty) (τs₀ : List BC.Ty) (vs : List Value)
      (V : List (Option (List BC.Ty))) (π_v : Path),
      BC.Variants.lookup W c = some μs ∧
      PlaceEval Γ Ω pre root P k (.variants T c τs₀ vs V) π_v ∧
      SharedSubtypeVT D Δ Γ (.variants T c τs₀ vs V) (.cons T c τs μs)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
    intro Γ Ω V pre ρ root P k v π T τs W
      hwf hacyc hVsub hVcard hcap hroot hpl hrel hal hzr
    generalize htarget : BC.Ty.variants T τs W = target at hrel
    induction hrel generalizing pre ρ root P k π with
    | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
        cases htarget.trans ht
    | variants hv ht hT hlenτ hc hlenV hlk hlen hfields hσ hlens hcomps ih =>
        subst hv
        cases htarget.trans ht
        exact Or.inr ⟨_, _, _, _, _, π, hlk, hpl, .variantsCons rfl rfl hlenτ hc hlen hfields⟩
    | consVariants hv ht hT hlenτ hc hlenV hlk hlen hfields hσ hlens hcomps ih =>
        subst hv
        cases htarget.trans ht
        exact Or.inl ⟨_, _, _, _, _, _, π, hlk, hpl, .cons rfl rfl hlenτ hc hlen hfields⟩
    | botEnter hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal
          (hzr.elem (Read.bot rfl rfl (.base rfl rfl)) rfl) htarget
    | deadShrBorrowEnter hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterDeadShrBorrow rfl (.base rfl rfl))) hal.2.2.2
          (hzr.elem (Read.deadShrBorrow rfl rfl (.base rfl rfl)) rfl) htarget
    | deadMutBorrowEnter hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterDeadMutBorrow rfl (.base rfl rfl))) hal.2.2.2.2.2
          (hzr.elem (Read.deadMutBorrow rfl rfl (.base rfl rfl)) rfl) htarget
    | shrBorrowDeadRight ht | mutBorrowDeadRight ht =>
        cases htarget.trans ht
    | shrLoanLeft hv h ih =>
        subst hv
        have hnotMut : k ≠ .mut := by
          rcases hcap with rfl | ⟨γ, rfl⟩
          · decide
          · simp
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2
          (hzr.elem (Read.shrLoan rfl rfl (.base rfl rfl)) rfl) htarget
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
    | activatedResLoanSkip hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl))) hal.2.2.1
          (hzr.elem (Read.activatedResLoan rfl rfl (.base rfl rfl)) rfl) htarget
    | activatedResBorrowSkip hv h ih =>
        subst hv
        exact ih hwf hcap hroot
          (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl))) hal.2.2.1
          (hzr.elem (Read.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) htarget
    | resLoan hv ha hb hp hc hm hs ih =>
        subst hv
        rw [← htarget] at hs
        have hf : False := SharedReservedRoot.resLoan
          (fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1) hs
        exact hf.elim
    | cyclicResLoan hv hb hm hs =>
        subst hv
        rw [← htarget] at hs
        exact ((BC.LftDead.leDead (bcSharedSubtype_mutLoan_variants hs).1 hb).not_live
          hal.1).elim
    | resBorrow hv ha hb hm hf hs =>
        rw [← htarget] at hs
        have hh := hs.toShape
        simp only [BC.Ty.shape, reduceCtorEq] at hh
    | activatedResLoan | activatedResBorrow | cyclicResBorrow
    | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
    | mutLoan hv hle hmem hs =>
        subst hv
        have hn : ¬ BC.LftDead _ _ :=
          not_dead_of_live_le hal.1 hle
        rw [← htarget] at hs
        exact (hn (bcSharedSubtype_mutLoan_variants hs).1).elim
    | virtualMutLoan hv hle hmem hs =>
        subst hv
        have hn : ¬ BC.LftDead _ _ :=
          not_dead_of_live_le hal.1 hle
        rw [← htarget] at hs
        exact (hn (bcSharedSubtype_mutLoan_variants hs).1).elim
    | @cyclicMutLoan Γ v target vis ℓ Α_c α β_v τ_f τ_view τ_seq hv hmem hs =>
        subst v
        rw [← htarget] at hs
        have hsub := (bcSharedSubtype_mutLoan_variants hs).2
        have hloanId :
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq).toMutOrCyclicLoan = some ℓ := rfl
        obtain ⟨ρ_l, hread_l⟩ := hpl.outputEnvRead hroot
        obtain ⟨Α, hcmlWf⟩ := hwf.wellFormed_of_envRead hread_l
        obtain ⟨π_b, β_b, τ_bp_0, τ_bp, τ_bc_0, τ_bc, v_c, hborrow, hty⟩ :=
          hwf.cmlToCmb hread_l
        have hreadC := hborrow.append
          (Read.cyclicMutBorrow
            (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_bp_0 τ_bp τ_bc_0 τ_bc v_c) rfl rfl
            (.base rfl rfl))
        have halC := hwf.allLive_read hreadC
        obtain ⟨Α_c, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
        have hviewC :=
          HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hmem hty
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
    | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons
    | variantsCons | variantsAdt | bot | mutLoanRight | shrLoanRight =>
        simp_all only [reduceCtorEq]
    | fnPtr hv hτ' =>
        rw [← htarget] at hτ'
        cases hτ'

/-- Existing BC access at a set of variants realizes, at the same place, a
    constructor of the set (as an ADT value or as a set of variants), together
    with its shared view at that constructor. -/
theorem matchPlace_variants {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {π : BC.Path} {T : String} {τs : List BC.Ty}
    {W : List (Option (List BC.Ty))}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.variants T τs W) π) :
    (∃ (c : Nat) (μs : List BC.Ty) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Ty) (vs : List Value) (π_v : Path),
      BC.Variants.lookup W c = some μs ∧
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v ∧
      SharedSubtypeVT D Δ Γ (.adt T c cons αs₀ τs₀ vs) (.cons T c τs μs)) ∨
    (∃ (c : Nat) (μs : List BC.Ty) (τs₀ : List BC.Ty) (vs : List Value)
      (V : List (Option (List BC.Ty))) (π_v : Path),
      BC.Variants.lookup W c = some μs ∧
      Place Γ Ω p .immut (.variants T c τs₀ vs V) π_v ∧
      SharedSubtypeVT D Δ Γ (.variants T c τs₀ vs V) (.cons T c τs μs)) := by
  obtain ⟨⟨hwf, -, -⟩, -, hacyc⟩ := hinv
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v, π_v, ρ', hpl, hrel, hread, hal⟩ := access_shared hwf hacyc hacc
  cases hpl with
  | @base i root hfind hlook hp =>
      have hroot : EnvRead Ω ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      rcases hp.normalize_variants_aux Ω.loanSet.card hwf hacyc
          (Finset.empty_subset _) (by simp) (Or.inl rfl) hroot hrel hal Env.ZeroReach.empty with
        ⟨c, μs, cons, αs₀, τs₀, vs, π_v, hlk, hp, hview⟩ |
        ⟨c, μs, τs₀, vs, V, π_v, hlk, hp, hview⟩
      · exact Or.inl ⟨c, μs, cons, αs₀, τs₀, vs, π_v, hlk, .base hfind hlook hp, hview⟩
      · exact Or.inr ⟨c, μs, τs₀, vs, V, π_v, hlk, .base hfind hlook hp, hview⟩

/-! ### The refined initial view of a shared borrow

`UpdateView-Deref-SharedBorrow` stores a new initial view `τ'₀`, subject to
`τ'₀ ⊑^& τ₀` and `τ'₀ ⊑^& τ'`. The construction below asks for those bounds
only at the one borrow actually reached. The rule has no recursive premise,
so at most one shared borrow is crossed. Preserving the environment invariant
additionally requires retaining an actual loan witness shared-typed by `τ'₀`;
the two type bounds alone do not establish that linkage. -/

/-- The result of the write construction: either the descent ends at a physical
    leaf and asks for exact conversion, or it stops at a shared borrow, reached
    at `Read v R (SB ℓ α₀ τ₀ α? σ)`, whose current view BC accessed at `Q`
    and wrote `τ_n` into, giving `σ'` — and a refined initial view for *that*
    borrow completes the exact write. Checked preservation is proved separately. -/
private def UpdateViewOutcome (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : BC.LftSet) (τ_p τ_n : BC.Ty)
    (v : Value) (P : Projs) (τ' : BC.Ty) : Prop :=
  (∃ (R : PathElems) (Α_w : BC.LftSet) (w : Value),
    WriteRead v R w ∧ Α_w = Value.alphaAt Γ Α v R ∧
    w.WellFormed D Δ Γ Α_w ∧ w.AllValidLifetimes Γ ∧
    w.NoBareCyclicMutLoan ∧ w.toBC = τ_p ∧
    ¬ w.IsSharedLoan ∧ ¬ w.IsFakeMutLoan ∧
    (∀ Ω pre, ∃ π, PlaceEval Γ Ω pre v P .immut w π) ∧
    ∀ w', w'.toBC = τ_n →
      ∃ v', v'.toBC = τ' ∧ Write v R w' v') ∨
  (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
     (τ₀ : BC.Ty) (α : Option Lifetime) (σ σ' : BC.Ty) (Q : Projs)
     (Pi_b : BC.PathElems),
    WriteRead v R (.shrBorrow ℓ α₀ τ₀ α σ) ∧
    VisibleViewSpine Γ v R (.shrBorrow ℓ α₀ τ₀ α σ) ∧ α ≠ none ∧
    BC.Ty.PlaceProj Γ σ Q .immut τ_p Pi_b ∧
    BC.Ty.Write σ Pi_b τ_n σ' ∧
    (∀ Ω pre w π, PlaceEval Γ Ω (pre ++ R)
      (.shrBorrow ℓ α₀ τ₀ α σ) (.deref :: Q) .immut w π →
      PlaceEval Γ Ω pre v P .immut w π) ∧
    ∀ τ'₀ : BC.Ty,
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ σ' →
      ∃ v', v'.toBC = τ' ∧
        Write v R (.shrBorrow ℓ α₀ τ'₀ α σ') v')

/-- Wrap an outcome obtained at a child `w`, reached from `v` through the path
    element `e`, into an outcome at `v`: the completed derivation is rebuilt by
    `f`, and a pending borrow keeps its data with `e` prefixed to its read path
    and `f` composed into its continuation. -/
private theorem UpdateViewOutcome.map {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α Α' : BC.LftSet}
    {τ_p τ_n : BC.Ty} {v w : Value} {P P' : Projs}
    {τ' τ'' : BC.Ty} (e : PathElem)
    (hstep : ∀ {R : PathElems} {r : Value}, WriteRead w R r → WriteRead v (e :: R) r)
    (hspine : ∀ {R : PathElems} {r : Value},
      VisibleViewSpine Γ w R r → VisibleViewSpine Γ v (e :: R) r)
    (hplace : ∀ {Ω pre r π}, PlaceEval Γ Ω (pre ++ [e]) w P' .immut r π →
      PlaceEval Γ Ω pre v P .immut r π)
    (hindex : ∀ R, Value.alphaAt Γ Α v (e :: R) = Value.alphaAt Γ Α' w R)
    (f : ∀ w' : Value, w'.toBC = τ'' →
      ∃ v', v'.toBC = τ' ∧
        ∀ {R a}, Write w R a w' → Write v (e :: R) a v')
    (h : UpdateViewOutcome D Δ Γ Α' τ_p τ_n w P' τ'') :
    UpdateViewOutcome D Δ Γ Α τ_p τ_n v P τ' := by
  rcases h with ⟨R, Α_w, u, hr, hΑ, hwf, hal, hcyc, hto, hnsl, hnfml, hp, hcont⟩ |
    ⟨R, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hread, hcurrent, hnonempty, haccb, hwrb, hlift, hcont⟩
  · refine Or.inl ⟨e :: R, Α_w, u, hstep hr, hΑ.trans (hindex R).symm,
      hwf, hal, hcyc, hto,
      hnsl, hnfml, ?_, ?_⟩
    · intro Ω pre
      obtain ⟨π, heval⟩ := hp Ω (pre ++ [e])
      exact ⟨π, hplace heval⟩
    · intro u' hto'
      obtain ⟨w', htow, hwrite⟩ := hcont u' hto'
      obtain ⟨v', htov, hmap⟩ := f w' htow
      exact ⟨v', htov, hmap hwrite⟩
  · refine Or.inr ⟨e :: R, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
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
      obtain ⟨w', htow, hwrite⟩ := hcont τ'₀ h₁ h₂
      obtain ⟨v', htov, hmap⟩ := f w' htow
      exact ⟨v', htov, hmap hwrite⟩

private def _root_.BorrowCheck.BC.Ty.BlockedAdtAccess (Γ : LftCtx) : BC.Ty → Prop
  | .lit _ | .var _ | .bot _ | .resBorrow .. => True
  | .mutBorrow none _ _ | .shrBorrow none _ => True
  | .mutLoan α _ => ¬ BC.LftDead Γ (BC.LftVar.toFree? α)
  | .resLoan α .. => BC.LftDead Γ (BC.LftVar.toFree? α)
  | _ => False

/-- The BC access types of a `match`: a folded ADT (`Eval-Match`) or a set of
    variants (`Eval-Match-Variants`). -/
def _root_.BorrowCheck.BC.Ty.MatchAccess : BC.Ty → Prop
  | .adt .. | .variants .. => True
  | _ => False

private theorem _root_.BorrowCheck.BC.Ty.MatchAccess.not_blocked {Γ : LftCtx} {τ : BC.Ty}
    (h : τ.MatchAccess) : ¬ τ.BlockedAdtAccess Γ := by
  unfold BC.Ty.MatchAccess at h
  split at h
  case h_1 => simp only [BC.Ty.BlockedAdtAccess, not_false_eq_true]
  case h_2 => simp only [BC.Ty.BlockedAdtAccess, not_false_eq_true]
  case h_3 => exact h.elim

private theorem _root_.BorrowCheck.BC.Ty.PlaceProj.not_from_blocked
    {Γ : LftCtx} {source : BC.Ty} {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa}
    {τ_p : BC.Ty}
    (ha : BC.Ty.PlaceProj Γ source P k τ_p Pi) (htarget : τ_p.MatchAccess)
    (hb : source.BlockedAdtAccess Γ) : False := by
  cases ha with
  | base hp hτ hPi =>
      subst hτ
      exact htarget.not_blocked hb
  | enterMutLoan hv hd hp hPi hi =>
      subst hv
      simp only [BC.Ty.BlockedAdtAccess, BC.LftVar.toFree?_monadLift] at hb
      exact hb hd
  | enterResLoan hv hl hk hp hPi hi =>
      subst hv
      simp only [BC.Ty.BlockedAdtAccess, BC.LftVar.toFree?_monadLift] at hb
      exact hl.not_dead hb
  | derefBox hv hp hPi hi | derefMutBorrow hv hp hPi hk hi
  | derefShrBorrow hv hp hPi hk hi | enterShrLoan hv hk hp hPi hi
  | fieldTuple hv hg hp hPi hi | fieldCons hv hg hp hPi hi =>
      subst hv
      exact hb

private theorem UpdateViewOutcome.base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {v : Value} {τ_p τ_n : BC.Ty}
    (hw : v.WellFormed D Δ Γ Α) (hl : v.AllValidLifetimes Γ)
    (hc : v.ClosedCycles) (hto : v.toBC = τ_p)
    (hsl : ¬ v.IsSharedLoan) (hfml : ¬ v.IsFakeMutLoan) :
    UpdateViewOutcome D Δ Γ Α τ_p τ_n v [] τ_n :=
  .inl ⟨[], Α, v, .base rfl rfl, rfl, hw, hl, Value.NoBareCyclicMutLoan.of_closedCycles hc, hto, hsl, hfml,
    fun Ω pre => ⟨pre, PlaceEval.base (Ω := Ω) rfl rfl⟩,
    fun w ht => ⟨w, ht, .base rfl rfl⟩⟩

private theorem bcWrite_resLoan_inv {a b : Option Lifetime} {p c f value out : BC.Ty}
    {Pi : BC.PathElems}
    (h : BC.Ty.Write (.resLoan a p c b f) (.loan :: Pi) value out) :
    ∃ current, out = .resLoan a p current b f ∧ BC.Ty.Write c Pi value current := by
  cases h with
  | resLoan hv hp hout hi =>
      injection hv with ha' hp' hc' hb' hf'
      rw [BC.LftVar.monadLift_inj] at ha' hb'
      subst ha' hp' hc' hb' hf'
      cases hp; subst hout
      exact ⟨_, rfl, hi⟩
  | empty hp hout => cases hp
  | derefBox hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv
  | fieldTuple hv | fieldCons hv => cases hv

set_option maxRecDepth 2048 in
/-- Construct the exact physical/shared write selected by a BC access.
    Checked refinement is established by the environment consumers, without
    assuming the legacy `UpdateView` judgement can enter a reservation. -/
private theorem updateView_of_access {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τ_p : BC.Ty} {Α : BC.LftSet} {v : Value}
    {τ τ' τ_n : BC.Ty} {P : Projs} {Pi : BC.PathElems}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α)
    (hl : v.AllValidLifetimes Γ) (hclosed : v.ClosedCycles) (hto : v.toBC = τ)
    (htarget : τ_p.MatchAccess)
    (ha : BC.Ty.PlaceProj Γ τ P .immut τ_p Pi)
    (hwrite : BC.Ty.Write τ Pi τ_n τ') :
    UpdateViewOutcome D Δ Γ Α τ_p τ_n v P τ' := by
  subst τ
  cases v with
  | lit q l =>
      cases q with
      | none =>
          exact (ha.not_from_blocked htarget (by
            simp only [Value.toBC, BC.Ty.BlockedAdtAccess])).elim
      | some tag =>
          obtain ⟨s, transparent⟩ := tag
          cases transparent with
          | false =>
              exact (ha.not_from_blocked htarget (by
                simp only [Value.toBC, BC.Ty.BlockedAdtAccess])).elim
          | true =>
              simp only [Value.toBC] at ha
              cases ha with
              | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
              | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv
              | enterShrLoan hv | fieldTuple hv | fieldCons hv | enterResLoan hv => cases hv
  | ifThenElse s b child τ_i_0 other =>
      cases b with
      | false | true =>
          simp only [Value.toBC] at ha
          cases ha with
          | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
          | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv
          | enterShrLoan hv | fieldTuple hv | fieldCons hv | enterResLoan hv => cases hv
  | var | bot | activatedResBorrow =>
      exact (ha.not_from_blocked htarget (by simp only [Value.toBC, BC.Ty.BlockedAdtAccess])).elim
  | variants U n args vs V =>
      simp only [Value.toBC] at ha hwrite
      cases ha with
      | base hP hτ hPi =>
          subst P; subst Pi
          have houtput := bcWrite_nil_inv hwrite
          subst τ'
          exact UpdateViewOutcome.base hw hl hclosed (by simp only [Value.toBC, hτ])
            (by simp [Value.IsSharedLoan]) (by simp [Value.IsFakeMutLoan])
      | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv
      | enterShrLoan hv | fieldTuple hv | fieldCons hv | enterResLoan hv => cases hv
  | fnPtr f αs' τ_fn =>
      obtain ⟨n, C, τs_fn, τ_ret, rfl⟩ := hw.fnPtr_shape
      simp only [Value.toBC] at ha
      cases ha with
      | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
      | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv
      | enterShrLoan hv | fieldTuple hv | fieldCons hv | enterResLoan hv => cases hv
  | resBorrow res =>
      cases res with
      | false => exact ((hw.2.2.2.1 rfl).not_live hl.2.1).elim
      | true =>
          exact (ha.not_from_blocked htarget
            (by simp only [Value.toBC, BC.Ty.BlockedAdtAccess])).elim
  | cyclicMutLoan => exact hclosed.root_not_target.elim
  | cyclicResBorrow => exact hclosed.cyclicResBorrow_elim.elim
  | mutLoan vis ℓ a₀ a f ts =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hl.2.1).elim
      | true =>
          exact (ha.not_from_blocked htarget (by
            simp only [Value.toBC, BC.Ty.BlockedAdtAccess]
            exact fun hd => hd.not_live hl.2.1)).elim
  | virtualMutLoan a₀ a child f ts =>
      exact (ha.not_from_blocked htarget (by
        simp only [Value.toBC, BC.Ty.BlockedAdtAccess, BC.LftVar.toFree?.eq_1]
        exact fun hd => hd.not_live hl.2.1)).elim
  | cyclicResLoan vis ℓ Α_c b₀ b f ts child =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hl.2.1).elim
      | true =>
          exact (ha.not_from_blocked htarget (by
            simp only [Value.toBC, BC.Ty.BlockedAdtAccess, BC.LftVar.toFree?.eq_1]
            exact fun hd => hd.not_live hl.2.1)).elim
  | activatedResLoan a p c b f child =>
      exact (ha.not_from_blocked htarget (by
        simpa only [Value.toBC, BC.Ty.BlockedAdtAccess, BC.LftVar.toFree?_monadLift]
          using hw.1)).elim
  | deadMutBorrow a τ_p_0 p τ_c_0 c ov =>
      have hd : BC.LftDead Γ a := by
        cases ov with
        | none => exact hw.2.1
        | some _ => exact hw.2.1
      have hla : BC.LftValid Γ a := by
        cases ov with
        | none => exact hl.1
        | some _ => exact hl.1
      cases a with
      | some a => exact (hd.not_live (BC.LftValid_some.mp (hla))).elim
      | none =>
          exact (ha.not_from_blocked htarget (by
            simp only [Value.toBC, BC.Ty.BlockedAdtAccess, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none])).elim
  | deadShrBorrow a τ₀ t ov =>
      have hd : BC.LftDead Γ a := by
        cases ov with
        | none => exact hw.1
        | some _ => exact hw.1
      have hla : BC.LftValid Γ a := by
        cases ov with
        | none => exact hl.1
        | some _ => exact hl.1
      cases a with
      | some a => exact (hd.not_live (BC.LftValid_some.mp (hla))).elim
      | none =>
          exact (ha.not_from_blocked htarget (by
            simp only [Value.toBC, BC.Ty.BlockedAdtAccess, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none])).elim
  | cyclicMutBorrow ℓ Α_c a τ_p_0 p τ_c_0 c child =>
      cases a with
      | some a => exact (hw.2.1.not_live (BC.LftValid_some.mp (hl.1))).elim
      | none =>
          exact (ha.not_from_blocked htarget (by
            simp only [Value.toBC, BC.Ty.BlockedAdtAccess, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none])).elim
  | box child =>
      simp only [Value.toBC] at ha hwrite
      cases ha with
      | derefBox hv hP hPi ha =>
          cases hv; subst P; subst Pi
          obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_box_inv hwrite
          have hresult := updateView_of_access (v := child) hD hw hl (hclosed.unbox) rfl
            htarget ha hchildWrite
          apply hresult.map .deref (fun hr => .derefBox rfl rfl hr) (fun hr => hr)
            (fun hp => .derefBox rfl rfl hp) (fun R => rfl)
          intro w hw
          refine ⟨.box w, ?_, fun hr => .derefBox rfl rfl rfl hr⟩
          simp only [Value.toBC, hw]
      | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
      | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv | enterShrLoan hv
      | enterResLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | mutBorrow ℓ a₀ a p₀ p child =>
      simp only [Value.toBC] at ha hwrite
      cases a with
      | none => exact (ha.not_from_blocked htarget trivial).elim
      | some a =>
          cases ha with
          | derefMutBorrow hv hP hPi hk ha =>
              cases hv; subst P; subst Pi
              obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_mutBorrow_inv hwrite
              have hresult := updateView_of_access hD hw.2.2.2.1 hl.2.2.2.2
                (hclosed.child (e := .deref) trivial rfl) rfl htarget ha hchildWrite
              apply hresult.map .deref (fun hr => .derefMutBorrow rfl rfl hr) (fun hr => hr)
                (fun hp => .derefMutBorrow rfl rfl (.inr (.inl rfl)) hp) (fun R => rfl)
              intro w hw
              refine ⟨.mutBorrow ℓ a₀ (some a) p₀ p w, ?_, fun hr => .derefMutBorrow rfl rfl rfl hr⟩
              simp only [Value.toBC, hw]
          | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
          | derefBox hv | derefShrBorrow hv | enterMutLoan hv | enterShrLoan hv
          | enterResLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | shrBorrow ℓ a₀ initial a current =>
      simp only [Value.toBC] at ha hwrite
      cases a with
      | none => exact (ha.not_from_blocked htarget trivial).elim
      | some a =>
          cases ha with
          | derefShrBorrow hv hP hPi hk ha =>
              cases hv; subst P; subst Pi
              obtain ⟨out, rfl, hw⟩ := bcWrite_shrBorrow_inv hwrite
              refine .inr ⟨[], ℓ, a₀, initial, some a, current, out, _, _,
                .base rfl rfl, rfl, by simp, ha, hw, ?_, ?_⟩
              · intro Ω pre w π hp
                have heq : pre ++ ([] : PathElems) = pre := by
                  cases pre with
                  | mk i R =>
                      change Path.mk i (R ++ []) = Path.mk i R
                      exact congrArg (Path.mk i) (List.append_nil R)
                simpa only [heq] using hp
              · intro initial' hb ht
                exact ⟨.shrBorrow ℓ a₀ initial' (some a) out, by simp only [Value.toBC], .base rfl rfl⟩
          | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
          | derefBox hv | derefMutBorrow hv | enterMutLoan hv | enterShrLoan hv
          | enterResLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | resLoan res ℓ a₀ a p child vis b₀ b f ts =>
      cases vis with
      | false => exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hl.2.2.1).elim
      | true =>
          cases res with
          | false =>
              exact (ha.not_from_blocked htarget (by
                simp only [Value.toBC, BC.Ty.BlockedAdtAccess, BC.LftVar.toFree?_monadLift]
                exact fun hd => (hd.leDead hw.2.1).not_live hl.2.2.1)).elim
          | true =>
              simp only [Value.toBC] at ha hwrite
              cases ha with
              | enterResLoan hv hα hk hP hPi ha =>
                  injection hv with ha' hp' hc' hb' hf'
                  rw [BC.LftVar.monadLift_inj] at ha' hb'
                  subst ha' hp' hc' hb' hf'; subst P; subst Pi
                  obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_resLoan_inv hwrite
                  have hresult := updateView_of_access hD hw.2.2.2.1 hl.2.2.2.2.1
                    (hclosed.child (e := .loan) trivial rfl) rfl htarget ha hchildWrite
                  apply hresult.map .loan (fun hr => .resLoan rfl rfl hr) (fun hr => hr)
                    (fun hp => .enterReservedLoan rfl (.inr (.inl rfl)) hp) (fun R => rfl)
                  intro w hw
                  refine ⟨.resLoan true ℓ a₀ a p w true b₀ b f ts, ?_, fun hr => .resLoan rfl rfl rfl hr⟩
                  simp only [Value.toBC, hw]
              | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
              | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv
              | enterShrLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | shrLoan vis ℓ a child =>
      cases vis with
      | false =>
          simp only [Value.toBC] at ha hwrite
          have hresult := updateView_of_access hD hw.2 hl.2
            (hclosed.child (e := .loan) trivial rfl) rfl htarget ha hwrite
          apply hresult.map .loan (fun hr => .shrLoan rfl rfl hr) (fun hr => hr)
            (fun hp => .enterSharedLoan rfl (by decide) hp) (fun R => rfl)
          intro w hw
          exact ⟨.shrLoan false ℓ a w, by simpa only [Value.toBC] using hw, fun hr => .shrLoan rfl rfl rfl hr⟩
      | true =>
          simp only [Value.toBC] at ha hwrite
          cases ha with
          | enterShrLoan hv hk hP hPi ha =>
              injection hv with ha' hc'
              rw [BC.LftVar.monadLift_inj] at ha'
              subst ha' hc'; subst P; subst Pi
              obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_shrLoan_inv hwrite
              have hresult := updateView_of_access hD hw.2 hl.2
                (hclosed.child (e := .loan) trivial rfl) rfl htarget ha hchildWrite
              apply hresult.map .loan (fun hr => .shrLoan rfl rfl hr) (fun hr => hr)
                (fun hp => .enterSharedLoan rfl (by decide) hp) (fun R => rfl)
              intro w hw
              refine ⟨.shrLoan true ℓ a w, ?_, fun hr => .shrLoan rfl rfl rfl hr⟩
              simp only [Value.toBC, hw]
          | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
          | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv
          | enterResLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | fakeMutLoan a child =>
      simp only [Value.toBC] at ha hwrite
      cases ha with
      | enterMutLoan hv hd hP hPi ha =>
          injection hv with ha' hc'
          rw [BC.LftVar.monadLift_inj] at ha'
          subst ha' hc'; subst P; subst Pi
          obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_mutLoan_inv hwrite
          have hresult := updateView_of_access (v := child) hD hw hl.2
            (hclosed.child (e := .loan) trivial rfl) rfl htarget ha hchildWrite
          apply hresult.map .loan (fun hr => .fakeMutLoan rfl rfl hr) (fun hr => ⟨hd, hr⟩)
            (fun hp => .enterFakeMutLoan rfl hp) (fun R => rfl)
          intro w hw
          refine ⟨.fakeMutLoan a w, ?_, fun hr => .fakeMutLoan rfl rfl rfl hr⟩
          simp only [Value.toBC, hw]
      | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
      | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterShrLoan hv
      | enterResLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | tuple vs =>
      simp only [Value.toBC] at ha hwrite
      cases ha with
      | fieldTuple hv hget hP hPi ha =>
          cases hv; subst P; subst Pi
          rename_i leaf i P Pi
          obtain ⟨hindex, he⟩ := List.getElem?_eq_some_iff.mp hget
          have hiv : i < vs.length := by simpa only [List.length_map] using hindex
          have hleaf : vs[i].toBC = leaf := by simpa only [List.getElem_map] using he
          obtain ⟨old, out, hget', rfl, hchildWrite⟩ := bcWrite_tuple_inv hwrite
          cases Option.some.inj (hget.symm.trans hget')
          have hresult := updateView_of_access hD (Values.WellFormed.get hw i hiv)
            (Values.AllValidLifetimes.get hl i hiv)
            (hclosed.child (e := .field i) trivial
              (by simpa only [Value.childAt] using List.getElem?_eq_getElem hiv))
            hleaf htarget ha hchildWrite
          apply hresult.map (.field i)
            (fun hr => .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl hr)
            (fun hr => ⟨hiv, hr⟩)
            (fun hp => .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl hp)
            (fun R => by simp only [Value.alphaAt, List.getElem?_eq_getElem hiv])
          intro w hw
          refine ⟨.tuple (vs.set i w), ?_, fun hr =>
            .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl rfl hr⟩
          simp only [Value.toBC, List.map_set, hw]
      | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
      | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv
      | enterShrLoan hv | enterResLoan hv | fieldCons hv => cases hv
  | adt U n cons as args vs =>
      cases cons with
      | false =>
          cases as with
          | none =>
              obtain ⟨⟨Td, hT, hshape, hrest⟩, htail⟩ := hw
              cases hshape.mpr rfl
          | some as =>
              simp only [Value.toBC] at ha hwrite
              cases ha with
              | base hP hτ hPi =>
                  subst P; subst Pi
                  have houtput := bcWrite_nil_inv hwrite
                  subst τ'
                  exact UpdateViewOutcome.base hw hl hclosed
                    (by simpa only [Value.toBC] using hτ.symm)
                    (by simp [Value.IsSharedLoan]) (by simp [Value.IsFakeMutLoan])
              | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv
              | enterShrLoan hv | enterResLoan hv | fieldTuple hv | fieldCons hv => cases hv
      | true =>
          simp only [Value.toBC] at ha hwrite
          cases ha with
          | fieldCons hv hget hP hPi ha =>
              cases hv; subst P; subst Pi
              rename_i leaf i P Pi
              obtain ⟨hindex, he⟩ := List.getElem?_eq_some_iff.mp hget
              have hiv : i < vs.length := by simpa only [List.length_map] using hindex
              have hleaf : vs[i].toBC = leaf := by simpa only [List.getElem_map] using he
              obtain ⟨old, out, hget', rfl, hchildWrite⟩ := bcWrite_cons_inv hwrite
              cases Option.some.inj (hget.symm.trans hget')
              have hvl : Values.AllValidLifetimes Γ vs := by
                cases as with
                | none => exact hl
                | some => exact hl.2.2
              have hresult := updateView_of_access hD (Values.WellFormed.get hw.2.1 i hiv)
                (Values.AllValidLifetimes.get hvl i hiv)
                (hclosed.child (e := .field i) trivial
                  (by simpa only [Value.childAt] using List.getElem?_eq_getElem hiv))
                hleaf htarget ha hchildWrite
              apply hresult.map (v := .adt U n true as args vs) (.field i)
                (fun hr => .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hr)
                (fun hr => ⟨hiv, hr⟩)
                (fun hp => .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hp)
                (fun R => by simp only [Value.alphaAt, List.getElem?_eq_getElem hiv])
              intro w hw
              refine ⟨.adt U n true as args (vs.set i w), ?_, fun hr =>
                .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl rfl hr⟩
              simp only [Value.toBC, List.map_set, hw]
          | base hp hτ hPi => rw [hτ] at htarget; exact (htarget : False).elim
          | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | enterMutLoan hv
          | enterShrLoan hv | enterResLoan hv | fieldTuple hv => cases hv
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega

/-- The specific shared borrow reached by an update descent, together with
    the continuation that writes a chosen initial view at that same node.
    Invariant preservation additionally requires actual linkage of that view. -/
def SharedViewUpdatePlaceOutcome (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (p : BC.Place) (τ_p τ_n : BC.Ty) (Ω_c : BC.Env) : Prop :=
  ∃ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
      (τ₀ : BC.Ty) (α : Option Lifetime) (σ σ' : BC.Ty) (Q : Projs)
      (Pi_b : BC.PathElems),
    EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α σ) ∧
    Ω.findVarPos p.var = some π_b.pos ∧
    (∀ root, Ω.lookup π_b.pos = some root →
      WriteRead root π_b.projs (.shrBorrow ℓ α₀ τ₀ α σ)) ∧
    (∀ root, Ω.lookup π_b.pos = some root →
      VisibleViewSpine Γ root π_b.projs (.shrBorrow ℓ α₀ τ₀ α σ)) ∧
    α ≠ none ∧
    BC.Ty.PlaceProj Γ σ Q .immut τ_p Pi_b ∧
    BC.Ty.Write σ Pi_b τ_n σ' ∧
    (∀ w π, PlaceEval Γ Ω π_b (.shrBorrow ℓ α₀ τ₀ α σ)
      (.deref :: Q) .immut w π → Place Γ Ω p .immut w π) ∧
    ∀ τ'₀,
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ σ' →
      ∃ Ω_l, Ω_l.toBC = Ω_c ∧
        EnvWrite Ω π_b (.shrBorrow ℓ α₀ τ'₀ α σ') Ω_l

/-- The descent records either a physical leaf at its actual enclosing index,
    or a shared leaf. Both continuations identify the exact environment write,
    so later preservation proofs can retain the chosen leaf's properties. -/
def UpdateViewPlaceOutcome (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (p : BC.Place) (τ_p τ_n : BC.Ty) (Ω_c : BC.Env) : Prop :=
  (∃ (π_w : Path) (Α_w : BC.LftSet) (w : Value),
    EnvRead Ω π_w w ∧
    Ω.findVarPos p.var = some π_w.pos ∧
    (∀ root, Ω.lookup π_w.pos = some root → WriteRead root π_w.projs w) ∧
    Α_w = Ω.alphaAt Γ π_w ∧
    w.WellFormed D Δ Γ Α_w ∧ w.AllValidLifetimes Γ ∧
    w.NoBareCyclicMutLoan ∧ w.toBC = τ_p ∧
    ¬ w.IsSharedLoan ∧ ¬ w.IsFakeMutLoan ∧
    (∃ π, Place Γ Ω p .immut w π) ∧
    ∀ w', w'.toBC = τ_n →
      ∃ Ω_l, Ω_l.toBC = Ω_c ∧
        EnvWrite Ω π_w w' Ω_l) ∨
  SharedViewUpdatePlaceOutcome D Δ Γ Ω p τ_p τ_n Ω_c

/-- Lift the value descent to the containing binding, preserving exact
    conversion without requiring a physical conversion at a shared leaf. -/
theorem updateViewPlace_of_access {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {τ_p : BC.Ty} {τ_n : BC.Ty}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut τ_p π) (htarget : τ_p.MatchAccess)
    (hwr : BC.Env.Write Ω.toBC π τ_n Ω_c) :
    UpdateViewPlaceOutcome D Δ Γ Ω p τ_p τ_n Ω_c := by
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
          have hout := (show UpdateViewOutcome D Δ Γ ∅
              τ_p τ_n v_b p.projs out_r from
            updateView_of_access hD hwf_b hal_b (hccE.root hlook_l)
              hto_eq htarget hacc_inner hwrite_r)
          have finish : ∀ {R w}, (∃ v_new,
                v_new.toBC = out_r ∧ Write v_b R w v_new) →
              ∃ Ω_l, Ω_l.toBC = Ω_c ∧
                EnvWrite Ω ⟨i_l, R⟩ w Ω_l := by
            rintro R w ⟨v_new, hto_new, hwrite⟩
            refine ⟨Ω.update i_l v_new, ?_, .base hlook_l hwrite rfl⟩
            subst hΩc
            obtain ⟨b_r, hget_r, hbrval⟩ := Option.map_eq_some_iff.mp hlook_wr
            obtain ⟨x_r, old_r'⟩ := b_r
            obtain ⟨b_lp, hget_l, hbval⟩ := Option.map_eq_some_iff.mp hlook_l
            subst hbval
            subst hbrval
            have hx : x_r = p.var := by
              rw [BC.Env.pos, List.findIdx?_eq_some_iff_getElem] at hfind_r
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
            ⟨R, ℓ, α₀, τ₀, α, σ_b, σ_b', Q, Pi_b,
              hread_b, hspine_b, hnonempty_b, hacc_b, hwr_b, hlift, hcont⟩
          · obtain ⟨π_w, hp_w⟩ := hp Ω ⟨i_l, []⟩
            refine Or.inl ⟨⟨i_l, R⟩, Α_w, w, .base hlook_l hr.toRead,
              hfind_l, ?_,
              by simpa only [Env.alphaAt, hlook_l] using hΑ,
              hwf, hal, hcyc, hto, hnsl, hnfml,
              ⟨π_w, .base hfind_l hlook_l hp_w⟩,
              fun w' hto => finish (hdone w' hto)⟩
            intro root hlook
            have heq := Option.some.inj (hlook_l.symm.trans hlook)
            subst root
            exact hr
          · refine Or.inr ⟨⟨i_l, R⟩, ℓ, α₀, τ₀, α, σ_b, σ_b', Q,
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
    (Ω : Env) (p : BC.Place) (v : Value) (τ_p τ_n : BC.Ty) (Ω_c : BC.Env) : Prop :=
  ∃ (π_w : Path) (w : Value) (Ω_l : Env),
    EnvRead Ω π_w v ∧
    Ω.findVarPos p.var = some π_w.pos ∧
    (∀ root, Ω.lookup π_w.pos = some root → WriteRead root π_w.projs v) ∧
    v.WellFormed D Δ Γ (Ω.alphaAt Γ π_w) ∧ v.toBC = τ_p ∧
    Subtype D Δ Γ (Ω.alphaAt Γ π_w) Ω.loanSet v w ∧ w.toBC = τ_n ∧
    w.AllValidLifetimes Γ ∧ w.WellFormed D Δ Γ (Ω.alphaAt Γ π_w) ∧
    w.MutLoanLinked D Δ Γ ∧ w.MutBorrowLinked D Δ Γ Ω ∧
    w.SharedBorrowLinked D Δ Γ Ω ∧
    EnvWrite Ω π_w w Ω_l ∧ Ω_l.toBC = Ω_c

private theorem coeLfts_inj {as bs : List (Option Lifetime)}
    (h : (do let a ← as; pure (BC.LftVar.ofOpt a) : List (Option BC.LftVar)) =
      (do let a ← bs; pure (BC.LftVar.ofOpt a))) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => rfl
    | cons b bs => cases h
  | cons a as ih => cases bs with
    | nil => cases h
    | cons b bs =>
        simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons,
          List.singleton_append, List.cons.injEq, BC.LftVar.ofOpt_inj] at h ih ⊢
        exact ⟨h.1, ih h.2⟩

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
    {τs τs₀ : List BC.Ty}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v)
    (hwr : BC.Env.Write Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    PhysicalViewUpdatePlaceResult D Δ Γ Ω p
      (.adt T c cons αs₀ τs₀ vs) (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c ∨
    SharedViewUpdatePlaceOutcome D Δ Γ Ω p (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  rcases updateViewPlace_of_access hD hinv hacc trivial hwr with
    ⟨π_w, Α_w, w, hr, hfind, hphysical, hΑ, hwf, hal, hcyc, hto, hnsl, hnfml,
      ⟨π', hp⟩, hcont⟩ |
    hshared
  · subst Α_w
    apply Value.toBC_cases hto
    case adt =>
        intros
        rename_i hv hτ
        injection hτ with hTeq hαeq hτeq
        subst hTeq hτeq
        obtain rfl := coeLfts_inj hαeq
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
        obtain ⟨Ω_l, hbc, hwrite⟩ := hcont w' hto
        exact Or.inl ⟨π_w, w', Ω_l, hr, hfind, hphysical, hwf, by simp only [Value.toBC, Option.getD_some],
          hsub, hto, hal', hwf', hml, hmb, hsb, hwrite, hbc⟩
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
    case litUntagged | litHidden =>
        intros
        rename_i hv hτ
        cases hτ
    case litVisible | ifThenElseTrue | ifThenElseFalse =>
        intros
        rename_i hτ
        cases hτ
    case tuple =>
        intros
        rename_i hv hτ hlen hfields
        cases hτ
    case variants =>
        intros
        rename_i hv hτ
        cases hτ
    case var | box | mutLoanVisible | cyclicMutLoanVisible | mutBorrow
        | deadMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
        | shrLoanVisible | shrBorrow | deadShrBorrow | cons | bot
        | resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable
        | activatedResLoan | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
        intros
        rename_i hτ
        cases hτ
    case cyclicResLoanHidden =>
        intro ℓ β₀ β f ts current hv hτ
        subst w
        have hd := hwf.2.1 rfl
        exact (hd.not_live hal.2.1).elim
    case resLoanHidden =>
        intro ℓ a₀ a p current b₀ b f ts hv hτ
        subst w
        exact (((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
    case fnPtr =>
        intro f τs' τ_fn τ_fn_0 hv hτ
        subst w
        obtain ⟨n, C, τs_fn, τ_ret, rfl⟩ := hwf.fnPtr_shape
        cases hτ
  · exact Or.inr hshared

/-- A physical leaf whose BC image is a set of variants is a set of variants. -/
private theorem physical_variants_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {w : Value} {T : String} {τs : List BC.Ty}
    {W : List (Option (List BC.Ty))}
    (hwf : w.WellFormed D Δ Γ Α) (hal : w.AllValidLifetimes Γ)
    (hcyc : w.NoBareCyclicMutLoan) (hnsl : ¬ w.IsSharedLoan)
    (hto : w.toBC = .variants T τs W) :
    ∃ c τs₀ vs V, w = .variants T c τs₀ vs V ∧
      W = V.set c (some (vs.map Value.toBC)) ∧ τs₀ = τs := by
  apply Value.toBC_cases hto
  case variants =>
      intro T₀ c τs₀ vs V hv hτ
      injection hτ with hT hτs hV
      subst hT hτs
      exact ⟨c, _, vs, V, hv, hV, rfl⟩
  case mutLoanHidden =>
      intros
      rename_i hv hτ
      have hh : w.HiddenMutLoan (.variants T τs W) := ⟨_, _, _, _, _, hv, hτ.symm⟩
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
  case litUntagged | litHidden | adt =>
      intros
      rename_i hv hτ
      cases hτ
  case litVisible | ifThenElseTrue | ifThenElseFalse =>
      intros
      rename_i hτ
      cases hτ
  case tuple =>
      intros
      rename_i hv hτ hlen hfields
      cases hτ
  case var | box | mutLoanVisible | cyclicMutLoanVisible | mutBorrow
      | deadMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | cons | bot
      | resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable
      | activatedResLoan | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
      intros
      rename_i hτ
      cases hτ
  case cyclicResLoanHidden =>
      intro ℓ β₀ β f ts current hv hτ
      subst w
      have hd := hwf.2.1 rfl
      exact (hd.not_live hal.2.1).elim
  case resLoanHidden =>
      intro ℓ a₀ a p current b₀ b f ts hv hτ
      subst w
      exact (((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
  case fnPtr =>
      intro f τs' τ_fn τ_fn_0 hv hτ
      subst w
      obtain ⟨n, C, τs_fn, τ_ret, rfl⟩ := hwf.fnPtr_shape
      cases hτ

/-- `updateViewPlace_construction` for `Eval-Match-Variants`: the place holds a
    set of variants of actual constructor `c`. Physically, the leaf is that set
    of variants, which becomes its constructor application with the same field
    values (`Value.retargetVariantsCons`); otherwise the update stops at a shared
    borrow. -/
theorem updateViewPlace_construction_variants {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {c : Nat} {τs τs₀ : List BC.Ty} {W V : List (Option (List BC.Ty))}
    {υs : List BC.Ty} {vs : List Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.variants T τs W) π)
    (hlk : BC.Variants.lookup W c = some υs)
    (hpl : Place Γ Ω p .immut (.variants T c τs₀ vs V) π_v)
    (hwr : BC.Env.Write Ω.toBC π (.cons T c τs υs) Ω_c) :
    PhysicalViewUpdatePlaceResult D Δ Γ Ω p
      (.variants T c τs₀ vs V) (.variants T τs W) (.cons T c τs υs) Ω_c ∨
    SharedViewUpdatePlaceOutcome D Δ Γ Ω p (.variants T τs W) (.cons T c τs υs) Ω_c := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  rcases updateViewPlace_of_access hD hinv hacc trivial hwr with
    ⟨π_w, Α_w, w, hr, hfind, hphysical, hΑ, hwf, hal, hcyc, hto, hnsl, -,
      ⟨π', hp⟩, hcont⟩ |
    hshared
  · subst Α_w
    obtain ⟨c', τs', vs', V', rfl, rfl, rfl⟩ := physical_variants_leaf hwf hal hcyc hnsl hto
    obtain ⟨heq, -⟩ := hp.variants_agree hΩ.toWellFormed hpl
    cases heq
    have hυs : υs = vs.map Value.toBC := by
      have hlt := BC.Variants.lt_length_of_lookup hlk
      rw [List.length_set] at hlt
      rw [BC.Variants.lookup_set_self hlt] at hlk
      exact (Option.some.inj hlk).symm
    subst hυs
    obtain ⟨w', hsub, hto', hal', hwf', hml, hmb, hsb⟩ :=
      Value.retargetVariantsCons hD hΩ hr hwf
    obtain ⟨Ω_l, hbc, hwrite⟩ := hcont w' hto'
    exact Or.inl ⟨π_w, w', Ω_l, hr, hfind, hphysical, hwf, hto, hsub, hto', hal', hwf', hml,
      hmb, hsb, hwrite, hbc⟩
  · exact Or.inr hshared

/-- At a set-of-variants access, a place holding an ADT value is never the physical
    leaf (whose BC image is a set of variants): its update stops at a shared borrow. -/
theorem updateViewPlace_adt_variants_shared {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {c : Nat} {cons : Bool} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Ty} {W : List (Option (List BC.Ty))}
    {vs : List Value} {π_v : Path} {τ_n : BC.Ty}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.variants T τs W) π)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v)
    (hwr : BC.Env.Write Ω.toBC π τ_n Ω_c) :
    SharedViewUpdatePlaceOutcome D Δ Γ Ω p (.variants T τs W) τ_n Ω_c := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  rcases updateViewPlace_of_access hD hinv hacc trivial hwr with
    ⟨π_w, Α_w, w, hr, hfind, hphysical, hΑ, hwf, hal, hcyc, hto, hnsl, -,
      ⟨π', hp⟩, hcont⟩ |
    hshared
  · subst Α_w
    obtain ⟨c', τs', vs', V', rfl, -, -⟩ := physical_variants_leaf hwf hal hcyc hnsl hto
    exact (hpl.adt_variants_absurd hΩ.toWellFormed hp).elim
  · exact hshared

/-- A completed physical branch is a checked refinement preserving the full
    invariant, counted acyclicity, and exact chosen BC environment. Its actual
    named write is retained for caller-frame preservation. -/
theorem PhysicalViewUpdatePlaceResult.refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l,
      Refine D Δ Γ Ω Ω_l ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.toBC = Ω_c ∧
      ∃ π_w w, Ω.findVarPos p.var = some π_w.pos ∧ EnvWrite Ω π_w w Ω_l := by
  obtain ⟨π_w, w, Ω_l, hr, hfind, hphysical, hwf, hto, hsub, htow,
    halw, hwfw, hml, hmb, hsb, hwrite, hbc⟩ := h
  have hwfBC := hwfw.toBC
  rw [htow] at hwfBC
  obtain ⟨T_d', hT', hlenτ, hc, hlen, hfields⟩ := (BC.Ty.WellFormedL.cons_iff.mp hwfBC).2.1
  have hdecl := hT'.unique hT
  subst T_d'
  have hsrc := hwf.toBC
  rw [hto] at hsrc
  obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := BC.Ty.WellFormedL.adt_iff.mp hsrc
  obtain rfl := hT.unique hd
  have hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' w.toBC v.toBC := by
    intro Γ' Α'
    rw [htow, hto]
    exact .consAdtOld rfl (by rw [coeLft_eq_map]) hT
      (by simpa only [coeLft_eq_map, List.length_map] using ha.symm) rfl (fun _ _ => .refl)
      hc rfl rfl (fun i hi => .refl) hlenτ.symm
  have hinv' :=
    hwrite.retarget_preserves hinv hfind hphysical hsub hback hwfw halw hmb hsb
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have href := hwrite.physicalRefine hwfΩ hfind hphysical hsub hback hwfw halw hmb hsb
  exact ⟨Ω_l, href, hinv', hbc, π_w, w, hfind, hwrite⟩

/-- The legacy physical update retains its invariant-preservation contract. -/
theorem PhysicalViewUpdatePlaceResult.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l,
      Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.toBC = Ω_c := by
  obtain ⟨Ω_l, hr, hi, he, -⟩ := h.refines hT hinv
  exact ⟨Ω_l, hi, he⟩

end BorrowCheck.LLBCA

end
