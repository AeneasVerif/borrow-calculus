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
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePhysical
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorView
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicSharedObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.VisibleViewSpine
public import BorrowCheck.BC.Proofs.ExtAdtChain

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
  ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value},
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
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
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
  | fieldCons hv hi hP hPi h | enterReservedLoan hv hl hk hP hPi hi => cases hv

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
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτp hσ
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
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hσ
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
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hσ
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
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hσ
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

/-- Inversion of a mutable loan seen as an ADT through extended subtyping in a live
    shared mode: the loan's payload is seen as the ADT. -/
private theorem extSubtype_mutLoan_adt_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m) {α : Option Lifetime} {σ : BC.Value}
    {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan α σ) (.adt T αs τs)) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m σ (.adt T αs τs) := by
  rcases h.mutLoan_source_inv hm with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, he⟩ |
    ⟨_, _, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, hs⟩ | ⟨_, _, _, _, _, he, _⟩ |
    ⟨_, _, _, _, he, _⟩
  case inl => cases he
  case inr.inl => cases he
  case inr.inr.inl => cases he
  case inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inr.inl => exact hs
  case inr.inr.inr.inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inr.inr.inr => cases he

/-- Inversion of a mutable loan seen as a constructor through extended subtyping in
    a live shared mode: the loan's payload is seen as the constructor. -/
private theorem extSubtype_mutLoan_cons_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m) {α : Option Lifetime} {σ : BC.Value}
    {T : String} {c : Nat} {τs fields : List BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan α σ) (.cons T c τs fields)) :
    BC.LftDead Γ α ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m σ (.cons T c τs fields) := by
  rcases h.mutLoan_source_inv hm with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, he⟩ |
    ⟨_, _, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨hd, hs⟩ | ⟨_, _, _, _, _, he, _⟩ |
    ⟨_, _, _, _, he, _⟩
  case inl => cases he
  case inr.inl => cases he
  case inr.inr.inl => cases he
  case inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inr.inl => exact ⟨hd, hs⟩
  case inr.inr.inr.inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inr.inr.inr => cases he

/-- A constructor view `X` of the constructor `c` of an ADT or constructor core, for the
    normalization of a view of an ADT value with hidden lifetimes `η⃗`: as `BC.CtorAt` in the
    mode `md`, except that at an ADT core the existential arguments are either above the mode
    lifetime (not in `shared-strict`) or the hidden lifetimes `η⃗` of the value. Proof-only. -/
private def AdtCtorView (D : BC.DeclCtx) (Γ : LftCtx) (md : BC.ExtSubtypeMode) (c : Nat)
    (ηs : List Lifetime) (core X : BC.Value) : Prop :=
  (∃ T τs F, core = .cons T c τs F ∧ X = .cons T c τs F) ∨
  (∃ (T : String) (αs : List (Option Lifetime)) (τs : List BC.Value) (T_d : BC.TypeDecl)
      (γs : List (Option Lifetime)),
    core = .adt T (αs.map BC.LftVar.ofOpt) τs ∧ D.HasTypeDecl T T_d ∧
    c < T_d.constructors.length ∧ γs.length = (T_d.ctorExists c).length ∧
    ((md ≠ .sharedStrict ∧ ∀ ρ, md = .sharedExists ρ → ∀ l (hl : l < γs.length),
        BC.LftGe Γ γs[l] ρ) ∨ γs = ηs.map some) ∧
    X = .cons T c τs (T_d.fieldTypes c αs τs γs))

private theorem AdtCtorView.ofStrict {D : BC.DeclCtx} {Γ : LftCtx} {md : BC.ExtSubtypeMode}
    {c : Nat} {ηs : List Lifetime} {core X : BC.Value}
    (h : AdtCtorView D Γ .sharedStrict c ηs core X) : AdtCtorView D Γ md c ηs core X := by
  rcases h with h | ⟨T, αs, τs, T_d, γs, hc, hT, hn, hlen, hb, hX⟩
  · exact Or.inl h
  · refine Or.inr ⟨T, αs, τs, T_d, γs, hc, hT, hn, hlen, ?_, hX⟩
    rcases hb with ⟨hne, -⟩ | hb
    · exact (hne rfl).elim
    · exact Or.inr hb

private theorem AdtCtorView.lower {D : BC.DeclCtx} {Γ : LftCtx} {md : BC.ExtSubtypeMode}
    {ρ ρ' : Option Lifetime} (hmd : md = .sharedExists ρ') (hle : BC.LftLe Γ ρ' ρ)
    {c : Nat} {ηs : List Lifetime} {core X : BC.Value}
    (h : AdtCtorView D Γ (.sharedExists ρ) c ηs core X) : AdtCtorView D Γ md c ηs core X := by
  rcases h with h | ⟨T, αs, τs, T_d, γs, hc, hT, hn, hlen, hb, hX⟩
  · exact Or.inl h
  · refine Or.inr ⟨T, αs, τs, T_d, γs, hc, hT, hn, hlen, ?_, hX⟩
    rcases hb with ⟨-, hb⟩ | hb
    · refine Or.inl ⟨by rw [hmd]; exact nofun, fun ρ₁ h₁ l hl => ?_⟩
      rw [hmd] at h₁
      cases h₁
      exact BC.LftLe.trans hle (hb ρ rfl l hl)
    · exact Or.inr hb

/-- In a shared mode `shared-exists(ρ^?)` where the hidden constraints of the ADT value hold,
    its hidden lifetimes are above `ρ^?`, so a constructor view is a `BC.CtorAt` view. -/
private theorem AdtCtorView.toCtorAt {D : BC.DeclCtx} {Γ : LftCtx} {ρ : Option Lifetime}
    {T' : String} {c : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs₀ : List BC.Value} {vs : List Value} {ηs : List Lifetime} {core X : BC.Value}
    (hshc : ∀ k ∈ Value.sharedHiddenConstraints Γ (.sharedExists ρ)
      (.adt T' c cons αs? τs₀ vs ηs), BC.LftLe Γ (some k.shorter) (some k.longer))
    (h : AdtCtorView D Γ (.sharedExists ρ) c ηs core X) :
    BC.CtorAt D Γ (.sharedExists ρ) c core X := by
  rcases h with h | ⟨T, αs, τs, T_d, γs, hc, hT, hn, hlen, hb, hX⟩
  · exact Or.inl h
  · refine Or.inr ⟨T, αs, τs, T_d, γs, hc, hT, hn, hlen, fun ρ₁ h₁ l hl => ?_, hX⟩
    cases h₁
    rcases hb with ⟨-, hb⟩ | rfl
    · exact hb ρ rfl l hl
    · simp only [List.getElem_map]
      cases ρ with
      | none => exact BC.LftLe.deadLe .empty
      | some r =>
          exact hshc _ (Value.sharedHiddenConstraints_adt_mem (ρ := r) (cons := cons) (αs? := αs?)
            (τs := τs₀) (vs := vs) (T := T') (n := c) l (by simpa using hl))

private theorem AdtCtorView.ofCtorAt {D : BC.DeclCtx} {Γ : LftCtx} {ρ : Option Lifetime}
    {c : Nat} {ηs : List Lifetime} {core X : BC.Value}
    (h : BC.CtorAt D Γ (.sharedExists ρ) c core X) :
    AdtCtorView D Γ (.sharedExists ρ) c ηs core X := by
  rcases h with h | ⟨T, αs, τs, T_d, γs, hc, hT, hn, hlen, hb, hX⟩
  · exact Or.inl h
  · exact Or.inr ⟨T, αs, τs, T_d, γs, hc, hT, hn, hlen, Or.inl ⟨nofun, hb⟩, hX⟩

/-- The outcome of normalizing a view `v ⊑ τ` at an ADT spine `τ`: a place evaluating to an ADT
    value `w` of constructor `c` seen, in the mode, at a constructor view `X` of the core of `τ`,
    `w` lying below `v` (the provenance of `v` in every mode is a provenance of `w`).
    Proof-only. -/
private def AdtNormOut (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (pre : Path)
    (root : Value) (P : Projs) (k : Capa) (md : BC.ExtSubtypeMode) (v : Value)
    (core : BC.Value) : Prop :=
  ∃ (w : Value) (π_v : Path) (c : Nat) (X : BC.Value),
    PlaceEval Γ Ω pre root P k w π_v ∧
    (∃ (T : String) (cons : Bool) (αs₀ : Option (List (Option Lifetime))) (τs₀ : List BC.Value)
        (vs : List Value) (ηs : List Lifetime),
      w = .adt T c cons αs₀ τs₀ vs ηs ∧ (∃ τsX F, X = .cons T c τsX F) ∧
      AdtCtorView D Γ md c ηs core X) ∧
    SharedSubtypeVT D Δ Γ md w X ∧
    ∀ m', Value.ShcProv Γ Ω m' v → Value.ShcProv Γ Ω m' w

private theorem AdtNormOut.wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {pre : Path} {root : Value} {P : Projs} {k : Capa} {md : BC.ExtSubtypeMode} {v u : Value}
    {core : BC.Value} (htr : ∀ m', Value.ShcProv Γ Ω m' v → Value.ShcProv Γ Ω m' u)
    (h : AdtNormOut D Δ Γ Ω pre root P k md u core) :
    AdtNormOut D Δ Γ Ω pre root P k md v core := by
  obtain ⟨w, π_v, c, X, hpe, hsh, hview, hT⟩ := h
  exact ⟨w, π_v, c, X, hpe, hsh, hview, fun m' h' => hT m' (htr m' h')⟩

private theorem AdtNormOut.ofStrict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {pre : Path} {root : Value} {P : Projs} {k : Capa} {md : BC.ExtSubtypeMode} {v : Value}
    {core : BC.Value} (hmd : md.IsShared) (hprov : Value.ShcProv Γ Ω md v)
    (h : AdtNormOut D Δ Γ Ω pre root P k .sharedStrict v core) :
    AdtNormOut D Δ Γ Ω pre root P k md v core := by
  obtain ⟨w, π_v, c, X, hpe, ⟨T, cons, αs₀, τs₀, vs, ηs, hw, hXn, hcv⟩, hview, hT⟩ := h
  exact ⟨w, π_v, c, X, hpe, ⟨T, cons, αs₀, τs₀, vs, ηs, hw, hXn, hcv.ofStrict⟩,
    SharedSubtypeVT.liftStrict Γ hmd ((hT md hprov).satBelowMode.shc) hview, hT⟩

private theorem AdtNormOut.lower {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {pre : Path} {root : Value} {P : Projs} {k : Capa} {md : BC.ExtSubtypeMode}
    {ρ ρ' : Option Lifetime} (hmd : md = .sharedExists ρ') (hle : BC.LftLe Γ ρ' ρ) {v : Value}
    {core : BC.Value} (h : AdtNormOut D Δ Γ Ω pre root P k (.sharedExists ρ) v core) :
    AdtNormOut D Δ Γ Ω pre root P k md v core := by
  obtain ⟨w, π_v, c, X, hpe, ⟨T, cons, αs₀, τs₀, vs, ηs, hw, hXn, hcv⟩, hview, hT⟩ := h
  exact ⟨w, π_v, c, X, hpe, ⟨T, cons, αs₀, τs₀, vs, ηs, hw, hXn, hcv.lower hmd hle⟩,
    .lower hmd hle hview, hT⟩

/-- `PlaceEval.normalize_adt_aux` generalised from an ADT target to an ADT spine
    (`BC.Value.AdtSpine`): the outcome is a constructor view of the core of the target
    (`AdtNormOut`). Through SharedSubtype-Exists-Subsume the constructor view of the source of the
    absorbed BC steps is carried along them (`BC.ExtSubtype.ctorAt_forward`); below a dead mutable
    loan the view is in `shared-strict` and is lifted back by the provenance of the value. -/
private theorem PlaceEval.normalize_adtSpine_aux {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {pre ρ : Path} {root : Value} {P : Projs} {k : Capa}
      {v : Value} {π : Path}
      {τ : BC.Value} {md : BC.ExtSubtypeMode}
      {U : List (Option Lifetime)},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    (k = .immut ∨ ∃ γ, k = .deref γ) →
    ExtModeLive Γ md →
    EnvRead Ω ρ root →
    PlaceEval Γ Ω pre root P k v π →
    SharedSubtypeVTB D Δ U Γ md v τ →
    Value.ShcProv Γ Ω md v →
    Value.BoundsVisible Γ U → Value.ShcProvU Γ Ω U v →
    Value.AllValidLifetimes Γ v →
    Env.ZeroReach Ω V v →
    τ.AdtSpine Γ → AdtNormOut D Δ Γ Ω pre root P k md v τ.shrCore := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
    intro Γ Ω V pre ρ root P k v π τ md U
      hwf hacyc hVsub hVcard hcap hmd hroot hpl hrel hprov hvis hprovU hal hzr hsp
    induction hrel generalizing pre ρ root P k π with
    | @cons _ _ _ _ _ T n cons αs? τs τs' vs ηs μs hv ht hlenτ hc hlen hcomp _ =>
        subst hv ht
        exact ⟨_, π, n, _, hpl, ⟨T, cons, αs?, τs, vs, ηs, rfl, ⟨_, _, rfl⟩,
          Or.inl ⟨T, τs', μs, rfl, rfl⟩⟩,
          (SharedSubtypeVTB.cons rfl rfl hlenτ hc hlen hcomp).toVT, fun _ h' => h'⟩
    | @adt _ _ _ _ _ T T_d n cons αs? τs αs' τs' τf vs ηs hv ht hT hlenα hlenτ hcompat hn hη
        hηρ hfields hlen htyping _ =>
        subst hv ht
        refine ⟨_, π, n, _, hpl, ⟨T, cons, αs?, τs, vs, ηs, rfl, ⟨_, _, rfl⟩,
          Or.inr ⟨T, αs', τs', T_d, ηs.map some, rfl, hT, hn, by simpa using hη, Or.inr rfl,
            by rw [hfields]⟩⟩, ?_, fun _ h' => h'⟩
        exact (SharedSubtypeVTB.cons rfl rfl hlenτ hcompat hlen
          fun k hk => htyping k hk (by omega)).toVT
    | @adtView _ _ _ _ _ ρ₀ T T_d n cons αs? τs αs' τs' τf vs ηs hv ht hmode hT hlenα hlenτ
        hcompat hn hfields hlen htyping _ =>
        subst hv ht
        refine ⟨_, π, n, _, hpl, ⟨T, cons, αs?, τs, vs, ηs, rfl, ⟨_, _, rfl⟩,
          Or.inr ⟨T, αs', τs', T_d, T_d.existsArgs n ρ₀, rfl, hT, hn,
            by simp [BC.TypeDecl.existsArgs], Or.inl ⟨by rw [hmode]; exact nofun,
              fun ρ₁ h₁ l hl => ?_⟩, by rw [hfields]⟩⟩, ?_, fun _ h' => h'⟩
        · rw [hmode] at h₁
          cases h₁
          simp only [BC.TypeDecl.existsArgs, List.getElem_replicate]
          exact BC.LftLe.refl rfl
        · exact (SharedSubtypeVTB.cons rfl rfl hlenτ hcompat hlen
            fun k hk => htyping k hk (by omega)).toVT
    | lower hmρ hle hU _ ih =>
        have hmdρ : ExtModeLive _ (.sharedExists _) :=
          ⟨BC.ExtSubtypeMode.isShared_sharedExists _, fun _ h hd => by
            cases h
            exact hmd.2 _ hmρ (BC.LftDead.leDead hd hle)⟩
        exact (ih hwf hcap hmdρ hroot hpl (hprovU.prov hvis hU) hvis hprovU hal hzr hsp).lower hmρ hle
    | existsSubsume hm' hi hs ih =>
        obtain ⟨ρ_l, hread_l⟩ := hpl.outputEnvRead hroot
        obtain ⟨_, hvw⟩ := hwf.wellFormed_of_envRead hread_l
        have hsp₁ := hs.adtSpine_back hmd.2 hsp
        obtain ⟨w, π_v, c, X, hpe, ⟨T, cons, αs₀, τs₀, vs, ηs, rfl, ⟨τsX, F, rfl⟩, hcv⟩, hview,
          hT⟩ := ih hwf hcap hmd hroot hpl hprov hvis hprovU hal hzr hsp₁
        subst hm'
        have hcat := hcv.toCtorAt ((hT _ hprov).satBelowMode.shc)
        obtain ⟨Y, hkept, hY, hstep⟩ := hs.ctorAt_forward hwf.declsWf hmd.1 ⟨rfl, rfl⟩ hmd.2
          (Or.inl rfl) (hi.toVT.wellFormedWF hwf.declsWf hvw) hsp hcat
        obtain ⟨τsY, FY, rfl⟩ := hkept T τsX F rfl
        exact ⟨_, π_v, c, _, hpe, ⟨T, cons, αs₀, τs₀, vs, ηs, rfl, ⟨τsY, FY, rfl⟩,
          AdtCtorView.ofCtorAt hY⟩, .existsSubsume rfl hview hstep, hT⟩
    | mutLoanRight ht _ ih =>
        subst ht
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
        rw [LftCtx.kill_eq_of_dead hsp.1] at ih
        exact (ih hwf hcap (ExtModeLive.sharedStrict _) hroot hpl Value.ShcProv.sharedStrict hvis
          hprovU hal hzr hsp.2).ofStrict hmd.1 hprov
    | shrLoanRight ht _ ih =>
        subst ht
        exact ih hwf hcap hmd hroot hpl hprov hvis hprovU hal hzr hsp
    | resLoanDeadRight ht _ _ _ _ ih =>
        subst ht
        exact ih hwf hcap hmd hroot hpl hprov hvis hprovU hal hzr hsp
    | botEnter hv h ih =>
        subst hv
        exact (ih hwf hcap hmd hroot
          (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl)))
          (hprov.child (e := .bot) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis
          (hprovU.child (e := .bot) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal
          (hzr.elem (Read.bot rfl rfl (.base rfl rfl)) rfl) hsp)
          |>.wrap (fun _ h' => (h'.child (e := .bot) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | shrLoanLeft hv h ih =>
        subst hv
        have hnotMut : k ≠ .mut := by
          rcases hcap with rfl | ⟨γ, rfl⟩
          · decide
          · simp
        exact (ih hwf hcap hmd hroot
          (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.shrLoan rfl rfl (.base rfl rfl)) rfl) hsp)
          |>.wrap (fun _ h' => (h'.child (e := .loan) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | virtualMutLoanSkip hv h ih =>
        subst hv
        exact (ih hwf hcap hmd hroot
          (hpl.then_empty (.enterVirtualMutLoan rfl hcap (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2.2.1
          (hzr.elem (Read.virtualMutLoan rfl rfl (.base rfl rfl)) rfl) hsp)
          |>.wrap (fun _ h' => (h'.child (e := .loan) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | fakeMutLoanSkip hv h ih =>
        subst hv
        exact (ih hwf hcap hmd hroot
          (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.fakeMutLoan rfl rfl (.base rfl rfl)) rfl) hsp)
          |>.wrap (fun _ h' => (h'.child (e := .loan) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | activatedResLoanSkip hv h ih =>
        subst hv
        exact (ih hwf hcap hmd hroot
          (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2.2.1
          (hzr.elem (Read.activatedResLoan rfl rfl (.base rfl rfl)) rfl) hsp)
          |>.wrap (fun _ h' => (h'.child (e := .loan) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | ghost hv h ih =>
        subst hv
        exact (ih hwf hcap hmd hroot
          (hpl.then_empty (.enterGhost rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) (by simpa only [Value.AllValidLifetimes] using hal)
          (hzr.elem (Read.ghost rfl rfl (.base rfl rfl)) rfl) hsp)
          |>.wrap (fun _ h' => (h'.child (e := .loan) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | activatedResBorrowSkip hv h ih =>
        subst hv
        exact (ih hwf hcap hmd hroot
          (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2.2.1
          (hzr.elem (Read.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) hsp)
          |>.wrap (fun _ h' => (h'.child (e := .loan) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | shrLoan hv ht h ih =>
        subst hv ht
        have hnotMut : k ≠ .mut := by
          rcases hcap with rfl | ⟨γ, rfl⟩
          · decide
          · simp
        exact (ih hwf hcap hmd hroot
          (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.shrLoan rfl rfl (.base rfl rfl)) rfl) hsp)
          |>.wrap (fun _ h' => (h'.child (e := .loan) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | activatedResLoan hv ht _ _ _ h ih =>
        subst hv ht
        exact (ih hwf hcap hmd hroot
          (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2.2.1
          (hzr.elem (Read.activatedResLoan rfl rfl (.base rfl rfl)) rfl) hsp)
          |>.wrap (fun _ h' => (h'.child (e := .loan) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | fakeMutLoan hv ht _ h ih =>
        subst hv ht
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
        have hprovC := (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp))
        have out := ih hwf hcap hmd.strict hroot
          (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl)))
          (by rw [hmd.1.strict_eq]; exact Value.ShcProv.sharedStrict) hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.fakeMutLoan rfl rfl (.base rfl rfl)) rfl) hsp.2
        rw [hmd.1.strict_eq] at out
        exact (out.ofStrict hmd.1 hprovC)
          |>.wrap (fun _ h' => (h'.child (e := .loan) rfl
            (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | fakeMutLoanExists hv ht _ _ h ih =>
        subst hv ht
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
        have hprovC := (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp))
        exact ((ih hwf hcap (ExtModeLive.sharedStrict _) hroot
          (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl)))
          Value.ShcProv.sharedStrict hvis
          (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.fakeMutLoan rfl rfl (.base rfl rfl)) rfl) hsp.2).ofStrict hmd.1 hprovC).wrap
          (fun _ h' => (h'.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp)
            (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)))
    | resLoan hv _ hb _ _ _ hs _ =>
        subst hv
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact ((hd.1.leDead hb).not_live hal.2.2.1).elim
    | resLoanExists _ hρ _ _ _ hb _ _ _ hs _ =>
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact (hmd.2 _ hρ (hd.1.leDead hb)).elim
    | cyclicResLoan hv hb _ hs =>
        subst hv
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact ((hd.1.leDead hb).not_live hal.1).elim
    | cyclicResLoanExists _ hρ hb _ hs =>
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact (hmd.2 _ hρ (hd.1.leDead hb)).elim
    | resBorrow _ _ _ _ _ hs | resBorrowExists _ _ _ _ _ _ hs =>
        have hd := hs.adtSpine_back hmd.2 hsp
        simp [BC.Value.AdtSpine] at hd
    | mutLoan hv hle _ hs | virtualMutLoan hv hle _ hs =>
        subst hv
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact (not_dead_of_live_le hal.1 hle hd.1).elim
    | mutLoanExists _ hρ hle _ hs | virtualMutLoanExists _ hρ hle _ hs =>
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact (hmd.2 _ hρ (hd.1.leDead hle)).elim
    | @cyclicMutLoan Uc Γ m v target vis ℓ Α_c α β_v τ_f τ_view τ_seq hv hmem hs =>
        subst v
        -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the
        -- pinned relation `pn` (reference 30384077). Missing: the head inversion of a `Pin` at a
        -- mutable-loan source (the argument below still uses a single extended-subtyping step).
        have hs := (sorry : ∀ {Γ' : BC.LftCtx} {m' : BC.ExtSubtypeMode} {a b : BC.Value},
          Pin D Δ (.ext Γ') ∅ m' a b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m' a b) hs
        have hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_view target :=
          BC.ExtSubtype.trans_ext
            (BC.SharedSubtype.toExt hmd.1 (.sharedMutLoanRight rfl rfl rfl (.refl rfl))) hs
        have hloanId :
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq).toMutOrCyclicLoan = some ℓ := rfl
        obtain ⟨ρ_l, hread_l⟩ := hpl.outputEnvRead hroot
        obtain ⟨Α, hcmlWf⟩ := hwf.wellFormed_of_envRead hread_l
        obtain ⟨π_b, β_b, τ_bp_0, τ_bp, τ_bc_0, τ_bc, v_c, hborrow, -⟩ :=
          hwf.cmlToCmb hread_l
        have hreadC := hborrow.append
          (Read.cyclicMutBorrow
            (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_bp_0 τ_bp τ_bc_0 τ_bc v_c) rfl rfl (.base rfl rfl))
        have halC := hwf.allLive_read hreadC
        obtain ⟨Α_c, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
        have hprovC : Value.ShcProv Γ Ω m v_c := hprov.cml_content hborrow
        have hprovUC : Value.ShcProvU Γ Ω Uc v_c := hprovU.cml_content hborrow
        have hviewC : SharedSubtypeVTB _ _ Uc Γ m v_c _ :=
          SharedSubtypeVTB.liftStrict Γ hmd.1 hprovC.satBelowMode.shc
            ((HasType.sharedView BC.ExtSubtypeMode.isShared_sharedStrict hwf.declsWf
              Value.SatBelowMode.sharedStrict hwfC hcmlWf.2.2.1 hmem
              (hwf.toWellFormed.cmbContent_hasType hread_l hborrow)).toVTB_strict rfl [])
        have hrelC := SharedSubtypeVTB.trans hmd.1 hwf.declsWf hwfC
            hprovC.satBelowMode (hprovUC.satBelowModes hvis) (fun _ _ => halC)
            hviewC hsub
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread_l.loanSet_subset
            (by simpa [Value.loanSet] using Value.toMutOrCyclicLoan_mem_loans hloanId)
        exact (decrV _ (lt_of_lt_of_le
            (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
          hwf hacyc (Env.ZeroReach.insert_subset hVsub hread_l hloanId)
          (le_refl _) hcap hmd hroot
          (hpl.then_empty (.cyclicMutLoan rfl hborrow (.base rfl rfl)))
          hrelC hprovC hvis hprovUC halC (Env.ZeroReach.jump hzr hborrow rfl hloanId) hsp).wrap
          (fun _ h' => h'.cml_content hborrow)
    | lit _ ht | var _ ht | tuple _ ht | mutBorrow _ ht | mutBorrowExists _ ht
    | cyclicMutBorrow _ ht | cyclicMutBorrowExists _ ht | deadMutBorrow _ ht
    | deadMutBorrowExists _ ht | shrBorrow _ ht | deadShrBorrow _ ht | box _ ht | botBot _ ht
    | activatedResBorrow _ ht | cyclicResBorrow _ ht | cyclicResBorrowExists _ ht
    | symbolicElim _ ht | symbolicSubtype _ ht | ifThenElseTrue _ ht | ifThenElseFalse _ ht
    | fnPtr _ ht =>
        subst ht
        simp [BC.Value.AdtSpine] at hsp
    | bot ht _ | resBorrowRight ht _ =>
        subst ht
        simp [BC.Value.AdtSpine] at hsp

/-- **The place a `match` accesses evaluates to a constructor application.**

    BC's `Eval-Match-Adt` accesses exactly `Τ⟨ᾱ?, τ̄⟩` at `immut`.
    `access_shared` (`Sim/Rvalue/SharedAccess.lean`) mirrors that access and
    relates the two by `SharedSubtypeVT` in a live shared mode; this lemma
    normalizes the value it returns to the ADT underneath, which `Value.WellFormed`
    forces to carry a constructor index. The constructor view instantiates the
    existential lifetimes of the constructor with some `γ⃗` (the hidden lifetimes of
    the value for `SharedSubtype-Adt`, `ρ^?` for `SharedSubtype-Adt-View`).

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
      {αs : List (Option Lifetime)} {τs : List BC.Value} {md : BC.ExtSubtypeMode}
      {U : List (Option Lifetime)},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    D.HasTypeDecl T T_d →
    (k = .immut ∨ ∃ γ, k = .deref γ) →
    ExtModeLive Γ md →
    EnvRead Ω ρ root →
    PlaceEval Γ Ω pre root P k v π →
    SharedSubtypeVTB D Δ U Γ md v (.adt T αs τs) →
    Value.ShcProv Γ Ω md v →
    Value.BoundsVisible Γ U → Value.ShcProvU Γ Ω U v →
    Value.AllValidLifetimes Γ v →
    Env.ZeroReach Ω V v →
    ∃ (c : Nat) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (ηs : List Lifetime) (π_v : Path)
      (γs : List (Option Lifetime)),
      c < T_d.constructors.length ∧
      PlaceEval Γ Ω pre root P k (.adt T c cons αs₀ τs₀ vs ηs) π_v ∧
      SharedSubtypeVT D Δ Γ md (.adt T c cons αs₀ τs₀ vs ηs)
        (.cons T c τs (T_d.fieldTypes c αs τs γs)) := by
  intro m Γ Ω V pre ρ root P k v π T T_d αs τs md U hwf hacyc hVsub hVcard hT hcap hmd hroot hpl
    hrel hprov hvis hprovU hal hzr
  rw [coeLft_eq_map] at hrel
  obtain ⟨w, π_v, c, X, hpe, ⟨T', cons, αs₀, τs₀, vs, ηs, rfl, ⟨τsX, F, rfl⟩, hcv⟩, hview, -⟩ :=
    PlaceEval.normalize_adtSpine_aux m hwf hacyc hVsub hVcard hcap hmd hroot hpl hrel hprov hvis
      hprovU hal hzr trivial
  rcases hcv with ⟨_, _, _, he, -⟩ | ⟨T₁, αs₁, τs₁, T_d₁, γs, he, hT₁, hc, -, -, hX⟩
  · simp [BC.Value.shrCore] at he
  · simp only [BC.Value.shrCore] at he
    injection he with h₁ h₂ h₃
    rw [BC.LftVar.map_ofOpt_inj] at h₂
    subst h₁ h₂ h₃
    cases hT₁.unique hT
    injection hX with hT' _ hτs hF
    subst hT' hτs hF
    exact ⟨c, cons, αs₀, τs₀, vs, ηs, π_v, γs, hc, hpe, hview⟩

private theorem Place.normalize_adt_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId} {p : BC.Place}
    {v : Value} {π : Path} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {md : BC.ExtSubtypeMode}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hVsub : V ⊆ Ω.loanSet)
    (hVcard : Ω.loanSet.card - V.card ≤ m)
    (hT : D.HasTypeDecl T T_d) (hmd : ExtModeLive Γ md) (hpl : Place Γ Ω p .immut v π)
    {U : List (Option Lifetime)}
    (hrel : SharedSubtypeVTB D Δ U Γ md v (.adt T αs τs)) (hprov : Value.ShcProv Γ Ω md v)
    (hvis : Value.BoundsVisible Γ U) (hprovU : Value.ShcProvU Γ Ω U v)
    (hal : v.AllValidLifetimes Γ) (hzr : Env.ZeroReach Ω V v) :
    ∃ (c : Nat) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (ηs : List Lifetime) (π_v : Path)
      (γs : List (Option Lifetime)),
      c < T_d.constructors.length ∧
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs) π_v ∧
      SharedSubtypeVT D Δ Γ md (.adt T c cons αs₀ τs₀ vs ηs)
        (.cons T c τs (T_d.fieldTypes c αs τs γs)) := by
  cases hpl with
  | @base i root hfind hlook hpe =>
      have hroot : EnvRead Ω ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨c, cons, αs₀, τs₀, vs, ηs, π_v, γs, hc, hpe', hview⟩ :=
        hpe.normalize_adt_aux m hwf hacyc hVsub hVcard hT (Or.inl rfl) hmd hroot hrel hprov hvis hprovU
          hal hzr
      exact ⟨c, cons, αs₀, τs₀, vs, ηs, π_v, γs, hc, .base hfind hlook hpe', hview⟩

/-- `PlaceEval.normalize_cons_aux` generalised from a constructor target to a target which is an
    ADT spine (`BC.Value.AdtSpine`: dead loans above an ADT or constructor type) choosing the
    constructor `c` of `T` (`BC.Value.AdtChoice`): the BC steps absorbed by
    SharedSubtype-Exists-Subsume towards such a target start from such a target
    (`BC.ExtSubtype.adtSpine_back`, `BC.ExtSubtype.adtChoice_back`), the loan rules on the right
    peel dead loans (which do not change the context), and the place-transparent values seen at
    the matching loan type are entered. -/
theorem PlaceEval.normalize_choice_aux {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {pre ρ : Path} {root : Value} {P : Projs} {k : Capa}
      {v : Value} {π : Path} {T : String} {c : Nat}
      {τ : BC.Value} {md : BC.ExtSubtypeMode}
      {U : List (Option Lifetime)},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    (k = .immut ∨ ∃ γ, k = .deref γ) →
    ExtModeLive Γ md →
    EnvRead Ω ρ root →
    PlaceEval Γ Ω pre root P k v π →
    SharedSubtypeVTB D Δ U Γ md v τ →
    Value.ShcProv Γ Ω md v →
    Value.BoundsVisible Γ U → Value.ShcProvU Γ Ω U v →
    Value.AllValidLifetimes Γ v →
    Env.ZeroReach Ω V v →
    τ.AdtSpine Γ → τ.AdtChoice D T c →
    ∃ (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (ηs : List Lifetime) (π_v : Path),
      PlaceEval Γ Ω pre root P k (.adt T c cons αs₀ τs₀ vs ηs) π_v := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
    intro Γ Ω V pre ρ root P k v π T c τ md U
      hwf hacyc hVsub hVcard hcap hmd hroot hpl hrel hprov hvis hprovU hal hzr hsp hch
    induction hrel generalizing pre ρ root P k π with
    | cons hv ht =>
        subst hv ht
        obtain ⟨rfl, rfl⟩ := hch
        exact ⟨_, _, _, _, _, π, hpl⟩
    | @adt _ _ _ _ _ _ _ n _ _ _ _ _ _ _ _ hv ht hT' _ _ _ hn =>
        subst hv ht
        obtain ⟨rfl, rfl, T_d, hT, hone⟩ := hch
        cases hT'.unique hT
        obtain rfl : n = 0 := by omega
        exact ⟨_, _, _, _, _, π, hpl⟩
    | @adtView _ _ _ _ _ _ _ _ n _ _ _ _ _ _ _ _ hv ht _ hT' _ _ _ hn =>
        subst hv ht
        obtain ⟨rfl, rfl, T_d, hT, hone⟩ := hch
        cases hT'.unique hT
        obtain rfl : n = 0 := by omega
        exact ⟨_, _, _, _, _, π, hpl⟩
    | lower hmρ hle hU _ ih =>
        have hmdρ : ExtModeLive _ (.sharedExists _) :=
          ⟨BC.ExtSubtypeMode.isShared_sharedExists _, fun _ h hd => by
            cases h
            exact hmd.2 _ hmρ (BC.LftDead.leDead hd hle)⟩
        exact ih hwf hcap hmdρ hroot hpl (hprovU.prov hvis hU) hvis hprovU hal hzr hsp hch
    | existsSubsume _ _ hs ih =>
        exact ih hwf hcap hmd hroot hpl hprov hvis hprovU hal hzr (hs.adtSpine_back hmd.2 hsp)
          (hs.adtChoice_back hch)
    | mutLoanRight ht _ ih =>
        subst ht
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
        rw [LftCtx.kill_eq_of_dead hsp.1] at ih
        exact ih hwf hcap (ExtModeLive.sharedStrict _) hroot hpl Value.ShcProv.sharedStrict hvis
          hprovU hal hzr hsp.2 hch
    | shrLoanRight ht _ ih =>
        subst ht
        exact ih hwf hcap hmd hroot hpl hprov hvis hprovU hal hzr hsp hch
    | resLoanDeadRight ht _ _ _ _ ih =>
        subst ht
        exact ih hwf hcap hmd hroot hpl hprov hvis hprovU hal hzr hsp hch
    | botEnter hv h ih =>
        subst hv
        exact ih hwf hcap hmd hroot
          (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl)))
          (hprov.child (e := .bot) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis (hprovU.child (e := .bot) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal
          (hzr.elem (Read.bot rfl rfl (.base rfl rfl)) rfl) hsp hch
    | shrLoanLeft hv h ih =>
        subst hv
        have hnotMut : k ≠ .mut := by
          rcases hcap with rfl | ⟨γ, rfl⟩
          · decide
          · simp
        exact ih hwf hcap hmd hroot
          (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.shrLoan rfl rfl (.base rfl rfl)) rfl) hsp hch
    | shrLoan hv ht h ih =>
        subst hv ht
        have hnotMut : k ≠ .mut := by
          rcases hcap with rfl | ⟨γ, rfl⟩
          · decide
          · simp
        exact ih hwf hcap hmd hroot
          (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.shrLoan rfl rfl (.base rfl rfl)) rfl) hsp hch
    | virtualMutLoanSkip hv h ih =>
        subst hv
        exact ih hwf hcap hmd hroot
          (hpl.then_empty (.enterVirtualMutLoan rfl hcap (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2.2.1
          (hzr.elem (Read.virtualMutLoan rfl rfl (.base rfl rfl)) rfl) hsp hch
    | fakeMutLoanSkip hv h ih =>
        subst hv
        exact ih hwf hcap hmd hroot
          (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.fakeMutLoan rfl rfl (.base rfl rfl)) rfl) hsp hch
    | fakeMutLoan hv ht _ h ih =>
        subst hv ht
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
        exact ih hwf hcap hmd.strict hroot
          (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl)))
          (by rw [hmd.1.strict_eq]; exact Value.ShcProv.sharedStrict) hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.fakeMutLoan rfl rfl (.base rfl rfl)) rfl) hsp.2 hch
    | fakeMutLoanExists hv ht _ _ h ih =>
        subst hv ht
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
        exact ih hwf hcap (ExtModeLive.sharedStrict _) hroot
          (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl)))
          Value.ShcProv.sharedStrict hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2
          (hzr.elem (Read.fakeMutLoan rfl rfl (.base rfl rfl)) rfl) hsp.2 hch
    | activatedResLoanSkip hv h ih =>
        subst hv
        exact ih hwf hcap hmd hroot
          (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2.2.1
          (hzr.elem (Read.activatedResLoan rfl rfl (.base rfl rfl)) rfl) hsp hch
    | activatedResLoan hv ht _ _ _ h ih =>
        subst hv ht
        exact ih hwf hcap hmd hroot
          (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2.2.1
          (hzr.elem (Read.activatedResLoan rfl rfl (.base rfl rfl)) rfl) hsp hch
    | ghost hv h ih =>
        subst hv
        exact ih hwf hcap hmd hroot
          (hpl.then_empty (.enterGhost rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp))
          (by simpa only [Value.AllValidLifetimes] using hal)
          (hzr.elem (Read.ghost rfl rfl (.base rfl rfl)) rfl) hsp hch
    | activatedResBorrowSkip hv h ih =>
        subst hv
        exact ih hwf hcap hmd hroot
          (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl)))
          (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hvis (hprovU.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hal.2.2.1
          (hzr.elem (Read.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) hsp hch
    | resLoan hv _ hb _ _ _ hs _ =>
        subst hv
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact ((hd.1.leDead hb).not_live hal.2.2.1).elim
    | resLoanExists _ hρ _ _ _ hb _ _ _ hs _ =>
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact (hmd.2 _ hρ (hd.1.leDead hb)).elim
    | cyclicResLoan hv hb _ hs =>
        subst hv
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact ((hd.1.leDead hb).not_live hal.1).elim
    | cyclicResLoanExists _ hρ hb _ hs =>
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact (hmd.2 _ hρ (hd.1.leDead hb)).elim
    | resBorrow _ _ _ _ _ hs | resBorrowExists _ _ _ _ _ _ hs =>
        have hd := hs.adtSpine_back hmd.2 hsp
        simp [BC.Value.AdtSpine] at hd
    | mutLoan hv hle _ hs | virtualMutLoan hv hle _ hs =>
        subst hv
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact (not_dead_of_live_le hal.1 hle hd.1).elim
    | mutLoanExists _ hρ hle _ hs | virtualMutLoanExists _ hρ hle _ hs =>
        have hd := hs.adtSpine_back hmd.2 hsp
        simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
        exact (hmd.2 _ hρ (hd.1.leDead hle)).elim
    | @cyclicMutLoan Uc Γ m v target vis ℓ Α_c α β_v τ_f τ_view τ_seq hv hmem hs =>
        subst v
        -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the
        -- pinned relation `pn` (reference 30384077). Missing: the head inversion of a `Pin` at a
        -- mutable-loan source (the argument below still uses a single extended-subtyping step).
        have hs := (sorry : ∀ {Γ' : BC.LftCtx} {m' : BC.ExtSubtypeMode} {a b : BC.Value},
          Pin D Δ (.ext Γ') ∅ m' a b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m' a b) hs
        have hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_view target :=
          BC.ExtSubtype.trans_ext
            (BC.SharedSubtype.toExt hmd.1 (.sharedMutLoanRight rfl rfl rfl (.refl rfl))) hs
        have hloanId :
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq).toMutOrCyclicLoan = some ℓ := rfl
        obtain ⟨ρ_l, hread_l⟩ := hpl.outputEnvRead hroot
        obtain ⟨Α, hcmlWf⟩ := hwf.wellFormed_of_envRead hread_l
        obtain ⟨π_b, β_b, τ_bp_0, τ_bp, τ_bc_0, τ_bc, v_c, hborrow, -⟩ :=
          hwf.cmlToCmb hread_l
        have hreadC := hborrow.append
          (Read.cyclicMutBorrow
            (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_bp_0 τ_bp τ_bc_0 τ_bc v_c) rfl rfl (.base rfl rfl))
        have halC := hwf.allLive_read hreadC
        obtain ⟨Α_c, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
        have hprovC : Value.ShcProv Γ Ω m v_c := hprov.cml_content hborrow
        have hprovUC : Value.ShcProvU Γ Ω Uc v_c := hprovU.cml_content hborrow
        have hviewC : SharedSubtypeVTB _ _ Uc Γ m v_c _ :=
          SharedSubtypeVTB.liftStrict Γ hmd.1 hprovC.satBelowMode.shc
            ((HasType.sharedView BC.ExtSubtypeMode.isShared_sharedStrict hwf.declsWf
              Value.SatBelowMode.sharedStrict hwfC hcmlWf.2.2.1 hmem
              (hwf.toWellFormed.cmbContent_hasType hread_l hborrow)).toVTB_strict rfl [])
        have hrelC := SharedSubtypeVTB.trans hmd.1 hwf.declsWf hwfC
            hprovC.satBelowMode (hprovUC.satBelowModes hvis) (fun _ _ => halC)
            hviewC hsub
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread_l.loanSet_subset
            (by simpa [Value.loanSet] using Value.toMutOrCyclicLoan_mem_loans hloanId)
        exact decrV _ (lt_of_lt_of_le
            (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
          hwf hacyc (Env.ZeroReach.insert_subset hVsub hread_l hloanId)
          (le_refl _) hcap hmd hroot
          (hpl.then_empty (.cyclicMutLoan rfl hborrow (.base rfl rfl)))
          hrelC hprovC hvis hprovUC halC (Env.ZeroReach.jump hzr hborrow rfl hloanId) hsp hch
    | lit _ ht | var _ ht | tuple _ ht | mutBorrow _ ht | mutBorrowExists _ ht
    | cyclicMutBorrow _ ht | cyclicMutBorrowExists _ ht | deadMutBorrow _ ht
    | deadMutBorrowExists _ ht | shrBorrow _ ht | deadShrBorrow _ ht | box _ ht | botBot _ ht
    | activatedResBorrow _ ht | cyclicResBorrow _ ht | cyclicResBorrowExists _ ht
    | symbolicElim _ ht | symbolicSubtype _ ht | ifThenElseTrue _ ht | ifThenElseFalse _ ht
    | fnPtr _ ht =>
        subst ht
        simp [BC.Value.AdtSpine] at hsp
    | bot ht _ | resBorrowRight ht _ =>
        subst ht
        simp [BC.Value.AdtSpine] at hsp

/-- Normalize a shared constructor view without changing its constructor index.
    Cyclic redirection uses the existing zero-reach budget and acyclicity. -/
theorem PlaceEval.normalize_cons_aux {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {pre ρ : Path} {root : Value} {P : Projs} {k : Capa}
      {v : Value} {π : Path} {T : String} {c : Nat}
      {τs fields : List BC.Value} {md : BC.ExtSubtypeMode}
      {U : List (Option Lifetime)},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    (k = .immut ∨ ∃ γ, k = .deref γ) →
    ExtModeLive Γ md →
    EnvRead Ω ρ root →
    PlaceEval Γ Ω pre root P k v π →
    SharedSubtypeVTB D Δ U Γ md v (.cons T c τs fields) →
    Value.ShcProv Γ Ω md v →
    Value.BoundsVisible Γ U → Value.ShcProvU Γ Ω U v →
    Value.AllValidLifetimes Γ v →
    Env.ZeroReach Ω V v →
    ∃ (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (ηs : List Lifetime) (π_v : Path),
      PlaceEval Γ Ω pre root P k (.adt T c cons αs₀ τs₀ vs ηs) π_v := by
  intro m Γ Ω V pre ρ root P k v π T c τs fields md U
    hwf hacyc hVsub hVcard hcap hmd hroot hpl hrel hprov hvis hprovU hal hzr
  exact PlaceEval.normalize_choice_aux m hwf hacyc hVsub hVcard hcap hmd hroot hpl hrel hprov
    hvis hprovU hal hzr trivial ⟨rfl, rfl⟩

/-- Existing BC constructor access realizes the same concrete constructor
    under the source simulation's existing well-formedness and acyclicity. -/
theorem matchPlace_cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {π : BC.Path} {T : String} {c : Nat}
    {τs fields : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.cons T c τs fields) π) :
    ∃ (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (ηs : List Lifetime) (π_v : Path),
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs) π_v := by
  have hsatL : Env.LoansHiddenSat Γ _ :=
    hsat.loansHiddenSat (by simpa [Env.consAnonList] using hinv.hiddenWf.2.1.2.2)
  have hfreeN : ∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅ := by
    simpa [Env.consAnonList] using hinv.hiddenWf.2.2
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨v, π_v, ρ', hpl, ⟨md, U, hmd, hrel, hprovA, hvis, hprovU, -⟩, hread, hal⟩ :=
    access_sharedB hwf hsatL hfreeN hacyc hacc
  cases hpl with
  | @base i root hfind hlook hp =>
      have hroot : EnvRead Ω ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨cons, αs₀, τs₀, vs, ηs, π_v, hp⟩ :=
        hp.normalize_cons_aux Ω.loanSet.card hwf hacyc
          (Finset.empty_subset _) (by simp) (Or.inl rfl) hmd hroot hrel hprovA hvis hprovU hal
          Env.ZeroReach.empty
      exact ⟨cons, αs₀, τs₀, vs, ηs, π_v, .base hfind hlook hp⟩

theorem matchPlace_adt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {π : BC.Path} {T : String}
    {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d) :
    ∃ (c : Nat) (cons : Bool) (αs₀ : Option (List (Option Lifetime)))
      (τs₀ : List BC.Value) (vs : List Value) (ηs : List Lifetime) (π_v : Path),
      c < T_d.constructors.length ∧
      Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs) π_v := by
  have hsatL : Env.LoansHiddenSat Γ _ :=
    hsat.loansHiddenSat (by simpa [Env.consAnonList] using hinv.hiddenWf.2.1.2.2)
  have hfreeN : ∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅ := by
    simpa [Env.consAnonList] using hinv.hiddenWf.2.2
  obtain ⟨⟨hwf, -, -⟩, -, hacyc⟩ := hinv
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v, π_v, ρ', hpl, ⟨md, U, hmd, hrel, hprovA, hvis, hprovU, -⟩, hread, hal⟩ :=
    access_sharedB hwf hsatL hfreeN hacyc hacc
  obtain ⟨c, cons, αs₀, τs₀, vs, ηs, π_v, γs, hc, hpl, -⟩ :=
    Place.normalize_adt_aux Ω.loanSet.card (V := ∅) hwf hacyc
    (Finset.empty_subset _) (by simp) hT hmd hpl
    hrel hprovA hvis hprovU hal Env.ZeroReach.empty
  exact ⟨c, cons, αs₀, τs₀, vs, ηs, π_v, hc, hpl⟩

/-- Exact folded access supplies the selected constructor's shared view to
    any ADT-valued derivation of the same place. Agreement fixes its value,
    arguments, fields, and constructor index; no ordinary header transport
    or exact conversion is asserted. The view is in a live shared mode and
    instantiates the existential lifetimes of the constructor with some `γ⃗`. -/
theorem matchPlace_constructor_view {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {π : BC.Path} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {cons : Bool} {αs : List (Option Lifetime)}
    {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value} {vs : List Value} {ηs : List Lifetime} {π_v : Path}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsat : HiddenSaturated Γ Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs) π_v) :
    ∃ (md : BC.ExtSubtypeMode) (γs : List (Option Lifetime)), ExtModeLive Γ md ∧
      SharedSubtypeVT D Δ Γ md (.adt T c cons αs₀ τs₀ vs ηs)
        (.cons T c τs (T_d.fieldTypes c αs τs γs)) := by
  have hsatL : Env.LoansHiddenSat Γ _ :=
    hsat.loansHiddenSat (by simpa [Env.consAnonList] using hinv.hiddenWf.2.1.2.2)
  have hfreeN : ∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅ := by
    simpa [Env.consAnonList] using hinv.hiddenWf.2.2
  obtain ⟨⟨hwf, -, -⟩, -, hacyc⟩ := hinv
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v, π₀, ρ', hpl₀, ⟨md, U, hmd, hrel, hprovA, hvis, hprovU, -⟩, hread, hal⟩ :=
    access_sharedB hwf hsatL hfreeN hacyc hacc
  obtain ⟨c', cons', αs₀', τs₀', vs', ηs', π_v', γs, hc', hpl', hshared⟩ :=
    Place.normalize_adt_aux Ω.loanSet.card (V := ∅) hwf hacyc
      (Finset.empty_subset _) (by simp) hT hmd hpl₀ hrel hprovA hvis hprovU hal
      Env.ZeroReach.empty
  obtain ⟨heq, -⟩ := hpl.adt_agree hwf.toWellFormed hpl'
  cases heq
  exact ⟨md, γs, hmd, hshared⟩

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
    (Α : BC.LftSet) (τ_p τ_n : BC.Value)
    (v : Value) (P : Projs) (τ' : BC.Value) : Prop :=
  (∃ (R : PathElems) (Α_w : BC.LftSet) (w : Value),
    WriteRead v R w ∧ Α_w = Value.alphaAt Γ Α v R ∧
    w.WellFormed D Δ Γ Α_w ∧ w.AllValidLifetimes Γ ∧
    w.NoBareCyclicMutLoan ∧ w.toBC = τ_p ∧
    ¬ w.IsSharedLoan ∧ ¬ w.IsFakeMutLoan ∧
    (∀ Ω pre, ∃ π, PlaceEval Γ Ω pre v P .immut w π) ∧
    ∀ w', w'.toBC = τ_n →
      ∃ v', v'.toBC = τ' ∧ Write v R w' v') ∨
  (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
     (τ₀ : BC.Value) (α : Option Lifetime) (σ σ' : BC.Value) (Q : Projs)
     (Pi_b : BC.PathElems),
    WriteRead v R (.shrBorrow ℓ α₀ τ₀ α σ) ∧
    VisibleViewSpine Γ v R (.shrBorrow ℓ α₀ τ₀ α σ) ∧ α ≠ none ∧
    BC.Access Γ σ Q .immut τ_p Pi_b ∧
    BC.Write σ Pi_b τ_n σ' ∧
    (∀ Ω pre w π, PlaceEval Γ Ω (pre ++ R)
      (.shrBorrow ℓ α₀ τ₀ α σ) (.deref :: Q) .immut w π →
      PlaceEval Γ Ω pre v P .immut w π) ∧
    ∀ τ'₀ : BC.Value,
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
    {τ_p τ_n : BC.Value} {v w : Value} {P P' : Projs}
    {τ' τ'' : BC.Value} (e : PathElem)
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

private def _root_.BorrowCheck.BC.Value.BlockedAdtAccess (Γ : LftCtx) : BC.Value → Prop
  | .lit _ | .var _ | .bot _ | .resBorrow .. => True
  | .mutBorrow none _ _ | .shrBorrow none _ => True
  | .mutLoan α _ => ¬ BC.LftDead Γ (BC.LftVar.toFree? α)
  | .resLoan α .. => BC.LftDead Γ (BC.LftVar.toFree? α)
  | _ => False

private theorem _root_.BorrowCheck.BC.Access.not_from_blocked
    {Γ : LftCtx} {source : BC.Value} {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa}
    {T : String} {as : List (Option Lifetime)} {ts : List BC.Value}
    (ha : BC.Access Γ source P k (.adt T as ts) Pi)
    (hb : source.BlockedAdtAccess Γ) : False := by
  cases ha with
  | base hp ht hPi => subst source; exact hb
  | enterMutableLoan hv hd hp hPi hi =>
      subst hv
      simp only [BC.Value.BlockedAdtAccess, BC.LftVar.toFree?_monadLift] at hb
      exact hb hd
  | enterReservedLoan hv hl hk hp hPi hi =>
      subst hv
      simp only [BC.Value.BlockedAdtAccess, BC.LftVar.toFree?_monadLift] at hb
      exact hl.not_dead hb
  | derefBox hv hp hPi hi | derefMutBorrow hv hp hPi hk hi
  | derefSharedBorrow hv hp hPi hk hi | enterSharedLoan hv hk hp hPi hi
  | fieldTuple hv hg hp hPi hi | fieldCons hv hg hp hPi hi =>
      subst hv
      exact hb

private theorem UpdateViewOutcome.base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {v : Value} {τ_p τ_n : BC.Value}
    (hw : v.WellFormed D Δ Γ Α) (hl : v.AllValidLifetimes Γ)
    (hc : v.ClosedCycles) (hto : v.toBC = τ_p)
    (hsl : ¬ v.IsSharedLoan) (hfml : ¬ v.IsFakeMutLoan) :
    UpdateViewOutcome D Δ Γ Α τ_p τ_n v [] τ_n :=
  .inl ⟨[], Α, v, .base rfl rfl, rfl, hw, hl, Value.NoBareCyclicMutLoan.of_closedCycles hc, hto, hsl, hfml,
    fun Ω pre => ⟨pre, PlaceEval.base (Ω := Ω) rfl rfl⟩,
    fun w ht => ⟨w, ht, .base rfl rfl⟩⟩

private theorem bcWrite_resLoan_inv {a b : Option Lifetime} {p c f value out : BC.Value}
    {Pi : BC.PathElems}
    (h : BC.Write (.resLoan a p c b f) (.loan :: Pi) value out) :
    ∃ current, out = .resLoan a p current b f ∧ BC.Write c Pi value current := by
  cases h with
  | resLoan hv hp hout hi =>
      injection hv with ha' hp' hc' hb' hf'
      rw [BC.LftVar.monadLift_inj] at ha' hb'
      subst ha' hp' hc' hb' hf'
      cases hp; subst hout
      exact ⟨_, rfl, hi⟩
  | base hp hout => cases hp
  | derefBox hv | derefMutBorrow hv | derefShrBorrow hv | mutLoan hv | shrLoan hv
  | fieldTuple hv | fieldCons hv => cases hv

set_option maxRecDepth 2048 in
/-- Construct the exact physical/shared write selected by a BC access.
    Checked refinement is established by the environment consumers, without
    assuming the legacy `UpdateView` judgement can enter a reservation. -/
private theorem updateView_of_access {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Value} {Α : BC.LftSet} {v : Value}
    {τ τ' τ_n : BC.Value} {P : Projs} {Pi : BC.PathElems}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α)
    (hl : v.AllValidLifetimes Γ) (hclosed : v.ClosedCycles) (hto : v.toBC = τ)
    (ha : BC.Access Γ τ P .immut (.adt T αs τs) Pi)
    (hwrite : BC.Write τ Pi τ_n τ') :
    UpdateViewOutcome D Δ Γ Α (.adt T αs τs) τ_n v P τ' := by
  subst τ
  cases v with
  | lit q l =>
      cases q with
      | none =>
          exact (ha.not_from_blocked (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess])).elim
      | some tag =>
          obtain ⟨s, transparent⟩ := tag
          cases transparent with
          | false =>
              exact (ha.not_from_blocked (by
                simp only [Value.toBC, BC.Value.BlockedAdtAccess])).elim
          | true =>
              simp only [Value.toBC] at ha
              cases ha with
              | base hp ht hPi => cases ht
              | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
              | enterSharedLoan hv | fieldTuple hv | fieldCons hv | enterReservedLoan hv => cases hv
  | ifThenElse s b child τ_i_0 other =>
      cases b with
      | false | true =>
          simp only [Value.toBC] at ha
          cases ha with
          | base hp ht hPi => cases ht
          | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
          | enterSharedLoan hv | fieldTuple hv | fieldCons hv | enterReservedLoan hv => cases hv
  | var | bot | activatedResBorrow =>
      exact (ha.not_from_blocked (by simp only [Value.toBC, BC.Value.BlockedAdtAccess])).elim
  | fnPtr f αs' τ_fn =>
      obtain ⟨n, C, τs_fn, τ_ret, rfl⟩ := hw.fnPtr_shape
      simp only [Value.toBC] at ha
      cases ha with
      | base hp ht hPi => cases ht
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
      | enterSharedLoan hv | fieldTuple hv | fieldCons hv | enterReservedLoan hv => cases hv
  | resBorrow res =>
      cases res with
      | false => exact ((hw.2.2.2.1 rfl).not_live hl.2.1).elim
      | true =>
          exact (ha.not_from_blocked (by simp only [Value.toBC, BC.Value.BlockedAdtAccess])).elim
  | cyclicMutLoan => exact hclosed.root_not_target.elim
  | cyclicResBorrow => exact hclosed.cyclicResBorrow_elim.elim
  | mutLoan vis ℓ a₀ a f ts =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hl.2.1).elim
      | true =>
          exact (ha.not_from_blocked (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess]
            exact fun hd => hd.not_live hl.2.1)).elim
  | virtualMutLoan a₀ a child f ts =>
      exact (ha.not_from_blocked (by
        simp only [Value.toBC, BC.Value.BlockedAdtAccess, BC.LftVar.toFree?.eq_1]
        exact fun hd => hd.not_live hl.2.1)).elim
  | cyclicResLoan vis ℓ Α_c b₀ b f ts child =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hl.2.1).elim
      | true =>
          exact (ha.not_from_blocked (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess, BC.LftVar.toFree?.eq_1]
            exact fun hd => hd.not_live hl.2.1)).elim
  | activatedResLoan a p c b f child =>
      exact (ha.not_from_blocked (by
        simpa only [Value.toBC, BC.Value.BlockedAdtAccess, BC.LftVar.toFree?_monadLift]
          using hw.1)).elim
  | deadMutBorrow a τ_p_0 p τ_c_0 c =>
      have hd : BC.LftDead Γ a := hw.2.1
      have hla : BC.LftLiveOpt Γ a := hl.1
      cases a with
      | some a => exact (hd.not_live hla).elim
      | none =>
          exact (ha.not_from_blocked (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none])).elim
  | deadShrBorrow a τ₀ t =>
      have hd : BC.LftDead Γ a := hw.2.1
      have hla : BC.LftLiveOpt Γ a := hl.1
      cases a with
      | some a => exact (hd.not_live hla).elim
      | none =>
          exact (ha.not_from_blocked (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none])).elim
  | cyclicMutBorrow ℓ Α_c a τ_p_0 p τ_c_0 c child =>
      cases a with
      | some a => exact (hw.2.1.not_live hl.1).elim
      | none =>
          exact (ha.not_from_blocked (by
            simp only [Value.toBC, BC.Value.BlockedAdtAccess, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none])).elim
  | box child =>
      simp only [Value.toBC] at ha hwrite
      cases ha with
      | derefBox hv hP hPi ha =>
          cases hv; subst P; subst Pi
          obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_box_inv hwrite
          have hresult := updateView_of_access (v := child) hD hw hl (hclosed.unbox) rfl ha hchildWrite
          apply hresult.map .deref (fun hr => .derefBox rfl rfl hr) (fun hr => hr)
            (fun hp => .derefBox rfl rfl hp) (fun R => rfl)
          intro w hw
          refine ⟨.box w, ?_, fun hr => .derefBox rfl rfl rfl hr⟩
          simp only [Value.toBC, hw]
      | base hp ht hPi => cases ht
      | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv | enterSharedLoan hv
      | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | mutBorrow ℓ a₀ a p₀ p child =>
      simp only [Value.toBC] at ha hwrite
      cases a with
      | none => exact (ha.not_from_blocked trivial).elim
      | some a =>
          cases ha with
          | derefMutBorrow hv hP hPi hk ha =>
              cases hv; subst P; subst Pi
              obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_mutBorrow_inv hwrite
              have hresult := updateView_of_access hD hw.2.2.2.1 hl.2.2.2.2
                (hclosed.child (e := .deref) trivial rfl) rfl ha hchildWrite
              apply hresult.map .deref (fun hr => .derefMutBorrow rfl rfl hr) (fun hr => hr)
                (fun hp => .derefMutBorrow rfl rfl (.inr (.inl rfl)) hp) (fun R => rfl)
              intro w hw
              refine ⟨.mutBorrow ℓ a₀ (some a) p₀ p w, ?_, fun hr => .derefMutBorrow rfl rfl rfl hr⟩
              simp only [Value.toBC, hw]
          | base hp ht hPi => cases ht
          | derefBox hv | derefSharedBorrow hv | enterMutableLoan hv | enterSharedLoan hv
          | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | shrBorrow ℓ a₀ initial a current =>
      simp only [Value.toBC] at ha hwrite
      cases a with
      | none => exact (ha.not_from_blocked trivial).elim
      | some a =>
          cases ha with
          | derefSharedBorrow hv hP hPi hk ha =>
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
          | base hp ht hPi => cases ht
          | derefBox hv | derefMutBorrow hv | enterMutableLoan hv | enterSharedLoan hv
          | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | resLoan res ℓ a₀ a p child vis b₀ b f ts =>
      cases vis with
      | false => exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hl.2.2.1).elim
      | true =>
          cases res with
          | false =>
              exact (ha.not_from_blocked (by
                simp only [Value.toBC, BC.Value.BlockedAdtAccess, BC.LftVar.toFree?_monadLift]
                exact fun hd => (hd.leDead hw.2.1).not_live hl.2.2.1)).elim
          | true =>
              simp only [Value.toBC] at ha hwrite
              cases ha with
              | enterReservedLoan hv hα hk hP hPi ha =>
                  injection hv with ha' hp' hc' hb' hf'
                  rw [BC.LftVar.monadLift_inj] at ha' hb'
                  subst ha' hp' hc' hb' hf'; subst P; subst Pi
                  obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_resLoan_inv hwrite
                  have hresult := updateView_of_access hD hw.2.2.2.1 hl.2.2.2.2.1
                    (hclosed.child (e := .loan) trivial rfl) rfl ha hchildWrite
                  apply hresult.map .loan (fun hr => .resLoan rfl rfl hr) (fun hr => hr)
                    (fun hp => .enterReservedLoan rfl (.inr (.inl rfl)) hp) (fun R => rfl)
                  intro w hw
                  refine ⟨.resLoan true ℓ a₀ a p w true b₀ b f ts, ?_, fun hr => .resLoan rfl rfl rfl hr⟩
                  simp only [Value.toBC, hw]
              | base hp ht hPi => cases ht
              | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
              | enterSharedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | shrLoan vis ℓ a child =>
      cases vis with
      | false =>
          simp only [Value.toBC] at ha hwrite
          have hresult := updateView_of_access hD hw.2 hl.2
            (hclosed.child (e := .loan) trivial rfl) rfl ha hwrite
          apply hresult.map .loan (fun hr => .shrLoan rfl rfl hr) (fun hr => hr)
            (fun hp => .enterSharedLoan rfl (by decide) hp) (fun R => rfl)
          intro w hw
          exact ⟨.shrLoan false ℓ a w, by simpa only [Value.toBC] using hw, fun hr => .shrLoan rfl rfl rfl hr⟩
      | true =>
          simp only [Value.toBC] at ha hwrite
          cases ha with
          | enterSharedLoan hv hk hP hPi ha =>
              injection hv with ha' hc'
              rw [BC.LftVar.monadLift_inj] at ha'
              subst ha' hc'; subst P; subst Pi
              obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_shrLoan_inv hwrite
              have hresult := updateView_of_access hD hw.2 hl.2
                (hclosed.child (e := .loan) trivial rfl) rfl ha hchildWrite
              apply hresult.map .loan (fun hr => .shrLoan rfl rfl hr) (fun hr => hr)
                (fun hp => .enterSharedLoan rfl (by decide) hp) (fun R => rfl)
              intro w hw
              refine ⟨.shrLoan true ℓ a w, ?_, fun hr => .shrLoan rfl rfl rfl hr⟩
              simp only [Value.toBC, hw]
          | base hp ht hPi => cases ht
          | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
          | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
  | ghost child ηs =>
      -- TODO(exadt-w3): `updateView_of_access` through a ghost holder `GH(child, η⃗)` (BC image
      -- of `child`): lift the child's outcome with `UpdateViewOutcome.map .loan`; this needs
      -- `VisibleViewSpine` (proof-side) to enter a ghost holder through `loan`, as the BC image
      -- does, with the matching cases of its consumers.
      exact sorry
  | fakeMutLoan a child =>
      simp only [Value.toBC] at ha hwrite
      cases ha with
      | enterMutableLoan hv hd hP hPi ha =>
          injection hv with ha' hc'
          rw [BC.LftVar.monadLift_inj] at ha'
          subst ha' hc'; subst P; subst Pi
          obtain ⟨out, rfl, hchildWrite⟩ := bcWrite_mutLoan_inv hwrite
          have hresult := updateView_of_access (v := child) hD hw hl.2
            (hclosed.child (e := .loan) trivial rfl) rfl ha hchildWrite
          apply hresult.map .loan (fun hr => .fakeMutLoan rfl rfl hr) (fun hr => ⟨hd, hr⟩)
            (fun hp => .enterFakeMutLoan rfl hp) (fun R => rfl)
          intro w hw
          refine ⟨.fakeMutLoan a w, ?_, fun hr => .fakeMutLoan rfl rfl rfl hr⟩
          simp only [Value.toBC, hw]
      | base hp ht hPi => cases ht
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterSharedLoan hv
      | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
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
            hleaf ha hchildWrite
          apply hresult.map (.field i)
            (fun hr => .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl hr)
            (fun hr => ⟨hiv, hr⟩)
            (fun hp => .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl hp)
            (fun R => by simp only [Value.alphaAt, List.getElem?_eq_getElem hiv])
          intro w hw
          refine ⟨.tuple (vs.set i w), ?_, fun hr =>
            .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl rfl hr⟩
          simp only [Value.toBC, List.map_set, hw]
      | base hp ht hPi => cases ht
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
      | enterSharedLoan hv | enterReservedLoan hv | fieldCons hv => cases hv
  | adt U n cons as args vs ηs =>
      cases cons with
      | false =>
          cases as with
          | none =>
              obtain ⟨⟨Td, hT, hshape, hrest⟩, htail⟩ := hw
              cases hshape.mpr rfl
          | some as =>
              simp only [Value.toBC] at ha hwrite
              cases ha with
              | base hp ht hPi =>
                  subst P; subst Pi
                  have houtput := bcWrite_nil_inv hwrite
                  subst τ'
                  exact UpdateViewOutcome.base hw hl hclosed (by simpa only [Value.toBC] using ht.symm)
                    (by simp [Value.IsSharedLoan]) (by simp [Value.IsFakeMutLoan])
              | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
              | enterSharedLoan hv | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv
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
                | none => exact hl.1
                | some => exact hl.2.2.1
              have hresult := updateView_of_access hD (Values.WellFormed.get hw.2.1 i hiv)
                (Values.AllValidLifetimes.get hvl i hiv)
                (hclosed.child (e := .field i) trivial
                  (by simpa only [Value.childAt] using List.getElem?_eq_getElem hiv))
                hleaf ha hchildWrite
              apply hresult.map (v := .adt U n true as args vs ηs) (.field i)
                (fun hr => .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hr)
                (fun hr => ⟨hiv, hr⟩)
                (fun hp => .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hp)
                (fun R => by simp only [Value.alphaAt, List.getElem?_eq_getElem hiv])
              intro w hw
              refine ⟨.adt U n true as args (vs.set i w) ηs, ?_, fun hr =>
                .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl rfl hr⟩
              simp only [Value.toBC, List.map_set, hw]
          | base hp ht hPi => cases ht
          | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | enterMutableLoan hv
          | enterSharedLoan hv | enterReservedLoan hv | fieldTuple hv => cases hv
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
    (Ω : Env) (p : BC.Place) (τ_p τ_n : BC.Value) (Ω_c : BC.Env) : Prop :=
  ∃ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
      (τ₀ : BC.Value) (α : Option Lifetime) (σ σ' : BC.Value) (Q : Projs)
      (Pi_b : BC.PathElems),
    EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α σ) ∧
    Ω.findVarPos p.var = some π_b.pos ∧
    (∀ root, Ω.lookup π_b.pos = some root →
      WriteRead root π_b.projs (.shrBorrow ℓ α₀ τ₀ α σ)) ∧
    (∀ root, Ω.lookup π_b.pos = some root →
      VisibleViewSpine Γ root π_b.projs (.shrBorrow ℓ α₀ τ₀ α σ)) ∧
    α ≠ none ∧
    BC.Access Γ σ Q .immut τ_p Pi_b ∧
    BC.Write σ Pi_b τ_n σ' ∧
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
    (Ω : Env) (p : BC.Place) (τ_p τ_n : BC.Value) (Ω_c : BC.Env) : Prop :=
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
          have hout := (show UpdateViewOutcome D Δ Γ ∅
              (.adt T αs τs) τ_n v_b p.elems out_r from
            updateView_of_access hD hwf_b hal_b (hccE.root hlook_l)
              hto_eq hacc_inner hwrite_r)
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
    (Ω : Env) (p : BC.Place) (v : Value) (τ_p τ_n : BC.Value) (Ω_c : BC.Env) : Prop :=
  ∃ (π_w : Path) (w : Value) (Ω_l : Env),
    EnvRead Ω π_w v ∧
    Ω.findVarPos p.var = some π_w.pos ∧
    (∀ root, Ω.lookup π_w.pos = some root → WriteRead root π_w.projs v) ∧
    v.WellFormed D Δ Γ (Ω.alphaAt Γ π_w) ∧ v.toBC = τ_p ∧
    Subtype D Δ (.ext Γ) (Ω.alphaAt Γ π_w) Ω.loanSet v w ∧ w.toBC = τ_n ∧
    w.AllValidLifetimes Γ ∧ w.WellFormed D Δ Γ (Ω.alphaAt Γ π_w) ∧
    w.MutLoanLinked D Δ Γ ∧ w.MutBorrowLinked D Δ Γ Ω ∧
    w.SharedBorrowLinked D Δ Γ Ω ∧
    EnvWrite Ω π_w w Ω_l ∧ Ω_l.toBC = Ω_c ∧
    Value.CyclicContentsKept D Δ Γ v w ∧ Value.RetargetLeaf D Δ Γ v w ∧
    w.retained = v.retained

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
    {τs τs₀ : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {π_v : Path} {γs : List (Option Lifetime)}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c) :
    PhysicalViewUpdatePlaceResult D Δ Γ Ω p
      (.adt T c cons αs₀ τs₀ vs ηs) (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c ∨
    SharedViewUpdatePlaceOutcome D Δ Γ Ω p (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c := by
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
        obtain ⟨w', hsub, hto, hal', hwf', hml, hmb, hsb, hkeep, hretw'⟩ :=
          Value.retargetFoldedAdt hD hΩ
            (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hT hr
            (by
              rw [hto]
              exact hinv.envAccess_hiddenFree (ν := id)
                (by simpa only [Env.toBCWithSymbols_id] using hacc)) hwf
        have hto' : w'.toBC =
            .cons T c τs (T_d.fieldTypes c ((some as).getD []) τs γs) := by
          by_cases hex : T_d.ctorExists c = []
          · rw [hto, Option.getD_some, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex,
              BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
          · -- TODO(exadt-w3): Eval-Match-Adt at a constructor with existential
            -- lifetimes writes the fields at its own instantiation `γ⃗` (`InstExists`),
            -- while the retargeted physical value keeps its hidden lifetimes `η⃗`;
            -- relating them needs the renaming of `η⃗` to `γ⃗` in the simulation.
            sorry
        obtain ⟨Ω_l, hbc, hwrite⟩ := hcont w' hto'
        have hleafw : Value.RetargetLeaf D Δ Γ (.adt T c false (some as) τs vs ηs) w' := by
          -- TODO(exadt-w3): the leaf facts of the unfolding `T⟨α⃗, τ⃗⟩ ↦ c(w⃗)` of a folded ADT
          -- (`Value.retargetFoldedAdt`, `w' = adt(T, c, cons, τ⃗, w⃗, η⃗)` with `toBC(w_i)` the
          -- declared field types): its typings in the leaf contexts (HasType-Fold of `w'` over
          -- HasType-Exact of the fields, then the chain of the folded value), its
          -- forgettability, the BC-origin step ExtSubtype-Cons-Adt binding nothing, and the
          -- hidden lists kept by the field steps. Needs `retargetFoldedAdt` to expose the shape
          -- of `w'`.
          sorry
        exact Or.inl ⟨π_w, w', Ω_l, hr, hfind, hphysical, hwf, by simp only [Value.toBC, Option.getD_some],
          hsub, hto', hal', hwf', hml, hmb, hsb, hwrite, hbc, hkeep, hleafw, hretw'⟩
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
    case ghost =>
        intros
        -- TODO(exadt-w3): the physical view selected by `updateViewPlace_of_access` is a ghost
        -- holder `GH(inner, η⃗)` with `inner.toBC` the viewed ADT; select the peeled holder
        -- content instead (`Place.peelGhost`), as `updateView_of_access` must do at its ghost case.
        exact sorry
  · exact Or.inr hshared

/-- A completed physical branch is a checked refinement preserving the full
    invariant, counted acyclicity, and exact chosen BC environment. Its actual
    named write is retained for caller-frame preservation. -/
theorem PhysicalViewUpdatePlaceResult.refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {γs : List (Option Lifetime)}
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c) :
    ∃ Ω_l,
      Refine D Δ Γ Ω Ω_l ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.toBC = Ω_c ∧
      ∃ π_w w, Ω.findVarPos p.var = some π_w.pos ∧ EnvWrite Ω π_w w Ω_l := by
  obtain ⟨π_w, w, Ω_l, hr, hfind, hphysical, hwf, hto, hsub, htow,
    halw, hwfw, hml, hmb, hsb, hwrite, hbc, hkeep, hleafw, hretw⟩ := h
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfΩ.declsWf
  by_cases hex : T_d.ctorExists c = []
  case neg =>
    -- TODO(exadt-w3): retargeting a folded ADT at a constructor with existential
    -- lifetimes: the BC image `cons(T, c, τ⃗, fields(γ⃗))` folds back into
    -- `T⟨α?⃗, τ⃗⟩` only by extended subtyping (ExtSubtype-Cons-Adt binding `γ⃗`), while
    -- `EnvWrite.retarget_preserves`/`physicalRefine` take a plain BC subtype.
    sorry
  replace htow : w.toBC = .cons T c τs (T_d.fieldTypes c αs τs []) := by
    rw [htow, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex,
      BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
  have hwfBC := hwfw.toBC
  rw [htow] at hwfBC
  obtain ⟨T_d', hT', hlenτ, hc, hlen, hfields⟩ := (BC.Value.WellFormedL.cons_iff.mp hwfBC).2.1
  have hdecl := hT'.unique hT
  subst T_d'
  have hsrc := hwf.toBC
  rw [hto] at hsrc
  obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := BC.Value.WellFormedL.adt_iff.mp hsrc
  obtain rfl := hT.unique hd
  have hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' w.toBC v.toBC := by
    intro Γ' Α'
    rw [htow, hto]
    exact .consAdt rfl (by rw [coeLft_eq_map]) hT
      (by simpa only [coeLft_eq_map, List.length_map] using ha.symm) rfl (fun _ _ => .refl rfl)
      hc hex rfl rfl (fun i hi => .refl rfl)
  have hlftw : w.toBC.lifetimes ⊆ v.toBC.lifetimes := by
    rw [htow, hto, coeLft_eq_map]
    exact BC.Value.cons_fieldTypes_lifetimes_subset
  replace hretw : ∀ a ∈ w.retained, a ∈ Γ.hidden := by
    intro a ha
    rw [hretw] at ha
    exact (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf : HiddenWf D Γ Ω).hiddenOf_hidden
      hr a (Multiset.mem_add.mpr (Or.inr ha))
  have hinv' :=
    hwrite.retarget_preserves hinv hfind hphysical hsub hback hwfw halw hmb hsb hkeep hleafw
      hlftw hretw
  have href := hwrite.physicalRefine hwfΩ hfind hphysical hsub hback hwfw halw hmb hsb hkeep
    hleafw (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hlftw hretw
  exact ⟨Ω_l, href, hinv', hbc, π_w, w, hfind, hwrite⟩

/-- The legacy physical update retains its invariant-preservation contract. -/
theorem PhysicalViewUpdatePlaceResult.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {γs : List (Option Lifetime)}
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c) :
    ∃ Ω_l,
      Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.toBC = Ω_c := by
  obtain ⟨Ω_l, hr, hi, he, -⟩ := h.refines hT hinv
  exact ⟨Ω_l, hi, he⟩

end BorrowCheck.LLBCA

end
