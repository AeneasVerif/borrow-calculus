/-
  BorrowCheck.LLBCA.Proofs.CheckedViewUpdate — Checked view-update witnesses

  These stronger proof-side rules refine the lightweight shape/conversion
  helper in `doc/Proofs/llbca.typ`, § Indexed view-update helper.

  `Eval-Match-Adt` refines the *view* we have of an ADT, and is the only rule of
  either system that writes through a place taken at capability `immut`. Place
  evaluation is the wrong tool for that write: on dereferencing a shared borrow
  it jumps to the matching shared loan (`PlaceProj-Deref-SharedBorrow`), whereas
  BC's own `PlaceProj-Deref-SharedBorrow` stays *inside* the borrow and BC's
  `Write-SharedBorrow` rewrites the type it stores.

  `UpdateView` mirrors `PlaceEval` at `k = immut` and *rebuilds* the value
  instead of returning the one it reaches: while it has not dereferenced a
  shared borrow it updates the LLBC^α value, and on dereferencing one it updates
  the BC *type* the borrow stores — which is what BC sees. Physical widening
  happens at the leaf, under the enclosing shared-loan index derived by the
  descent, and requires exact conversion to the supplied constructor view.
  A shared-borrow refinement instead updates only the stored views.
  Every node on the descent is rebuilt. BC reads exactly a folded ADT, so
  visible loan wrappers must be entered and preserved, not dropped.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.LLBCA.ViewUpdate

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- View update through a value: `𝒟, Δ, Γ, Α, Λ ⊢ v ⟨P⟩ ← τ_n ⇒ v'`.

    The judgement *rebuilds* the value rather than writing into the environment
    at the path it reaches. That is what keeps it aligned with place evaluation:
    everything the descent passes through is put back, so no loan or borrow
    living between the root and the position the update stops at is destroyed.
    `Α` records enclosing visible shared loans since the last borrow boundary.
    `Λ` protects the whole environment's existing loan identifiers.
    `UpdateViewPlace` performs the single environment write, at the binding. -/
@[typst "jcheckedupdateview" [true, true, true, true, true, false, true, false, false]]
inductive UpdateView (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    BC.LftSet → Finset LoanId → Value → Projs → BC.Value → Value → Prop where
  /-- UpdateView-Base: the update stops here. The side condition is what keeps
      the update from stopping *on top of* a loan that place evaluation enters
      and replacing it by a value that is not one: a shared loan and a fake
      mutable loan are the only two forms the `Enter-*` rules traverse without
      consuming a projection. -/
  | base : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {P : Projs} {τ_n : BC.Value},
      P = [] →
      ¬ v.IsSharedLoan →
      ¬ v.IsFakeMutLoan →
      Subtype D Δ Γ Α Λ v v' →
      v'.toBC = τ_n →
      UpdateView D Δ Γ Α Λ v P τ_n v'
  /-- UpdateView-Deref-SharedBorrow: write the supplied constructor view into
      the current stored type, without replacing the loan's value. The initial
      view is chosen independently, subject to the two shared-subtyping
      constraints. Its linkage to the actual loan must be preserved by the
      simulation proof. -/
  | derefShrBorrow : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {P Q : Projs}
      {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime} {α : Option Lifetime}
      {τ₀ τ τ_n τ' τ'₀ τ_p : BC.Value} {Pi : BC.PathElems},
      v = .shrBorrow ℓ P_b α₀ τ₀ α τ →
      P = BC.Proj.deref :: Q →
      α ≠ none →
      BC.Access Γ τ Q .immut τ_p Pi →
      BC.Write τ Pi τ_n τ' →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ' →
      v' = .shrBorrow ℓ P_b α₀ τ'₀ α τ' →
      UpdateView D Δ Γ Α Λ v P τ_n v'
  /-- UpdateView-Deref-Box -/
  | derefBox : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' w w' : Value} {P Q : Projs} {τ_n : BC.Value},
      v = .box w →
      P = BC.Proj.deref :: Q →
      UpdateView D Δ Γ Α Λ w Q τ_n w' →
      v' = .box w' →
      UpdateView D Δ Γ Α Λ v P τ_n v'
  /-- UpdateView-Deref-MutableBorrow: reset the enclosing shared-loan index. -/
  | derefMutBorrow : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_c v'_c : Value} {P Q : Projs}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p τ_n : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      P = BC.Proj.deref :: Q →
      UpdateView D Δ Γ ∅ Λ v_c Q τ_n v'_c →
      v' = .mutBorrow ℓ α₀ α τ_p v'_c →
      UpdateView D Δ Γ Α Λ v P τ_n v'
  /-- UpdateView-Enter-SharedLoan: only a visible loan extends the index. -/
  | enterShrLoan : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' w w' : Value} {P : Projs}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ_n : BC.Value},
      v = .shrLoan vis ℓ α w →
      UpdateView D Δ Γ (if vis then insert α Α else Α) Λ w P τ_n w' →
      v' = .shrLoan vis ℓ α w' →
      UpdateView D Δ Γ Α Λ v P τ_n v'
  /-- UpdateView-Enter-FakeMutableLoan: a fake mutable loan converts to a *mutable*
      loan, which BC can only traverse once its lifetime is dead. -/
  | enterFakeMutLoan : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' w w' : Value} {P : Projs}
      {α : Option Lifetime} {τ_n : BC.Value},
      v = .fakeMutLoan α w →
      BC.LftDead Γ α →
      UpdateView D Δ Γ Α Λ w P τ_n w' →
      v' = .fakeMutLoan α w' →
      UpdateView D Δ Γ Α Λ v P τ_n v'
  /-- UpdateView-Field-Tuple -/
  | fieldTuple : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_i v'_i : Value} {P Q : Projs}
      {vs : List Value} {i : Nat} {τ_n : BC.Value},
      v = .tuple vs →
      P = BC.Proj.field i :: Q →
      vs[i]? = some v_i →
      UpdateView D Δ Γ Α Λ v_i Q τ_n v'_i →
      v' = .tuple (vs.set i v'_i) →
      UpdateView D Δ Γ Α Λ v P τ_n v'
  /-- UpdateView-Field-Adt: only a constructor application has fields BC can
      project, so the `cons` flag must be `true`. -/
  | fieldAdt : ∀ {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' υ_f υ'_f : Value} {P Q : Projs}
      {T : String} {n? : Option Nat} {αs : List (Option Lifetime)}
      {τs : List BC.Value} {υs : List Value} {f : Nat} {τ_n : BC.Value},
      v = .adt T n? true αs τs υs →
      P = BC.Proj.field f :: Q →
      υs[f]? = some υ_f →
      UpdateView D Δ Γ Α Λ υ_f Q τ_n υ'_f →
      v' = .adt T n? true αs τs (υs.set f υ'_f) →
      UpdateView D Δ Γ Α Λ v P τ_n v'

/-- View update at a place: `𝒟, Δ, Γ, Ω ⊢ p ← τ_n ⇒ Ω'` (UpdateView-Place). -/
@[typst "jcheckedupdateviewp" [true, true, true, true, true, false, true]]
inductive UpdateViewPlace (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (place : BC.Place) (τ_n : BC.Value) (Ω' : Env) : Prop where
  | place : ∀ {i : Nat} {v v' : Value},
      Ω.findVarPos place.var = some i →
      Ω.lookup i = some v →
      UpdateView D Δ Γ ∅ Ω.loanSet v place.elems τ_n v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      UpdateViewPlace D Δ Γ Ω place τ_n Ω'

/-- Erase only the proof-side guards, preserving the indexed physical update. -/
theorem UpdateView.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {P : Projs} {τ_n : BC.Value}
    (h : UpdateView D Δ Γ Α Λ v P τ_n v') :
    RawUpdateView D Δ Γ Α Λ v P τ_n v' := by
  induction h with
  | base hp _ _ hsub hto => exact .base hp hsub hto
  | derefShrBorrow hv hp hα hacc hwrite _ _ hv' =>
      exact .derefShrBorrow hv hp hα hacc hwrite hv'
  | derefBox hv hp _ hv' ih => exact .derefBox hv hp ih hv'
  | derefMutBorrow hv hp _ hv' ih => exact .derefMutBorrow hv hp ih hv'
  | enterShrLoan hv _ hv' ih => exact .enterShrLoan hv ih hv'
  | enterFakeMutLoan hv hdead _ hv' ih => exact .enterFakeMutLoan hv hdead ih hv'
  | fieldTuple hv hp hget _ hv' ih => exact .fieldTuple hv hp hget ih hv'
  | fieldAdt hv hp hget _ hv' ih => exact .fieldAdt hv hp hget ih hv'

theorem UpdateViewPlace.toRaw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {τ_n : BC.Value}
    (h : UpdateViewPlace D Δ Γ Ω p τ_n Ω') :
    RawUpdateViewPlace D Δ Γ Ω p τ_n Ω' := by
  cases h with
  | place hfind hlook hupdate hwrite => exact .place hfind hlook hupdate.toRaw hwrite

end BorrowCheck.LLBCA

end
