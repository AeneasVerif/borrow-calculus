module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.G19Route
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OrcLoanForgettable
public import BorrowCheck.BC.Proofs.HR.RegularViews

/-!
# The subject's covariant view (round 33b, `Read.subject_covView`)

`reports/bc3-inv-g19.md` §R31c.4 step 2. A mutable borrow reached from a value through nodes whose
BC view shows the child on its covariant side (`Value.CovSeeAt`: tuple components, box contents,
mutable-borrow currents, constructed-ADT fields, fake-loan and shared-loan contents, the current of
a reserved loan in its reserved view, the present branch of a conditional) has its own view as a
covariant view of the value's BC view (`Value.CovSeeAt.subject_covView`). Below the written output
of Eval-CallPtr-Body-Return such a subject is vacuous in the G19 slice
(`ReorgEnd.CallPtrProv.covSee_vacuous`).

The nodes that do not show their child are the forgettability sources (`.bot`, virtual and cyclic
reserved loans, the non-reserved view of a reserved loan) — the `⊥`-image case, closed on the whole
residual by `Env.ForgetRoute.mutBorrow_kill` (`ReorgEnd.tckResidual_core`) — and the typed nodes
(folded ADT fields, the contents of pinned and cyclic mutable borrows, `var` payloads, activated
reserved pairs), whose child is related to a stored type by typing only. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: **`v` reads `m` at `P` through nodes whose BC view shows the child covariantly**
    (round 33b). -/
inductive Value.CovSeeAt : Value → PathElems → Value → Prop
  | nil {v : Value} : Value.CovSeeAt v [] v
  | tuple {vs : List Value} {i : Nat} {c m : Value} {P : PathElems} :
      vs[i]? = some c → Value.CovSeeAt c P m → Value.CovSeeAt (.tuple vs) (.field i :: P) m
  | box {c m : Value} {P : PathElems} :
      Value.CovSeeAt c P m → Value.CovSeeAt (.box c) (.deref :: P) m
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
      {c m : Value} {P : PathElems} :
      Value.CovSeeAt c P m → Value.CovSeeAt (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) (.deref :: P) m
  | cons {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Value} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat} {c m : Value}
      {P : PathElems} :
      vs[i]? = some c → Value.CovSeeAt c P m →
      Value.CovSeeAt (.adt T n true hdr τs vs ηs ζ φ) (.field i :: P) m
  | fakeMutLoan {γ : Option Lifetime} {c m : Value} {P : PathElems} :
      Value.CovSeeAt c P m → Value.CovSeeAt (.fakeMutLoan γ c) (.loan :: P) m
  | shrLoan {vis : Bool} {ℓ : LoanId} {β : Option Lifetime} {c m : Value} {P : PathElems} :
      Value.CovSeeAt c P m → Value.CovSeeAt (.shrLoan vis ℓ β c) (.loan :: P) m
  | resLoan {vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value} {τs : List BC.Value} {c m : Value} {P : PathElems} :
      Value.CovSeeAt c P m →
      Value.CovSeeAt (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f τs) (.loan :: P) m
  | ifThenElse {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value} {c m : Value} {P : PathElems} :
      Value.CovSeeAt c P m → Value.CovSeeAt (.ifThenElse s b c τ_i_0 τ) (.ifThenElse :: P) m

namespace Value.CovSeeAt

theorem read {v m : Value} {P : PathElems} (h : Value.CovSeeAt v P m) : Read v P m := by
  induction h with
  | nil => exact .base rfl rfl
  | tuple hget _ ih => exact Read.cons_iff.mpr ⟨_, by simpa [Value.childAt] using hget, ih⟩
  | box _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | mutBorrow _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | cons hget _ ih => exact Read.cons_iff.mpr ⟨_, by simpa [Value.childAt] using hget, ih⟩
  | fakeMutLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | shrLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | resLoan _ ih => exact .resLoan rfl rfl ih
  | ifThenElse _ ih => exact .ifThenElse rfl rfl ih

/-- A `Value.BcSeeAt` read is a `Value.CovSeeAt` read. -/
theorem of_bcSeeAt {v m : Value} {P : PathElems} (h : Value.BcSeeAt v P m) :
    Value.CovSeeAt v P m := by
  induction h with
  | nil => exact .nil
  | tuple hget _ ih => exact .tuple hget ih
  | box _ ih => exact .box ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | cons hget _ ih => exact .cons hget ih
  | fakeMutLoan _ ih => exact .fakeMutLoan ih
  | shrLoan _ ih => exact .shrLoan ih

/-- Covariant views of the reached value's BC view are covariant views of the source's. -/
theorem covView {v m : Value} {P : PathElems} (h : Value.CovSeeAt v P m) {g : Option Lifetime}
    (hg : BC.Value.CovView D m.toBC g) : BC.Value.CovView D v.toBC g := by
  induction h with
  | nil => exact hg
  | tuple hget _ ih =>
      simp only [Value.toBC]
      exact .tuple rfl (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩) (ih hg)
  | box _ ih =>
      simp only [Value.toBC]
      exact .box rfl (ih hg)
  | mutBorrow _ ih =>
      simp only [Value.toBC]
      exact .mutBorrowCurrent rfl (ih hg)
  | cons hget _ ih =>
      simp only [Value.toBC]
      exact .cons rfl (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩) (ih hg)
  | fakeMutLoan _ ih =>
      simp only [Value.toBC]
      exact .mutLoan rfl (ih hg)
  | @shrLoan vis _ _ _ _ _ _ ih =>
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl (ih hg)
      | false =>
          simp only [Value.toBC]
          exact ih hg
  | resLoan _ ih =>
      simp only [Value.toBC]
      exact .resLoan rfl (ih hg)
  | @ifThenElse _ b _ _ _ _ _ _ ih =>
      cases b with
      | true =>
          simp only [Value.toBC, if_true]
          exact .ifThenElseLeft rfl (ih hg)
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElseRight rfl (ih hg)

/-- `Value.CovSeeAt.covView` for the views through reserved-loan futures (round 35). -/
theorem covViewF {v m : Value} {P : PathElems} (h : Value.CovSeeAt v P m) {g : Option Lifetime}
    (hg : BC.Value.CovViewF D m.toBC g) : BC.Value.CovViewF D v.toBC g := by
  induction h with
  | nil => exact hg
  | tuple hget _ ih =>
      simp only [Value.toBC]
      exact .tuple rfl (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩) (ih hg)
  | box _ ih =>
      simp only [Value.toBC]
      exact .box rfl (ih hg)
  | mutBorrow _ ih =>
      simp only [Value.toBC]
      exact .mutBorrowCurrent rfl (ih hg)
  | cons hget _ ih =>
      simp only [Value.toBC]
      exact .cons rfl (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩) (ih hg)
  | fakeMutLoan _ ih =>
      simp only [Value.toBC]
      exact .mutLoan rfl (ih hg)
  | @shrLoan vis _ _ _ _ _ _ ih =>
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl (ih hg)
      | false =>
          simp only [Value.toBC]
          exact ih hg
  | resLoan _ ih =>
      simp only [Value.toBC]
      exact .resLoan rfl (ih hg)
  | @ifThenElse _ b _ _ _ _ _ _ ih =>
      cases b with
      | true =>
          simp only [Value.toBC, if_true]
          exact .ifThenElseLeft rfl (ih hg)
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElseRight rfl (ih hg)

/-- **`Read.subject_covView`, covariant part** (`reports/bc3-inv-g19.md` §R31c.4 step 2): a
    mutable borrow `MB(ℓ, α₀, α, τ_p_0, τ_p, w)` reached by `Value.CovSeeAt` has its view `α` as
    a covariant view of the source's BC view. -/
theorem subject_covView {v : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (h : Value.CovSeeAt v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    BC.Value.CovView D v.toBC α :=
  h.covView (.mutBorrow (τ_p := τ_p) (τ_c := w.toBC) (by
    simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]))

/-- Borrow nodes of the reached value's BC view are borrow nodes of the source's. -/
theorem covNode {v m : Value} {P : PathElems} (h : Value.CovSeeAt v P m) {g : Option Lifetime}
    {Pr Cu : BC.Value} (hg : BC.Value.CovNode D m.toBC g Pr Cu) :
    BC.Value.CovNode D v.toBC g Pr Cu := by
  induction h with
  | nil => exact hg
  | tuple hget _ ih =>
      simp only [Value.toBC]
      exact .tuple rfl (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩) (ih hg)
  | box _ ih =>
      simp only [Value.toBC]
      exact .box rfl (ih hg)
  | mutBorrow _ ih =>
      simp only [Value.toBC]
      exact .mutBorrowCurrent rfl (ih hg)
  | cons hget _ ih =>
      simp only [Value.toBC]
      exact .cons rfl (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩) (ih hg)
  | fakeMutLoan _ ih =>
      simp only [Value.toBC]
      exact .mutLoan rfl (ih hg)
  | @shrLoan vis _ _ _ _ _ _ ih =>
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl (ih hg)
      | false =>
          simp only [Value.toBC]
          exact ih hg
  | resLoan _ ih =>
      simp only [Value.toBC]
      exact .resLoan rfl (ih hg)
  | @ifThenElse _ b _ _ _ _ _ _ ih =>
      cases b with
      | true =>
          simp only [Value.toBC, if_true]
          exact .ifThenElseLeft rfl (ih hg)
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElseRight rfl (ih hg)

/-- The subject's borrow node: a mutable borrow `MB(ℓ, α₀, α, τ_p_0, τ_p, w)` reached by
    `Value.CovSeeAt` is the borrow node `&α mut (τ_p | toBC(w))` of the source's BC view. -/
theorem subject_covNode {v : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (h : Value.CovSeeAt v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    BC.Value.CovNode D v.toBC α τ_p w.toBC :=
  h.covNode (.mutBorrow (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]))

end Value.CovSeeAt

/-- **G19 (a), the covariantly visible subjects below the written output are vacuous** (round
    33b): at the relaxed `End {γ}`, a mutable borrow reached from `v_out` by `Value.CovSeeAt`,
    whose initial lifetime is hidden and unprotected in the phase and whose view is below it
    (its well-formedness), does not exist (`Value.CovSeeAt.subject_covView`,
    `ReorgEnd.CallPtrProv.covView_not_le_hidden`). -/
theorem ReorgEnd.CallPtrProv.covSee_vacuous {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Value}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out) (hD : D.WellFormed)
    (hhw : Ω.hidden.toFinset ∩ ((Γ.freshBelow γ).killSet {γ}).lifetimes = ∅) {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hsee : Value.CovSeeAt v_out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hα₀ : α₀ ∈ Ω.hidden)
    (hprot : α₀ ∉ Env.prot ((Γ.freshBelow γ).killSet {γ}) Ω)
    (hle : BC.LftLe (Env.hctx ((Γ.freshBelow γ).killSet {γ}) Ω) α (some α₀)) : False :=
  hp.covView_not_le_hidden hD hhw hsee.subject_covView hα₀ hprot hle

end BorrowCheck.LLBCA

end
