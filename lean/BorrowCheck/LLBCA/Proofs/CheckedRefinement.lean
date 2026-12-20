/-
  BorrowCheck.LLBCA.Proofs.CheckedRefinement — Checked environment refinement

  Proof-side witnesses for the lightweight rules in
  `doc/Proofs/llbca.typ`, § Environment refinement.
-/
module

public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.Proofs.Linkage
public import BorrowCheck.LLBCA.Proofs.CheckedCyclicRefinement
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed


@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Check one complete replacement against the source `Ω`. The root is strict;
    named payloads retain their stronger frozen check through `WellFormed`. As in the
    simulation invariant, the local checks, the links and the droppability of an anonymous
    binding are stated in `Env.hctx Γ Ω`, and an outer-frame replacement keeps the
    lifetimes BC sees, and the initial lifetimes, frozen in `Γ^Ω` whenever the replaced value had
    them frozen there (`outer_frozen`). The next three checks keep `hidden_wf`; the last keeps
    `var_frozen`: the type-variable payloads of `v'` are frozen in the stored `Γ`. -/
@[typst "pcheckbinding" [true, true, true, true, true, true] false]
def CheckBinding (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (i : Nat) (v' : Value) : Prop :=
  ∃ b v, Ω.bindings[i]? = some (b, v) ∧
    v'.WellFormed D Δ (Env.hctx Γ Ω) ∅ false ∧
    v'.AllValidLifetimes (Env.hctx Γ Ω) ∧
    v'.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω ∧
    v'.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω ∧
    (b = .anon → Forgettable D Δ (Env.hctx Γ Ω) ∅ false v') ∧
    (Ω.curFrame.bindings.length ≤ i →
      v.toBC.lifetimes ∪ v.initLfts ⊆ (Env.hctx Γ Ω).frozen →
      v'.toBC.lifetimes ∪ v'.initLfts ⊆ (Env.hctx Γ Ω).frozen) ∧
    v'.hidden = v.hidden ∧ v'.AnchorsHidden ∧
    (∀ x, b = .named x → Ω.hidden.toFinset ∩ v'.toBC.lifetimes = ∅) ∧
    (∀ {P : PathElems} {name : String} {w : Value}, Read v' P (.var name w) → w.Frozen Γ) ∧
    v'.toBC.lifetimes ⊆ v.toBC.lifetimes

/-- The exact physical spine `R_Γ(v, Pi, w)` used only by current-view refinement.
    Initial-view refinement instead uses unrestricted physical `Read`/`Write`. -/
@[typst "pcurrentviewspine" [true, true, true, true] false]
def CurrentViewSpine (Γ : LftCtx) : Value → PathElems → Value → Prop
  | v, [], w => v = w
  | .box v, .deref :: Pi, w => CurrentViewSpine Γ v Pi w
  | .mutBorrow _ _ _ _ _ v, .deref :: Pi, w => CurrentViewSpine Γ v Pi w
  | .shrLoan _ _ _ v, .loan :: Pi, w => CurrentViewSpine Γ v Pi w
  | .fakeMutLoan α v, .loan :: Pi, w =>
      BC.LftDead Γ α ∧ CurrentViewSpine Γ v Pi w
  | .tuple vs, .field f :: Pi, w =>
      ∃ h : f < vs.length, CurrentViewSpine Γ vs[f] Pi w
  | .adt _ _ true _ _ vs _ _ _, .field f :: Pi, w =>
      ∃ h : f < vs.length, CurrentViewSpine Γ vs[f] Pi w
  | _, _, _ => False

/-- One checked representation or shared-view refinement of a complete binding. -/
@[typst "jcheckedrefine" [true, true, true, false, false]]
inductive DirectRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop where
  /-- A subtyping of a binding of the current frame only: at an outer binding, Subtype-Adt could
      raise a field of a folded value above every forgettable view, breaking
      `outer_revealed_covered` (`reports/bc3-assess-orc-subtype.md` §2.1). The subtyping keeps
      every unreserved reserved loan unreserved (`Value.ResKept`), the contained fold
      anchors (`Value.ACKept`), and the fields of the folded values hiding a lifetime
      (`Value.FoldFieldsKept`). -/
  | physical : ∀ {i : Nat} {v v' : Value},
      Ω.lookup i = some v →
      Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet v v' →
      v.ResKept v' →
      v.ACKept v' →
      CheckBinding D Δ Γ Ω i v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      i < Ω.curFrame.bindings.length →
      v.FoldFieldsKept v' ∧ v.ViewKept (Env.hctx Γ Ω) v' →
      DirectRefine D Δ Γ Ω Ω'
  | initial : ∀ {i : Nat} {v v' : Value} {Pi : PathElems}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Ty}
      {α : Option Lifetime},
      Ω.lookup i = some v →
      Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ'₀ τ₀ →
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ'₀ τ →
      Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v' →
      CheckBinding D Δ Γ Ω i v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      DirectRefine D Δ Γ Ω Ω'
  | current : ∀ {i : Nat} {v v' : Value} {Pi : PathElems}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty}
      {α : Option Lifetime},
      Ω.lookup i = some v →
      CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ) →
      α ≠ none →
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ τ' →
      BC.SharedSubtype D Δ.toBC Γ τ' τ →
      Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v' →
      CheckBinding D Δ Γ Ω i v' →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      DirectRefine D Δ Γ Ω Ω'
  | cyclic : ∀ {i : Nat} {v v' : Value},
      Ω.lookup i = some v →
      CyclicRepr D Δ (Env.hctx Γ Ω) v v' →
      CheckBinding D Δ Γ Ω i v' →
      CyclicPairs D Δ (Env.hctx Γ Ω) v' →
      CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) v v' →
      v'.initLfts ⊆ v.initLfts →
      EnvWrite Ω ⟨i, []⟩ v' Ω' →
      Value.SpineFixed v v' →
      DirectRefine D Δ Γ Ω Ω'

/-- The reflexive-transitive closure of checked environment refinement. -/
@[typst "jcheckedrefinestar" [true, true, true, false, false]]
inductive Refine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Env → Env → Prop where
  | refl : ∀ {Ω Ω' : Env},
      Ω' = Ω →
      Refine D Δ Γ Ω Ω'
  | step : ∀ {Ω₀ Ω₁ Ω₂ : Env},
      DirectRefine D Δ Γ Ω₀ Ω₁ →
      Refine D Δ Γ Ω₁ Ω₂ →
      Refine D Δ Γ Ω₀ Ω₂

end BorrowCheck.LLBCA

end
