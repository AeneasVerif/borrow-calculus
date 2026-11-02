/-
  BorrowCheck.LLBCA.Hidden — Hidden lists and well-formed hidden lifetimes

  See `doc/Proofs/llbca.typ` (§ Lifetime contexts): `lists(v)`, the lifetimes of
  the hidden lists of the ADT values occurring in `v`, and `hidden_wf(Γ, Ω)`, the
  conjunct of the simulation invariant stating that the hidden lifetimes are well
  formed.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.LftCtx

@[expose] public section

namespace BorrowCheck.LLBCA

open Classical in
/-- `lists(v)`: the set of the lifetimes of the hidden lists of the ADT values
    occurring in `v` (the values `w` such that `read(v, Π, w)` for some `Π`).

    Lean-only: the extended lifetime contexts in which `lists(v)` is used take
    finite sets (`Finset`), so the set is converted to a finite set; it is finite
    since a value is a finite tree (`∅` is a fallback that is never reached). -/
@[typst "phiddenlists" [true] false]
noncomputable def Value.hiddenLists (v : Value) : Finset Lifetime :=
  let S : Set Lifetime := {η | ∃ (Pi : PathElems) (T : String) (n : Nat) (cons : Bool)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
    (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
    Read v Pi (.adt T n cons αs? τs υs ηs τ_h_0?) ∧ η ∈ ηs}
  if h : S.Finite then h.toFinset else ∅

/-- `α^? ∉ lists(v)`: the optional lifetime `α^?` is not a lifetime of the hidden
    lists of `v` (`∅` never is). Lean-only artefact: as for
    `BC.ExtLftCtx.NotForbidden`, `lists(v)` is a set of (non-empty) lifetimes, so
    the membership of an optional lifetime is stated on its non-empty case. -/
@[typst "pnotinhiddenlists" [true, true] false]
def Value.NotInHiddenLists (α : Option Lifetime) (v : Value) : Prop :=
  ∀ a, α = some a → a ∉ v.hiddenLists

/-- `hidden_wf(Γ, Ω)`: the hidden lifetimes are well formed in `Γ` and `Ω`
    (`doc/Proofs/llbca.typ`, § Lifetime contexts):
    - they are live, not frozen and unconstrained;
    - the hidden lists hold distinct hidden lifetimes;
    - BC does not see them: no named binding, in any frame, mentions one in the
      lifetimes `lifetimes_nl` of its BC view.

    A conjunct of the simulation invariant (`Env.SimInvariant`). -/
@[typst "phiddenwf" [true, true] false]
def Env.HiddenWf (Γ : LftCtx) (Ω : Env) : Prop :=
  (Γ.hidden ⊆ Γ.live ∧
    Γ.hidden ∩ Γ.frozen = ∅ ∧
    ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden) ∧
  (∀ (π : Path) (T : String) (n : Nat) (cons : Bool)
      (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
      (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
    EnvRead Ω π (.adt T n cons αs? τs υs ηs τ_h_0?) →
    ηs.toFinset ⊆ Γ.hidden ∧ ηs.Nodup ∧
    ∀ (π' : Path) (T' : String) (n' : Nat) (cons' : Bool)
      (αs'? : Option (List (Option Lifetime))) (τs' : List BC.Value) (υs' : List Value)
      (ηs' : List Lifetime) (τ'_h_0? : Option BC.Value),
      EnvRead Ω π' (.adt T' n' cons' αs'? τs' υs' ηs' τ'_h_0?) → π' ≠ π →
      ηs.toFinset ∩ ηs'.toFinset = ∅) ∧
  (∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
    v.toBC.lifetimes ∩ Γ.hidden = ∅)

end BorrowCheck.LLBCA

end
