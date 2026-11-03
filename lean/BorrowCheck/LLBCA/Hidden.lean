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

/-- `lists(Ω)`: the union of the sets `lists(v)` over the bindings `(b ↦ v)` of `Ω`. -/
@[typst "phiddenlists" [true] false]
noncomputable def Env.hiddenLists (Ω : Env) : Finset Lifetime :=
  Ω.bindings.foldr (fun p acc => p.2.hiddenLists ∪ acc) ∅

/-- `α^? ∉ lists(v)`: the optional lifetime `α^?` is not a lifetime of the hidden
    lists of `v` (`∅` never is). Lean-only artefact: as for
    `BC.ExtLftCtx.NotForbidden`, `lists(v)` is a set of (non-empty) lifetimes, so
    the membership of an optional lifetime is stated on its non-empty case. -/
@[typst "pnotinhiddenlists" [true, true] false]
def Value.NotInHiddenLists (α : Option Lifetime) (v : Value) : Prop :=
  ∀ a, α = some a → a ∉ v.hiddenLists

/-- `vis_lfts(v)`: the lifetimes of the positions of `v` counted by `local_vis`: those
    shown by `toBC(v)`, except ghost types, pins and layout annotations, together with
    those of the values retained by activated reserved borrows and loans. -/
@[typst "pvislfts" [true] false]
def Value.visLifetimes : Value → Finset Lifetime
  | .lit _ _ => ∅
  | .var _ _ => ∅
  | .bot _ _ => ∅
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.visLifetimes) ∅
  | .mutLoan true _ _ α τ_f τs => {α} ∪ (latestFuture τ_f τs).lifetimes
  | .virtualMutLoan _ α _ τ_f τs => {α} ∪ (latestFuture τ_f τs).lifetimes
  | .mutLoan false _ _ _ τ_f τs => (latestFuture τ_f τs).lifetimes
  | .cyclicMutLoan false _ _ _ τ_f τs => (latestFuture τ_f τs).lifetimes
  | .cyclicResLoan false _ _ _ _ τ_f τs _ => (latestFuture τ_f τs).lifetimes
  | .resLoan false _ _ _ _ _ false _ _ τ_f τs => (latestFuture τ_f τs).lifetimes
  | .mutBorrow _ _ α _ τ_p v_c =>
      optionalLifetimeSet α ∪ τ_p.lifetimes ∪ v_c.visLifetimes
  | .deadMutBorrow α _ τ_p _ _ => optionalLifetimeSet α ∪ τ_p.lifetimes
  | .cyclicMutBorrow _ _ α _ τ_p _ _ _ => optionalLifetimeSet α ∪ τ_p.lifetimes
  | .cyclicMutLoan true _ _ α τ_f τs =>
      optionalLifetimeSet α ∪ (latestFuture τ_f τs).lifetimes
  | .fakeMutLoan α v => optionalLifetimeSet α ∪ v.visLifetimes
  | .shrLoan true _ α v => optionalLifetimeSet α ∪ v.visLifetimes
  | .shrLoan false _ _ v => v.visLifetimes
  | .box v => v.visLifetimes
  | .ifThenElse _ _ v _ _ => v.visLifetimes
  | .shrBorrow _ _ _ α τ => optionalLifetimeSet α ∪ τ.lifetimes
  | .deadShrBorrow α _ τ => optionalLifetimeSet α ∪ τ.lifetimes
  | .resBorrow true _ _ α τ_p τs _ β _ τ_f =>
      {α} ∪ (latestFuture τ_p τs).lifetimes ∪ optionalLifetimeSet β ∪ τ_f.lifetimes
  | .resBorrow false _ _ _ τ_p τs _ β _ τ_f =>
      optionalLifetimeSet β ∪ τ_f.lifetimes ∪ (latestFuture τ_p τs).lifetimes
  | .cyclicResBorrow _ _ _ β _ τ_f τ_p τs =>
      optionalLifetimeSet β ∪ τ_f.lifetimes ∪ (latestFuture τ_p τs).lifetimes
  | .activatedResBorrow α τ_p β τ_f v_b =>
      optionalLifetimeSet α ∪ τ_p.lifetimes ∪ optionalLifetimeSet β ∪ τ_f.lifetimes ∪
        v_b.visLifetimes
  | .resLoan true _ _ α τ_p v_c _ _ β τ_f τs =>
      optionalLifetimeSet α ∪ τ_p.lifetimes ∪ v_c.visLifetimes ∪ optionalLifetimeSet β ∪
        (latestFuture τ_f τs).lifetimes
  | .resLoan false _ _ _ _ _ true _ β τ_f τs =>
      optionalLifetimeSet β ∪ (latestFuture τ_f τs).lifetimes
  | .activatedResLoan α τ_p _ β τ_f v_l =>
      optionalLifetimeSet α ∪ τ_p.lifetimes ∪ optionalLifetimeSet β ∪ τ_f.lifetimes ∪
        v_l.visLifetimes
  | .cyclicResLoan true _ _ _ β τ_f τs _ => {β} ∪ (latestFuture τ_f τs).lifetimes
  | .adt _ _ true _ _ υs _ _ => υs.foldl (fun acc υ => acc ∪ υ.visLifetimes) ∅
  | .adt T _ false (some αs) τs _ _ _ => (BC.Value.adt T αs τs).lifetimes
  | .adt T _ false none τs _ _ _ => (BC.Value.adt T [] τs).lifetimes
  | .fnPtr _ _ τ_fn _ => τ_fn.lifetimes

/-- `local_vis(H, v)`: the lifetimes of `H` listed in `v` occur (at the positions
    counted by `vis_lfts`) only inside the ADT values that list them. -/
@[typst "plocalvis" [true, true] false]
def Value.LocalVis (H : Finset Lifetime) (v : Value) : Prop :=
  ∀ η ∈ H, ∀ (Pi : PathElems) (w : Value) (T : String) (n : Nat) (cons : Bool)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
    (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
    Read v Pi (.adt T n cons αs? τs υs ηs τ_h_0?) → η ∈ ηs →
    Write v Pi (.tuple []) w → η ∉ w.visLifetimes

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
