/-
  BorrowCheck.LLBCA.Hidden — Hidden lists and well-formed hidden lifetimes

  See `doc/Proofs/llbca.typ` (§ Lifetime contexts): `lists(v)`, the lifetimes of
  the hidden lists of the ADT values occurring in `v`, and `hidden_wf(Γ, Ω)`, the
  conjunct of the simulation invariant stating that the hidden lifetimes are well
  formed; `self_cover(𝒟, Δ, Γ, Ω)`, the conjunct of the simulation invariant that relates
  the base future types of the loans of a cyclic content to the ghost of its borrow.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.BC.Subtyping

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

/-- The projections of `uread` paths: `*`, `.k` (component `k` of a tuple) and `.(n, k, η⃗)`
    (field `k` of the constructor `n`, whose existential lifetimes are read at `η⃗` in a folded
    header). -/
inductive SelfCover.UProj where
  | deref : SelfCover.UProj
  | field : Nat → SelfCover.UProj
  | ctorField : Nat → Nat → List Lifetime → SelfCover.UProj
  deriving DecidableEq

/-- `uread(τ, Π)`: the BC types read in `τ` along the projections `Π`, through loan
    wrappers (before a projection) and folded constructors, whose existential lifetimes are
    read at the lifetimes `η⃗` of the projection. Membership form:
    `URead D τ Π τ'` is `τ' ∈ uread(τ, Π)`. One constructor per equation of the reference; the
    `otherwise ∅` equation has none. -/
inductive SelfCover.URead (D : BC.DeclCtx) :
    BC.Value → List SelfCover.UProj → BC.Value → Prop where
  | nil : ∀ {τ τ' : BC.Value},
      τ' = τ →
      URead D τ [] τ'
  | mutLoan : ∀ {τ σ τ' : BC.Value} {α : Option Lifetime} {Pi : List SelfCover.UProj},
      τ = .mutLoan α σ →
      Pi ≠ [] →
      URead D σ Pi τ' →
      URead D τ Pi τ'
  | shrLoan : ∀ {τ σ τ' : BC.Value} {α : Option Lifetime} {Pi : List SelfCover.UProj},
      τ = .shrLoan α σ →
      Pi ≠ [] →
      URead D σ Pi τ' →
      URead D τ Pi τ'
  | resLoan : ∀ {τ τ_p τ_c τ_f τ' : BC.Value} {α β : Option Lifetime}
      {Pi : List SelfCover.UProj},
      τ = .resLoan α τ_p τ_c β τ_f →
      Pi ≠ [] →
      URead D τ_f Pi τ' →
      URead D τ Pi τ'
  | box : ∀ {τ σ τ' : BC.Value} {Pi Pi' : List SelfCover.UProj},
      τ = .box σ →
      Pi = .deref :: Pi' →
      URead D σ Pi' τ' →
      URead D τ Pi τ'
  | mutBorrow : ∀ {τ τ_p τ_c τ' : BC.Value} {α : Option Lifetime}
      {Pi Pi' : List SelfCover.UProj},
      τ = .mutBorrow α τ_p τ_c →
      Pi = .deref :: Pi' →
      URead D τ_c Pi' τ' →
      URead D τ Pi τ'
  | resBorrow : ∀ {τ τ_p τ_f τ' : BC.Value} {α β : Option Lifetime}
      {Pi Pi' : List SelfCover.UProj},
      τ = .resBorrow α τ_p β τ_f →
      Pi = .deref :: Pi' →
      URead D τ_p Pi' τ' →
      URead D τ Pi τ'
  | tuple : ∀ {τ τ_k τ' : BC.Value} {τs : List BC.Value} {k : Nat}
      {Pi Pi' : List SelfCover.UProj},
      τ = .tuple τs →
      Pi = .field k :: Pi' →
      τs[k]? = some τ_k →
      URead D τ_k Pi' τ' →
      URead D τ Pi τ'
  | cons : ∀ {τ υ_k τ' : BC.Value} {T : String} {n k : Nat} {τs υs : List BC.Value}
      {ηs : List Lifetime} {Pi Pi' : List SelfCover.UProj},
      τ = .cons T n τs υs →
      Pi = .ctorField n k ηs :: Pi' →
      υs[k]? = some υ_k →
      URead D υ_k Pi' τ' →
      URead D τ Pi τ'
  | adt : ∀ {τ τ_k τ' : BC.Value} {T : String} {T_d : BC.TypeDecl} {n k : Nat}
      {αs : List (Option Lifetime)} {τs : List BC.Value} {ηs : List Lifetime}
      {Pi Pi' : List SelfCover.UProj},
      τ = .adt T (αs.map BC.LftVar.ofOpt) τs →
      Pi = .ctorField n k ηs :: Pi' →
      D.HasTypeDecl T T_d →
      (T_d.ctorExists n).length ≤ ηs.length →
      (T_d.fieldTypes n αs τs (ηs.map some))[k]? = some τ_k →
      URead D τ_k Pi' τ' →
      URead D τ Pi τ'

/-- `uread^k(τ, Π)`, membership form. -/
inductive SelfCover.UReadIter (D : BC.DeclCtx) (τ : BC.Value) (Pi : List SelfCover.UProj) :
    Nat → BC.Value → Prop where
  | zero : ∀ {τ' : BC.Value}, τ' = τ → UReadIter D τ Pi 0 τ'
  | succ : ∀ {k : Nat} {τ'' τ' : BC.Value},
      UReadIter D τ Pi k τ'' → SelfCover.URead D τ'' Pi τ' → UReadIter D τ Pi (k + 1) τ'

/-- `strip(τ)`: `τ` without its outer loan wrappers (a reserved loan is read through its
    future type). Only loans at free optional lifetimes `ℓ^?` (`none`, `some (.free _)`) are
    stripped, as in the reference. -/
def SelfCover.strip : BC.Value → BC.Value
  | .mutLoan none τ | .mutLoan (some (.free _)) τ => SelfCover.strip τ
  | .shrLoan none τ | .shrLoan (some (.free _)) τ => SelfCover.strip τ
  | .resLoan none _ _ none τ_f | .resLoan none _ _ (some (.free _)) τ_f
  | .resLoan (some (.free _)) _ _ none τ_f
  | .resLoan (some (.free _)) _ _ (some (.free _)) τ_f => SelfCover.strip τ_f
  | τ => τ

/-- `fallback(Γ, τ)`: `τ` has a plain supertype forgettable at some shared-loan index. -/
def SelfCover.Fallback (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : BC.Value) :
    Prop :=
  ∃ τ' Α Α', BC.Subtype D Δ.toBC Γ.toLftCtx Α τ τ' ∧
    BC.Forgettable D Δ.toBC Γ.toLftCtx Α' true τ'

/-- `covers(Γ, τ_f, τ_c)`: the ghost `τ_c` covers the base future type `τ_f` of a cyclic loan,
    at every depth from `k₀` on along a non-empty path `Π` whose instantiations are hidden. -/
def SelfCover.Covers (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ_f τ_c : BC.Value) :
    Prop :=
  SelfCover.Fallback D Δ Γ τ_f ∨
    ∃ (Pi : List SelfCover.UProj) (k₀ : Nat), Pi ≠ [] ∧
      (∀ {n k : Nat} {ηs : List Lifetime}, .ctorField n k ηs ∈ Pi → ηs.toFinset ⊆ Γ.hidden) ∧
      ∀ k ≥ k₀,
      (∃ τ, SelfCover.UReadIter D τ_c Pi k τ) ∧
      ∀ τ, SelfCover.UReadIter D τ_c Pi k τ → ∃ Α,
        BC.Subtype D Δ.toBC Γ.toLftCtx Α τ_f (SelfCover.strip τ)

/-- `self_cover(𝒟, Δ, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime contexts): BC checks a
    cyclic loan only through the ghost `τ_c` of its borrow. A conjunct of the reference's
    simulation invariant `sim_inv`, not carried yet by `Env.SimInvariant`. -/
def Env.SelfCover (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {i : Nat} {Pi_b : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
    EnvRead Ω ⟨i, Pi_b⟩ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    PathElem.var ∉ Pi_b →
    ∀ {i_l : Nat} {Pi_l : PathElems} {vis : Bool} {α : Option Lifetime} {τ_f : BC.Value}
      {τ_s : List BC.Value},
      EnvRead Ω ⟨i_l, Pi_l⟩ (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s) →
      PathElem.var ∉ Pi_l →
      SelfCover.Covers D Δ Γ τ_f τ_c

end BorrowCheck.LLBCA

end
