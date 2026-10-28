/-
  BorrowCheck.LLBCA.Hidden — Well-formedness of the hidden lifetimes

  See `doc/Proofs/llbca.typ` (§ Lifetime contexts): the hidden lifetimes of an
  LLBC^α lifetime context and the hidden lists of the ADT values of an
  environment, `hidden_wf(Γ, Ω)`, the validity of the hidden constraints,
  `hidden_constraints_valid(Γ, Ω)`, the coverage of the sets of the cyclic pairs,
  `cyclic_sets_covered(Γ, Ω)`, and the replacement of hidden lists, `Ω ≈^Y_hidden Ω'`.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Replacing hidden lists -/

/-- `v ≈^Y_hidden v'` on values (the value-level part of `Env.Rehide`): `v'` is `v` where
    the hidden lists of some ADT values have been replaced, where some lifetimes have been
    removed from retained lists (the retained list `η⃗'` of the DMB, ARL and GH values of `v'`
    is a sublist `η⃗' <+ η⃗` of that of `v`), and where some values at *typed
    hidden positions* have been wrapped in ghost holders `GH(w, η⃗)` with `{η⃗} ⊆ Y`
    (`doc/Proofs/llbca.typ`, § Reorganizations). The flag `typed` records whether `v` sits at
    a typed hidden position, which BC places cannot reach: the content of a CMB, the fields of
    a folded ADT value, the content of a VML, an RL or a CRL, the content `v_b` of an ARB and
    the part `v_l` of an ARL. The reference states the relation in prose; it is mechanized
    with one congruence constructor per value form holding a value (`refl` covers the
    others). -/
inductive Value.Rehide (Y : Finset Lifetime) : Bool → Value → Value → Prop where
  | refl : ∀ {typed : Bool} {v v' : Value}, v' = v → Rehide Y typed v v'
  /-- Wrapping a value at a typed hidden position. -/
  | wrap : ∀ {typed : Bool} {v v' w : Value} {ηs : List Lifetime},
      typed = true →
      v' = .ghost w ηs →
      ηs.toFinset ⊆ Y →
      Rehide Y false v w →
      Rehide Y typed v v'
  | var : ∀ {typed : Bool} {v v' : Value} {a : String} {v₀ v'₀ : Value},
      v = .var a v₀ →
      v' = .var a v'₀ →
      Rehide Y false v₀ v'₀ →
      Rehide Y typed v v'
  | tuple : ∀ {typed : Bool} {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length), Rehide Y false vs[i] vs'[i]) →
      Rehide Y typed v v'
  /-- Some lifetimes may be removed from the retained list of a dead mutable borrow. -/
  | deadMutBorrow : ∀ {typed : Bool} {v v' : Value} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs ηs' : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      v' = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs' →
      ηs'.Sublist ηs →
      Rehide Y typed v v'
  | mutBorrow : ∀ {typed : Bool} {v v' : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c v'_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      v' = .mutBorrow ℓ α₀ α τ_p_0 τ_p v'_c →
      Rehide Y false v_c v'_c →
      Rehide Y typed v v'
  | cyclicMutBorrow : ∀ {typed : Bool} {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v'_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      v' = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v'_c →
      Rehide Y true v_c v'_c →
      Rehide Y typed v v'
  | virtualMutLoan : ∀ {typed : Bool} {v v' : Value} {α₀ α : Lifetime} {v_l v'_l : Value}
      {τ_f : BC.Value} {τ_s : List BC.Value},
      v = .virtualMutLoan α₀ α v_l τ_f τ_s →
      v' = .virtualMutLoan α₀ α v'_l τ_f τ_s →
      Rehide Y true v_l v'_l →
      Rehide Y typed v v'
  | fakeMutLoan : ∀ {typed : Bool} {v v' : Value} {α : Option Lifetime} {v_l v'_l : Value},
      v = .fakeMutLoan α v_l →
      v' = .fakeMutLoan α v'_l →
      Rehide Y false v_l v'_l →
      Rehide Y typed v v'
  | shrLoan : ∀ {typed : Bool} {v v' : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {v_l v'_l : Value},
      v = .shrLoan vis ℓ α v_l →
      v' = .shrLoan vis ℓ α v'_l →
      Rehide Y false v_l v'_l →
      Rehide Y typed v v'
  | activatedResBorrow : ∀ {typed : Bool} {v v' : Value} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value} {v_b v'_b : Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      v' = .activatedResBorrow α τ_p β τ_f v'_b →
      Rehide Y true v_b v'_b →
      Rehide Y typed v v'
  | resLoan : ∀ {typed : Bool} {v v' : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v_c v'_c : Value} {τ_s : List BC.Value},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s →
      v' = .resLoan res ℓ α₀ α τ_p v'_c vis β₀ β τ_f τ_s →
      Rehide Y true v_c v'_c →
      Rehide Y typed v v'
  | activatedResLoan : ∀ {typed : Bool} {v v' : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value} {v_l v'_l : Value} {ηs ηs' : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      v' = .activatedResLoan α τ_p τ_c β τ_f v'_l ηs' →
      ηs'.Sublist ηs →
      Rehide Y true v_l v'_l →
      Rehide Y typed v v'
  | cyclicResLoan : ∀ {typed : Bool} {v v' : Value} {vis : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τ_s : List BC.Value}
      {v_c v'_c : Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c →
      v' = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v'_c →
      Rehide Y true v_c v'_c →
      Rehide Y typed v v'
  | box : ∀ {typed : Bool} {v v' v₀ v'₀ : Value},
      v = .box v₀ →
      v' = .box v'₀ →
      Rehide Y false v₀ v'₀ →
      Rehide Y typed v v'
  /-- The hidden list of an ADT value may be replaced; the fields of a folded ADT value are
      typed hidden positions. -/
  | adt : ∀ {typed : Bool} {v v' : Value} {T : String} {n : Nat} {cons : Bool}
      {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs vs' : List Value}
      {ηs ηs' : List Lifetime},
      v = .adt T n cons αs τs vs ηs →
      v' = .adt T n cons αs τs vs' ηs' →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length), Rehide Y (!cons) vs[k] vs'[k]) →
      Rehide Y typed v v'
  | botSome : ∀ {typed : Bool} {v v' v₀ v'₀ : Value} {τ : BC.Value},
      v = .bot (some v₀) τ →
      v' = .bot (some v'₀) τ →
      Rehide Y false v₀ v'₀ →
      Rehide Y typed v v'
  | ifThenElse : ∀ {typed : Bool} {v v' : Value} {s : SymbolId} {b : Bool} {v₀ v'₀ : Value}
      {τ_i_0 τ : BC.Value},
      v = .ifThenElse s b v₀ τ_i_0 τ →
      v' = .ifThenElse s b v'₀ τ_i_0 τ →
      Rehide Y false v₀ v'₀ →
      Rehide Y typed v v'
  | ghost : ∀ {typed : Bool} {v v' v₀ v'₀ : Value} {ηs ηs' : List Lifetime},
      v = .ghost v₀ ηs →
      v' = .ghost v'₀ ηs' →
      ηs'.Sublist ηs →
      Rehide Y false v₀ v'₀ →
      Rehide Y typed v v'

/-- `Ω ≈^Y_hidden Ω'`: `Ω'` is `Ω` where the hidden lists of some ADT values have been
    replaced, where some lifetimes have been removed from retained lists, and where some values at typed hidden positions have been wrapped in ghost
    holders `GH(v, η⃗)` with `{η⃗} ⊆ Y` (`Value.Rehide`, binding by binding; the frames are
    kept). -/
@[typst "jrehide" [true, true, true] false]
def Env.Rehide (Y : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun e e' =>
      (e = .frame ∧ e' = .frame) ∨
      ∃ b v v', e = .binding b v ∧ e' = .binding b v' ∧ Value.Rehide Y false v v')
    Ω.elems Ω'.elems

/-! ### Well-formed hidden lifetimes -/

/-- `hidden_wf(𝒟, Γ, Ω)`: the hidden lifetimes are well formed in `Γ` and `Ω`
    (`doc/Proofs/llbca.typ`, § Lifetime contexts):
    - every ADT value of `Ω` has a declared type, and its hidden list either
      instantiates the existential lifetimes of its constructor, or is empty and the
      value is an unfolded constructor application (`cons`);
    - the lifetimes of the hidden lists of the ADT values are pairwise distinct (within a
      list and between lists), and `hidden(Ω) ⊆ Γ.hidden` (a multiset used as a set stands
      for its support: the retained lists of DMB, ARL and GH values hold hidden lifetimes
      too, possibly repeated);
    - for every named binding `x ↦ w` of `Ω`, in every frame,
      `lifetimes_nl(toBC(w)) ∩ Γ.hidden = ∅`.

    The ADT values of `Ω` are the values read at some path of `Ω`; two lists are
    distinct when they are read at distinct paths. -/
@[typst "phiddenwf" [true, true, true] false]
def HiddenWf (D : BC.DeclCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  (∀ π T n cons αs? τs vs ηs, EnvRead Ω π (.adt T n cons αs? τs vs ηs) →
    ∃ T_d, D.HasTypeDecl T T_d ∧
      (ηs.length = (T_d.ctorExists n).length ∨ (ηs = [] ∧ cons = true))) ∧
  ((∀ π T n cons αs? τs vs ηs, EnvRead Ω π (.adt T n cons αs? τs vs ηs) → ηs.Nodup) ∧
    (∀ π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs',
      EnvRead Ω π (.adt T n cons αs? τs vs ηs) →
      EnvRead Ω π' (.adt T' n' cons' αs'? τs' vs' ηs') →
      π ≠ π' → Disjoint ηs.toFinset ηs'.toFinset) ∧
    Ω.hiddenOf.toFinset ⊆ Γ.hidden) ∧
  (∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅)

/-- `hidden_constraints_valid(Γ, Ω)`: every hidden constraint `λ ≤ η` of `Γ` is
    justified by a shared loan `ρ` of `Ω` with `Γ ⊢ λ ≤ ρ`, below which lies (at
    the projections `P`) an ADT value whose hidden list contains `η`, `λ` being
    below the initial lifetime of every mutable borrow dereferenced by `P` and of
    every reserved loan entered by `P` (`doc/Proofs/llbca.typ`, § Lifetime
    contexts). -/
@[typst "phcvalid" [true, true] false]
def HiddenConstraintsValid (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ c ∈ Γ.hconstraints,
    ∃ (π_l : Path) (vis : Bool) (ℓ : LoanId) (ρ : Option Lifetime) (v_l : Value)
      (P : PathElems) (v : Value),
      EnvRead Ω π_l (.shrLoan vis ℓ ρ v_l) ∧ BC.LftLe Γ (some c.shorter) ρ ∧
      Read v_l P v ∧
      (∃ T n cons αs? τs vs ηs, v = .adt T n cons αs? τs vs ηs ∧ c.longer ∈ ηs) ∧
      (∀ P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c, P = P₁ ++ PathElem.deref :: P₂ →
        Read v_l P₁ (.mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c) →
        BC.LftLe Γ (some c.shorter) (some α₀)) ∧
      (∀ P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, P = P₁ ++ PathElem.loan :: P₂ →
        Read v_l P₁ (.resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs) →
        BC.LftLe Γ (some c.shorter) (some α₀))

/-- `cyclic_sets_covered(Γ, Ω)`: the sets `Α_c` of the cyclic pairs are covered by
    lifetimes BC sees (`doc/Proofs/llbca.typ`, § Lifetime contexts): every cyclic pair has
    an anchor set `Α_l` such that every `γ^? ∈ Α_c` is dead, belongs to `Α_l`, or is below
    some `δ ∈ Α_l` with `δ ∈ toBC(Γ).live`. An anchor set of a cyclic mutable pair
    is the set of a walk of the outer shared loans (`OuterSharedLoans`) from `∅` ending at
    the cyclic loan's place; for a cyclic reserved pair it is `filter_{Γ,β₀}` of such a set
    ending at the cyclic borrow's place. -/
@[typst "pcyccovered" [true, true] false]
def CyclicSetsCovered (Γ : LftCtx) (Ω : Env) : Prop :=
  (∀ (π_b : Path) (ℓ : LoanId) (Α_c : BC.LftSet) (β : Option Lifetime)
      (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (v_c : Value) (π_l : Path) (vis : Bool)
      (α : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value),
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ (π_src : Path) (v_src : Value) (P_src : BC.Projs) (Α_l : BC.LftSet),
      EnvRead Ω π_src v_src ∧
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l ∧
      ∀ γ ∈ Α_c, BC.LftDead Γ γ ∨ γ ∈ Α_l ∨
        ∃ δ, some δ ∈ Α_l ∧ BC.LftLe Γ γ (some δ) ∧ δ ∈ Γ.toBC.live) ∧
  (∀ (π_l : Path) (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ β : Lifetime)
      (τ_f : BC.Value) (τs : List BC.Value) (v_c : Value) (π_b : Path)
      (β_b : Option Lifetime) (τ_b_0 τ_b τ_p : BC.Value) (τs' : List BC.Value),
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
    ∃ (π_src : Path) (v_src : Value) (P_src : BC.Projs) (Α_b : BC.LftSet),
      EnvRead Ω π_src v_src ∧
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b ∧
      ∀ γ ∈ Α_c, BC.LftDead Γ γ ∨ γ ∈ BC.LftSet.filterLe Γ (some β₀) Α_b ∨
        ∃ δ, some δ ∈ BC.LftSet.filterLe Γ (some β₀) Α_b ∧ BC.LftLe Γ γ (some δ) ∧
          δ ∈ Γ.toBC.live)

end BorrowCheck.LLBCA

end
