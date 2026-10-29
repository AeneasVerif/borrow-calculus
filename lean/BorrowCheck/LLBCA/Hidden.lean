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

/-- `⊢ τ[Π] = τ'` on a BC type along an LLBC^α path, as used by the future-view conjunct of
    `hidden_wf(𝒟, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime contexts): BC's type read
    (`BC.Read`, `doc/BC/08-path.typ`), where `cycle` also enters the current type of a mutable
    borrow type and `if` either branch of a conditional type. -/
@[typst "jreadty" [false, true, true]]
inductive ReadTy : BC.Value → PathElems → BC.Value → Prop where
  | base : ∀ {τ τ' : BC.Value} {projs : PathElems},
      projs = [] →
      τ' = τ →
      ReadTy τ projs τ'
  | derefBox : ∀ {v τ' τ : BC.Value} {projs Pi : PathElems},
      v = .box τ →
      projs = .deref :: Pi →
      ReadTy τ Pi τ' →
      ReadTy v projs τ'
  | derefMutBorrow : ∀ {v τ' : BC.Value} {α : Option Lifetime}
      {τ_p τ_c : BC.Value} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .deref :: Pi →
      ReadTy τ_c Pi τ' →
      ReadTy v projs τ'
  /-- `cycle` enters the current type of a mutable borrow type. -/
  | cycleMutBorrow : ∀ {v τ' : BC.Value} {α : Option Lifetime}
      {τ_p τ_c : BC.Value} {projs Pi : PathElems},
      v = .mutBorrow α τ_p τ_c →
      projs = .cycle :: Pi →
      ReadTy τ_c Pi τ' →
      ReadTy v projs τ'
  | mutLoan : ∀ {v τ' τ : BC.Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .mutLoan α τ →
      projs = .loan :: Pi →
      ReadTy τ Pi τ' →
      ReadTy v projs τ'
  | derefShrBorrow : ∀ {v τ' τ : BC.Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .shrBorrow α τ →
      projs = .deref :: Pi →
      ReadTy τ Pi τ' →
      ReadTy v projs τ'
  | shrLoan : ∀ {v τ' τ : BC.Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .shrLoan α τ →
      projs = .loan :: Pi →
      ReadTy τ Pi τ' →
      ReadTy v projs τ'
  | resLoan : ∀ {v τ' τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime}
      {projs Pi : PathElems},
      v = .resLoan α τ_p τ_c β τ_f →
      projs = .loan :: Pi →
      ReadTy τ_c Pi τ' →
      ReadTy v projs τ'
  | fieldTuple : ∀ {v τ τ' : BC.Value} {τs : List BC.Value}
      {i : Nat} {projs Pi : PathElems},
      v = .tuple τs →
      τs[i]? = some τ →
      projs = .field i :: Pi →
      ReadTy τ Pi τ' →
      ReadTy v projs τ'
  | fieldCons : ∀ {v τ' υ_f : BC.Value} {T : String} {n : Nat}
      {τs υs : List BC.Value}
      {f : Nat} {projs Pi : PathElems},
      v = .cons T n τs υs →
      υs[f]? = some υ_f →
      projs = .field f :: Pi →
      ReadTy υ_f Pi τ' →
      ReadTy v projs τ'
  /-- `if` enters either branch of a conditional type: the first one. -/
  | ifThenElseThen : ∀ {v τ' τ₁ τ₂ : BC.Value} {s : SymbolId} {projs Pi : PathElems},
      v = .ifThenElse s τ₁ τ₂ →
      projs = .ifThenElse :: Pi →
      ReadTy τ₁ Pi τ' →
      ReadTy v projs τ'
  /-- `if` enters either branch of a conditional type: the second one. -/
  | ifThenElseElse : ∀ {v τ' τ₁ τ₂ : BC.Value} {s : SymbolId} {projs Pi : PathElems},
      v = .ifThenElse s τ₁ τ₂ →
      projs = .ifThenElse :: Pi →
      ReadTy τ₂ Pi τ' →
      ReadTy v projs τ'

/-- A path with its `↓` (`loan`) and `↓_if` (`ifThenElse`) steps removed: the future-view
    conjunct of `hidden_wf(𝒟, Γ, Ω)` relates the paths `Π_v` and `Π_t` "equal once their `↓`
    and `↓_if` steps are removed". -/
def PathElems.withoutLoanIf (Pi : PathElems) : PathElems :=
  Pi.filter (fun e => e != .loan && e != .ifThenElse)

/-- The stored contents `v_c` of `Ω` and their stored views `τ_v`, as listed by the
    future-view conjunct of `hidden_wf(𝒟, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime
    contexts): one constructor per case (the RL and CRL cases, with an "either … or …", have
    one constructor per alternative). -/
inductive StoredContentView (Ω : Env) (v_c : Value) (τ_v : BC.Value) : Prop where
  /-- `⊢ Ω[_] = VML(_, _, v_c, τ_f, τ⃗_s)` and `τ_v ∈ τ_f :: τ⃗_s`. -/
  | virtualMutLoan {π : Path} {α₀ α : Lifetime} {τ_f : BC.Value} {τ_s : List BC.Value} :
      EnvRead Ω π (.virtualMutLoan α₀ α v_c τ_f τ_s) →
      τ_v ∈ τ_f :: τ_s →
      StoredContentView Ω v_c τ_v
  /-- `⊢ Ω[_] = ML(_, ℓ, _, _, τ_f, τ⃗_s)`, `⊢ Ω[_] = MB(ℓ, _, _, _, _, v_c)` and
      `τ_v ∈ τ_f :: τ⃗_s`. -/
  | mutLoan {π π' : Path} {vis : Bool} {ℓ : LoanId} {α₀ α α'₀ : Lifetime}
      {α' : Option Lifetime} {τ_f τ_p_0 τ_p : BC.Value} {τ_s : List BC.Value} :
      EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τ_s) →
      EnvRead Ω π' (.mutBorrow ℓ α'₀ α' τ_p_0 τ_p v_c) →
      τ_v ∈ τ_f :: τ_s →
      StoredContentView Ω v_c τ_v
  /-- `⊢ Ω[_] = CML(_, ℓ, _, _, τ_f, τ⃗_s)`, `⊢ Ω[_] = CMB(ℓ, _, _, _, _, _, _, v_c)` and
      `τ_v ∈ τ_f :: τ⃗_s`. -/
  | cyclicMutLoan {π π' : Path} {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet}
      {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τ_s : List BC.Value} :
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α α τ_f τ_s) →
      EnvRead Ω π' (.cyclicMutBorrow ℓ Α' β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      τ_v ∈ τ_f :: τ_s →
      StoredContentView Ω v_c τ_v
  /-- `⊢ Ω[_] = RL(_, ℓ, _, _, _, v_c, _, _, _, τ_f, τ⃗_s)` and `τ_v ∈ τ_f :: τ⃗_s`. -/
  | resLoan {π : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τ_s : List BC.Value} :
      EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s) →
      τ_v ∈ τ_f :: τ_s →
      StoredContentView Ω v_c τ_v
  /-- `⊢ Ω[_] = RL(_, ℓ, _, _, _, v_c, _, _, _, τ_f, τ⃗_s)`,
      `⊢ Ω[_] = RB(_, ℓ, _, _, τ_p, τ⃗'_s, _, _, _, _)` and `τ_v ∈ τ_p :: τ⃗'_s`. -/
  | resLoanResBorrow {π π' : Path} {res vis res' : Bool} {ℓ : LoanId}
      {α₀ β₀ α'₀ α' β'₀ : Lifetime} {α β β' : Option Lifetime}
      {τ_p_l τ_f τ_p τ'_f_0 τ'_f : BC.Value} {τ_s τ'_s : List BC.Value} :
      EnvRead Ω π (.resLoan res ℓ α₀ α τ_p_l v_c vis β₀ β τ_f τ_s) →
      EnvRead Ω π' (.resBorrow res' ℓ α'₀ α' τ_p τ'_s β'₀ β' τ'_f_0 τ'_f) →
      τ_v ∈ τ_p :: τ'_s →
      StoredContentView Ω v_c τ_v
  /-- `⊢ Ω[_] = CRL(_, ℓ, _, _, _, τ_f, τ⃗_s, v_c)` and `τ_v ∈ τ_f :: τ⃗_s`. -/
  | cyclicResLoan {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_s : List BC.Value} :
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τ_s v_c) →
      τ_v ∈ τ_f :: τ_s →
      StoredContentView Ω v_c τ_v
  /-- `⊢ Ω[_] = CRL(_, ℓ, _, _, _, τ_f, τ⃗_s, v_c)`,
      `⊢ Ω[_] = CRB(ℓ, _, _, _, _, _, τ_p, τ⃗'_s)` and `τ_v ∈ τ_p :: τ⃗'_s`. -/
  | cyclicResLoanCyclicResBorrow {π π' : Path} {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet}
      {β₀ β β'₀ : Lifetime} {β' : Option Lifetime} {τ_f τ'_f_0 τ'_f τ_p : BC.Value}
      {τ_s τ'_s : List BC.Value} :
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τ_s v_c) →
      EnvRead Ω π' (.cyclicResBorrow ℓ Α' β'₀ β' τ'_f_0 τ'_f τ_p τ'_s) →
      τ_v ∈ τ_p :: τ'_s →
      StoredContentView Ω v_c τ_v
  /-- `⊢ Ω[_] = ARB(_, τ_p, β?, τ_f, v_c)` and `τ_v = &β? mut (τ_f | τ_p)`. -/
  | activatedResBorrow {π : Path} {α β : Option Lifetime} {τ_p τ_f : BC.Value} :
      EnvRead Ω π (.activatedResBorrow α τ_p β τ_f v_c) →
      τ_v = .mutBorrow β τ_f τ_p →
      StoredContentView Ω v_c τ_v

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
      `lifetimes_nl(toBC(w)) ∩ Γ.hidden = ∅`;
    - the lifetimes of the reserved borrows are hidden only together with their initial
      reservation lifetime: for every reserved borrow
      `RB res ℓ α₀ α τ_p τ⃗_s β₀ β? τ_(f,0) τ_f` of `Ω` (in every frame, in named and
      anonymous bindings):
      - `Γ ⊢ α₀ ≤ α`, and `α ∈ Γ.hidden ⇒ α = α₀`;
      - `β? ∈ Γ.hidden ⇒ β? = α₀`, and `Γ ⊢ dead(β?)` or `Γ ⊢ α₀ ≤ β?` or
        `∃ γ ∈ toBC(Γ).live. γ ≠ β? ∧ Γ ⊢ α₀ ≤ γ ∧ Γ ⊢ β? ≤ γ`;
    - every view stored for a content respects the previous conjunct: for every content
      `v_c` and view `τ_v` (`StoredContentView`), and for all paths `Π_v` and `Π_t` that are
      equal once their `↓` and `↓_if` steps are removed (`PathElems.withoutLoanIf`), with
      `⊢ v_c[Π_v] = RB(_, _, α₀, …)` and `⊢ τ_v[Π_t] = τ_r` (`ReadTy`):
      - if `τ_r = &α' res (_ | β'? | _)`, then `α₀`, `α'` and `β'?` satisfy the previous
        conjunct (in place of `α₀`, `α` and `β?`);
      - if `τ_r = &β'? mut (_ | _)`, then `α₀` and `β'?` satisfy the second item of the
        previous conjunct (in place of `α₀` and `β?`).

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
  (∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅) ∧
  (∀ π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
    EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) →
    (BC.LftLe Γ (some α₀) (some α) ∧ (α ∈ Γ.hidden → α = α₀)) ∧
    ((∀ b, β = some b → b ∈ Γ.hidden → b = α₀) ∧
      (BC.LftDead Γ β ∨ BC.LftLe Γ (some α₀) β ∨
        ∃ γ ∈ Γ.toBC.live, some γ ≠ β ∧ BC.LftLe Γ (some α₀) (some γ) ∧
          BC.LftLe Γ β (some γ)))) ∧
  (∀ v_c τ_v, StoredContentView Ω v_c τ_v →
    ∀ Pi_v Pi_t, Pi_v.withoutLoanIf = Pi_t.withoutLoanIf →
    ∀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r,
      Read v_c Pi_v (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) →
      ReadTy τ_v Pi_t τ_r →
      (∀ (α' : Lifetime) τ'_p (β' : Option Lifetime) τ'_f,
        τ_r = .resBorrow (some α') τ'_p β' τ'_f →
        (BC.LftLe Γ (some α₀) (some α') ∧ (α' ∈ Γ.hidden → α' = α₀)) ∧
        ((∀ b, β' = some b → b ∈ Γ.hidden → b = α₀) ∧
          (BC.LftDead Γ β' ∨ BC.LftLe Γ (some α₀) β' ∨
            ∃ γ ∈ Γ.toBC.live, some γ ≠ β' ∧ BC.LftLe Γ (some α₀) (some γ) ∧
              BC.LftLe Γ β' (some γ)))) ∧
      (∀ (β' : Option Lifetime) τ'_p τ'_c, τ_r = .mutBorrow β' τ'_p τ'_c →
        (∀ b, β' = some b → b ∈ Γ.hidden → b = α₀) ∧
        (BC.LftDead Γ β' ∨ BC.LftLe Γ (some α₀) β' ∨
          ∃ γ ∈ Γ.toBC.live, some γ ≠ β' ∧ BC.LftLe Γ (some α₀) (some γ) ∧
            BC.LftLe Γ β' (some γ))))

/-- The path conditions of `hidden_constraints_valid(Γ, Ω)` for a constraint of shorter
    lifetime `λ` and a segment `P` read below `v`: `λ` is below the initial lifetime of every
    mutable borrow dereferenced by `P` and of every reserved loan entered by `P`. -/
def HiddenPathConds (Γ : BC.LftCtx) («λ» : Lifetime) (v : Value) (P : PathElems) : Prop :=
  (∀ P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c, P = P₁ ++ PathElem.deref :: P₂ →
    Read v P₁ (.mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c) → BC.LftLe Γ (some «λ») (some α₀)) ∧
  (∀ P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, P = P₁ ++ PathElem.loan :: P₂ →
    Read v P₁ (.resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs) → BC.LftLe Γ (some «λ») (some α₀))

/-- `v` lies *logically* below `v₀` for a constraint of shorter lifetime `λ`, as in
    `hidden_constraints_valid(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime contexts): segments
    `v_i ⊢ P_i ⇝ w_(i+1)` satisfying the path conditions, each `w_(i+1)` a jump as in
    PlaceProj-CyclicMutableLoan (a cyclic mutable loan `ℓ_i`, continuing in the content of
    the cyclic mutable borrow `ℓ_i` of `Ω`) or PlaceProj-CyclicReservedBorrow (a cyclic
    reserved borrow `ℓ_i` of initial lifetime `β_i`, continuing in the content of the cyclic
    reserved loan `ℓ_i` of `Ω` with the same `β_i`, `Γ ⊢ λ ≤ β_i`), the last segment ending at
    `v`. Lean-only encoding: the segmented path `P_0, …, P_n` is the derivation itself, and the
    path conditions are stated segment by segment (`HiddenPathConds`). -/
inductive HiddenLogicalRead (Γ : BC.LftCtx) (Ω : Env) («λ» : Lifetime) : Value → Value → Prop where
  | read {v₀ v : Value} {P_n : PathElems} :
      Read v₀ P_n v → HiddenPathConds Γ «λ» v₀ P_n → HiddenLogicalRead Γ Ω «λ» v₀ v
  | cml {v₀ v v_i : Value} {P_i : PathElems} {vis : Bool} {ℓ_i : LoanId} {Α Α' : BC.LftSet}
      {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value}
      {π : Path} :
      Read v₀ P_i (.cyclicMutLoan vis ℓ_i Α α τ_f τs) → HiddenPathConds Γ «λ» v₀ P_i →
      EnvRead Ω π (.cyclicMutBorrow ℓ_i Α' β τ_p_0 τ_p τ_c_0 τ_c v_i) →
      HiddenLogicalRead Γ Ω «λ» v_i v → HiddenLogicalRead Γ Ω «λ» v₀ v
  | crb {v₀ v v_i : Value} {P_i : PathElems} {vis : Bool} {ℓ_i : LoanId} {Α Α' : BC.LftSet}
      {β_i β' : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p τ'_f : BC.Value}
      {τs τs' : List BC.Value} {π : Path} :
      Read v₀ P_i (.cyclicResBorrow ℓ_i Α β_i β τ_f_0 τ_f τ_p τs) → HiddenPathConds Γ «λ» v₀ P_i →
      EnvRead Ω π (.cyclicResLoan vis ℓ_i Α' β_i β' τ'_f τs' v_i) →
      BC.LftLe Γ (some «λ») (some β_i) →
      HiddenLogicalRead Γ Ω «λ» v_i v → HiddenLogicalRead Γ Ω «λ» v₀ v

/-- `hidden_constraints_valid(Γ, Ω)`: every hidden constraint `λ ≤ η` of `Γ` is
    justified by a shared loan `ρ` of `Ω` with `Γ ⊢ λ ≤ ρ`, below which lies logically
    (`HiddenLogicalRead`: segmented paths with the path conditions, jumping from a cyclic
    mutable loan or a cyclic reserved borrow to the content of its partner) an ADT value
    whose hidden list contains `η` (`doc/Proofs/llbca.typ`, § Lifetime contexts). -/
@[typst "phcvalid" [true, true] false]
def HiddenConstraintsValid (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ c ∈ Γ.hconstraints,
    ∃ (π_l : Path) (vis : Bool) (ℓ : LoanId) (ρ : Option Lifetime) (v_l : Value) (v : Value),
      EnvRead Ω π_l (.shrLoan vis ℓ ρ v_l) ∧ BC.LftLe Γ (some c.shorter) ρ ∧
      (∃ T n cons αs? τs vs ηs, v = .adt T n cons αs? τs vs ηs ∧ c.longer ∈ ηs) ∧
      HiddenLogicalRead Γ Ω c.shorter v_l v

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
