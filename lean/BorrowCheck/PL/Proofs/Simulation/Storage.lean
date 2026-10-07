module

public import BorrowCheck.PL.Proofs.Simulation.Invariant
public import BorrowCheck.PL.Path

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Identifier substitutions and storage

See `doc/Proofs/PL_sim.typ`, section *Identifier substitutions and storage*.
A block identifier `id_block` used as a path denotes its empty-projection path
`⟨id_block, []⟩`. -/

/-- The identifier substitution `σ`: `σ(b)` maps an LLBC box to a PL block and
    `σ(ℓ)` maps an LLBC loan to a PL path. Box injectivity is part of the
    definition of `σ` in the reference, so it is a field here;
    `σ.loan` need not be injective. -/
structure IdSubst where
  box : LLBC.BoxId → Option BlockId
  loan : LLBC.LoanId → Option Path
  box_inj : ∀ (b b' : LLBC.BoxId) (id_block : BlockId),
    box b = some id_block → box b' = some id_block → b = b'

/-! ## Storage separation -/

/-- `(x ↦ id_block)` in `Ω_l` is matched with the LLBC binding at position `i`
    of `Ω_r`. Named roots match the environments in order, preserving frames and
    skipping only anonymous LLBC bindings; the LLBC position counts all list
    elements, including frames and anonymous bindings. A named PL binding is
    matched only with an LLBC binding of the same name, as in `Rel-Binder`. -/
inductive MatchedBinder (x : String) (id_block : BlockId) :
    Env → List LLBC.EnvElem → Nat → Prop where
  | here : ∀ {Ω_l Ω'_l : Env} {Ω_r Ω'_r : List LLBC.EnvElem} {i : Nat}
      {v_r : LLBC.Value},
      Ω_l = .binding x id_block :: Ω'_l →
      Ω_r = .binding (.named x) v_r :: Ω'_r →
      i = 0 →
      MatchedBinder x id_block Ω_l Ω_r i
  | frame : ∀ {Ω_l Ω'_l : Env} {Ω_r Ω'_r : List LLBC.EnvElem} {i i' : Nat},
      Ω_l = .frame :: Ω'_l →
      Ω_r = .frame :: Ω'_r →
      MatchedBinder x id_block Ω'_l Ω'_r i' →
      i = i' + 1 →
      MatchedBinder x id_block Ω_l Ω_r i
  | binder : ∀ {Ω_l Ω'_l : Env} {Ω_r Ω'_r : List LLBC.EnvElem} {i i' : Nat}
      {y : String} {id'_block : BlockId} {v_r : LLBC.Value},
      Ω_l = .binding y id'_block :: Ω'_l →
      Ω_r = .binding (.named y) v_r :: Ω'_r →
      MatchedBinder x id_block Ω'_l Ω'_r i' →
      i = i' + 1 →
      MatchedBinder x id_block Ω_l Ω_r i
  | anon : ∀ {Ω_l : Env} {Ω_r Ω'_r : List LLBC.EnvElem} {i i' : Nat}
      {v_r : LLBC.Value},
      Ω_r = .binding .anon v_r :: Ω'_r →
      MatchedBinder x id_block Ω_l Ω'_r i' →
      i = i' + 1 →
      MatchedBinder x id_block Ω_l Ω_r i

/-- `v` is a tuple or ADT with field `i`. -/
def HasField (v : LLBC.Value) (i : Nat) : Prop :=
  (∃ vs, v = .tuple vs ∧ i < vs.length) ∨
  (∃ T c τs vs, v = .adt T c τs vs ∧ i < vs.length)

/-- `v ∈ {SL ℓ w, RL ℓ w τ, CRL ℓ τ w}` for some `ℓ`, `w`, `τ`: a loan wrapper
    stored in place with its value. -/
def TransparentLoan (v : LLBC.Value) : Prop :=
  (∃ ℓ w, v = .shrLoan ℓ w) ∨
  (∃ ℓ w τ, v = .resLoan ℓ w τ) ∨
  (∃ ℓ τ w, v = .cyclicResLoan ℓ τ w)

/-- The physical-location relation `Ω_l, Ω_r ⊢_σ ρ ↦ π`: the least relation
    closed under the seven clauses of the reference, in order. It does not read
    PL memory. -/
inductive Loc (Ω_l : Env) (Ω_r : LLBC.Env) (σ : IdSubst) :
    LLBC.Path → Path → Prop where
  | binder : ∀ {ρ : LLBC.Path} {π : Path} {x : String} {id_block : BlockId}
      {i : Nat},
      MatchedBinder x id_block Ω_l Ω_r.elems i →
      ρ = ⟨i, []⟩ → π = ⟨id_block, []⟩ →
      Loc Ω_l Ω_r σ ρ π
  | loan : ∀ {ρ : LLBC.Path} {π : Path} {v : LLBC.Value} {ℓ : LLBC.LoanId},
      LLBC.EnvRead Ω_r ρ v → Sim.loan v = some ℓ → σ.loan ℓ = some π →
      Loc Ω_l Ω_r σ ρ π
  | mutBorrow : ∀ {ρ ρ' : LLBC.Path} {π : Path} {ℓ : LLBC.LoanId} {v : LLBC.Value},
      LLBC.EnvRead Ω_r ρ (.mutBorrow ℓ v) → σ.loan ℓ = some π →
      ρ' = ρ ++ [LLBC.PathElem.deref] →
      Loc Ω_l Ω_r σ ρ' π
  | cyclicMutBorrow : ∀ {ρ ρ' : LLBC.Path} {π : Path} {ℓ : LLBC.LoanId}
      {τ : BC.Value} {v : LLBC.Value},
      LLBC.EnvRead Ω_r ρ (.cyclicMutBorrow ℓ τ v) → σ.loan ℓ = some π →
      ρ' = ρ ++ [LLBC.PathElem.cycle] →
      Loc Ω_l Ω_r σ ρ' π
  | box : ∀ {ρ ρ' : LLBC.Path} {π : Path} {b : LLBC.BoxId} {v : LLBC.Value}
      {id_block : BlockId},
      LLBC.EnvRead Ω_r ρ (.box b v) → σ.box b = some id_block →
      ρ' = ρ ++ [LLBC.PathElem.deref] → π = ⟨id_block, []⟩ →
      Loc Ω_l Ω_r σ ρ' π
  | field : ∀ {ρ ρ' : LLBC.Path} {π π' : Path} {v : LLBC.Value} {i : Nat},
      Loc Ω_l Ω_r σ ρ π → LLBC.EnvRead Ω_r ρ v → HasField v i →
      ρ' = ρ ++ [LLBC.PathElem.field i] → π' = π ++ [PathElem.field i] →
      Loc Ω_l Ω_r σ ρ' π'
  | transparentLoan : ∀ {ρ ρ' : LLBC.Path} {π : Path} {v : LLBC.Value},
      Loc Ω_l Ω_r σ ρ π → LLBC.EnvRead Ω_r ρ v → TransparentLoan v →
      ρ' = ρ ++ [LLBC.PathElem.loan] →
      Loc Ω_l Ω_r σ ρ' π

/-- A concrete cell is any value other than ML, CML, SL, RL, or CRL. -/
def ConcreteCell : LLBC.Value → Prop
  | .mutLoan .. | .cyclicMutLoan .. | .shrLoan .. | .resLoan ..
  | .cyclicResLoan .. => False
  | _ => True

/-- In-place LLBC containment `in_place(Ω_r, ρ, Π, ρ')`: it follows fields and
    loan proxies, but never dereferences an actual borrow or box. -/
inductive InPlace (Ω_r : LLBC.Env) : LLBC.Path → PathElems → LLBC.Path → Prop where
  /-- InPlace-Base -/
  | base : ∀ {ρ ρ' : LLBC.Path} {Pi : PathElems},
      Pi = [] → ρ' = ρ →
      InPlace Ω_r ρ Pi ρ'
  /-- InPlace-Field -/
  | field : ∀ {ρ ρ' : LLBC.Path} {Pi Pi' : PathElems} {v : LLBC.Value} {i : Nat},
      LLBC.EnvRead Ω_r ρ v → HasField v i →
      InPlace Ω_r (ρ ++ [LLBC.PathElem.field i]) Pi' ρ' →
      Pi = .field i :: Pi' →
      InPlace Ω_r ρ Pi ρ'
  /-- InPlace-TransparentLoan -/
  | transparentLoan : ∀ {ρ ρ' : LLBC.Path} {Pi : PathElems} {v : LLBC.Value},
      LLBC.EnvRead Ω_r ρ v → TransparentLoan v →
      InPlace Ω_r (ρ ++ [LLBC.PathElem.loan]) Pi ρ' →
      InPlace Ω_r ρ Pi ρ'
  /-- InPlace-MutableLoan -/
  | mutLoan : ∀ {ρ ρ_b ρ' : LLBC.Path} {Pi : PathElems} {ℓ : LLBC.LoanId}
      {τ : BC.Value} {w : LLBC.Value},
      LLBC.EnvRead Ω_r ρ (.mutLoan ℓ τ) → LLBC.EnvRead Ω_r ρ_b (.mutBorrow ℓ w) →
      InPlace Ω_r (ρ_b ++ [LLBC.PathElem.deref]) Pi ρ' →
      InPlace Ω_r ρ Pi ρ'
  /-- InPlace-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {ρ ρ_b ρ' : LLBC.Path} {Pi : PathElems} {ℓ : LLBC.LoanId}
      {τ τ_b : BC.Value} {w : LLBC.Value},
      LLBC.EnvRead Ω_r ρ (.cyclicMutLoan ℓ τ) →
      LLBC.EnvRead Ω_r ρ_b (.cyclicMutBorrow ℓ τ_b w) →
      InPlace Ω_r (ρ_b ++ [LLBC.PathElem.cycle]) Pi ρ' →
      InPlace Ω_r ρ Pi ρ'

/-- `separated(Ω_l, Ω_r, σ)`: the four clauses of the reference, in order. -/
structure Separated (Ω_l : Env) (Ω_r : LLBC.Env) (σ : IdSubst) : Prop where
  locUnique : ∀ (ρ : LLBC.Path) (π π' : Path),
    Loc Ω_l Ω_r σ ρ π → Loc Ω_l Ω_r σ ρ π' → π = π'
  inPlace : ∀ (ρ ρ' : LLBC.Path) (π : Path) (Pi : PathElems) (v v' : LLBC.Value),
    Loc Ω_l Ω_r σ ρ π → Loc Ω_l Ω_r σ ρ' (π ++ Pi) →
    LLBC.EnvRead Ω_r ρ v → LLBC.EnvRead Ω_r ρ' v' →
    ConcreteCell v → ConcreteCell v' →
    InPlace Ω_r ρ Pi ρ'
  boxFresh : ∀ (b : LLBC.BoxId) (id_block : BlockId) (x : String),
    σ.box b = some id_block → EnvElem.binding x id_block ∉ Ω_l
  blocksDistinct : (Ω_l.filterMap fun e =>
    match e with
    | .binding _ id_block => some id_block
    | .frame => none).Nodup

end BorrowCheck.PL.Sim

end
