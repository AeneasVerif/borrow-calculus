import BorrowCheck.LLBCA.Env
import BorrowCheck.BC.Path
import BorrowCheck.BC.Rvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (PathElem PathElems Path Proj Projs)

/-- LLBC^α access capability.

    Unlike BC (whose `rshared` records only an optional lifetime), place evaluation in LLBC^α
    must remember, for a shared reborrow, the *loan* it points to together with the *projection*
    from that loan reaching the borrowed sub-value. The reference writes this capability as
    `k_rshared((ℓ, α, P)^?)`: it is parameterized by an optional tuple
    (loan identifier, lifetime, projection list). -/
inductive Capa where
  | mut : Capa
  | read : Capa
  | shared : Capa
  | rshared : Option (LoanId × Lifetime × Projs) → Capa
  deriving DecidableEq, Inhabited

/-! ### Path read/write (no environment jump)

`Read`/`Write` traverse a value along path projections (`PathElems`) without jumping through
the environment. There is no shared-*borrow* rule (dereferencing a shared borrow requires an
environment jump, handled by `PlaceEval`); there is no reserved-loan rule (out of scope). -/

inductive Read : Value → PathElems → Value → Prop where
  | base : ∀ {v v' : Value} {projs : PathElems},
      projs = [] →
      v' = v →
      Read v projs v'
  | derefBox : ∀ {v v' v₀ : Value} {projs Pi : PathElems},
      v = .box v₀ →
      projs = .deref :: Pi →
      Read v₀ Pi v' →
      Read v projs v'
  | derefMutBorrow : ∀ {v v' : Value} {ℓ : LoanId} {α : Lifetime} {τ_p : BC.Value} {v_c : Value} {projs Pi : PathElems},
      v = .mutBorrow ℓ α τ_p v_c →
      projs = .deref :: Pi →
      Read v_c Pi v' →
      Read v projs v'
  | shrLoan : ∀ {v v' v_inner : Value} {ℓ : LoanId} {α : Lifetime} {projs Pi : PathElems},
      v = .shrLoan ℓ α v_inner →
      projs = .loan :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | fieldFst : ∀ {v v' v₁ v₂ : Value} {projs Pi : PathElems},
      v = .pair v₁ v₂ →
      projs = .fst :: Pi →
      Read v₁ Pi v' →
      Read v projs v'
  | fieldSnd : ∀ {v v' v₁ v₂ : Value} {projs Pi : PathElems},
      v = .pair v₁ v₂ →
      projs = .snd :: Pi →
      Read v₂ Pi v' →
      Read v projs v'

inductive EnvRead (Ω : Env) (π : Path) (v : Value) : Prop where
  | base : ∀ {v₀ : Value},
      Ω.lookup π.pos = some v₀ →
      Read v₀ π.projs v →
      EnvRead Ω π v

inductive Write : Value → PathElems → Value → Value → Prop where
  | base : ∀ {v v_n out : Value} {projs : PathElems},
      projs = [] →
      out = v_n →
      Write v projs v_n out
  | derefBox : ∀ {v v_n out v₀ out' : Value} {projs Pi : PathElems},
      v = .box v₀ →
      projs = .deref :: Pi →
      out = .box out' →
      Write v₀ Pi v_n out' →
      Write v projs v_n out
  | derefMutBorrow : ∀ {v v_n out : Value} {ℓ : LoanId} {α : Lifetime} {τ_p : BC.Value} {v_cur v'_cur : Value} {projs Pi : PathElems},
      v = .mutBorrow ℓ α τ_p v_cur →
      projs = .deref :: Pi →
      out = .mutBorrow ℓ α τ_p v'_cur →
      Write v_cur Pi v_n v'_cur →
      Write v projs v_n out
  | shrLoan : ∀ {v v_n out v_inner out' : Value} {ℓ : LoanId} {α : Lifetime} {projs Pi : PathElems},
      v = .shrLoan ℓ α v_inner →
      projs = .loan :: Pi →
      out = .shrLoan ℓ α out' →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | fieldFst : ∀ {v v_n out v₁ v₁' v₂ : Value} {projs Pi : PathElems},
      v = .pair v₁ v₂ →
      projs = .fst :: Pi →
      out = .pair v₁' v₂ →
      Write v₁ Pi v_n v₁' →
      Write v projs v_n out
  | fieldSnd : ∀ {v v_n out v₁ v₂ v₂' : Value} {projs Pi : PathElems},
      v = .pair v₁ v₂ →
      projs = .snd :: Pi →
      out = .pair v₁ v₂' →
      Write v₂ Pi v_n v₂' →
      Write v projs v_n out

inductive EnvWrite (Ω : Env) (π : Path) (v_n : Value) (Ω' : Env) : Prop where
  | base : ∀ {v v' : Value},
      Ω.lookup π.pos = some v →
      Write v π.projs v_n v' →
      Ω' = Ω.update π.pos v' →
      EnvWrite Ω π v_n Ω'

/-! ### Place evaluation

The judgement `jplaceval(Ω, π, v, P, k, v', π')` evaluates the place projections `P` over the
value `v` under capability `k`, starting from the value located at path prefix `π` in the
environment `Ω`. It yields the accessed value `v'` and the final path `π'`.

The environment `Ω` and prefix path `π` are threaded because, when dereferencing a shared
borrow, evaluation jumps to a shared loan located elsewhere in the environment (via `EnvRead`)
and continues from there.

`Field-Cons` is **out of scope** (no `Cons` value form; see `Env.lean`). -/
inductive PlaceEval (Ω : Env) : Path → Value → Projs → Capa → Value → Path → Prop where
  /-- PlaceProj-Base -/
  | base : ∀ {π : Path} {v v' : Value} {P : Projs} {k : Capa},
      P = [] →
      v' = v →
      (k = .mut ∨ k = .read ∨ k = .shared ∨ k = .rshared none) →
      PlaceEval Ω π v P k v' π
  /-- PlaceProj-Deref-Box -/
  | derefBox : ∀ {π π' : Path} {v v₀ v' : Value} {P Q : Projs} {k : Capa},
      v = .box v₀ →
      P = Proj.deref :: Q →
      PlaceEval Ω (π ++ [PathElem.deref]) v₀ Q k v' π' →
      PlaceEval Ω π v P k v' π'
  /-- PlaceProj-Deref-MutableBorrow -/
  | derefMutBorrow : ∀ {π π' : Path} {v v_c v' : Value} {ℓ : LoanId} {α : Lifetime}
      {τ_p : BC.Value} {P Q : Projs} {k : Capa},
      v = .mutBorrow ℓ α τ_p v_c →
      P = Proj.deref :: Q →
      PlaceEval Ω (π ++ [PathElem.deref]) v_c Q k v' π' →
      PlaceEval Ω π v P k v' π'
  /-- PlaceProj-Deref-SharedBorrow: dereferencing a shared borrow `SB ℓ P α τ` (either with a
      `read`, or with a shared reborrow whose lifetime is unrelated to the borrow's) jumps to
      the shared loan `SL ℓ β vl` reachable at some path `π'` in the environment and continues
      from `vl` with the projections `P ++ P'`. -/
  | derefShrBorrow : ∀ {π π' π'' : Path} {v vl v' : Value} {ℓ : LoanId} {α β : Lifetime}
      {τ : BC.Value} {P P' P_k : Projs} {k : Capa},
      v = .shrBorrow ℓ P α τ →
      (k = .read ∨ ∃ t, k = .rshared t) →
      EnvRead Ω π' (.shrLoan ℓ β vl) →
      P_k = P ++ P' →
      PlaceEval Ω π' vl P_k k v' π'' →
      PlaceEval Ω π v (Proj.deref :: P') k v' π''
  /-- PlaceProj-Enter-SharedLoan: for any non-`mut` capability, a shared loan is transparent
      (record a `loan` path element and recurse). -/
  | enterSharedLoan : ∀ {π π' : Path} {v v₀ v' : Value} {ℓ : LoanId} {α : Lifetime}
      {P : Projs} {k : Capa},
      v = .shrLoan ℓ α v₀ →
      k ≠ .mut →
      PlaceEval Ω (π ++ [PathElem.loan]) v₀ P k v' π' →
      PlaceEval Ω π v P k v' π'
  /-- PlaceProj-Select-SharedBorrow: a shared reborrow (`rshared none`) through a shared borrow
      `SB ℓ P α τ` jumps to the shared loan `SL ℓ β vl` and recurses with `P_k = P ++ P'`,
      recording the loan/lifetime/projection in the resulting capability. -/
  | selectSharedBorrow : ∀ {π π' π'' : Path} {v vl v' : Value} {ℓ : LoanId} {α β : Lifetime}
      {τ : BC.Value} {P P' P_k : Projs},
      v = .shrBorrow ℓ P α τ →
      EnvRead Ω π' (.shrLoan ℓ β vl) →
      P_k = P ++ P' →
      PlaceEval Ω π' vl P_k (.rshared none) v' π'' →
      PlaceEval Ω π v (Proj.deref :: P') (.rshared (some (ℓ, α, P_k))) v' π''
  /-- PlaceProj-Select-SharedLoan: a shared reborrow (`rshared none`) entering a shared loan
      `SL ℓ α v` records the loan/lifetime/projection in the resulting capability. -/
  | selectSharedLoan : ∀ {π π' : Path} {v v₀ v' : Value} {ℓ : LoanId} {α : Lifetime} {P : Projs},
      v = .shrLoan ℓ α v₀ →
      PlaceEval Ω (π ++ [PathElem.loan]) v₀ P (.rshared none) v' π' →
      PlaceEval Ω π v P (.rshared (some (ℓ, α, P))) v' π'
  /-- PlaceProj-Field-Tuple (first component) -/
  | fieldFst : ∀ {π π' : Path} {v v₁ v₂ v' : Value} {P Q : Projs} {k : Capa},
      v = .pair v₁ v₂ →
      P = Proj.fst :: Q →
      PlaceEval Ω (π ++ [PathElem.fst]) v₁ Q k v' π' →
      PlaceEval Ω π v P k v' π'
  /-- PlaceProj-Field-Tuple (second component) -/
  | fieldSnd : ∀ {π π' : Path} {v v₁ v₂ v' : Value} {P Q : Projs} {k : Capa},
      v = .pair v₁ v₂ →
      P = Proj.snd :: Q →
      PlaceEval Ω (π ++ [PathElem.snd]) v₂ Q k v' π' →
      PlaceEval Ω π v P k v' π'

/-- Place evaluation `Ω ⊢ p ⇒[k] (v', π)` (Place-Base): look up the place's variable and
    evaluate its projections from the empty prefix path. -/
inductive Place (Ω : Env) (place : BC.Place) (k : Capa) (v' : Value) (π : Path) : Prop where
  | base : ∀ {i : Nat} {v : Value},
      Ω.findVarPos place.var = some i →
      Ω.lookup i = some v →
      PlaceEval Ω ⟨i, []⟩ v place.elems k v' π →
      Place Ω place k v' π

/-! ### Path prefixes and disjointness (reused from BC)

The path/projection types are BC's, so LLBC^α proofs reuse BC's `PathElems.Disjoint`,
`Path.IsPrefix` and `Path.Disjoint`. -/

end BorrowCheck.LLBCA
