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
  | base : ∀ {v v' : Value} {P : PathElems},
      P = [] →
      v' = v →
      Read v P v'
  | derefBox : ∀ {v v' v₀ : Value} {P Q : PathElems},
      v = .box v₀ →
      P = .deref :: Q →
      Read v₀ Q v' →
      Read v P v'
  | derefMutBorrow : ∀ {v v' : Value} {l : LoanId} {α : Lifetime} {τ_p : BC.Value} {v_cur : Value} {P Q : PathElems},
      v = .mutBorrow l α τ_p v_cur →
      P = .deref :: Q →
      Read v_cur Q v' →
      Read v P v'
  | shrLoan : ∀ {v v' v_inner : Value} {l : LoanId} {α : Lifetime} {P Q : PathElems},
      v = .shrLoan l α v_inner →
      P = .loan :: Q →
      Read v_inner Q v' →
      Read v P v'
  | fieldFst : ∀ {v v' v₁ v₂ : Value} {P Q : PathElems},
      v = .pair v₁ v₂ →
      P = .fst :: Q →
      Read v₁ Q v' →
      Read v P v'
  | fieldSnd : ∀ {v v' v₁ v₂ : Value} {P Q : PathElems},
      v = .pair v₁ v₂ →
      P = .snd :: Q →
      Read v₂ Q v' →
      Read v P v'

inductive EnvRead (env : Env) (path : Path) (v : Value) : Prop where
  | base : ∀ {v₀ : Value},
      env.lookup path.pos = some v₀ →
      Read v₀ path.projs v →
      EnvRead env path v

inductive Write : Value → PathElems → Value → Value → Prop where
  | base : ∀ {v v_new out : Value} {P : PathElems},
      P = [] →
      out = v_new →
      Write v P v_new out
  | derefBox : ∀ {v v_new out v₀ out' : Value} {P Q : PathElems},
      v = .box v₀ →
      P = .deref :: Q →
      out = .box out' →
      Write v₀ Q v_new out' →
      Write v P v_new out
  | derefMutBorrow : ∀ {v v_new out : Value} {l : LoanId} {α : Lifetime} {τ_p : BC.Value} {v_cur v'_cur : Value} {P Q : PathElems},
      v = .mutBorrow l α τ_p v_cur →
      P = .deref :: Q →
      out = .mutBorrow l α τ_p v'_cur →
      Write v_cur Q v_new v'_cur →
      Write v P v_new out
  | shrLoan : ∀ {v v_new out v_inner out' : Value} {l : LoanId} {α : Lifetime} {P Q : PathElems},
      v = .shrLoan l α v_inner →
      P = .loan :: Q →
      out = .shrLoan l α out' →
      Write v_inner Q v_new out' →
      Write v P v_new out
  | fieldFst : ∀ {v v_new out v₁ v₁' v₂ : Value} {P Q : PathElems},
      v = .pair v₁ v₂ →
      P = .fst :: Q →
      out = .pair v₁' v₂ →
      Write v₁ Q v_new v₁' →
      Write v P v_new out
  | fieldSnd : ∀ {v v_new out v₁ v₂ v₂' : Value} {P Q : PathElems},
      v = .pair v₁ v₂ →
      P = .snd :: Q →
      out = .pair v₁ v₂' →
      Write v₂ Q v_new v₂' →
      Write v P v_new out

inductive EnvWrite (env : Env) (path : Path) (v_new : Value) (env' : Env) : Prop where
  | base : ∀ {v v' : Value},
      env.lookup path.pos = some v →
      Write v path.projs v_new v' →
      env' = env.update path.pos v' →
      EnvWrite env path v_new env'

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
      PlaceEval Ω ⟨π.pos, π.projs ++ [PathElem.deref]⟩ v₀ Q k v' π' →
      PlaceEval Ω π v P k v' π'
  /-- PlaceProj-Deref-MutableBorrow -/
  | derefMutBorrow : ∀ {π π' : Path} {v v_cur v' : Value} {l : LoanId} {α : Lifetime}
      {τ_p : BC.Value} {P Q : Projs} {k : Capa},
      v = .mutBorrow l α τ_p v_cur →
      P = Proj.deref :: Q →
      PlaceEval Ω ⟨π.pos, π.projs ++ [PathElem.deref]⟩ v_cur Q k v' π' →
      PlaceEval Ω π v P k v' π'
  /-- PlaceProj-Deref-SharedBorrow: dereferencing a shared borrow `SB ℓ P α τ` (either with a
      `read`, or with a shared reborrow whose lifetime is unrelated to the borrow's) jumps to
      the shared loan `SL ℓ β vl` reachable at some path `π'` in the environment and continues
      from `vl` with the projections `P ++ P'`. -/
  | derefShrBorrow : ∀ {π π' π'' : Path} {v vl vout : Value} {l : LoanId} {α β : Lifetime}
      {τ : BC.Value} {P P' P_k : Projs} {k : Capa},
      v = .shrBorrow l P α τ →
      (k = .read ∨ ∃ t, k = .rshared t) →
      EnvRead Ω π' (.shrLoan l β vl) →
      P_k = P ++ P' →
      PlaceEval Ω π' vl P_k k vout π'' →
      PlaceEval Ω π v (Proj.deref :: P') k vout π''
  /-- PlaceProj-Enter-SharedLoan: for any non-`mut` capability, a shared loan is transparent
      (record a `loan` path element and recurse). -/
  | enterSharedLoan : ∀ {π π' : Path} {v v₀ v' : Value} {l : LoanId} {α : Lifetime}
      {P : Projs} {k : Capa},
      v = .shrLoan l α v₀ →
      k ≠ .mut →
      PlaceEval Ω ⟨π.pos, π.projs ++ [PathElem.loan]⟩ v₀ P k v' π' →
      PlaceEval Ω π v P k v' π'
  /-- PlaceProj-Select-SharedBorrow: a shared reborrow (`rshared none`) through a shared borrow
      `SB ℓ P α τ` jumps to the shared loan `SL ℓ β vl` and recurses with `P_k = P ++ P'`,
      recording the loan/lifetime/projection in the resulting capability. -/
  | selectSharedBorrow : ∀ {π π' π'' : Path} {v vl vout : Value} {l : LoanId} {α β : Lifetime}
      {τ : BC.Value} {P P' P_k : Projs},
      v = .shrBorrow l P α τ →
      EnvRead Ω π' (.shrLoan l β vl) →
      P_k = P ++ P' →
      PlaceEval Ω π' vl P_k (.rshared none) vout π'' →
      PlaceEval Ω π v (Proj.deref :: P') (.rshared (some (l, α, P_k))) vout π''
  /-- PlaceProj-Select-SharedLoan: a shared reborrow (`rshared none`) entering a shared loan
      `SL ℓ α v` records the loan/lifetime/projection in the resulting capability. -/
  | selectSharedLoan : ∀ {π π' : Path} {v v₀ v' : Value} {l : LoanId} {α : Lifetime} {P : Projs},
      v = .shrLoan l α v₀ →
      PlaceEval Ω ⟨π.pos, π.projs ++ [PathElem.loan]⟩ v₀ P (.rshared none) v' π' →
      PlaceEval Ω π v P (.rshared (some (l, α, P))) v' π'
  /-- PlaceProj-Field-Tuple (first component) -/
  | fieldFst : ∀ {π π' : Path} {v v₁ v₂ v' : Value} {P Q : Projs} {k : Capa},
      v = .pair v₁ v₂ →
      P = Proj.fst :: Q →
      PlaceEval Ω ⟨π.pos, π.projs ++ [PathElem.fst]⟩ v₁ Q k v' π' →
      PlaceEval Ω π v P k v' π'
  /-- PlaceProj-Field-Tuple (second component) -/
  | fieldSnd : ∀ {π π' : Path} {v v₁ v₂ v' : Value} {P Q : Projs} {k : Capa},
      v = .pair v₁ v₂ →
      P = Proj.snd :: Q →
      PlaceEval Ω ⟨π.pos, π.projs ++ [PathElem.snd]⟩ v₂ Q k v' π' →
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
