import BorrowCheck.LLBCA.Env
import BorrowCheck.BC.Access

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Capa PathElem PathElems Path)

def Env.lookup (env : Env) (x : String) : Option Value :=
  (env.bindings.find? fun
    | (tb, _) =>
        match tb.binder with
        | .named y => decide (y = x)
        | .anon => false)
  |>.map Prod.snd

def Env.update (env : Env) (x : String) (v' : Value) : Env :=
  let rec go : List (LLBC.TypedBinder × Value) → List (LLBC.TypedBinder × Value)
    | [] => []
    | (tb, v) :: bs =>
        match tb.binder with
        | .named y =>
            if y = x then
              (tb, v') :: bs
            else
              (tb, v) :: go bs
        | .anon =>
            (tb, v) :: go bs
  { bindings := go env.bindings }

/- DONE: merged AccessTy into curried value-level Access; env-level lookup stays in EnvAccess. -/
inductive Access : Value → PathElems → Capa → Value → PathElems → Prop where
  | base : ∀ {v v' : Value} {P P' : PathElems} {k : Capa},
      P = [] →
      v' = v →
      P' = [] →
      Access v P k v' P'
  | derefBox : ∀ {v v' v₀ : Value} {P P' Q Q' : PathElems} {k : Capa},
      v = .box v₀ →
      P = .deref :: Q →
      P' = .deref :: Q' →
      Access v₀ Q k v' Q' →
      Access v P k v' P'
  | derefMutBorrow : ∀ {v v' : Value} {l : LoanId} {α : Lifetime} {τ_p : BC.Value} {v_cur : Value} {P P' Q Q' : PathElems} {k : Capa},
      v = .mutBorrow l α τ_p v_cur →
      P = .deref :: Q →
      P' = .deref :: Q' →
      Access v_cur Q k v' Q' →
      Access v P k v' P'
  | derefShrBorrow : ∀ {v v' v_promise v_cur : Value} {l : LoanId} {α : Lifetime} {P P' Q Q' : PathElems},
      v = .shrBorrow l α v_promise v_cur →
      P = .deref :: Q →
      P' = .deref :: Q' →
      Access v_cur Q .immut v' Q' →
      Access v P .immut v' P'
  | shrLoan : ∀ {v v' v_inner : Value} {l : LoanId} {α : Lifetime} {P P' Q Q' : PathElems},
      v = .shrLoan l α v_inner →
      Q ≠ [] →
      P = Q →
      P' = .loan :: Q' →
      Access v_inner Q .immut v' Q' →
      Access v P .immut v' P'
  | fieldFst : ∀ {v v' v₁ v₂ : Value} {P P' Q Q' : PathElems} {k : Capa},
      v = .pair v₁ v₂ →
      P = .fst :: Q →
      P' = .fst :: Q' →
      Access v₁ Q k v' Q' →
      Access v P k v' P'
  | fieldSnd : ∀ {v v' v₁ v₂ : Value} {P P' Q Q' : PathElems} {k : Capa},
      v = .pair v₁ v₂ →
      P = .snd :: Q →
      P' = .snd :: Q' →
      Access v₂ Q k v' Q' →
      Access v P k v' P'

inductive EnvAccess (env : Env) (path : Path) (k : Capa) (v : Value) (path' : Path) : Prop where
  | base : ∀ {x : String} {v₀ : Value} {P P' : PathElems},
      env.lookup x = some v₀ →
      path = ⟨x, P⟩ →
      path' = ⟨x, P'⟩ →
      Access v₀ P k v P' →
      EnvAccess env path k v path'

/- DONE: merged ReadTy into curried value-level Read; env-level lookup stays in EnvRead. -/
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
  | derefShrBorrow : ∀ {v v' v_promise v_cur : Value} {l : LoanId} {α : Lifetime} {P Q : PathElems},
      v = .shrBorrow l α v_promise v_cur →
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
  | base : ∀ {x : String} {v₀ : Value} {P : PathElems},
      env.lookup x = some v₀ →
      path = ⟨x, P⟩ →
      Read v₀ P v →
      EnvRead env path v

/- DONE: merged WriteTy into curried value-level Write; env-level lookup stays in EnvWrite. -/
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
  | derefShrBorrow : ∀ {v v_new out v_promise v_cur v'_cur : Value} {l : LoanId} {α : Lifetime} {P Q : PathElems},
      v = .shrBorrow l α v_promise v_cur →
      P = .deref :: Q →
      out = .shrBorrow l α v_promise v'_cur →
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
  | base : ∀ {x : String} {v v' : Value} {P : PathElems},
      env.lookup x = some v →
      path = ⟨x, P⟩ →
      env' = env.update x v' →
      Write v P v_new v' →
      EnvWrite env path v_new env'

end BorrowCheck.LLBCA
