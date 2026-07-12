import BorrowCheck.BC.Env

namespace BorrowCheck.BC

inductive Capa where
  | mut : Capa
  | immut : Capa
  deriving DecidableEq, Inhabited

inductive PathElem where
  | deref : PathElem
  | loan : PathElem
  | fst : PathElem
  | snd : PathElem
  deriving DecidableEq, Inhabited

abbrev PathElems := List PathElem

structure Path where
  pos : Nat
  projs : PathElems
  deriving DecidableEq, Inhabited

def Env.lookup (env : Env) (i : Nat) : Option Value :=
  (env.bindings[i]?).map Prod.snd

def Env.lookupVar (env : Env) (x : String) : Option Value :=
  (env.bindings.find? (fun (b, _) =>
    match (b : Binder) with
    | .named y => x = y
    | .anon => false)).map Prod.snd

def Env.findVarPos (env : Env) (x : String) : Option Nat :=
  env.bindings.findIdx? (fun (b, _) => b == .named x)

def Env.update (env : Env) (i : Nat) (τ : Value) : Env :=
  match env.bindings[i]? with
  | some (b, _) => { bindings := env.bindings.set i (b, τ) }
  | none => env

inductive Read : Value → PathElems → Value → Prop where
  | base : ∀ {v result : Value} {projs : PathElems},
      projs = [] →
      result = v →
      Read v projs result
  | derefBox : ∀ {v result t : Value} {projs P : PathElems},
      v = .box t →
      projs = .deref :: P →
      Read t P result →
      Read v projs result
  | derefMutBorrow : ∀ {v result : Value} {α : Lifetime} {promise cur : Value} {projs P : PathElems},
      v = .mutBorrow α promise cur →
      projs = .deref :: P →
      Read cur P result →
      Read v projs result
  | derefShrBorrow : ∀ {v result promise cur : Value} {α : Lifetime} {projs P : PathElems},
      v = .shrBorrow α promise cur →
      projs = .deref :: P →
      Read cur P result →
      Read v projs result
  | mutLoan : ∀ {v result t : Value} {α : Lifetime} {projs P : PathElems},
      v = .mutLoan α t →
      projs = .loan :: P →
      Read t P result →
      Read v projs result
  | shrLoan : ∀ {v result t : Value} {α : Lifetime} {projs P : PathElems},
      v = .shrLoan α t →
      projs = .loan :: P →
      Read t P result →
      Read v projs result
  | fieldFst : ∀ {v result t₁ t₂ : Value} {projs P : PathElems},
      v = .pair t₁ t₂ →
      projs = .fst :: P →
      Read t₁ P result →
      Read v projs result
  | fieldSnd : ∀ {v result t₁ t₂ : Value} {projs P : PathElems},
      v = .pair t₁ t₂ →
      projs = .snd :: P →
      Read t₂ P result →
      Read v projs result

inductive EnvRead (env : Env) (path : Path) (v : Value) : Prop where
  | base : ∀ {t : Value},
      env.lookup path.pos = some t →
      Read t path.projs v →
      EnvRead env path v

inductive Write : Value → PathElems → Value → Value → Prop where
  | base : ∀ {v newTy out : Value} {projs : PathElems},
      projs = [] →
      out = newTy →
      Write v projs newTy out
  | derefBox : ∀ {v newTy out t out' : Value} {projs P : PathElems},
      v = .box t →
      projs = .deref :: P →
      out = .box out' →
      Write t P newTy out' →
      Write v projs newTy out
  | derefMutBorrow : ∀ {v newTy out : Value} {α : Lifetime} {promise cur cur' : Value} {projs P : PathElems},
      v = .mutBorrow α promise cur →
      projs = .deref :: P →
      out = .mutBorrow α promise cur' →
      Write cur P newTy cur' →
      Write v projs newTy out
  | derefShrBorrow : ∀ {v newTy out promise cur cur' : Value} {α : Lifetime} {projs P : PathElems},
      v = .shrBorrow α promise cur →
      projs = .deref :: P →
      out = .shrBorrow α promise cur' →
      Write cur P newTy cur' →
      Write v projs newTy out
  | mutLoan : ∀ {v newTy out t out' : Value} {α : Lifetime} {projs P : PathElems},
      v = .mutLoan α t →
      projs = .loan :: P →
      out = .mutLoan α out' →
      Write t P newTy out' →
      Write v projs newTy out
  | shrLoan : ∀ {v newTy out t out' : Value} {α : Lifetime} {projs P : PathElems},
      v = .shrLoan α t →
      projs = .loan :: P →
      out = .shrLoan α out' →
      Write t P newTy out' →
      Write v projs newTy out
  | fieldFst : ∀ {v newTy out t₁ t₂ t₁' : Value} {projs P : PathElems},
      v = .pair t₁ t₂ →
      projs = .fst :: P →
      out = .pair t₁' t₂ →
      Write t₁ P newTy t₁' →
      Write v projs newTy out
  | fieldSnd : ∀ {v newTy out t₁ t₂ t₂' : Value} {projs P : PathElems},
      v = .pair t₁ t₂ →
      projs = .snd :: P →
      out = .pair t₁ t₂' →
      Write t₂ P newTy t₂' →
      Write v projs newTy out

inductive EnvWrite (env : Env) (path : Path) (newTy : Value) (env' : Env) : Prop where
  | base : ∀ {t t' : Value},
      env.lookup path.pos = some t →
      Write t path.projs newTy t' →
      env' = env.update path.pos t' →
      EnvWrite env path newTy env'

/-! ### Path prefixes and disjointness

We reuse Mathlib's list prefix definition `π <+: π'` (`List.IsPrefix`) to define that
the prefix relation between two `PathElems`. -/

/-- Two value paths are disjoint iff neither is a prefix of the other. -/
def PathElems.Disjoint (π π' : PathElems) : Prop :=
  ¬ (π <+: π') ∧ ¬ (π' <+: π)

/-- `p ≺ p'`: environment-path prefix. -/
def Path.IsPrefix (p p' : Path) : Prop :=
  p.pos = p'.pos ∧ p.projs <+: p'.projs

/-- Two environment paths are disjoint iff neither is a prefix of the other. -/
def Path.Disjoint (p p' : Path) : Prop :=
  ¬ p.IsPrefix p' ∧ ¬ p'.IsPrefix p

end BorrowCheck.BC
