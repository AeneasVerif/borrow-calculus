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

-- TODO: we might want to start with an index rather than a variable name
structure Path where
  var : String
  projs : PathElems
  deriving DecidableEq, Inhabited

@[simp]
def Env.lookupAux (x : String) (env : List (Binder × Value)) : Option Value :=
    match env with
    | [] => none
    | (.named y, v) :: env => if y = x then some v else lookupAux x env
    | _ :: env => lookupAux x env

def Env.lookup (x : String) (env : Env) : Option Value :=
    lookupAux x env.bindings

@[simp]
def Env.updateAux (x : String) (τ : Value) (env : List (Binder × Value)) : List (Binder × Value) :=
    match env with
    | [] => []
    | (b, v) :: bs =>
        match b with
        | .named y =>
            if y = x then
                (b, τ) :: bs
            else
                (b, v) :: updateAux x τ bs
        | .anon =>
            (b, v) :: updateAux x τ bs

def Env.update (x : String) (τ : Value) (env : Env) : Env :=
    { bindings := updateAux x τ env.bindings }

-- TODO: move to EvalOperand and update so that operates over a list of projections, not path elements
inductive Access : Value → PathElems → Capa → Value → PathElems → Prop where
  | base : ∀ {v v' : Value} {ps ps' : PathElems} {k : Capa},
      ps = [] →
      v' = v →
      ps' = [] →
      Access v ps k v' ps'
  | derefBox : ∀ {v v' t : Value} {ps ps' P P' : PathElems} {k : Capa},
      v = .box t →
      ps = .deref :: P →
      ps' = .deref :: P' →
      Access t P k v' P' →
      Access v ps k v' ps'
  | derefMutBorrow : ∀ {v v' : Value} {α : Lifetime} {promise cur : Value} {ps ps' P P' : PathElems} {k : Capa},
      v = .mutBorrow α promise cur →
      ps = .deref :: P →
      ps' = .deref :: P' →
      Access cur P k v' P' →
      Access v ps k v' ps'
  | derefShrBorrow : ∀ {v v' promise cur : Value} {α : Lifetime} {ps ps' P P' : PathElems},
      v = .shrBorrow α promise cur →
      ps = .deref :: P →
      ps' = .deref :: P' →
      Access cur P .immut v' P' →
      Access v ps .immut v' ps'
  | shrLoan : ∀ {v v' τ : Value} {α : Lifetime} {ps ps' P P' : PathElems},
      v = .shrLoan α τ →
      P ≠ [] →
      ps = P →
      ps' = .loan :: P' →
      Access τ P .immut v' P' →
      Access v ps .immut v' ps'
  | fieldFst : ∀ {v v' t₁ t₂ : Value} {ps ps' P P' : PathElems} {k : Capa},
      v = .pair t₁ t₂ →
      ps = .fst :: P →
      ps' = .fst :: P' →
      Access t₁ P k v' P' →
      Access v ps k v' ps'
  | fieldSnd : ∀ {v v' t₁ t₂ : Value} {ps ps' P P' : PathElems} {k : Capa},
      v = .pair t₁ t₂ →
      ps = .snd :: P →
      ps' = .snd :: P' →
      Access t₂ P k v' P' →
      Access v ps k v' ps'

-- TODO: move to EvalOperand and update so that operates over a Place, not a Path
inductive EnvAccess (env : Env) (path : Path) (k : Capa) (v : Value) (path' : Path) : Prop where
  | base : ∀ {x : String} {t : Value} {P P' : PathElems},
      env.lookup x = some t →
      path = ⟨x, P⟩ →
      path' = ⟨x, P'⟩ →
      Access t P k v P' →
      EnvAccess env path k v path'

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
  | base : ∀ {x : String} {t : Value} {P : PathElems},
      env.lookup x = some t →
      path = ⟨x, P⟩ →
      Read t P v →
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
  | base : ∀ {x : String} {t t' : Value} {P : PathElems},
      env.lookup x = some t →
      path = ⟨x, P⟩ →
      env' = env.update x t' →
      Write t P newTy t' →
      EnvWrite env path newTy env'

end BorrowCheck.BC
