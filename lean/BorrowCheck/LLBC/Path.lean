module

public import BorrowCheck.LLBC.Env
public import BorrowCheck.BC.Path
public import BorrowCheck.BC.EvalPlace

@[expose] public section

namespace BorrowCheck.LLBC

inductive PathElem where
  | deref : PathElem
  | field : Nat → PathElem
  | loan : PathElem
  | cycle : PathElem
  deriving DecidableEq, Inhabited

abbrev PathElems := List PathElem

structure Path where
  pos : Nat
  projs : PathElems
  deriving DecidableEq, Inhabited

instance : HAppend Path PathElems Path where
  hAppend π Pi := ⟨π.pos, π.projs ++ Pi⟩

@[typst "llbcPathPrefix" [true, true] false]
def Path.IsPrefix (π π' : Path) : Prop :=
  π.pos = π'.pos ∧ π.projs.IsPrefix π'.projs

@[typst "llbcDisjoint" [true, true] false]
def Path.Disjoint (π π' : Path) : Prop :=
  ¬ π.IsPrefix π' ∧ ¬ π'.IsPrefix π

inductive Capa where
  | mut : Capa
  | immut : Capa
  | noShrDeref : Capa
  /-- Used by reborrows. -/
  | deref : Capa
  deriving DecidableEq, Inhabited

/-- Physical reading never follows a shared-borrow or cyclic-loan link. -/
@[rules "LLBC read rules", "Read", typst "jreadty" [false, true, true]]
inductive Read : Value → PathElems → Value → Prop where
  | base : ∀ {v w : Value} {Pi : PathElems},
      Pi = [] → w = v → Read v Pi w
  | derefBox : ∀ {v w v₀ : Value} {id_box : BoxId} {Pi Q : PathElems},
      v = .box id_box v₀ → Pi = .deref :: Q →
      Read v₀ Q w → Read v Pi w
  | mutBorrow : ∀ {v w v₀ : Value} {ℓ : LoanId} {Pi Q : PathElems},
      v = .mutBorrow ℓ v₀ → Pi = .deref :: Q →
      Read v₀ Q w → Read v Pi w
  | shrLoan : ∀ {v w v₀ : Value} {ℓ : LoanId} {Pi Q : PathElems},
      v = .shrLoan ℓ v₀ → Pi = .loan :: Q →
      Read v₀ Q w → Read v Pi w
  | cyclicMutBorrow : ∀ {v w v₀ : Value} {ℓ : LoanId} {τ : BC.Value}
      {Pi Q : PathElems},
      v = .cyclicMutBorrow ℓ τ v₀ → Pi = .cycle :: Q →
      Read v₀ Q w → Read v Pi w
  | resLoan : ∀ {v w v₀ : Value} {ℓ : LoanId} {τ : BC.Value} {Pi Q : PathElems},
      v = .resLoan ℓ v₀ τ → Pi = .loan :: Q →
      Read v₀ Q w → Read v Pi w
  | cyclicResLoan : ∀ {v w v₀ : Value} {ℓ : LoanId} {τ : BC.Value} {Pi Q : PathElems},
      v = .cyclicResLoan ℓ τ v₀ → Pi = .loan :: Q →
      Read v₀ Q w → Read v Pi w
  | fieldTuple : ∀ {v w v_f : Value} {vs : List Value} {f : Nat}
      {Pi Q : PathElems},
      v = .tuple vs → vs[f]? = some v_f → Pi = .field f :: Q →
      Read v_f Q w → Read v Pi w
  | fieldAdt : ∀ {v w v_f : Value} {T : String} {n : Nat}
      {τs : List BC.Value} {vs : List Value} {f : Nat} {Pi Q : PathElems},
      v = .adt T n τs vs → vs[f]? = some v_f → Pi = .field f :: Q →
      Read v_f Q w → Read v Pi w

@[rules_ext Read "Read", typst "jenvread" [true, true, true]]
inductive EnvRead (Ω : Env) (π : Path) (v : Value) : Prop where
  | base : ∀ {v₀ : Value},
      Ω.lookup π.pos = some v₀ → Read v₀ π.projs v → EnvRead Ω π v

@[rules "LLBC write rules", "Write", typst "jwritety" [false, true, true, true]]
inductive Write : Value → PathElems → Value → Value → Prop where
  | base : ∀ {v w v' : Value} {Pi : PathElems},
      Pi = [] → v' = w → Write v Pi w v'
  | derefBox : ∀ {v w v' v₀ v'₀ : Value} {id_box : BoxId} {Pi Q : PathElems},
      v = .box id_box v₀ → Pi = .deref :: Q → v' = .box id_box v'₀ →
      Write v₀ Q w v'₀ → Write v Pi w v'
  | mutBorrow : ∀ {v w v' v₀ v'₀ : Value} {ℓ : LoanId} {Pi Q : PathElems},
      v = .mutBorrow ℓ v₀ → Pi = .deref :: Q → v' = .mutBorrow ℓ v'₀ →
      Write v₀ Q w v'₀ → Write v Pi w v'
  | shrLoan : ∀ {v w v' v₀ v'₀ : Value} {ℓ : LoanId} {Pi Q : PathElems},
      v = .shrLoan ℓ v₀ → Pi = .loan :: Q → v' = .shrLoan ℓ v'₀ →
      Write v₀ Q w v'₀ → Write v Pi w v'
  | cyclicMutBorrow : ∀ {v w v' v₀ v'₀ : Value} {ℓ : LoanId} {τ : BC.Value}
      {Pi Q : PathElems},
      v = .cyclicMutBorrow ℓ τ v₀ → Pi = .cycle :: Q →
      v' = .cyclicMutBorrow ℓ τ v'₀ →
      Write v₀ Q w v'₀ → Write v Pi w v'
  | resLoan : ∀ {v w v' v₀ v'₀ : Value} {ℓ : LoanId} {τ : BC.Value}
      {Pi Q : PathElems},
      v = .resLoan ℓ v₀ τ → Pi = .loan :: Q →
      v' = .resLoan ℓ v'₀ τ →
      Write v₀ Q w v'₀ → Write v Pi w v'
  | cyclicResLoan : ∀ {v w v' v₀ v'₀ : Value} {ℓ : LoanId} {τ : BC.Value}
      {Pi Q : PathElems},
      v = .cyclicResLoan ℓ τ v₀ → Pi = .loan :: Q →
      v' = .cyclicResLoan ℓ τ v'₀ →
      Write v₀ Q w v'₀ → Write v Pi w v'
  | fieldTuple : ∀ {v w v' v_f v'_f : Value} {vs : List Value} {f : Nat}
      {Pi Q : PathElems},
      v = .tuple vs → vs[f]? = some v_f → Pi = .field f :: Q →
      v' = .tuple (vs.set f v'_f) →
      Write v_f Q w v'_f → Write v Pi w v'
  | fieldAdt : ∀ {v w v' v_f v'_f : Value} {T : String} {n : Nat}
      {τs : List BC.Value} {vs : List Value} {f : Nat} {Pi Q : PathElems},
      v = .adt T n τs vs → vs[f]? = some v_f → Pi = .field f :: Q →
      v' = .adt T n τs (vs.set f v'_f) →
      Write v_f Q w v'_f → Write v Pi w v'

@[rules_ext Write "Write", typst "jenvwrite" [true, true, true, true]]
inductive EnvWrite (Ω : Env) (π : Path) (w : Value) (Ω' : Env) : Prop where
  | base : ∀ {v v' : Value},
      Ω.lookup π.pos = some v →
      Write v π.projs w v' →
      Ω' = Ω.update π.pos v' →
      EnvWrite Ω π w Ω'

/-- Place projections may redirect through SB and CML, unlike physical paths. -/
@[rules "LLBC place evaluation rules", "PlaceProj",
  typst "llbcPlaceVal" [true, true, false, true, true, true, true]]
inductive PlaceEval (Ω : Env) :
    Path → Value → Projs → Capa → Value → Path → Prop where
  | base : ∀ {π π' : Path} {v w : Value} {P : Projs} {k : Capa},
      P = [] → w = v → π' = π →
      PlaceEval Ω π v P k w π'
  | derefBox : ∀ {π π' : Path} {v w v₀ : Value} {id_box : BoxId}
      {P Q : Projs} {k : Capa},
      v = .box id_box v₀ → P = BC.Proj.deref :: Q →
      PlaceEval Ω (π ++ [PathElem.deref]) v₀ Q k w π' →
      PlaceEval Ω π v P k w π'
  | derefMutBorrow : ∀ {π π' : Path} {v w v₀ : Value} {ℓ : LoanId}
      {P Q : Projs} {k : Capa},
      v = .mutBorrow ℓ v₀ → P = BC.Proj.deref :: Q →
      PlaceEval Ω (π ++ [PathElem.deref]) v₀ Q k w π' →
      PlaceEval Ω π v P k w π'
  | derefShrBorrow : ∀ {π π_l π' : Path} {v v_l w : Value}
      {ℓ : LoanId} {τ : BC.Value} {P Q : Projs} {k : Capa},
      v = .shrBorrow ℓ τ → P = BC.Proj.deref :: Q → (k = .immut ∨ k = .deref) →
      EnvRead Ω π_l (.shrLoan ℓ v_l) →
      PlaceEval Ω (π_l ++ [PathElem.loan]) v_l Q k w π' →
      PlaceEval Ω π v P k w π'
  | enterSharedLoan : ∀ {π π' : Path} {v v₀ w : Value} {ℓ : LoanId}
      {P : Projs} {k : Capa},
      v = .shrLoan ℓ v₀ → k ≠ .mut →
      PlaceEval Ω (π ++ [PathElem.loan]) v₀ P k w π' →
      PlaceEval Ω π v P k w π'
  | cyclicMutLoan : ∀ {π π_b π' : Path} {v v_c w : Value} {ℓ : LoanId}
      {τ_l τ_b : BC.Value} {P : Projs} {k : Capa},
      v = .cyclicMutLoan ℓ τ_l →
      EnvRead Ω π_b (.cyclicMutBorrow ℓ τ_b v_c) →
      PlaceEval Ω (π_b ++ [PathElem.cycle]) v_c P k w π' →
      PlaceEval Ω π v P k w π'
  | cyclicResBorrow : ∀ {π π_l π' : Path} {v v_c w : Value} {ℓ : LoanId}
      {τ τ_f : BC.Value} {P Q : Projs} {k : Capa},
      v = .cyclicResBorrow ℓ τ → P = BC.Proj.deref :: Q →
      EnvRead Ω π_l (.cyclicResLoan ℓ τ_f v_c) →
      PlaceEval Ω (π_l ++ [PathElem.loan]) v_c Q k w π' →
      PlaceEval Ω π v P k w π'
  | enterReservedLoan : ∀ {π π' : Path} {v v₀ w : Value} {ℓ : LoanId}
      {τ : BC.Value} {P : Projs} {k : Capa},
      v = .resLoan ℓ v₀ τ →
      PlaceEval Ω (π ++ [PathElem.loan]) v₀ P k w π' →
      PlaceEval Ω π v P k w π'
  | fieldTuple : ∀ {π π' : Path} {v w v_i : Value} {vs : List Value}
      {i : Nat} {P Q : Projs} {k : Capa},
      v = .tuple vs → vs[i]? = some v_i → P = BC.Proj.field i :: Q →
      PlaceEval Ω (π ++ [PathElem.field i]) v_i Q k w π' →
      PlaceEval Ω π v P k w π'
  | fieldAdt : ∀ {π π' : Path} {v w v_f : Value} {T : String}
      {n : Nat} {τs : List BC.Value} {vs : List Value} {f : Nat}
      {P Q : Projs} {k : Capa},
      v = .adt T n τs vs → vs[f]? = some v_f → P = BC.Proj.consField T n f :: Q →
      PlaceEval Ω (π ++ [PathElem.field f]) v_f Q k w π' →
      PlaceEval Ω π v P k w π'

@[rules_ext PlaceEval "Place", typst "jplace" [true, true, true, true, true]]
inductive Place (Ω : Env) (p : BC.Place) (k : Capa) (v : Value) (π : Path) : Prop where
  | base : ∀ {i : Nat} {v₀ : Value},
      Ω.findVarPos p.var = some i →
      Ω.lookup i = some v₀ →
      PlaceEval Ω ⟨i, []⟩ v₀ p.elems k v π →
      Place Ω p k v π

@[typst "llbcNoSharedBorrow" [true, true] false]
def Env.NoSharedBorrowFor (Ω : Env) (ℓ : LoanId) : Prop :=
  ∀ π τ, ¬ EnvRead Ω π (.shrBorrow ℓ τ)

attribute [typst "pderef"] PathElem.deref
attribute [typst "pfield" [true] false] PathElem.field
attribute [typst "ploan"] PathElem.loan
attribute [typst "pcycle"] PathElem.cycle
attribute [typst "tpath" [true, true] false] Path.mk
attribute [typst "kmut"] Capa.mut
attribute [typst "kimmut"] Capa.immut
attribute [typst "knoshrderef"] Capa.noShrDeref
attribute [typst "kderefllbc"] Capa.deref

attribute [docRule "Base"] EnvRead.base
attribute [docRule "Empty"] Read.base
attribute [docRule "DerefBox"] Read.derefBox
attribute [docRule "MutableBorrow"] Read.mutBorrow
attribute [docRule "SharedLoan"] Read.shrLoan
attribute [docRule "CyclicMutableBorrow"] Read.cyclicMutBorrow
attribute [docRule "ReservedLoan"] Read.resLoan
attribute [docRule "CyclicReservedLoan"] Read.cyclicResLoan
attribute [docRule "FieldTuple"] Read.fieldTuple
attribute [docRule "FieldAdt"] Read.fieldAdt
attribute [docRule "Base"] EnvWrite.base
attribute [docRule "Empty"] Write.base
attribute [docRule "DerefBox"] Write.derefBox
attribute [docRule "MutableBorrow"] Write.mutBorrow
attribute [docRule "SharedLoan"] Write.shrLoan
attribute [docRule "CyclicMutableBorrow"] Write.cyclicMutBorrow
attribute [docRule "ReservedLoan"] Write.resLoan
attribute [docRule "CyclicReservedLoan"] Write.cyclicResLoan
attribute [docRule "FieldTuple"] Write.fieldTuple
attribute [docRule "FieldAdt"] Write.fieldAdt
attribute [docRule "Base"] Place.base
attribute [docRule "Base"] PlaceEval.base
attribute [docRule "Deref-Box"] PlaceEval.derefBox
attribute [docRule "Deref-MutableBorrow"] PlaceEval.derefMutBorrow
attribute [docRule "Deref-SharedBorrow"] PlaceEval.derefShrBorrow
attribute [docRule "Enter-SharedLoan"] PlaceEval.enterSharedLoan
attribute [docRule "CyclicMutableLoan"] PlaceEval.cyclicMutLoan
attribute [docRule "CyclicReservedBorrow"] PlaceEval.cyclicResBorrow
attribute [docRule "Enter-ReservedLoan"] PlaceEval.enterReservedLoan
attribute [docRule "Field-Tuple"] PlaceEval.fieldTuple
attribute [docRule "Field-Adt"] PlaceEval.fieldAdt

end BorrowCheck.LLBC

end
