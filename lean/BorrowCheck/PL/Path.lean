module

public import BorrowCheck.PL.Env
public import BorrowCheck.BC.Declarations

@[expose] public section

namespace BorrowCheck.PL

@[rules "PL path read rules", "Read", typst "jreadty" [false, true, true]]
inductive Read : Value → PathElems → Value → Prop where
  | empty : ∀ {v w : Value} {Pi : PathElems},
      Pi = [] → w = v → Read v Pi w
  | fieldTuple : ∀ {v w v_i : Value} {vs : List Value} {i : Nat}
      {Pi Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i → Pi = .field i :: Q →
      Read v_i Q w → Read v Pi w
  | fieldAdt : ∀ {v w v_i : Value} {T : String} {n i : Nat}
      {τs : List BC.Value} {vs : List Value} {Pi Q : PathElems},
      v = .adt T n τs vs → vs[i]? = some v_i → Pi = .field i :: Q →
      Read v_i Q w → Read v Pi w

@[rules_ext Read "Read", typst "jenvread" [true, true, true]]
inductive StateRead (S : State) (π : Path) (w : Value) : Prop where
  | base : ∀ {v : Value},
      S.heap.lookup π.bid = some (.value v) →
      Read v π.projs w → StateRead S π w

@[rules "PL path write rules", "Write",
  typst "plWrite" [true, false, true, true, true]]
inductive Write (D : BC.DeclCtx) : Value → PathElems → Value → Value → Prop where
  | empty : ∀ {v w v' : Value} {Pi : PathElems},
      Pi = [] → v' = w → Write D v Pi w v'
  | fieldTuple : ∀ {v w v' v_i v'_i : Value} {vs : List Value} {i : Nat}
      {Pi Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i → Pi = .field i :: Q →
      Write D v_i Q w v'_i →
      v' = .tuple (vs.set i v'_i) → Write D v Pi w v'
  | fieldAdt : ∀ {v w v' v_i v'_i : Value} {T : String} {n i : Nat}
      {τs : List BC.Value} {vs : List Value} {Pi Q : PathElems},
      v = .adt T n τs vs → vs[i]? = some v_i → Pi = .field i :: Q →
      Write D v_i Q w v'_i →
      v' = .adt T n τs (vs.set i v'_i) → Write D v Pi w v'

@[rules_ext Write "Write", typst "plStateWrite" [true, true, true, true, true]]
inductive StateWrite (D : BC.DeclCtx) (S : State) (π : Path)
    (w : Value) (S' : State) : Prop where
  | base : ∀ {v v' : Value},
      S.heap.lookup π.bid = some (.value v) →
      Write D v π.projs w v' →
      S' = ⟨S.heap.update π.bid (.value v'), S.env⟩ →
      StateWrite D S π w S'

@[rules "PL place evaluation rules", "PlaceProj",
  typst "plPlaceVal" [true, true, false, true, true, true]]
inductive PlaceEval (S : State) :
    Path → Value → BC.Projs → Value → Path → Prop where
  | base : ∀ {π π' : Path} {v w : Value} {P : BC.Projs},
      P = [] → w = v → π' = π → PlaceEval S π v P w π'
  | deref : ∀ {π π_b π' : Path} {v v_b w : Value} {τ : BC.Value}
      {P Q : BC.Projs},
      v = .ptr π_b τ → P = .deref :: Q →
      StateRead S π_b v_b →
      PlaceEval S π_b v_b Q w π' → PlaceEval S π v P w π'
  | fieldTuple : ∀ {π π' : Path} {v w v_i : Value} {vs : List Value} {i : Nat}
      {P Q : BC.Projs},
      v = .tuple vs → vs[i]? = some v_i → P = .field i :: Q →
      PlaceEval S (π ++ [PathElem.field i]) v_i Q w π' →
      PlaceEval S π v P w π'
  | fieldAdt : ∀ {π π' : Path} {v w v_i : Value} {T : String} {n i : Nat}
      {τs : List BC.Value} {vs : List Value} {P Q : BC.Projs},
      v = .adt T n τs vs → vs[i]? = some v_i → P = .field i :: Q →
      PlaceEval S (π ++ [PathElem.field i]) v_i Q w π' →
      PlaceEval S π v P w π'

@[rules_ext PlaceEval "Place", typst "plPlace" [true, true, true, true]]
inductive Place (S : State) (p : BC.Place) (w : Value) (π : Path) : Prop where
  | base : ∀ {bid : BlockId} {v : Value},
      S.env.lookup p.var = some bid →
      StateRead S ⟨bid, []⟩ v →
      PlaceEval S ⟨bid, []⟩ v p.elems w π → Place S p w π

attribute [docRule "Base"] StateRead.base
attribute [docRule "Empty"] Read.empty
attribute [docRule "FieldTuple"] Read.fieldTuple
attribute [docRule "FieldAdt"] Read.fieldAdt
attribute [docRule "Base"] StateWrite.base
attribute [docRule "Empty"] Write.empty
attribute [docRule "FieldTuple"] Write.fieldTuple
attribute [docRule "FieldAdt"] Write.fieldAdt
attribute [docRule "Base"] Place.base
attribute [docRule "Base"] PlaceEval.base
attribute [docRule "Deref"] PlaceEval.deref
attribute [docRule "Field-Tuple"] PlaceEval.fieldTuple
attribute [docRule "Field-Adt"] PlaceEval.fieldAdt

end BorrowCheck.PL

end
