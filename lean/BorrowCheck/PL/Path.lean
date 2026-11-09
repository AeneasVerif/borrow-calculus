module

public import BorrowCheck.PL.Layout
public import BorrowCheck.BC.Declarations

@[expose] public section

namespace BorrowCheck.PL

@[rules "PL path read rules", "Read", typst "jreadty" [false, true, true]]
inductive Read : Value → PathElems → Value → Prop where
  /-- Read-Empty -/
  | empty : ∀ {v w : Value} {Pi : PathElems},
      Pi = [] → w = v → Read v Pi w
  /-- Read-FieldTuple -/
  | fieldTuple : ∀ {v w : Value} {vs : List Value} {i : Nat}
      {Pi Q : PathElems},
      v = .tuple vs → (hi : i < vs.length) → Pi = .field i :: Q →
      Read vs[i] Q w → Read v Pi w
  /-- Read-FieldAdt -/
  | fieldAdt : ∀ {v w : Value} {T : String} {n i : Nat}
      {τs : List BC.Ty} {vs : List Value} {Pi Q : PathElems},
      v = .adt T n τs vs → (hi : i < vs.length) → Pi = .field i :: Q →
      Read vs[i] Q w → Read v Pi w

@[rules_ext Read "Read", typst "jenvread" [true, true, true]]
inductive HeapRead (H : Heap) (π : Path) (w : Value) : Prop where
  /-- Read-Base -/
  | base : ∀ {id_block : BlockId} {Pi : PathElems} {v : Value},
      π = ⟨id_block, Pi⟩ →
      H.lookup id_block = some (.value v) →
      Read v Pi w → HeapRead H π w

@[typst "jenvread" [true, true, true],
  equations "PL state reads"]
def StateRead (S : State) (π : Path) (v : Value) : Prop :=
  HeapRead S.heap π v

@[rules "PL path write rules", "Write",
  typst "plWrite" [true, false, true, true, true]]
inductive Write (D : BC.DeclCtx) : Value → PathElems → Value → Value → Prop where
  /-- Write-Empty -/
  | empty : ∀ {v w v' : Value} {Pi : PathElems},
      Pi = [] → v' = w → Write D v Pi w v'
  /-- Write-FieldTuple -/
  | fieldTuple : ∀ {v w v' v'_i : Value} {vs : List Value} {i : Nat}
      {Pi Q : PathElems},
      v = .tuple vs → (hi : i < vs.length) → Pi = .field i :: Q →
      Write D vs[i] Q w v'_i →
      v' = .tuple (vs.set i v'_i) → Write D v Pi w v'
  /-- Write-FieldAdt -/
  | fieldAdt : ∀ {v w v' v'_i : Value} {T : String} {n i : Nat}
      {τs : List BC.Ty} {vs : List Value} {Pi Q : PathElems},
      v = .adt T n τs vs → (hi : i < vs.length) → Pi = .field i :: Q →
      Write D vs[i] Q w v'_i →
      v' = .adt T n τs (vs.set i v'_i) → Write D v Pi w v'

@[rules_ext Write "Write", typst "plWrite" [true, false, true, true, true]]
inductive HeapWrite (D : BC.DeclCtx) (H : Heap) (π : Path)
    (w : Value) (H' : Heap) : Prop where
  /-- Write-Base -/
  | base : ∀ {id_block : BlockId} {Pi : PathElems} {v v' : Value},
      π = ⟨id_block, Pi⟩ →
      H.lookup id_block = some (.value v) →
      Write D v Pi w v' →
      H' = H.update id_block (.value v') →
      HeapWrite D H π w H'

@[typst "plWrite" [true, false, true, true, true],
  equations "PL state writes"]
def StateWrite (D : BC.DeclCtx) (S : State) (π : Path)
    (v : Value) (S' : State) : Prop :=
  HeapWrite D S.heap π v S'.heap ∧ S'.env = S.env

@[rules "PL place evaluation rules", "PlaceProj",
  typst "plPlaceVal" [true, true, true, false, true, true, true]]
inductive PlaceEval (D : BC.DeclCtx) (S : State) :
    Path → Value → BC.Projs → Value → Path → Prop where
  /-- PlaceProj-Base -/
  | base : ∀ {π π' : Path} {v w : Value} {P : BC.Projs},
      P = [] → w = v → π' = π → PlaceEval D S π v P w π'
  /-- PlaceProj-Deref -/
  | deref : ∀ {π π_b π' : Path} {v v_b w : Value} {τ τ' : BC.Ty}
      {P Q : BC.Projs},
      v = .ptr π_b τ → P = .deref :: Q →
      StateRead S π_b v_b →
      IsPointerOf D τ τ' →
      v_b.Compatible D τ' →
      PlaceEval D S π_b v_b Q w π' → PlaceEval D S π v P w π'
  /-- PlaceProj-Field-Tuple -/
  | fieldTuple : ∀ {π π' : Path} {v w : Value} {vs : List Value} {i : Nat}
      {P Q : BC.Projs},
      v = .tuple vs → (hi : i < vs.length) → P = .tupleField i :: Q →
      PlaceEval D S (π ++ [PathElem.field i]) vs[i] Q w π' →
      PlaceEval D S π v P w π'
  /-- PlaceProj-Field-Adt -/
  | fieldAdt : ∀ {π π' : Path} {v w : Value} {T : String} {n i : Nat}
      {τs : List BC.Ty} {vs : List Value} {P Q : BC.Projs},
      v = .adt T n τs vs → (hi : i < vs.length) → P = .consField T n i :: Q →
      PlaceEval D S (π ++ [PathElem.field i]) vs[i] Q w π' →
      PlaceEval D S π v P w π'

@[rules_ext PlaceEval "Place", typst "plPlace" [true, true, true, true, true]]
inductive Place (D : BC.DeclCtx) (S : State) (p : BC.Place)
    (w : Value) (π : Path) : Prop where
  /-- Place-Base -/
  | base : ∀ {x : String} {P : BC.Projs} {id_block : BlockId} {v : Value},
      p = ⟨x, P⟩ →
      S.env.lookup x = some id_block →
      StateRead S ⟨id_block, []⟩ v →
      PlaceEval D S ⟨id_block, []⟩ v P w π → Place D S p w π

attribute [docRule "Base"] HeapRead.base
attribute [docRule "Empty"] Read.empty
attribute [docRule "FieldTuple"] Read.fieldTuple
attribute [docRule "FieldAdt"] Read.fieldAdt
attribute [docRule "Base"] HeapWrite.base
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
