module

public import BorrowCheck.PL.Path

@[expose] public section

namespace BorrowCheck.PL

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

attribute [docRule "Base"] Place.base
attribute [docRule "Base"] PlaceEval.base
attribute [docRule "Deref"] PlaceEval.deref
attribute [docRule "Field-Tuple"] PlaceEval.fieldTuple
attribute [docRule "Field-Adt"] PlaceEval.fieldAdt

end BorrowCheck.PL

end
