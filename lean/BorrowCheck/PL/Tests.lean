import BorrowCheck.PL.Defs

namespace BorrowCheck.PL.Tests

private def bid₀ : BlockId := ⟨0⟩
private def bid₁ : BlockId := ⟨1⟩
private def H : Heap := (∅ : Heap).update bid₀ (.value (.lit (.bool true)))
private def S : State := ⟨H, [.binding "x" bid₀, .frame]⟩

#guard Env.lookup [.binding "x" bid₀, .binding "x" bid₁] "x" = some bid₀
#guard Env.lookup [.binding "y" bid₀, .binding "x" bid₁] "x" = some bid₁
#guard Env.lookup [.binding "y" bid₀, .frame, .binding "x" bid₁] "x" = none
#guard Env.lookup [] "x" = none
#guard bid₀ ∈ H.dom
#guard bid₁ ∉ H.dom
#guard bid₀ ∈ (H.update bid₀ .freed).dom
#guard (H.update bid₀ .freed).dom.card = 1
#guard match (H.update bid₀ .freed).lookup bid₀ with
  | some .freed => true
  | _ => false
#guard match (H.update bid₁ .freed).lookup bid₀ with
  | some (.value (.lit (.bool true))) => true
  | _ => false
#guard ((⟨bid₀, [.field 0]⟩ : Path) ++ [PathElem.field 1]) =
  ⟨bid₀, [.field 0, .field 1]⟩

#guard (Value.adt "Missing" 0 [] []).layout BC.DeclCtx.empty |>.isNone
#guard (Value.tuple [.lit (.bool true), .adt "Missing" 0 [] []]).layout
  BC.DeclCtx.empty |>.isNone
#guard match (Value.tuple [.lit (.bool true), .bot (.lit (.int .u32))]).layout
    BC.DeclCtx.empty with
  | some (.tuple [.lit .bool, .lit (.int .u32)]) => true
  | _ => false
#guard match (Value.ptr ⟨bid₀, []⟩ (.box (.lit (.int .u32)))).layout BC.DeclCtx.empty with
  | some (.box (.lit (.int .u32))) => true
  | _ => false

private def D : BC.DeclCtx :=
  { BC.DeclCtx.empty with
    types := [{
      name := "T", lifetimes := [⟨⟨"a"⟩, .invariant⟩, ⟨⟨"b"⟩, .covariant⟩],
      typeVars := [], constructors := [], lifetimeConstraints := [], forget := [],
      call := [], move := none, copy := none }] }

#guard match (Value.adt "T" 0 [.lit (.int .u32)] []).layout D with
  | some (.adt "T" [none, none] [.lit (.int .u32)]) => true
  | _ => false
#guard (Outcome.state .unit S).lift.isNone
#guard (Outcome.state (.continue 0) S).lift.isNone
#guard match (Outcome.state (.break 0) S).lift with
  | some (.state .unit _) => true
  | _ => false
#guard match (Outcome.state (.continue 2) S).lift with
  | some (.state (.continue 1) _) => true
  | _ => false
#guard match Outcome.outOfFuel.lift with
  | some .outOfFuel => true
  | _ => false
#guard match Outcome.abort.lift with
  | some .abort => true
  | _ => false

private def σ : BC.Subst :=
  (BC.Subst.ofParams [⟨"a"⟩] ["a"] [some ⟨"b"⟩] [.lit (.int .u32)]).orId

#guard σ.lft ⟨"a"⟩ = some ⟨"b"⟩
#guard σ.lft ⟨"c"⟩ = some ⟨"c"⟩
#guard (BC.Subst.ofParams [⟨"a"⟩] ["a"] [some ⟨"b"⟩] [.lit (.int .u32)]).lft ⟨"c"⟩ = none
#guard match (BC.Value.mutBorrow (some (.free ⟨"a"⟩)) (.var "a") (.var "b")).subst σ with
  | .mutBorrow (some (.free ⟨"b"⟩)) (.lit (.int .u32)) (.var "b") => true
  | _ => false

example (D : BC.DeclCtx) (v : Value) (τ : BC.Value)
    (h : v.layout D = some τ) : v.Compatible D τ :=
  ⟨τ, h, BC.Compat.refl⟩

example (D : BC.DeclCtx) (v : Value) (τ : BC.Value)
    (h : v.layout D = none) : ¬ v.Compatible D τ := by
  rintro ⟨τ', h', _⟩
  have heq : none = some τ' := h.symm.trans h'
  cases heq

example (D : BC.DeclCtx) (α : Option BC.Lifetime) (τ_p τ : BC.Value) :
    IsPointerOf D (.mutBorrow α τ_p τ) τ :=
  Or.inl ⟨α, τ_p, BC.Compat.refl⟩

example (D : BC.DeclCtx) (α : Option BC.Lifetime) (τ : BC.Value) :
    IsPointerOf D (.shrBorrow α τ) τ :=
  Or.inr (Or.inl ⟨α, BC.Compat.refl⟩)

example (D : BC.DeclCtx) (α β : Option BC.Lifetime) (τ τ_f : BC.Value) :
    IsPointerOf D (.resBorrow α τ β τ_f) τ :=
  Or.inr (Or.inr (Or.inl ⟨α, β, τ_f, BC.Compat.refl⟩))

example (D : BC.DeclCtx) (τ : BC.Value) : IsPointerOf D (.box τ) τ :=
  Or.inr (Or.inr (Or.inr (BC.Compat.refl)))

example (H : Heap) (id_block : BlockId) (Pi : PathElems) (v w : Value)
    (hlookup : H.lookup id_block = some (.value v)) (hread : Read v Pi w) :
    HeapRead H ⟨id_block, Pi⟩ w :=
  HeapRead.base rfl hlookup hread

example (D : BC.DeclCtx) (H : Heap) (id_block : BlockId) (Pi : PathElems)
    (v w v' : Value) (hlookup : H.lookup id_block = some (.value v))
    (hwrite : Write D v Pi w v') :
    HeapWrite D H ⟨id_block, Pi⟩ w (H.update id_block (.value v')) :=
  HeapWrite.base rfl hlookup hwrite rfl

example (S : State) (π : Path) (v : Value) (h : HeapRead S.heap π v) :
    StateRead S π v := h

example (D : BC.DeclCtx) (S : State) (H' : Heap) (π : Path) (v : Value)
    (h : HeapWrite D S.heap π v H') : StateWrite D S π v ⟨H', S.env⟩ :=
  ⟨h, rfl⟩

example (D : BC.DeclCtx) (S S' : State) (π : Path) (v : Value)
    (h : StateWrite D S π v S') : S'.env = S.env := h.2

example (D : BC.DeclCtx) (S : State) (π π_b : Path) (v : Value)
    (τ τ' : BC.Value) (hread : StateRead S π_b v)
    (hptr : IsPointerOf D τ τ') (hlayout : v.Compatible D τ') :
    PlaceEval D S π (.ptr π_b τ) [.deref] v π_b :=
  PlaceEval.deref rfl rfl hread hptr hlayout (PlaceEval.base rfl rfl rfl)

example : EvalRv BC.DeclCtx.empty S (.resBorrow ⟨"x", []⟩)
    (.ptr ⟨bid₀, []⟩ (.mutBorrow none (.lit .bool) (.lit .bool))) S := by
  have hread : StateRead S ⟨bid₀, []⟩ (.lit (.bool true)) := by
    refine HeapRead.base rfl ?_ (Read.empty rfl rfl)
    simp [S, H, Heap.lookup, Heap.update]
  have hplace : Place BC.DeclCtx.empty S ⟨"x", []⟩
      (.lit (.bool true)) ⟨bid₀, []⟩ :=
    Place.base rfl hread (PlaceEval.base rfl rfl rfl)
  have hlayout : (.lit (.bool true) : Value).HasLayout BC.DeclCtx.empty
      (.lit .bool) := by
    simp only [Value.HasLayout, Value.layout]
    rfl
  exact EvalRv.resBorrow rfl hplace hlayout rfl rfl rfl

end BorrowCheck.PL.Tests
