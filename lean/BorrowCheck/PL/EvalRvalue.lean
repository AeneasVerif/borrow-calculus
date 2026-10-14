module

public import BorrowCheck.PL.Layout
public import BorrowCheck.PL.Path
public import BorrowCheck.BC.Substitution

@[expose] public section

namespace BorrowCheck.PL

@[typst "plCtorSubst" [true, true, true] false]
def TypeDecl.operandSubst (T_d : BC.TypeDecl) (αs : List BC.Lifetime)
    (τs : List BC.Value) : BC.Subst :=
  BC.Subst.ofParams (T_d.lifetimes.map (·.name)) (T_d.typeVars.map (·.name)) αs τs

@[rules "PL operand evaluation rules", "Op",
  typst "plEvalOp" [true, true, true, true] false]
inductive EvalOp (D : BC.DeclCtx) : State → BC.Operand → Value → Prop where
  | lit : ∀ {S : State} {op : BC.Operand} {v : Value} {lv : Literal},
      op = .lit lv → v = .lit lv → EvalOp D S op v
  | move : ∀ {S : State} {op : BC.Operand} {p : BC.Place} {v : Value} {π : Path},
      op = .move p → Place D S p v π → EvalOp D S op v
  | copy : ∀ {S : State} {op : BC.Operand} {p : BC.Place} {v : Value} {π : Path},
      op = .copy p → Place D S p v π → EvalOp D S op v
  | tuple : ∀ {S : State} {op : BC.Operand} {v : Value}
      {ops : List BC.Operand} {vs : List Value},
      op = .tuple ops → v = .tuple vs →
      (hlen : ops.length = vs.length) →
      (∀ i (hi : i < ops.length), EvalOp D S ops[i] vs[i]) →
      EvalOp D S op v
  | cons : ∀ {S : State} {op : BC.Operand} {v : Value}
      {T : String} {n : Nat} {T_d : BC.TypeDecl}
      {αs : List BC.Lifetime} {τs : List BC.Value}
      {ops : List BC.Operand} {vs : List Value} {σ : BC.Subst},
      op = .cons T n αs τs ops →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      αs.length = T_d.lifetimes.length →
      τs.length = T_d.typeVars.length →
      (hops : ops.length = vs.length) →
      (hfields : vs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < ops.length), EvalOp D S ops[k] vs[k]) →
      σ = TypeDecl.operandSubst T_d αs τs →
      (∀ k (hk : k < vs.length),
        vs[k].Compatible D ((T_d.ctor n).fields[k].subst σ)) →
      v = .adt T n τs vs →
      EvalOp D S op v

@[rules "PL rvalue evaluation rules", "Rv",
  typst "plEvalRv" [true, true, true, true, true] false]
inductive EvalRv (D : BC.DeclCtx) : State → BC.Rvalue → Value → State → Prop where
  | operand : ∀ {S S' : State} {rv : BC.Rvalue} {op : BC.Operand} {v : Value},
      rv = .op op → EvalOp D S op v → S' = S → EvalRv D S rv v S'
  | mutBorrow : ∀ {S S' : State} {rv : BC.Rvalue} {p : BC.Place}
      {v v_p : Value} {π : Path} {τ τ_p : BC.Value},
      rv = .mutBorrow p → Place D S p v_p π →
      v_p.HasLayout D τ_p → τ = .mutBorrow none τ_p τ_p →
      v = .ptr π τ → S' = S → EvalRv D S rv v S'
  | shrBorrow : ∀ {S S' : State} {rv : BC.Rvalue} {p : BC.Place}
      {v v_p : Value} {π : Path} {τ τ_p : BC.Value},
      rv = .shrBorrow p → Place D S p v_p π →
      v_p.HasLayout D τ_p → τ = .shrBorrow none τ_p →
      v = .ptr π τ → S' = S → EvalRv D S rv v S'
  | resBorrow : ∀ {S S' : State} {rv : BC.Rvalue} {p : BC.Place}
      {v v_p : Value} {π : Path} {τ τ_p : BC.Value},
      rv = .resBorrow p → Place D S p v_p π →
      v_p.HasLayout D τ_p → τ = .mutBorrow none τ_p τ_p →
      v = .ptr π τ → S' = S → EvalRv D S rv v S'
  | new : ∀ {S S' : State} {rv : BC.Rvalue} {op : BC.Operand}
      {v v_op : Value} {id_block : BlockId} {π : Path} {τ τ_op : BC.Value},
      rv = .new op → EvalOp D S op v_op →
      id_block ∉ S.heap.dom → π = ⟨id_block, []⟩ →
      v_op.HasLayout D τ_op → τ = .box τ_op →
      S' = ⟨S.heap.update id_block (.value v_op), S.env⟩ →
      v = .ptr π τ → EvalRv D S rv v S'
  | boolNeg : ∀ {S S' : State} {rv : BC.Rvalue} {op : BC.Operand}
      {v : Value} {b : Bool},
      rv = .unOp .neg op →
      EvalOp D S op (.lit (.bool b)) →
      v = .lit (.bool (!b)) → S' = S → EvalRv D S rv v S'
  | u32Add : ∀ {S S' : State} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {n m : UInt32},
      rv = .binOp .add op₀ op₁ →
      EvalOp D S op₀ (.lit (.u32 n)) →
      EvalOp D S op₁ (.lit (.u32 m)) →
      v = .lit (.u32 (n + m)) → S' = S → EvalRv D S rv v S'
  | fnPtr : ∀ {S S' : State} {rv : BC.Rvalue} {v : Value} {f : String}
      {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Value},
      rv = .fnPtr f n κs τs →
      D.HasFunDecl f f_d →
      κs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      v = .fnPtr f τs → S' = S → EvalRv D S rv v S'

attribute [docRule "Literal"] EvalOp.lit
attribute [docRule "Move"] EvalOp.move
attribute [docRule "Copy"] EvalOp.copy
attribute [docRule "Tuple"] EvalOp.tuple
attribute [docRule "Cons"] EvalOp.cons
attribute [docRule "Operand"] EvalRv.operand
attribute [docRule "MutableBorrow"] EvalRv.mutBorrow
attribute [docRule "SharedBorrow"] EvalRv.shrBorrow
attribute [docRule "ReservedBorrow"] EvalRv.resBorrow
attribute [docRule "New"] EvalRv.new
attribute [docRule "BoolNeg"] EvalRv.boolNeg
attribute [docRule "U32Add"] EvalRv.u32Add
attribute [docRule "FnPtr"] EvalRv.fnPtr

end BorrowCheck.PL

end
