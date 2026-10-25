module

public import BorrowCheck.PL.Layout
public import BorrowCheck.PL.Path
public import BorrowCheck.BC.Substitution

@[expose] public section

namespace BorrowCheck.PL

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
      {ops : List BC.Operand} {vs : List Value} {τf : List BC.Value},
      op = .cons T n αs τs ops →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      αs.length = T_d.lifetimes.length →
      τs.length = T_d.typeVars.length →
      (hops : ops.length = vs.length) →
      (hfields : vs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < ops.length), EvalOp D S ops[k] vs[k]) →
      -- `σ(T_d.C_n.fields)` with
      -- `σ = {T_d.lifetimes[i] ↦ α_i, T_d.typeVars[j] ↦ τ_j, T_d.C_n.exists[l] ↦ ∅}`:
      -- `BC.Subst` is a renaming, which cannot map a lifetime to `∅`, so the
      -- instantiated field types are those of the declaration (`fieldTypes`)
      T_d.fieldTypes n (αs.map some) τs (T_d.existsArgs n none) = τf →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        vs[k].Compatible D τf[k]) →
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
  | boolNot : ∀ {S S' : State} {rv : BC.Rvalue} {op : BC.Operand}
      {v : Value} {b : Bool},
      rv = .unOp .neg op →
      EvalOp D S op (.lit (.bool b)) →
      v = .lit (BC.Literal.boolNeg b) → S' = S → EvalRv D S rv v S'
  | binOpArith : ∀ {S S' : State} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width},
      rv = .binOp (.arith «⊙_arith») op₀ op₁ →
      EvalOp D S op₀ (.lit (.int τ_int n)) →
      EvalOp D S op₁ (.lit (.int τ_int m)) →
      ¬ BC.Literal.arithAbort «⊙_arith» τ_int n m →
      v = .lit (BC.Literal.arith «⊙_arith» τ_int n m) → S' = S → EvalRv D S rv v S'
  | binOpCmp : ∀ {S S' : State} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {«⊙_cmp» : BC.CmpOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width},
      rv = .binOp (.cmp «⊙_cmp») op₀ op₁ →
      EvalOp D S op₀ (.lit (.int τ_int n)) →
      EvalOp D S op₁ (.lit (.int τ_int m)) →
      v = .lit (BC.Literal.cmp «⊙_cmp» τ_int n m) → S' = S → EvalRv D S rv v S'
  | binOpBoolCmp : ∀ {S S' : State} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {«⊙_cmp» : BC.CmpOp} {b b' : Bool},
      rv = .binOp (.cmp «⊙_cmp») op₀ op₁ →
      EvalOp D S op₀ (.lit (.bool b)) →
      EvalOp D S op₁ (.lit (.bool b')) →
      v = .lit (BC.Literal.cmpBool «⊙_cmp» b b') → S' = S → EvalRv D S rv v S'
  | fnPtr : ∀ {S S' : State} {rv : BC.Rvalue} {v : Value} {f : String}
      {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Value},
      rv = .fnPtr f n κs τs →
      D.HasFunDecl f f_d →
      κs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      v = .fnPtr f τs → S' = S → EvalRv D S rv v S'

/-- `𝒟, S ⊢ rv ⇓ abort`: the second conclusion form of rvalue evaluation, which
    gives back `abort`. -/
@[rules_ext EvalRv "Rv" 7, typst "plEvalRvAbort" [true, true, true] false]
inductive EvalRvAbort (D : BC.DeclCtx) : State → BC.Rvalue → Prop where
  | binOpAbort : ∀ {S : State} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width},
      rv = .binOp (.arith «⊙_arith») op₀ op₁ →
      EvalOp D S op₀ (.lit (.int τ_int n)) →
      EvalOp D S op₁ (.lit (.int τ_int m)) →
      BC.Literal.arithAbort «⊙_arith» τ_int n m →
      EvalRvAbort D S rv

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
attribute [docRule "BoolNot"] EvalRv.boolNot
attribute [docRule "BinOp-Arith"] EvalRv.binOpArith
attribute [docRule "BinOp-Cmp"] EvalRv.binOpCmp
attribute [docRule "BinOp-BoolCmp"] EvalRv.binOpBoolCmp
attribute [docRule "FnPtr"] EvalRv.fnPtr
attribute [docRule "BinOp-Abort"] EvalRvAbort.binOpAbort

end BorrowCheck.PL

end
