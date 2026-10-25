module

public import BorrowCheck.LLBC.Layout
public import BorrowCheck.LLBC.Path
public import BorrowCheck.BC.EvalRvalue

@[expose] public section

namespace BorrowCheck.LLBC

@[rules "LLBC copy rules", "Copy", typst "llbcCopy" [true, true, true] false]
inductive Copy (D : BC.DeclCtx) : Value → Value → Prop where
  | lit : ∀ {v w : Value} {lv : Literal},
      v = .lit lv → w = .lit lv → Copy D v w
  | shrBorrow : ∀ {v w : Value} {ℓ : LoanId} {τ τ' : BC.Value},
      v = .shrBorrow ℓ τ → w = .shrBorrow ℓ τ' →
      BC.Compat D τ τ' → Copy D v w
  | tuple : ∀ {v w : Value} {vs ws : List Value},
      v = .tuple vs → w = .tuple ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), Copy D vs[i] ws[i]) →
      Copy D v w
  | shrLoan : ∀ {v w v₀ : Value} {ℓ : LoanId},
      v = .shrLoan ℓ v₀ → Copy D v₀ w → Copy D v w
  | fnPtr : ∀ {v w : Value} {f : String} {τs : List BC.Value},
      v = .fnPtr f τs → w = .fnPtr f τs → Copy D v w
  | adt : ∀ {v w : Value} {T : String} {n : Nat} {τs : List BC.Value}
      {vs ws : List Value},
      v = .adt T n τs vs → w = .adt T n τs ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), Copy D vs[i] ws[i]) →
      Copy D v w

@[rules "LLBC moveability rules", "Moveable",
  typst "llbcMoveable" [true, true] false]
inductive Moveable : Env → Value → Prop where
  | lit : ∀ {Ω : Env} {v : Value} {lv : Literal},
      v = .lit lv → Moveable Ω v
  | tuple : ∀ {Ω : Env} {v : Value} {vs : List Value},
      v = .tuple vs → (∀ w ∈ vs, Moveable Ω w) → Moveable Ω v
  | adt : ∀ {Ω : Env} {v : Value} {T : String} {n : Nat}
      {τs : List BC.Value} {vs : List Value},
      v = .adt T n τs vs → (∀ w ∈ vs, Moveable Ω w) → Moveable Ω v
  | mutBorrow : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId},
      v = .mutBorrow ℓ v₀ → Moveable Ω v
  | cyclicMutBorrow : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId} {τ : BC.Value},
      v = .cyclicMutBorrow ℓ τ v₀ → Moveable Ω v
  | resBorrow : ∀ {Ω : Env} {v : Value} {ℓ : LoanId} {τ : BC.Value},
      v = .resBorrow ℓ τ → Moveable Ω v
  | cyclicResBorrow : ∀ {Ω : Env} {v : Value} {ℓ : LoanId} {τ : BC.Value},
      v = .cyclicResBorrow ℓ τ → Moveable Ω v
  | shrBorrow : ∀ {Ω : Env} {v : Value} {ℓ : LoanId} {τ : BC.Value},
      v = .shrBorrow ℓ τ → Moveable Ω v
  | box : ∀ {Ω : Env} {v v₀ : Value} {id_box : BoxId},
      v = .box id_box v₀ → Moveable Ω v
  | bot : ∀ {Ω : Env} {v : Value} {τ : BC.Value},
      v = .bot τ → Moveable Ω v
  | shrLoan : ∀ {Ω : Env} {v v₀ : Value} {ℓ : LoanId},
      v = .shrLoan ℓ v₀ →
      Ω.NoSharedBorrowFor ℓ → Moveable Ω v₀ → Moveable Ω v
  | cyclicMutLoan : ∀ {Ω Ω' : Env} {v v_c : Value} {ℓ : LoanId}
      {τ τ_b : BC.Value} {π_l π_b : Path},
      v = .cyclicMutLoan ℓ τ →
      EnvRead Ω π_l (.cyclicMutLoan ℓ τ) →
      EnvWrite Ω π_l (.bot τ) Ω' →
      EnvRead Ω' π_b (.cyclicMutBorrow ℓ τ_b v_c) →
      Moveable Ω' v_c → Moveable Ω v
  | fnPtr : ∀ {Ω : Env} {v : Value} {f : String} {τs : List BC.Value},
      v = .fnPtr f τs → Moveable Ω v

mutual

@[rules "LLBC operand evaluation rules", "Op",
  typst "llbcEval" [true, true, true, true, true] false]
inductive EvalOp (D : BC.DeclCtx) : Env → BC.Operand → Value → Env → Prop where
  | move : ∀ {Ω Ω' : Env} {op : BC.Operand} {p : BC.Place} {v : Value}
      {π : Path} {τ_bot : BC.Value},
      op = .move p →
      Place Ω p .mut v π → Moveable Ω v →
      v.Compatible D τ_bot →
      EnvWrite Ω π (.bot τ_bot) Ω' →
      EvalOp D Ω op v Ω'
  | copy : ∀ {Ω Ω' : Env} {op : BC.Operand} {p : BC.Place}
      {v w : Value} {π : Path},
      op = .copy p →
      Place Ω p .immut v π → Copy D v w → Ω' = Ω →
      EvalOp D Ω op w Ω'
  | lit : ∀ {Ω Ω' : Env} {op : BC.Operand} {v : Value} {lv : Literal},
      op = .lit lv → v = .lit lv → Ω' = Ω →
      EvalOp D Ω op v Ω'
  | tuple : ∀ {Ω Ω' : Env} {op : BC.Operand} {v : Value}
      {ops : List BC.Operand} {vs : List Value},
      op = .tuple ops → v = .tuple vs →
      EvalOps D Ω ops vs Ω' →
      EvalOp D Ω op v Ω'
  | cons : ∀ {Ω Ω' : Env} {op : BC.Operand} {v : Value}
      {T : String} {n : Nat} {T_d : BC.TypeDecl}
      {αs : List BC.Lifetime} {τs τ_f : List BC.Value}
      {ops : List BC.Operand} {vs : List Value},
      op = .cons T n αs τs ops →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      T_d.lifetimes.length = αs.length →
      T_d.typeVars.length = τs.length →
      EvalOps D Ω ops vs Ω' →
      T_d.fieldTypes n (αs.map Option.some) τs = τ_f →
      (hlen : vs.length = τ_f.length) →
      (∀ k (hk : k < vs.length), vs[k].Compatible D τ_f[k]) →
      v = .adt T n τs vs →
      EvalOp D Ω op v Ω'

/-- Earlier results remain unchanged in anonymous bindings while later
    operands run. The empty list has no evaluation premises. -/
@[rules_ext EvalOp "Ops", typst "llbcEvalOps" [true, true, true, true, true] false]
inductive EvalOps (D : BC.DeclCtx) :
    Env → List BC.Operand → List Value → Env → Prop where
  | eval : ∀ {Ω Ω' : Env} {ops : List BC.Operand} {vs : List Value} {Ωs : List Env},
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (hvalues : vs.length = ops.length) →
      (∀ k (hk : k < ops.length),
        EvalOp D
          (Env.consAnonList (vs.take k).reverse Ωs[k])
          ops[k] vs[k]
          (Env.consAnonList (vs.take k).reverse Ωs[k + 1])) →
      EvalOps D Ω ops vs Ω'

end

@[rules "LLBC rvalue evaluation rules", "Rv",
  typst "llbcEval" [true, true, true, true, true] false]
inductive EvalRv (D : BC.DeclCtx) : Env → BC.Rvalue → Value → Env → Prop where
  /-- Operands are rvalues in the reference. The generated Rv-Op rule records
      the mechanization's syntactic split, as in BC and LLBCα. -/
  | op : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {op : BC.Operand} {v : Value},
      rv = .op op → EvalOp D Ω op v Ω' → EvalRv D Ω rv v Ω'
  | mutBorrow : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {p : BC.Place}
      {v v_c : Value} {π : Path} {ℓ : LoanId} {τ : BC.Value},
      rv = .mutBorrow p →
      Place Ω p .mut v_c π → Ω.FreshLoan ℓ →
      v_c.Compatible D τ →
      EnvWrite Ω π (.mutLoan ℓ τ) Ω' →
      v = .mutBorrow ℓ v_c →
      EvalRv D Ω rv v Ω'
  | shrBorrowFresh : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {p : BC.Place}
      {v v_c : Value} {π : Path} {ℓ : LoanId} {τ : BC.Value},
      rv = .shrBorrow p →
      Place Ω p .noShrDeref v_c π → Ω.FreshLoan ℓ →
      v_c.Compatible D τ →
      EnvWrite Ω π (.shrLoan ℓ v_c) Ω' →
      v = .shrBorrow ℓ τ →
      EvalRv D Ω rv v Ω'
  | resBorrow : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {p : BC.Place}
      {v v_c : Value} {π : Path} {ℓ : LoanId} {τ : BC.Value},
      rv = .resBorrow p →
      Place Ω p .mut v_c π → Ω.FreshLoan ℓ →
      v_c.Compatible D τ →
      EnvWrite Ω π (.resLoan ℓ v_c τ) Ω' →
      v = .resBorrow ℓ τ →
      EvalRv D Ω rv v Ω'
  | shrBorrowBorrow : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {p : BC.Place}
      {v v_l v_c : Value} {π_b π_l π : Path} {ℓ ℓ' : LoanId}
      {P : Projs} {τ_b τ : BC.Value},
      rv = .shrBorrow (p ++ BC.Proj.deref :: P) →
      Place Ω p .immut (.shrBorrow ℓ τ_b) π_b →
      EnvRead Ω π_l (.shrLoan ℓ v_l) →
      PlaceEval Ω (π_l ++ [PathElem.loan]) v_l P .deref v_c π →
      v_c.Compatible D τ → Ω.FreshLoan ℓ' →
      EnvWrite Ω π (.shrLoan ℓ' v_c) Ω' →
      v = .shrBorrow ℓ' τ →
      EvalRv D Ω rv v Ω'
  | shrBorrowLoan : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {p : BC.Place}
      {v v_l v_c : Value} {π_l π : Path} {ℓ ℓ' : LoanId} {P : Projs} {τ : BC.Value},
      rv = .shrBorrow (p ++ P) →
      Place Ω p .noShrDeref (.shrLoan ℓ v_l) π_l →
      PlaceEval Ω (π_l ++ [PathElem.loan]) v_l P .deref v_c π →
      v_c.Compatible D τ → Ω.FreshLoan ℓ' →
      EnvWrite Ω π (.shrLoan ℓ' v_c) Ω' →
      v = .shrBorrow ℓ' τ →
      EvalRv D Ω rv v Ω'
  | boolNot : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {op : BC.Operand}
      {v : Value} {b : Bool},
      rv = .unOp .not op →
      EvalOp D Ω op (.lit (.bool b)) Ω' →
      v = .lit (BC.Literal.boolNeg b) →
      EvalRv D Ω rv v Ω'
  | binOpArith : ∀ {Ω Ω₁ Ω₂ : Env} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width},
      rv = .binOp (.arith «⊙_arith») op₀ op₁ →
      EvalOp D Ω op₀ (.lit (.int τ_int n)) Ω₁ →
      EvalOp D Ω₁ op₁ (.lit (.int τ_int m)) Ω₂ →
      ¬ BC.Literal.arithAbort «⊙_arith» τ_int n m →
      v = .lit (BC.Literal.arith «⊙_arith» τ_int n m) →
      EvalRv D Ω rv v Ω₂
  | binOpCmp : ∀ {Ω Ω₁ Ω₂ : Env} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {«⊙_cmp» : BC.CmpOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width},
      rv = .binOp (.cmp «⊙_cmp») op₀ op₁ →
      EvalOp D Ω op₀ (.lit (.int τ_int n)) Ω₁ →
      EvalOp D Ω₁ op₁ (.lit (.int τ_int m)) Ω₂ →
      v = .lit (BC.Literal.cmp «⊙_cmp» τ_int n m) →
      EvalRv D Ω rv v Ω₂
  | binOpBoolCmp : ∀ {Ω Ω₁ Ω₂ : Env} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {«⊙_cmp» : BC.CmpOp} {b b' : Bool},
      rv = .binOp (.cmp «⊙_cmp») op₀ op₁ →
      EvalOp D Ω op₀ (.lit (.bool b)) Ω₁ →
      EvalOp D Ω₁ op₁ (.lit (.bool b')) Ω₂ →
      v = .lit (BC.Literal.cmpBool «⊙_cmp» b b') →
      EvalRv D Ω rv v Ω₂
  | intNot : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {op : BC.Operand}
      {v : Value} {τ_int : BC.IntTy} {n : BitVec τ_int.width},
      rv = .unOp .not op →
      EvalOp D Ω op (.lit (.int τ_int n)) Ω' →
      v = .lit (BC.Literal.intNot τ_int n) →
      EvalRv D Ω rv v Ω'
  | intNeg : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {op : BC.Operand}
      {v : Value} {τ_int : BC.IntTy} {n : BitVec τ_int.width},
      rv = .unOp .neg op →
      EvalOp D Ω op (.lit (.int τ_int n)) Ω' →
      τ_int.signed →
      v = .lit (BC.Literal.neg τ_int n) →
      EvalRv D Ω rv v Ω'
  | binOpBit : ∀ {Ω Ω₁ Ω₂ : Env} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {«⊙_bit» : BC.BitOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width},
      rv = .binOp (.bit «⊙_bit») op₀ op₁ →
      EvalOp D Ω op₀ (.lit (.int τ_int n)) Ω₁ →
      EvalOp D Ω₁ op₁ (.lit (.int τ_int m)) Ω₂ →
      v = .lit (BC.Literal.bit «⊙_bit» τ_int n m) →
      EvalRv D Ω rv v Ω₂
  | binOpBoolBit : ∀ {Ω Ω₁ Ω₂ : Env} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {«⊙_bit» : BC.BitOp} {b b' : Bool},
      rv = .binOp (.bit «⊙_bit») op₀ op₁ →
      EvalOp D Ω op₀ (.lit (.bool b)) Ω₁ →
      EvalOp D Ω₁ op₁ (.lit (.bool b')) Ω₂ →
      v = .lit (BC.Literal.bitBool «⊙_bit» b b') →
      EvalRv D Ω rv v Ω₂
  | binOpShift : ∀ {Ω Ω₁ Ω₂ : Env} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {v : Value} {«⊙_shift» : BC.ShiftOp} {τ_int τ'_int : BC.IntTy}
      {n : BitVec τ_int.width} {m : BitVec τ'_int.width},
      rv = .binOp (.shift «⊙_shift») op₀ op₁ →
      EvalOp D Ω op₀ (.lit (.int τ_int n)) Ω₁ →
      EvalOp D Ω₁ op₁ (.lit (.int τ'_int m)) Ω₂ →
      v = .lit (BC.Literal.shift «⊙_shift» τ_int n τ'_int m) →
      EvalRv D Ω rv v Ω₂
  | intCast : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {op : BC.Operand}
      {v : Value} {τ_int τ'_int : BC.IntTy} {n : BitVec τ'_int.width},
      rv = .cast op τ_int →
      EvalOp D Ω op (.lit (.int τ'_int n)) Ω' →
      v = .lit (BC.Literal.cast τ_int τ'_int n) →
      EvalRv D Ω rv v Ω'
  | boolCast : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {op : BC.Operand}
      {v : Value} {τ_int : BC.IntTy} {b : Bool},
      rv = .cast op τ_int →
      EvalOp D Ω op (.lit (.bool b)) Ω' →
      v = .lit (BC.Literal.castBool τ_int b) →
      EvalRv D Ω rv v Ω'
  | new : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {op : BC.Operand} {v v_c : Value}
      {id_box : BoxId},
      rv = .new op → EvalOp D Ω op v_c Ω' →
      id_box ∉ Ω'.boxSet ∪ v_c.boxSet → v = .box id_box v_c →
      EvalRv D Ω rv v Ω'
  | fnPtr : ∀ {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value} {f : String}
      {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Value},
      rv = .fnPtr f n κs τs →
      D.HasFunDecl f f_d →
      κs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      v = .fnPtr f τs →
      Ω' = Ω →
      EvalRv D Ω rv v Ω'

/-- `𝒟, Ω ⊢ rv ⇓ abort`: the second conclusion form of rvalue evaluation, which
    gives back `abort`. -/
@[rules_ext EvalRv "Rv" 8, typst "llbcEvalAbort" [true, true, true] false]
inductive EvalRvAbort (D : BC.DeclCtx) : Env → BC.Rvalue → Prop where
  | binOpAbort : ∀ {Ω Ω₁ Ω₂ : Env} {rv : BC.Rvalue} {op₀ op₁ : BC.Operand}
      {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width},
      rv = .binOp (.arith «⊙_arith») op₀ op₁ →
      EvalOp D Ω op₀ (.lit (.int τ_int n)) Ω₁ →
      EvalOp D Ω₁ op₁ (.lit (.int τ_int m)) Ω₂ →
      BC.Literal.arithAbort «⊙_arith» τ_int n m →
      EvalRvAbort D Ω rv

attribute [docRule "Literal"] Copy.lit
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"] Copy.tuple
attribute [docRule "SharedLoan"] Copy.shrLoan
attribute [docRule "FnPtr"] Copy.fnPtr
attribute [docRule "Adt"] Copy.adt
attribute [docRule "Literal"] Moveable.lit
attribute [docRule "Tuple"] Moveable.tuple
attribute [docRule "Adt"] Moveable.adt
attribute [docRule "MutableBorrow"] Moveable.mutBorrow
attribute [docRule "CyclicMutableBorrow"] Moveable.cyclicMutBorrow
attribute [docRule "ReservedBorrow"] Moveable.resBorrow
attribute [docRule "CyclicReservedBorrow"] Moveable.cyclicResBorrow
attribute [docRule "SharedBorrow"] Moveable.shrBorrow
attribute [docRule "Box"] Moveable.box
attribute [docRule "Bottom"] Moveable.bot
attribute [docRule "SharedLoan"] Moveable.shrLoan
attribute [docRule "CyclicMutableLoan"] Moveable.cyclicMutLoan
attribute [docRule "FnPtr"] Moveable.fnPtr
attribute [docRule "Eval"] EvalOps.eval
attribute [docRule "Move"] EvalOp.move
attribute [docRule "Copy"] EvalOp.copy
attribute [docRule "Literal"] EvalOp.lit
attribute [docRule "Tuple"] EvalOp.tuple
attribute [docRule "Cons"] EvalOp.cons
attribute [docRule "Op"] EvalRv.op
attribute [docRule "MutableBorrow"] EvalRv.mutBorrow
attribute [docRule "ReservedBorrow"] EvalRv.resBorrow
attribute [docRule "SharedBorrow-Fresh"] EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"] EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"] EvalRv.shrBorrowLoan
attribute [docRule "BoolNot"] EvalRv.boolNot
attribute [docRule "BinOp-Arith"] EvalRv.binOpArith
attribute [docRule "BinOp-Cmp"] EvalRv.binOpCmp
attribute [docRule "BinOp-BoolCmp"] EvalRv.binOpBoolCmp
attribute [docRule "IntNot"] EvalRv.intNot
attribute [docRule "IntNeg"] EvalRv.intNeg
attribute [docRule "BinOp-Bit"] EvalRv.binOpBit
attribute [docRule "BinOp-BoolBit"] EvalRv.binOpBoolBit
attribute [docRule "BinOp-Shift"] EvalRv.binOpShift
attribute [docRule "IntCast"] EvalRv.intCast
attribute [docRule "BoolCast"] EvalRv.boolCast
attribute [docRule "New"] EvalRv.new
attribute [docRule "FnPtr"] EvalRv.fnPtr
attribute [docRule "BinOp-Abort"] EvalRvAbort.binOpAbort

end BorrowCheck.LLBC

end
