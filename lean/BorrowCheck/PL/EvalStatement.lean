module

public import BorrowCheck.PL.Frame
public import BorrowCheck.BC.EvalStatement

@[expose] public section

namespace BorrowCheck.PL

inductive Outcome where
  | outOfFuel : Outcome
  | abort : Outcome
  | state : BC.Result → State → Outcome
  deriving Inhabited

@[typst "oisunit" [true] false]
def Outcome.isUnit (o : Outcome) : Prop :=
  ∃ S, o = .state .unit S

@[typst "olift" [true] false]
def Outcome.lift : Outcome → Option Outcome
  | .abort => some .abort
  | .outOfFuel => some .outOfFuel
  | .state .unit _ => none
  | .state .«return» S => some (.state .«return» S)
  | .state (.break 0) S => some (.state .unit S)
  | .state (.break (m + 1)) S => some (.state (.break m) S)
  | .state (.continue 0) _ => none
  | .state (.continue (m + 1)) S => some (.state (.continue m) S)

mutual

@[rules "PL statement evaluation rules", "Eval",
  typst "plEvalStmt" [true, true, true, true, true] false]
inductive EvalStmt (D : BC.DeclCtx) : State → Nat → BC.Statement → Outcome → Prop where
  /-- Eval-Abort -/
  | abort : ∀ {S : State} {n : Nat} {s : BC.Statement} {o : Outcome},
      s = .abort → o = .abort → EvalStmt D S n s o
  /-- Eval-Return -/
  | «return» : ∀ {S : State} {n : Nat} {s : BC.Statement} {o : Outcome},
      s = .return → o = .state .«return» S → EvalStmt D S n s o
  /-- Eval-Break -/
  | «break» : ∀ {S : State} {n m : Nat} {s : BC.Statement} {o : Outcome},
      s = .break m → o = .state (.break m) S → EvalStmt D S n s o
  /-- Eval-Continue -/
  | «continue» : ∀ {S : State} {n m : Nat} {s : BC.Statement} {o : Outcome},
      s = .continue m → o = .state (.continue m) S → EvalStmt D S n s o
  /-- Eval-Assign -/
  | assign : ∀ {S S₁ S₂ : State} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {rv : BC.Rvalue} {v_rv v_dest : Value} {π : Path},
      s = .assign p rv →
      EvalRv D S rv v_rv S₁ →
      Place D S₁ p v_dest π →
      ValuesCompatible D v_rv v_dest →
      StateWrite D S₁ π v_rv S₂ →
      o = .state .unit S₂ → EvalStmt D S n s o
  /-- Eval-Assign-Abort -/
  | assignAbort : ∀ {S : State} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {rv : BC.Rvalue},
      s = .assign p rv →
      EvalRvAbort D S rv →
      o = .abort → EvalStmt D S n s o
  /-- Eval-Free -/
  | free : ∀ {S S' : State} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {id_block : BlockId} {τ : BC.Ty} {π : Path} {v : Value},
      s = .free p →
      Place D S p (.ptr ⟨id_block, []⟩ τ) π →
      S.heap.lookup id_block = some (.value v) →
      (∀ x, EnvElem.binding x id_block ∉ S.env) →
      S' = ⟨S.heap.update id_block .freed, S.env⟩ →
      o = .state .unit S' → EvalStmt D S n s o
  /-- Eval-Nop -/
  | nop : ∀ {S : State} {n : Nat} {s : BC.Statement} {o : Outcome},
      s = .nop → o = .state .unit S → EvalStmt D S n s o
  /-- Eval-Switch-Branch -/
  | switchBranch : ∀ {S : State} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {π : Path} {lv : Literal} {b_i : BC.Block}
      {branches : BC.PartialMap Literal BC.Block} {fallback : Option BC.Block},
      s = .switch p branches fallback →
      Place D S p (.lit lv) π →
      branches[lv]? = some b_i →
      EvalBlock D S n b_i o → EvalStmt D S n s o
  /-- Eval-Switch-Fallback -/
  | switchFallback : ∀ {S : State} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {π : Path} {lv : Literal} {b_other : BC.Block}
      {branches : BC.PartialMap Literal BC.Block},
      s = .switch p branches (some b_other) →
      Place D S p (.lit lv) π →
      lv ∉ branches →
      EvalBlock D S n b_other o → EvalStmt D S n s o
  /-- Eval-Match -/
  | «match» : ∀ {S : State} {n c : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {T : String} {τs : List BC.Ty} {vs : List Value}
      {π : Path} {b_l : BC.Block} {branches : BC.PartialMap Nat BC.Block},
      s = .match p branches →
      Place D S p (.adt T c τs vs) π →
      branches[c]? = some b_l →
      EvalBlock D S n b_l o → EvalStmt D S n s o
  /-- Eval-Loop-OutOfFuel -/
  | loopOutOfFuel : ∀ {S : State} {n : Nat} {s : BC.Statement} {o : Outcome}
      {b : BC.Block},
      s = .loop b → n = 0 → o = .outOfFuel → EvalStmt D S n s o
  /-- Eval-Loop-Exit -/
  | loopExit : ∀ {S : State} {n n' : Nat} {s : BC.Statement} {o o' : Outcome}
      {b : BC.Block},
      s = .loop b → n = n' + 1 →
      EvalBlock D S n' b o → o.lift = some o' →
      EvalStmt D S n s o'
  /-- Eval-Loop-Continue -/
  | loopContinue : ∀ {S S' : State} {n n' : Nat} {s : BC.Statement} {o : Outcome}
      {b : BC.Block},
      s = .loop b → n = n' + 1 →
      EvalBlock D S n' b (.state (.continue 0) S') →
      EvalStmt D S' n' s o → EvalStmt D S n s o
  /-- Eval-Call-OutOfFuel -/
  | callOutOfFuel : ∀ {S : State} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {f : String} {αs : List BC.Lifetime} {τs : List BC.Ty}
      {ops : List BC.Operand},
      s = .call p f αs τs ops → n = 0 → o = .outOfFuel →
      EvalStmt D S n s o
  /-- Eval-Call-Body-Return -/
  | callBodyReturn : ∀ {S S_e S₁ S₂ S₃ : State} {n n' : Nat}
      {s : BC.Statement} {o : Outcome} {p : BC.Place} {f : String}
      {αs : List BC.Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
      {b : BC.Block} {v_out v_dest : Value} {π : Path},
      s = .call p f αs τs ops → n = n' + 1 →
      CallInit D S f αs τs ops S_e b →
      EvalBlock D S_e n' b (.state .«return» S₁) →
      EvalOp D S₁ (.move BC.outPlace) v_out →
      PopFrame S₁ S₂ → Place D S₂ p v_dest π →
      ValuesCompatible D v_out v_dest →
      StateWrite D S₂ π v_out S₃ →
      o = .state .unit S₃ → EvalStmt D S n s o
  /-- Eval-Call-Body-Stop -/
  | callBodyStop : ∀ {S S_e : State} {n n' : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {f : String} {αs : List BC.Lifetime} {τs : List BC.Ty}
      {ops : List BC.Operand} {b : BC.Block},
      s = .call p f αs τs ops → n = n' + 1 →
      CallInit D S f αs τs ops S_e b →
      EvalBlock D S_e n' b o → o ∈ ({.abort, .outOfFuel} : Set Outcome) →
      EvalStmt D S n s o
  /-- Eval-CallPtr-OutOfFuel -/
  | callPtrOutOfFuel : ∀ {S : State} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {op : BC.Operand} {ops : List BC.Operand} {αs : List BC.Lifetime},
      s = .callPtr p op αs ops → n = 0 → o = .outOfFuel →
      EvalStmt D S n s o
  /-- Eval-CallPtr-Body-Return -/
  | callPtrBodyReturn : ∀ {S S_e S₁ S₂ S₃ : State} {n n' : Nat}
      {s : BC.Statement} {o : Outcome} {p : BC.Place} {op : BC.Operand}
      {ops : List BC.Operand} {αs : List BC.Lifetime} {f : String} {f_d : BC.FunDecl}
      {τs : List BC.Ty} {b : BC.Block} {v_out v_dest : Value} {π : Path},
      s = .callPtr p op αs ops → n = n' + 1 →
      EvalOp D S op (.fnPtr f τs) →
      D.HasFunDecl f f_d →
      CallInit D S f (FunDecl.erasedArgs f_d) τs ops S_e b →
      EvalBlock D S_e n' b (.state .«return» S₁) →
      EvalOp D S₁ (.move BC.outPlace) v_out →
      PopFrame S₁ S₂ → Place D S₂ p v_dest π →
      ValuesCompatible D v_out v_dest →
      StateWrite D S₂ π v_out S₃ →
      o = .state .unit S₃ → EvalStmt D S n s o
  /-- Eval-CallPtr-Body-Stop -/
  | callPtrBodyStop : ∀ {S S_e : State} {n n' : Nat} {s : BC.Statement}
      {o : Outcome} {p : BC.Place} {op : BC.Operand} {ops : List BC.Operand} {αs : List BC.Lifetime}
      {f : String} {f_d : BC.FunDecl} {τs : List BC.Ty} {b : BC.Block},
      s = .callPtr p op αs ops → n = n' + 1 →
      EvalOp D S op (.fnPtr f τs) →
      D.HasFunDecl f f_d →
      CallInit D S f (FunDecl.erasedArgs f_d) τs ops S_e b →
      EvalBlock D S_e n' b o → o ∈ ({.abort, .outOfFuel} : Set Outcome) →
      EvalStmt D S n s o

@[rules "PL block evaluation rules", "Eval",
  typst "plEvalStmt" [true, true, true, true, true] false]
inductive EvalBlock (D : BC.DeclCtx) : State → Nat → BC.Block → Outcome → Prop where
  /-- Eval-Block-Empty -/
  | empty : ∀ {S : State} {n : Nat} {b : BC.Block} {o : Outcome},
      b = [] → o = .state .unit S → EvalBlock D S n b o
  /-- Eval-Block-Seq-Continue -/
  | seqContinue : ∀ {S S₁ : State} {n : Nat} {b b' : BC.Block}
      {s : BC.Statement} {o : Outcome},
      b = s :: b' →
      EvalStmt D S n s (.state .unit S₁) →
      EvalBlock D S₁ n b' o → EvalBlock D S n b o
  /-- Eval-Block-Seq-Exit -/
  | seqExit : ∀ {S : State} {n : Nat} {b b' : BC.Block}
      {s : BC.Statement} {o : Outcome},
      b = s :: b' → EvalStmt D S n s o → ¬ o.isUnit →
      EvalBlock D S n b o

end

attribute [typst "oabort"] Outcome.abort
attribute [typst "ooutoffuel"] Outcome.outOfFuel
attribute [typst "llbcState" [true, true] false] Outcome.state
attribute [docRule "Abort"] EvalStmt.abort
attribute [docRule "Return"] EvalStmt.return
attribute [docRule "Break"] EvalStmt.break
attribute [docRule "Continue"] EvalStmt.continue
attribute [docRule "Assign"] EvalStmt.assign
attribute [docRule "Assign-Abort"] EvalStmt.assignAbort
attribute [docRule "Free"] EvalStmt.free
attribute [docRule "Nop"] EvalStmt.nop
attribute [docRule "Switch-Branch"] EvalStmt.switchBranch
attribute [docRule "Switch-Fallback"] EvalStmt.switchFallback
attribute [docRule "Match"] EvalStmt.match
attribute [docRule "Loop-OutOfFuel"] EvalStmt.loopOutOfFuel
attribute [docRule "Loop-Exit"] EvalStmt.loopExit
attribute [docRule "Loop-Continue"] EvalStmt.loopContinue
attribute [docRule "Call-OutOfFuel"] EvalStmt.callOutOfFuel
attribute [docRule "Call-Body-Return"] EvalStmt.callBodyReturn
attribute [docRule "Call-Body-Stop"] EvalStmt.callBodyStop
attribute [docRule "CallPtr-OutOfFuel"] EvalStmt.callPtrOutOfFuel
attribute [docRule "CallPtr-Body-Return"] EvalStmt.callPtrBodyReturn
attribute [docRule "CallPtr-Body-Stop"] EvalStmt.callPtrBodyStop
attribute [docRule "Block-Empty"] EvalBlock.empty
attribute [docRule "Block-Seq-Continue"] EvalBlock.seqContinue
attribute [docRule "Block-Seq-Exit"] EvalBlock.seqExit

end BorrowCheck.PL

end
