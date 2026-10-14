module

public import BorrowCheck.LLBC.EvalRvalue
public import BorrowCheck.LLBC.Subtyping
public import BorrowCheck.LLBC.Reorganization
public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Substitution

@[expose] public section

namespace BorrowCheck.LLBC

inductive Outcome where
  | abort : Outcome
  | outOfFuel : Outcome
  | state : BC.Result → Env → Outcome
  deriving Inhabited

@[typst "oisunit" [true] false]
def Outcome.isUnit (o : Outcome) : Prop :=
  ∃ Ω, o = .state .unit Ω

@[typst "olift" [true] false]
def Outcome.lift : Outcome → Option Outcome
  | .abort => some .abort
  | .outOfFuel => some .outOfFuel
  | .state .unit _ => none
  | .state .«return» Ω => some (.state .«return» Ω)
  | .state (.break 0) Ω => some (.state .unit Ω)
  | .state (.break (n + 1)) Ω => some (.state (.break n) Ω)
  | .state (.continue 0) _ => none
  | .state (.continue (n + 1)) Ω => some (.state (.continue n) Ω)

/-- The finite substitution of supplied arguments for signature parameters.
    Names outside the signature are unchanged. -/
@[typst "llbcCallSubst" [true, true, true] false]
def FunDecl.callSubst (f_d : BC.FunDecl) (αs : List BC.Lifetime)
    (τs : List BC.Value) : BC.Subst :=
  BC.Subst.ofParams f_d.lifetimes f_d.typeVars αs τs

/-- Initial callee bindings, in reverse declaration order. Call-Init supplies
    the argument-count premise, so the zip includes every declared input. -/
@[typst "denvcall" [true, true, true] false]
def FunDecl.envCall (f_d : BC.FunDecl) (σ : BC.Subst) (vs : List Value) : Env :=
  ⟨(f_d.locals.map
      (fun p => EnvElem.binding (.named p.1) (.bot (p.2.subst σ)))).reverse ++
    ((f_d.inputs.zip vs).map
      (fun p => EnvElem.binding (.named p.1.1) p.2)).reverse ++
    [EnvElem.binding (.named BC.outVar) (.bot (f_d.output.subst σ))]⟩

/-- The erased lifetime argument `'_` passed to `Call-Init` when calling a
    function pointer. The reference allows "any lifetime" for an erased
    lifetime; `Call-Init` takes concrete lifetimes, so we pick a fixed one.
    It renders as `'_`, like the layout lifetime `LLBC.erasedLifetime`, and is
    duplicated in PL as `PL.erasedLifetimeArg`. -/
@[typst "lerased"]
def erasedLifetimeArg : BC.Lifetime := ⟨"'_"⟩

/-- `erased-args(f_d)`: one erased lifetime per lifetime parameter of `f_d`. -/
@[typst "erased-args" [true] false]
def FunDecl.erasedArgs (f_d : BC.FunDecl) : List BC.Lifetime :=
  List.replicate f_d.lifetimes.length erasedLifetimeArg

@[rules "LLBC call initialization", "Call",
  typst "llbcCallInit" [true, true, true, true, true, true, true, true] false]
inductive CallInit (D : BC.DeclCtx) :
    Env → String → List BC.Lifetime → List BC.Value → List BC.Operand →
      BC.Block → Env → Prop where
  | init : ∀ {Ω Ω_m Ω_e : Env} {f : String} {f_d : BC.FunDecl}
      {αs : List BC.Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
      {vs vs' : List Value} {σ : BC.Subst} {b : BC.Block},
      D.HasFunDecl f f_d →
      αs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      EvalOps D Ω ops vs Ω_m →
      Subtype Ω_m.loanSet (.tuple vs) (.tuple vs') →
      (hinputs : vs'.length = f_d.inputs.length) →
      σ = FunDecl.callSubst f_d αs τs →
      (∀ k (hk : k < vs'.length),
        vs'[k].Compatible D (f_d.inputs[k].2.subst σ)) →
      Ω_e = (FunDecl.envCall f_d σ vs').pushCallFrame Ω_m →
      b = BC.Block.subst σ f_d.body →
      CallInit D Ω f αs τs ops b Ω_e

mutual

@[rules "LLBC statement evaluation rules", "Eval",
  typst "llbcEvalStmt" [true, true, true, true, true] false]
inductive EvalStmt (D : BC.DeclCtx) : Env → Nat → BC.Statement → Outcome → Prop where
  | abort : ∀ {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome},
      s = .abort → o = .abort → EvalStmt D Ω n s o
  | nop : ∀ {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome},
      s = .nop → o = .state .unit Ω → EvalStmt D Ω n s o
  | «return» : ∀ {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome},
      s = .return → o = .state .«return» Ω → EvalStmt D Ω n s o
  | «break» : ∀ {Ω : Env} {n m : Nat} {s : BC.Statement} {o : Outcome},
      s = .break m → o = .state (.break m) Ω → EvalStmt D Ω n s o
  | «continue» : ∀ {Ω : Env} {n m : Nat} {s : BC.Statement} {o : Outcome},
      s = .continue m → o = .state (.continue m) Ω → EvalStmt D Ω n s o
  | assign : ∀ {Ω Ω₁ Ω₂ Ω' : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {rv : BC.Rvalue} {v_rv v_dest : Value} {π : Path},
      s = .assign p rv →
      EvalRv D Ω rv v_rv Ω₁ →
      Place Ω₁ p .mut v_dest π →
      Overwritable (Env.consAnon v_rv Ω₁) v_dest →
      ValuesCompatible D v_rv v_dest →
      EnvWrite Ω₁ π v_rv Ω₂ →
      Ω' = Ω₂.pushAnon v_dest →
      o = .state .unit Ω' →
      EvalStmt D Ω n s o
  | free : ∀ {Ω Ω₁ Ω' : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {v : Value} {id_box : BoxId} {π : Path} {τ_bot : BC.Value},
      s = .free p →
      Place Ω p .mut (.box id_box v) π →
      Overwritable Ω v →
      (Value.box id_box v).Compatible D τ_bot →
      EnvWrite Ω π (.bot τ_bot) Ω₁ →
      Ω' = Ω₁.pushAnon v →
      o = .state .unit Ω' →
      EvalStmt D Ω n s o
  | switchBranch : ∀ {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {π : Path} {lv : Literal} {b_i : BC.Block}
      {branches : BC.PartialMap Literal BC.Block} {fallback : Option BC.Block},
      s = .switch p branches fallback →
      Place Ω p .immut (.lit lv) π →
      branches[lv]? = some b_i →
      EvalBlock D Ω n b_i o →
      EvalStmt D Ω n s o
  | switchFallback : ∀ {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {π : Path} {lv : Literal} {b_other : BC.Block}
      {branches : BC.PartialMap Literal BC.Block},
      s = .switch p branches (some b_other) →
      Place Ω p .immut (.lit lv) π →
      lv ∉ branches →
      EvalBlock D Ω n b_other o →
      EvalStmt D Ω n s o
  | «match» : ∀ {Ω Ω₁ : Env} {n c : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {T : String} {τs : List BC.Value} {vs : List Value}
      {π : Path} {b_l : BC.Block} {branches : BC.PartialMap Nat BC.Block},
      s = .match p branches →
      Reorg D Ω Ω₁ →
      Place Ω₁ p .immut (.adt T c τs vs) π →
      branches[c]? = some b_l →
      EvalBlock D Ω₁ n b_l o →
      EvalStmt D Ω n s o
  | loopOutOfFuel : ∀ {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
      {b : BC.Block},
      s = .loop b → n = 0 → o = .outOfFuel → EvalStmt D Ω n s o
  | loopContinue : ∀ {Ω Ω' : Env} {n n' : Nat} {s : BC.Statement} {o : Outcome}
      {b : BC.Block},
      s = .loop b → n = n' + 1 →
      EvalBlock D Ω n' b (.state (.continue 0) Ω') →
      EvalStmt D Ω' n' s o →
      EvalStmt D Ω n s o
  | loopExit : ∀ {Ω : Env} {n n' : Nat} {s : BC.Statement} {o o' : Outcome}
      {b : BC.Block},
      s = .loop b → n = n' + 1 →
      EvalBlock D Ω n' b o → o.lift = some o' →
      EvalStmt D Ω n s o'
  | callOutOfFuel : ∀ {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {f : String} {αs : List BC.Lifetime} {τs : List BC.Value}
      {ops : List BC.Operand},
      s = .call p f αs τs ops → n = 0 → o = .outOfFuel →
      EvalStmt D Ω n s o
  | callBodyReturn : ∀ {Ω Ω_e Ω₁ Ω₂ Ω₃ Ω₄ Ω' : Env} {n n' : Nat}
      {s : BC.Statement} {o : Outcome} {p : BC.Place} {f : String}
      {αs : List BC.Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
      {b : BC.Block} {v_out v_dest : Value} {π : Path},
      s = .call p f αs τs ops → n = n' + 1 →
      CallInit D Ω f αs τs ops b Ω_e →
      EvalBlock D Ω_e n' b (.state .«return» Ω₁) →
      (∀ bv ∈ Ω₁.curFrame.bindings, Overwritable Ω₁ bv.2) →
      EvalOp D Ω₁ (.move BC.outPlace) v_out Ω₂ →
      Ω₃ = Ω₂.popFrame →
      Place Ω₃ p .mut v_dest π →
      Overwritable (Env.consAnon v_out Ω₃) v_dest →
      ValuesCompatible D v_out v_dest →
      EnvWrite Ω₃ π v_out Ω₄ →
      Ω' = Ω₄.pushAnon v_dest →
      o = .state .unit Ω' →
      EvalStmt D Ω n s o
  | callBodyStop : ∀ {Ω Ω_e : Env} {n n' : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {f : String} {αs : List BC.Lifetime} {τs : List BC.Value}
      {ops : List BC.Operand} {b : BC.Block},
      s = .call p f αs τs ops → n = n' + 1 →
      CallInit D Ω f αs τs ops b Ω_e →
      EvalBlock D Ω_e n' b o →
      (o = .abort ∨ o = .outOfFuel) →
      EvalStmt D Ω n s o
  | callPtrOutOfFuel : ∀ {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
      {p : BC.Place} {op : BC.Operand} {ops : List BC.Operand} {αs : List (Option BC.Lifetime)},
      s = .callPtr p op αs ops → n = 0 → o = .outOfFuel →
      EvalStmt D Ω n s o
  | callPtrBodyReturn : ∀ {Ω Ω'₀ Ω₀ Ω_e Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ Ω' : Env} {n n' : Nat}
      {s : BC.Statement} {o : Outcome} {p : BC.Place} {op : BC.Operand}
      {ops : List BC.Operand} {αs : List (Option BC.Lifetime)} {f : String} {f_d : BC.FunDecl}
      {τs : List BC.Value} {b : BC.Block} {v_out v_dest : Value} {π : Path},
      s = .callPtr p op αs ops → n = n' + 1 →
      Reorg D Ω Ω'₀ →
      EvalOp D Ω'₀ op (.fnPtr f τs) Ω₀ →
      D.HasFunDecl f f_d →
      CallInit D Ω₀ f (FunDecl.erasedArgs f_d) τs ops b Ω_e →
      EvalBlock D Ω_e n' b (.state .«return» Ω₁) →
      (∀ bv ∈ Ω₁.curFrame.bindings, Overwritable Ω₁ bv.2) →
      EvalOp D Ω₁ (.move BC.outPlace) v_out Ω₂ →
      Ω₃ = Ω₂.popFrame →
      Place Ω₃ p .mut v_dest π →
      Overwritable (Env.consAnon v_out Ω₃) v_dest →
      ValuesCompatible D v_out v_dest →
      EnvWrite Ω₃ π v_out Ω₄ →
      Ω₅ = Ω₄.pushAnon v_dest →
      Reorg D Ω₅ Ω' →
      o = .state .unit Ω' →
      EvalStmt D Ω n s o
  | callPtrBodyStop : ∀ {Ω Ω'₀ Ω₀ Ω_e : Env} {n n' : Nat} {s : BC.Statement}
      {o : Outcome} {p : BC.Place} {op : BC.Operand} {ops : List BC.Operand} {αs : List (Option BC.Lifetime)}
      {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {b : BC.Block},
      s = .callPtr p op αs ops → n = n' + 1 →
      Reorg D Ω Ω'₀ →
      EvalOp D Ω'₀ op (.fnPtr f τs) Ω₀ →
      D.HasFunDecl f f_d →
      CallInit D Ω₀ f (FunDecl.erasedArgs f_d) τs ops b Ω_e →
      EvalBlock D Ω_e n' b o →
      (o = .abort ∨ o = .outOfFuel) →
      EvalStmt D Ω n s o

@[rules "LLBC block evaluation rules", "Eval",
  typst "llbcEvalStmt" [true, true, true, true, true] false]
inductive EvalBlock (D : BC.DeclCtx) : Env → Nat → BC.Block → Outcome → Prop where
  | empty : ∀ {Ω Ω' : Env} {n : Nat} {b : BC.Block} {o : Outcome},
      b = [] → Reorg D Ω Ω' → o = .state .unit Ω' →
      EvalBlock D Ω n b o
  | seqContinue : ∀ {Ω Ω₁ Ω₂ : Env} {n : Nat} {b b' : BC.Block}
      {s : BC.Statement} {o : Outcome},
      b = s :: b' →
      Reorg D Ω Ω₁ →
      EvalStmt D Ω₁ n s (.state .unit Ω₂) →
      EvalBlock D Ω₂ n b' o →
      EvalBlock D Ω n b o
  | seqExit : ∀ {Ω Ω₁ : Env} {n : Nat} {b b' : BC.Block}
      {s : BC.Statement} {o : Outcome},
      b = s :: b' →
      Reorg D Ω Ω₁ →
      EvalStmt D Ω₁ n s o →
      ¬ o.isUnit →
      EvalBlock D Ω n b o

end

attribute [typst "oabort"] Outcome.abort
attribute [typst "ooutoffuel"] Outcome.outOfFuel
attribute [typst "llbcState" [true, true] false] Outcome.state
attribute [docRule "Init"] CallInit.init
attribute [docRule "Abort"] EvalStmt.abort
attribute [docRule "Nop"] EvalStmt.nop
attribute [docRule "Return"] EvalStmt.return
attribute [docRule "Break"] EvalStmt.break
attribute [docRule "Continue"] EvalStmt.continue
attribute [docRule "Assign"] EvalStmt.assign
attribute [docRule "Free"] EvalStmt.free
attribute [docRule "Switch-Branch"] EvalStmt.switchBranch
attribute [docRule "Switch-Fallback"] EvalStmt.switchFallback
attribute [docRule "Match"] EvalStmt.match
attribute [docRule "Loop-OutOfFuel"] EvalStmt.loopOutOfFuel
attribute [docRule "Loop-Continue"] EvalStmt.loopContinue
attribute [docRule "Loop-Exit"] EvalStmt.loopExit
attribute [docRule "Call-OutOfFuel"] EvalStmt.callOutOfFuel
attribute [docRule "Call-Body-Return"] EvalStmt.callBodyReturn
attribute [docRule "Call-Body-Stop"] EvalStmt.callBodyStop
attribute [docRule "CallPtr-OutOfFuel"] EvalStmt.callPtrOutOfFuel
attribute [docRule "CallPtr-Body-Return"] EvalStmt.callPtrBodyReturn
attribute [docRule "CallPtr-Body-Stop"] EvalStmt.callPtrBodyStop
attribute [docRule "Block-Empty"] EvalBlock.empty
attribute [docRule "Block-Seq-Continue"] EvalBlock.seqContinue
attribute [docRule "Block-Seq-Exit"] EvalBlock.seqExit

end BorrowCheck.LLBC

end
