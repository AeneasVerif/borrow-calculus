module

public import BorrowCheck.PL.EvalStatement

@[expose] public section

namespace BorrowCheck.PL

/-! Program evaluation from `doc/PL.typ` (§ Program evaluation). -/

/-- Program outcomes `o_p`. -/
inductive ProgramOutcome where
  | outOfFuel : ProgramOutcome
  | abort : ProgramOutcome
  | value : UInt32 → ProgramOutcome
  deriving Inhabited

/-- Lean-only coercion of the stopping outcomes `abort` and `out_of_fuel` into
    program outcomes, left implicit in the reference. It is only applied to
    stopping outcomes; the `state` case is never used. -/
@[coe, typst "plProgramOutcome" [true] false]
def Outcome.toProgramOutcome : Outcome → ProgramOutcome
  | .abort => .abort
  | .outOfFuel => .outOfFuel
  | .state _ _ => .outOfFuel

/-- Program initialization. The `u32` values `v` are Lean `UInt32`s, injected
    into integer literals `v : u32` by the coercion `UInt32.toBitVec`. -/
@[rules "PL program initialization", "Program",
  typst "plProgramInit" [true, true, true, true, true] false]
inductive ProgramInit (D : BC.DeclCtx) :
    String → UInt32 → State → BC.Block → Prop where
  | init : ∀ {S_e : State} {f : String} {f_d : BC.FunDecl} {v : UInt32}
      {x_input : String} {locals : List (String × BC.Value)}
      {vars : List (String × Value)} {b : BC.Block},
      D.HasFunDecl f f_d →
      f_d.lifetimes = [] → f_d.typeVars = [] →
      f_d.inputs = [(x_input, .lit (.int .u32))] → f_d.output = .lit (.int .u32) →
      f_d.locals = locals →
      vars = (BC.outVar, .bot (.lit (.int .u32))) ::
        (x_input, .lit (.int .u32 v.toBitVec)) ::
        locals.map (fun p => (p.1, .bot p.2)) →
      AllocFrame ⟨∅, []⟩ vars.reverse S_e →
      b = f_d.body →
      ProgramInit D f v S_e b

@[rules "PL program evaluation rules", "Eval",
  typst "plEvalProgram" [true, true, true, true, true] false]
inductive EvalProgram (D : BC.DeclCtx) :
    Nat → String → UInt32 → ProgramOutcome → Prop where
  | «return» : ∀ {S_e S₁ : State} {n : Nat} {f : String}
      {v v' : UInt32} {b : BC.Block} {o_p : ProgramOutcome},
      ProgramInit D f v S_e b →
      EvalBlock D S_e n b (.state .«return» S₁) →
      EvalOp D S₁ (.move BC.outPlace) (.lit (.int .u32 v'.toBitVec)) →
      o_p = .value v' → EvalProgram D n f v o_p
  | stop : ∀ {S_e : State} {n : Nat} {f : String} {v : UInt32}
      {b : BC.Block} {o : Outcome} {o_p : ProgramOutcome},
      ProgramInit D f v S_e b →
      EvalBlock D S_e n b o → (o = .abort ∨ o = .outOfFuel) →
      o_p = o.toProgramOutcome → EvalProgram D n f v o_p

attribute [typst "ooutoffuel"] ProgramOutcome.outOfFuel
attribute [typst "oabort"] ProgramOutcome.abort
attribute [typst "plProgramValue" [true] false] ProgramOutcome.value
attribute [docRule "Init", docKeepEqualities] ProgramInit.init
attribute [docRule "Program-Return"] EvalProgram.return
attribute [docRule "Program-Stop"] EvalProgram.stop

end BorrowCheck.PL

end
