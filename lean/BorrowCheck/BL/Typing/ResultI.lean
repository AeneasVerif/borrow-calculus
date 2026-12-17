module

public import BorrowCheck.BL.Typing.AdequacyEntryI
public import BorrowCheck.PL.Proofs.Bridge

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L7: the results, on BC's own judgement `D.BorrowChecks`; `bc_program_closed` is PL's big-step form by the bridge
    `evalProgram_of_safe`. -/

namespace BorrowCheck.BL.AdequacyI

open BorrowCheck.BC BorrowCheck.BL.RulesI

/-- BC IS SOUND ON ITS OWN JUDGEMENT: a program that borrow-checks by BC's rules, started at `f(u32) -> u32`, never
    gets stuck, and if it stops it has returned with a `u32` in its output variable. -/
theorem bc_sound_closed (D : DeclCtx) :
    D.BorrowChecks →
    ∀ {f : String} {v : UInt32} {S_e : PL.State} {b : Block}, PL.ProgramInit D f v S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  fun hB _ _ _ _ hinit => bc_sound (GF := bcGF) (D := D) hB.1 hB hinit

/-- `bc_sound_closed` from a general entry: no lifetime or type parameter, literal inputs. -/
theorem bc_sound_entry_closed (D : DeclCtx) :
    D.BorrowChecks →
    ∀ {f : String} {vs : List BC.Literal.Val} {S_e : PL.State} {b : Block}, ProgramInitG D f vs S_e b →
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') → res = .return :=
  fun hB _ _ _ _ hinit => bc_sound_entry (GF := bcGF) (D := D) hB.1 hB hinit

/-- PL's big-step form on BC's judgement. -/
theorem bc_program_closed (D : DeclCtx) :
    D.BorrowChecks →
    ∀ {f : String} {v : UInt32} {S_e : PL.State} {b : Block}, PL.ProgramInit D f v S_e b →
    ∀ n : Nat, ∃ o_p, PL.EvalProgram D n f v o_p :=
  fun hB _ _ _ _ hinit n =>
    let h := bc_sound_closed D hB hinit
    PL.evalProgram_of_safe hinit h.1 h.2 n

/-- The old proof's top-level theorem (`Sim/Program.lean`, branch `main`), statement verbatim; `hD` is redundant
    (`D.BorrowChecks` contains `D.WellFormed`). -/
theorem program_eval {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (v_u32 : UInt32) (n : Nat) :
    ∃ o_p, PL.EvalProgram D n f v_u32 o_p := by
  have _ := hD
  obtain ⟨S_e, hal⟩ := PL.Logic.AllocFrame.exists ⟨∅, []⟩
    ((BC.outVar, PL.Value.bot (.lit (.int .u32))) ::
      (x_input, .lit (.int .u32 v_u32.toBitVec)) ::
      f_d.locals.map (fun p => (p.1, .bot p.2))).reverse
  exact bc_program_closed D hbchk (PL.ProgramInit.init hf hlft hty hin hout rfl rfl hal rfl) n

end BorrowCheck.BL.AdequacyI
