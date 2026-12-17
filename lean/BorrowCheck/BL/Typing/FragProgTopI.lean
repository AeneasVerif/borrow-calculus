import BorrowCheck.BL.Typing.FragProgI
import BorrowCheck.BL.Typing.AdequacyProgI
import BorrowCheck.BL.Typing.FragOfBCI

set_option linter.concreteInstances false

namespace BorrowCheck.BL.FragProg

open BorrowCheck.BC

/-- `P1` in PL's own big-step form, on every input and at every fuel. -/
theorem p1_program (v : UInt32) : ∀ n, ∃ o_p, PL.EvalProgram P1.decls n "main" v o_p :=
  AdequacyI.bc_program_frag_closed P1.decls (@p1_frag (Adts.ofDeclsNom P1.decls)) (p1_init (p1_alloc v))

/-- `P2` through BC's own judgement: its `D.BorrowChecks` from the fragment proof, then `bc_sound_closed`. -/
theorem p2_bc {v : UInt32} {S_e : PL.State}
    (h : PL.AllocFrame ⟨∅, []⟩ [(outVar, PL.Value.bot (.lit (.int .u32))), ("x", .lit (.int .u32 v.toBitVec)),
      ("p", .bot (.mutBorrow (some (.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32))))].reverse S_e) :
    PL.Safe P2.decls (PL.Cfg.init P2.Fn.main.body, S_e) ∧
      ∀ r S', PL.Steps P2.decls (PL.Cfg.init P2.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return ∧ ∃ v' : UInt32, PL.EvalOp P2.decls S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  AdequacyI.bc_sound_closed P2.decls (@p2_frag (Adts.ofDeclsNom P2.decls)).toBC (p2_init h)

end BorrowCheck.BL.FragProg
