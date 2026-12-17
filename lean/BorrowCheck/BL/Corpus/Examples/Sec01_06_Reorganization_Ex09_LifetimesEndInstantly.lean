import BorrowCheck.Examples.Sec01_06_Reorganization.Ex09_LifetimesEndInstantly.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Typing.AdequacyGenI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_06_Reorganization.Ex09_LifetimesEndInstantly


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- *x = copy y: x holds &'a mut (&'a u32 | &'b u32)
  bcf_step
  -- @out = ()
  bcf_step
  -- return: x is forgettable, as its current value &'b u32 is a subtype of its
  -- promised value &'a u32 under the assumption that 'a is dead (a dead
  -- lifetime is shorter than any lifetime)
  bcf_run


/-- Every function of the crate meets its contract (`fnSpecI`): `bc_contracts_frag`. -/
theorem contract :
    letI : BorrowCheck.BL.Adts := BorrowCheck.BL.Adts.ofDeclsNom decls
    haveI : BorrowCheck.BL.FromBC.AdtsDecls decls := BorrowCheck.BL.FromBC.AdtsDecls.ofDeclsNom decls
    ∀ [BorrowCheck.PL.Logic.PLHeapGS BorrowCheck.BL.AdequacyI.bcGF] [BorrowCheck.PL.Logic.WpGS BorrowCheck.BL.AdequacyI.bcGF]
      [BorrowCheck.BL.PLDecls decls] (R : BorrowCheck.BL.RulesI.Registry BorrowCheck.BL.AdequacyI.bcGF decls),
      ⊢ BorrowCheck.BL.RulesI.ContractsR R wellFormed' :=
  fun R => BorrowCheck.BL.AdequacyI.bc_contracts_frag decls frag_borrowChecks' R wellFormed'

end BorrowCheck.Examples.Sec01_06_Reorganization.Ex09_LifetimesEndInstantly
