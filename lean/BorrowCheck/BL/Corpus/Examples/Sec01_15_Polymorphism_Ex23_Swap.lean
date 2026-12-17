import BorrowCheck.Examples.Sec01_15_Polymorphism.Ex23_Swap.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Typing.AdequacyGenI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_15_Polymorphism.Ex23_Swap


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- tmp = move *x; *x = move *y; *y = move tmp: T is moveable, and both borrows
  -- hold a T again at the end
  bcf_step
  bcf_step
  bcf_step
  bcf_run


/-- Every function of the crate meets its contract (`fnSpecI`): `bc_contracts_frag`. -/
theorem contract :
    letI : BorrowCheck.BL.Adts := BorrowCheck.BL.Adts.ofDeclsNom decls
    haveI : BorrowCheck.BL.FromBC.AdtsDecls decls := BorrowCheck.BL.FromBC.AdtsDecls.ofDeclsNom decls
    ∀ [BorrowCheck.PL.Logic.PLHeapGS BorrowCheck.BL.AdequacyI.bcGF] [BorrowCheck.PL.Logic.WpGS BorrowCheck.BL.AdequacyI.bcGF]
      [BorrowCheck.BL.PLDecls decls] (R : BorrowCheck.BL.RulesI.Registry BorrowCheck.BL.AdequacyI.bcGF decls),
      ⊢ BorrowCheck.BL.RulesI.ContractsR R wellFormed' :=
  fun R => BorrowCheck.BL.AdequacyI.bc_contracts_frag decls frag_borrowChecks' R wellFormed'

end BorrowCheck.Examples.Sec01_15_Polymorphism.Ex23_Swap
