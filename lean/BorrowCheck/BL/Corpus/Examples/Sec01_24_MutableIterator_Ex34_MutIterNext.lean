import BorrowCheck.Examples.Sec01_24_MutableIterator.Ex34_MutIterNext.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Typing.AdequacyGenI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_24_MutableIterator.Ex34_MutIterNext


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- match **it: one goal per constructor, in which **it holds that constructor
  bcf_step
  · -- Nil: @out = None; it is dropped at the return
    bcf_run
  · -- Cons: hd = &mut (**it).0 and tl = &mut *(**it).1, with loan and borrow
    -- lifetimes 'b1 and 'b2: it holds
    -- &'a mut (&'b mut List<T> | &'b mut (List<T> | Cons(⌊'b1 mut T⌋, Box<⌊'b2 mut List<T>⌋>)))
    bcf_fresh 'b1
    bcf_step with 'b1 'b1
    bcf_fresh 'b2
    bcf_step with 'b2 'b2
    -- *it = move tl: the overwritten value is forgettable if the loans of 'b1
    -- and 'b2 are dead when 'b ends, that is 'b1 ≤ 'b and 'b2 ≤ 'b
    bcf_constraint 'b1 'b
    bcf_constraint 'b2 'b
    bcf_step
    -- @out = Some(move hd); end of the branch
    bcf_step
    bcf_step
    -- dropping it requires &'b2 mut List<T> ≤ &'b mut List<T>, that is 'b ≤ 'b2,
    -- and the output Some(&'b1 mut T) ≤ Option<&'b mut T> requires 'b ≤ 'b1: then
    -- 'b1 = 'b = 'b2, and Reorg-CollapseLifetimes replaces 'b1 and 'b2 by 'b
    bcf_constraint 'b 'b2
    bcf_constraint 'b 'b1
    bcf_collapse 'b1 'b
    bcf_collapse 'b2 'b
    bcf_run


/-- Every function of the crate meets its contract (`fnSpecI`): `bc_contracts_frag`. -/
theorem contract :
    letI : BorrowCheck.BL.Adts := BorrowCheck.BL.Adts.ofDeclsNom decls
    haveI : BorrowCheck.BL.FromBC.AdtsDecls decls := BorrowCheck.BL.FromBC.AdtsDecls.ofDeclsNom decls
    ∀ [BorrowCheck.PL.Logic.PLHeapGS BorrowCheck.BL.AdequacyI.bcGF] [BorrowCheck.PL.Logic.WpGS BorrowCheck.BL.AdequacyI.bcGF]
      [BorrowCheck.BL.PLDecls decls] (R : BorrowCheck.BL.RulesI.Registry BorrowCheck.BL.AdequacyI.bcGF decls),
      ⊢ BorrowCheck.BL.RulesI.ContractsR R wellFormed' :=
  fun R => BorrowCheck.BL.AdequacyI.bc_contracts_frag decls frag_borrowChecks' R wellFormed'

end BorrowCheck.Examples.Sec01_24_MutableIterator.Ex34_MutIterNext
