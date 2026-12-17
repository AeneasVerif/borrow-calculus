import BorrowCheck.Examples.Sec01_18_Loops.Ex33_LoopListNth.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Typing.AdequacyGenI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_18_Loops.Ex33_LoopListNth


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- loop, with the invariant (1) of the document, the direction of the
  -- constraint corrected: 'd ≤ 'a; l ↦ &'d mut List<T>, hd, tl ↦ ⊥.
  -- From the entry, 'd is created and l : &'a mut List<T> becomes
  -- &'d mut List<T> (Subtype-MutableBorrow, 'd ≤ 'a)
  bcf_loop with 'd where 'd <= 'a { l : &'d mut List<T> }
  -- match *l: Nil aborts; in the Cons branch *l holds the constructor Cons
  bcf_step
  -- hd = &mut (*l).0 and tl = &mut (*l).1, with loan and borrow lifetimes 'b and
  -- 'c: l holds &'d mut (List<T> | Cons(⌊'b mut T⌋, ⌊'c mut List<T>⌋))
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'c
  bcf_step with 'c 'c
  -- c = i == 0; if c: one goal per branch
  bcf_step
  bcf_step
  · -- @out = move hd; break
    bcf_step
    bcf_step
    -- after the loop, before the return: end 'c (tl becomes ⊥, its loan in l
    -- is dead); dropping l requires 'b ≤ 'd, and the output &'b mut T ≤ &'a mut T
    -- requires 'a ≤ 'b: 'b and 'd are fused with 'a
    bcf_end 'c
    bcf_clean
    bcf_constraint 'b 'd
    bcf_constraint 'a 'b
    bcf_collapse 'b 'a
    bcf_collapse 'd 'a
    bcf_run
  · -- i = i - 1
    bcf_step
    -- l = move tl: overwriting l requires the loans of 'b and 'c to be dead when
    -- 'd ends, that is 'b ≤ 'd and 'c ≤ 'd; l now holds &'c mut List<T>
    bcf_constraint 'b 'd
    bcf_constraint 'c 'd
    bcf_step
    -- back to the invariant before the continue: end 'b (hd becomes ⊥), and
    -- unify 'c with 'd (we add 'd ≤ 'c, and fuse 'c with 'd), so that
    -- l holds &'d mut List<T> again, with 'd ≤ 'a
    bcf_end 'b
    bcf_clean
    bcf_constraint 'd 'c
    bcf_collapse 'c 'd
    bcf_step


/-- Every function of the crate meets its contract (`fnSpecI`): `bc_contracts_frag`. -/
theorem contract :
    letI : BorrowCheck.BL.Adts := BorrowCheck.BL.Adts.ofDeclsNom decls
    haveI : BorrowCheck.BL.FromBC.AdtsDecls decls := BorrowCheck.BL.FromBC.AdtsDecls.ofDeclsNom decls
    ∀ [BorrowCheck.PL.Logic.PLHeapGS BorrowCheck.BL.AdequacyI.bcGF] [BorrowCheck.PL.Logic.WpGS BorrowCheck.BL.AdequacyI.bcGF]
      [BorrowCheck.BL.PLDecls decls] (R : BorrowCheck.BL.RulesI.Registry BorrowCheck.BL.AdequacyI.bcGF decls),
      ⊢ BorrowCheck.BL.RulesI.ContractsR R wellFormed' :=
  fun R => BorrowCheck.BL.AdequacyI.bc_contracts_frag decls frag_borrowChecks' R wellFormed'

end BorrowCheck.Examples.Sec01_18_Loops.Ex33_LoopListNth
