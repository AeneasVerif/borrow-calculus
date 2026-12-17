import BorrowCheck.Examples.Sec01_16_Joins.Ex30_JoinAdtLoan.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex30_JoinAdtLoan


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- if b, with the join: 'a live; x ↦ mut_loan 'a Option<u32>,
  -- p ↦ Option<&'a mut u32>
  bcf_join with 'a { x : mut_loan 'a Option<u32>, p : Option<&'a mut u32> }
  · -- x = None; p = None. At the join, 'a is created, None is a subtype of
    -- mut_loan 'a Option<u32> (Subtype-MutableLoan-RightForget: None is forgettable,
    -- and a subtype of Option<u32>), and None of Option<&'a mut u32>
    bcf_step
    bcf_step
    bcf_step
  · -- x = Some(0); r = &mut x.0, with loan and borrow lifetime 'a:
    -- x holds Some(⌊'a mut u32⌋); p = Some(move r). At the join, Some(⌊'a mut u32⌋)
    -- is a subtype of mut_loan 'a Option<u32> (Subtype-MutableLoan-RightForget: when
    -- 'a is dead, the inner loan is dead and Some(u32) is a subtype of
    -- Option<u32>), and Some(&'a mut u32) of Option<&'a mut u32>
    bcf_step
    bcf_fresh 'a
    bcf_step with 'a 'a
    bcf_step
    bcf_step
  · -- after the join, evaluated once: match p (Eval-Match-Adt), with the join:
    -- 'a live; x ↦ mut_loan 'a Option<u32>, p ↦ ⊥(Option<&'a mut u32>)
    bcf_join with 'a { p : ⊥(Option<&'a mut u32>) }
    · -- p holds None: nothing to do; at the join, p is not used anymore and is
      -- forgotten into ⊥(Option<&'a mut u32>) (Subtype-Bot)
      bcf_step
    · -- p holds Some(&'a mut u32): *p.0 = 1; at the join, p is forgotten
      bcf_step
      bcf_step
    · -- after the join, evaluated once: end 'a (x recovers its value);
      -- @out = move x
      bcf_end 'a
      bcf_clean
      bcf_run

/-- The crate's `main` is safe from its first frame, and ends by a `return`: `bc_sound_frag_entry_closed`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [(.bool : BorrowCheck.BC.Literal.Ty)])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := [(.bool : BorrowCheck.BC.Literal.Ty)]) rfl rfl rfl rfl hvs h rfl)


end BorrowCheck.Examples.Sec01_16_Joins.Ex30_JoinAdtLoan
