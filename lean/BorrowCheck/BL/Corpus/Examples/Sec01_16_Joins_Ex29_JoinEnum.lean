import BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- x = 0; y = 1
  bcf_step
  bcf_step
  -- if b, with the join of the document:
  -- 'a = 'a1 = 'a0, 'b = 'b1 = 'b0; x ↦ mut_loan 'a u32, y ↦ mut_loan 'b u32,
  -- e ↦ E<'a1, 'b1, u32>
  bcf_join with 'a 'a0 'a1 'b 'b0 'b1
      where 'a1 <= 'a, 'a <= 'a1, 'a0 <= 'a1, 'a1 <= 'a0, 'b1 <= 'b, 'b <= 'b1, 'b0 <= 'b1, 'b1 <= 'b0
    { x : mut_loan 'a u32, y : mut_loan 'b u32, e : E<'a1, 'b1, u32> }
  · -- r = &mut x, with loan and borrow lifetime 'a; e = E::<u32>::Left(move r):
    -- e holds Left(&'a mut u32).
    -- At the join, the other lifetimes are created; Left(&'a mut u32) is a
    -- subtype of E<'a1, 'b1, u32> (Subtype-Cons-Adt, 'a1 ≤ 'a), and
    -- y : u32 becomes mut_loan 'b u32
    bcf_fresh 'a
    bcf_step with 'a 'a
    bcf_step
    bcf_step
  · -- r = &mut y, with loan and borrow lifetime 'b;
    -- e = E::<u32>::Right(move r); symmetrically
    bcf_fresh 'b
    bcf_step with 'b 'b
    bcf_step
    bcf_step
  · -- after the join, evaluated once: match e (Eval-Match-Adt), with the join:
    -- the lifetimes and constraints of the first join, e ↦ ⊥(E<'a1, 'b1, u32>)
    bcf_join with 'a 'a0 'a1 'b 'b0 'b1
        where 'a1 <= 'a, 'a <= 'a1, 'a0 <= 'a1, 'a1 <= 'a0, 'b1 <= 'b, 'b <= 'b1, 'b0 <= 'b1, 'b1 <= 'b0
      { e : ⊥(E<'a1, 'b1, u32>) }
    · -- e holds Left(&'a1 mut u32): *e.0 = 2; at the join, e is not used anymore
      -- and is forgotten into ⊥(E<'a1, 'b1, u32>) (Subtype-Bot)
      bcf_step
      bcf_step
    · -- e holds Right(&'b1 mut u32): *e.0 = 3; symmetrically
      bcf_step
      bcf_step
    · -- after the join, evaluated once: end 'a, 'a0 and 'a1 (x recovers its
      -- value); @out = ()
      bcf_end 'a 'a0 'a1
      bcf_clean
      bcf_step
      -- end 'b, 'b0 and 'b1 before returning
      bcf_end 'b 'b0 'b1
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


end BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum
