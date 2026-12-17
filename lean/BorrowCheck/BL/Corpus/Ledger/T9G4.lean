/- T9 G4: the boundary as a pair. IN: the text of `T9.G1Outer` (`q1 = &x; q2 = &x.0; a = copy (*q1).1; b = copy *q2`),
   both ends after the reads: inside the fragment (`frag_borrowChecks`, `q2` by Rv-SharedBorrow-Loan from `x`,
   `'b ≤ 'a`). OUT: the same text with `x.1 = 5u32` between the two reads, i.e. P★ (`PStar`): the write needs `'a`
   dead; Fresh stops at `q2 = &x.0` (`noDerefShr ≠ noDerefShr`), Loan makes `end 'a` end `'b` and the read through
   `q2` fails (both pinned in `PStar`). -/
import BorrowCheck.BL.Corpus.Ledger.T9G1

set_option linter.unusedTactic false

namespace BorrowCheck.BL.Corpus.Ledger.T9.G4

/--
info: x : ⌊'a ((«u32», «u32»))⌋ ; q1 : &'a («u32», «u32») ; q2 : &'b «u32»
---
info: x : («u32», «u32») ; q1 : ⊥(&∅ («u32», «u32»)) ; q2 : ⊥(&∅ «u32»)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
theorem frag_borrowChecks : G1Outer.decls.FragChecks := by
  bcf_frag_checks using G1Outer.wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by EvalRvF.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (p := ⟨"x", []⟩) (P := [.tupleField 0])
  t9f_show x q1 q2
  bcf_step
  bcf_step
  bcf_end 'a
  bcf_clean
  t9f_show x q1 q2
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.G4.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T9.G4
