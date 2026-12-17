/- A copy through two nested shared loans (`x : ⌊'b ⌊'a u32⌋⌋`, copied at `u32`): `Op-Copy` at BC's premises. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI

crate BorrowCheck.BL.Corpus.Ledger.CopyNested begin
  fn main() -> u32 {
    let x: u32;
    let p: &'a u32;
    let q: &'a u32;

    x = 0u32;
    p = &x;
    q = &x;
    @out = copy x;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.CopyNested

open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_end 'a
  bcf_clean
  bcf_run

end BorrowCheck.BL.Corpus.Ledger.CopyNested
