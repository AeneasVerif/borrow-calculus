/- T2 program 6 (cat): `pa = &'l mut a; pb = &'l mut b; *pa = move b; *pb = move a; end 'l` (`a, b : u32` inputs; the
   memo gives no types). BC refuses it at `*pa = move b`: `b : ⌊'l mut u32⌋` with `'l` live; at `mut` the place is the
   loan itself (Enter-MutableLoan asks the loan dead) and Moveable-MutableLoan asks its lifetime `∅`
   (`move_live_mutLoan`, for every type). The same holds for any choice of types. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic

crate BorrowCheck.BL.Corpus.Ledger.T2.Cycle begin
  fn main(a: u32, b: u32) -> u32 {
    let pa: &'l mut u32;
    let pb: &'l mut u32;

    pa = &mut a;
    pb = &mut b;
    *pa = move b;
    *pb = move a;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T2.Cycle

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_solve: cannot prove
  'l ∉ Γ⟨live 'l⟩.live
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'l
  bc_step with 'l 'l
  bc_step with 'l 'l
  bc_step

open BorrowCheck.BC in
/-- Op-Move of a place whose type is a live mutable loan: the place at `mut` is the loan itself (Enter-MutableLoan
    asks the loan dead), and a loan of a non-empty lifetime is not moveable (Moveable-MutableLoan asks `α = ∅`). -/
theorem move_live_mutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {l : Lifetime} {τ τ' : Ty} {Pi : PathElems}
    (hl : LftLive Γ l) (h : Ty.PlaceProj Γ (.mutLoan (some (.free l)) τ) [] .mut τ' Pi) : ¬ τ'.Moveable D Δ := by
  intro hm
  cases h <;> try (cases hm <;> simp_all; done)
  rename_i hd he _ _ _
  rcases hd with ⟨e, hn⟩ | e <;> subst e <;> simp at he
  exact hn (he.left ▸ hl)

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.Cycle.move_live_mutLoan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms move_live_mutLoan

end BorrowCheck.BL.Corpus.Ledger.T2.Cycle
