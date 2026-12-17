/- T4 B4, the loop: `y : Opt` an input; `p = &'e mut y; q = &'a p; loop { match *p { A => continue, B => break } };
   end 'e; end 'a; return` (the smallest completion: the ends after the loop, `'e` first as in K-key). BC accepts it
   (`borrowChecks`): the loop invariant is the state before the loop; `continue` re-types `p`'s current `Opt::A` back to
   `Opt` under the live share. The fragment only under `LoopCond` at the `match` inside the loop (false, program (A)'s
   reason). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T4.B4 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let q: &'a &'e mut Opt;

    p = &mut y;
    q = &p;
    loop {
      match *p {
        Opt::A => {
          continue;
        },
        Opt::B => {
          break;
        },
      }
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T4.B4

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_loop with 'a 'e { }
  bc_step
  · bc_step
  · bc_step
    bc_end 'e
    bc_clean
    bc_end 'a
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Γm : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "e" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev Ωm : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.adt "Opt" [] []))),
  ("p", .shrLoan (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.adt "Opt" [] []))),
  ("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev LoopCond : Prop :=
  Env.NoShrAt Ωm ⟨1, [.loan, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γm Ωm ⟨"p", [.deref]⟩ ⟨1, [.loan, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γm Ωm ⟨"p", [.deref]⟩ ⟨1, [.loan, .deref]⟩ Ty.Opt (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : LoopCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_loop with 'a 'e { }
  bcft_match
  · bcf_step
  · bcf_step
    bcf_end 'e
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem loopCond_false : ¬ LoopCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · rcases P₁ with _ | ⟨x, P₁⟩
    · cases hok with
      | base he hπ' hpos hlk hτ =>
        simp at he; obtain ⟨rfl, rfl⟩ := he
        simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
        subst hpos
        simp at hlk
        subst hlk
        cases hτ <;> simp_all
    · simp at hp
  · simp [Env.shrTail, Env.lookup, afterShr, projCount] at hπ hok hlp
    cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      cases hτ <;> simp_all
      cases hlp

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B4.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B4.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B4.loopCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms loopCond_false

end BorrowCheck.BL.Corpus.Ledger.T4.B4
