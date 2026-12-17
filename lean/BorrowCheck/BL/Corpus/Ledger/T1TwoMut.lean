/- T1 two `&mut`: `pp = &mut z; y = move pp; p = &mut y; r = &mut **p; q = &p; end 'm; match **p; end 'e; *y = v`
   (`z, v : Opt` inputs; the access to `y` is a write through it, `'a` still alive). BC accepts it; the fragment only under
   `TwoMutCond` at the `match` (false: `LoanPath` has no step through `&mut`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T1.TwoMut begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(z: Opt, v: Opt) -> u32 {
    let pp: &'x mut Opt;
    let y: &'x mut Opt;
    let p: &'e mut &'x mut Opt;
    let r: &'m mut Opt;
    let q: &'a &'e mut &'x mut Opt;

    pp = &mut z;
    y = move pp;
    p = &mut y;
    r = &mut *(*p);
    q = &p;
    match *(*p) {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    *y = move v;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T1.TwoMut

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'x
  bc_step with 'x 'x
  bc_step
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'm
  bc_step with 'm 'm
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'm
  bc_step
  all_goals
    bc_end 'e
    bc_step
    bc_step
    bc_end 'a
    bc_clean
    bc_end 'x
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Γt : LftCtx :=
  Tactics.LftCtx.ofLists [{ name := "a" }, { name := "e" }, { name := "x" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev τx (τ : Ty) : Ty := .mutBorrow (some (.free { name := "x" })) (.adt "Opt" [] []) τ

open BorrowCheck.BC in
abbrev τe : Ty := .mutBorrow (some (.free { name := "e" })) (τx (.adt "Opt" [] [])) (τx (.mutLoan none (.adt "Opt" [] [])))

open BorrowCheck.BC in
abbrev Ωt : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) τe),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "a" })) τe),
  ("y", .mutLoan (some (.free { name := "e" })) (τx (.adt "Opt" [] []))),
  ("pp", .bot (τx (.adt "Opt" [] []))),
  ("v", .adt "Opt" [] []),
  ("z", .mutLoan (some (.free { name := "x" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match **p`. -/
abbrev TwoMutCond : Prop :=
  Env.NoShrAt Ωt ⟨2, [.loan, .deref, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γt Ωt ⟨"p", [.deref, .deref]⟩ ⟨2, [.loan, .deref, .deref, .loan]⟩
      (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γt Ωt ⟨"p", [.deref, .deref]⟩
      ⟨2, [.loan, .deref, .deref, .loan]⟩ Ty.Opt (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : TwoMutCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'x
  bcf_step with 'x 'x
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'm
  bcft_match
  all_goals
    bcf_end 'e
    bcf_step
    bcf_step
    bcf_end 'a
    bcf_clean
    bcf_end 'x
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem twoMutCond_false : ¬ TwoMutCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      rcases P₁ with _ | ⟨x, _ | ⟨x', P₁⟩⟩
      · cases hτ <;> simp_all
      · simp at hp; obtain ⟨rfl, rfl⟩ := hp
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
info: 'BorrowCheck.BL.Corpus.Ledger.T1.TwoMut.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.TwoMut.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.TwoMut.twoMutCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoMutCond_false

end BorrowCheck.BL.Corpus.Ledger.T1.TwoMut
