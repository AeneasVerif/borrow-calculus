/- T6 S3, R-READ (pay-closing-on-paper §5.3): `y = (Opt::A(0), 0u32); p = &'e mut y.0` (promise `Opt::A(u32)`, by
   `bct_step_by`); `p`'s current widened to `Opt`; `r = &'m mut *p; q = &'a p; qy = &'c y; end 'm;
   match *p { A => { end 'e; match (*qy).0 { A => {}, B => {} }; end 'a; end 'c; return }, B => abort }`.
   BC accepts it (`borrowChecks`): `qy` by Fresh at the base of `y` (BC's own choice), `y : ⌊'c (⌊'e mut Opt::A(u32)⌋, u32)⌋`;
   `match *p` writes `Opt::A(u32)` into `p`'s current; `end 'e` passes; the second `match` reads
   `(*qy).0 : Opt::A(u32)` (Deref-SharedBorrow, Field-Tuple, Enter-MutableLoan(∅)) and is Eval-Match-Cons (branch A
   only). The fragment fails first at `match *p` (`S3Cond`, false); under it the rest replays, the second `match`
   included (`frag_borrowChecks_of_match`): the fragment's Eval-Match-Cons asks only the place. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T4Tac
import BorrowCheck.BL.Corpus.Ledger.T6Tac

crate BorrowCheck.BL.Corpus.Ledger.T6.S3 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: (Opt, u32);
    let p: &'e mut Opt;
    let r: &'m mut Opt;
    let q: &'a &'e mut Opt;
    let qy: &'c (Opt, u32);

    y = (Opt::A(0u32), 0u32);
    p = &mut y.0;
    r = &mut *p;
    q = &p;
    qy = &y;
    match *p {
      Opt::A => {
        match (*qy).0 {
          Opt::A => {
          },
          Opt::B => {
          },
        }
        @out = 0u32;
        return;
      },
      Opt::B => {
        abort;
      },
    }
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T6.S3

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T4 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'c
  bc_step with 'c 'c
  bc_end 'm
  bc_step
  bc_end 'e
  bc_step
  bc_end 'a
  bc_end 'c
  bc_clean
  bc_step
  bc_run

open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
abbrev τe : Ty := .mutBorrow (some (.free { name := "e" })) tyA (.mutLoan none (.adt "Opt" [] []))

open BorrowCheck.BC in
abbrev τY : Ty := .tuple [.mutLoan (some (.free { name := "e" })) tyA, .lit (.int .u32)]

open BorrowCheck.BC in
abbrev Ω3 : Env := ⟨[
  ("qy", .shrBorrow (some (.free { name := "c" })) τY),
  ("q", .shrBorrow (some (.free { name := "a" })) τe),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "a" })) τe),
  ("y", .shrLoan (some (.free { name := "c" })) τY),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ3 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "c" }, { name := "e" }] [] [] (by decide)
  (by decide)

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at the first `match *p`. -/
abbrev S3Cond : Prop :=
  Env.NoShrAt Ω3 ⟨3, [.loan, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ3 Ω3 ⟨"p", [.deref]⟩ ⟨3, [.loan, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ3 Ω3 ⟨"p", [.deref]⟩ ⟨3, [.loan, .deref, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T4 in
theorem frag_borrowChecks_of_match (h : S3Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcft_widen p
  bcf_fresh 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "m" } : Lifetime)) (β := ({ name := "m" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_end 'm
  bcft_match
  bcf_end 'e
  bcf_step
  bcf_end 'a
  bcf_end 'c
  bcf_clean
  bcf_step
  bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem s3Cond_false : ¬ S3Cond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      rcases P₁ with _ | ⟨x, P₁⟩
      · cases hτ <;> simp_all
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
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S3.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S3.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S3.s3Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms s3Cond_false

end BorrowCheck.BL.Corpus.Ledger.T6.S3
