/- T6 S1, R-STACK (pay-closing-on-paper §3.5 (iv)): `p = &two_phase o` by Rv-ReservedBorrow with the final type
   `τf = ⌊'x res (Opt | Opt) 'y Opt⌋` ('x, 'y live) and `π := ⟨2, []⟩`, `s = &'c o` by Fresh at the base, `match o`.
   Completion: `end 'c; end 'x 'y; end 'a`; activation of the reservation (Reorg-Subtype, by hand); `end 'b; return`.
   BC accepts it (`borrowChecks`). By hand: `Compat Opt τf` (Compat-Symm of Compat-ReservedLoan; BC's solver does not try
   Compat-Symm, `compat_refused`), the Compat premise of the assignment `s = &o`, and the activation (BC's clean fails,
   `clean_refused`). The `match` goes by Enter-SharedLoan('c), Enter-ReservedLoan('a) and writes `Opt::A(u32)` / `Opt::B`
   into the reservation's current. The fragment replays the borrow and the share and fails first at the `match`
   (`S1Cond`, false: `s1Cond_false`), as T1's R-D with `τ_f = Opt`. BC's default route for the share (inside the
   reservation, `o : ⌊'a res (Opt | ⌊'c Opt⌋) 'b τf⌋`) is accepted by BC (`borrowChecks_inner`) and is in the fragment
   with this `τf` (`frag_borrowChecks_inner`, closed). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac

crate BorrowCheck.BL.Corpus.Ledger.T6.S1 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let p: &'a mut Opt;
    let s: &'c Opt;

    p = &two_phase o;
    s = &o;
    match o {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T6.S1

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC in
abbrev τf : Ty := .resLoan (some (.free { name := "x" })) (.adt "Opt" [] []) (.adt "Opt" [] [])
  (some (.free { name := "y" })) (.adt "Opt" [] [])

open BorrowCheck.BC in
theorem compat_τf : Compat decls (.adt "Opt" [] []) τf := .symm (.resLoan (α := some ⟨"x"⟩) (β := some ⟨"y"⟩) (by rfl) .refl .refl .refl)

open BorrowCheck.BC in
theorem compat_s : Compat decls (.shrBorrow (some (.free { name := "c" }))
    (.resLoan (some (.free { name := "a" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "b" })) τf))
    (.bot (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] []))) :=
  .symm (.bot rfl (.shrBorrow (α := some ⟨"c"⟩) (β := some ⟨"c"⟩) (by rfl) (by rfl)
    (.symm (.resLoan (α := some ⟨"a"⟩) (β := some ⟨"b"⟩) (by rfl) .refl compat_τf .refl))))

open BorrowCheck.BC in
abbrev τr : Ty := .resLoan (some (.free { name := "a" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "b" })) τf

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("s", .shrBorrow (some (.free { name := "c" })) τr),
  ("p", .resBorrow (some (.free { name := "a" })) (.adt "Opt" [] []) (some (.free { name := "b" })) τf),
  ("o", .shrLoan (some (.free { name := "c" })) τr),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "c" }, { name := "x" },
  { name := "y" }] [] [{ shorter := { name := "a" }, longer := { name := "b" } }] (by decide) (by decide)

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match o`. -/
abbrev S1Cond : Prop :=
  Env.NoShrAt Ω1 ⟨2, [.loan, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"o", []⟩ ⟨2, [.loan, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"o", []⟩ ⟨2, [.loan, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'x
  bc_fresh 'y
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bct_step_by BorrowCheck.BC.EvalRv.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)
    rfl ?_ ?_ ?_ ?_ compat_τf
  bc_fresh 'c
  t6_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) using compat_s
  bc_step
  all_goals
    bc_end 'c
    bc_clean
    bc_end 'x 'y
    bc_end 'a
    t6_s1_activate
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      · exact .trans (BorrowCheck.BC.SubtypeM.resBorrowActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl)
            (by decide) (by bc_solve))
          (.mutBorrow (α := some ⟨"b"⟩) (β := some ⟨"b"⟩) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl .refl
            (.trans (.mutLoanRight (α := none) (by rfl) .refl)
              (.resLoanDeadRight (α := none) (β := none) (by rfl) (by rfl) (by decide) (by bc_solve) .refl .refl)))
      · refine BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl) (by decide)
          (by bc_solve) ?_ (by bc_solve)
        exact .symm (.resLoan (α := none) (β := none) (by rfl) .refl .refl (.symm (by bc_solve)))
    bc_end 'b
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 in
theorem borrowChecks_inner : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'x
  bc_fresh 'y
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bct_step_by BorrowCheck.BC.EvalRv.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)
    rfl ?_ ?_ ?_ ?_ compat_τf
  bc_fresh 'c
  bc_step with 'c 'c
  bc_step
  all_goals
    bc_end 'c
    bc_clean
    bc_end 'x 'y
    bc_end 'a
    t6_s1_activate
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      · exact .trans (BorrowCheck.BC.SubtypeM.resBorrowActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl)
            (by decide) (by bc_solve))
          (.mutBorrow (α := some ⟨"b"⟩) (β := some ⟨"b"⟩) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl .refl
            (.trans (.mutLoanRight (α := none) (by rfl) .refl)
              (.resLoanDeadRight (α := none) (β := none) (by rfl) (by rfl) (by decide) (by bc_solve) .refl .refl)))
      · refine BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl) (by decide)
          (by bc_solve) ?_ (by bc_solve)
        exact .symm (.resLoan (α := none) (β := none) (by rfl) .refl .refl (.symm (by bc_solve)))
    bc_end 'b
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T6 in
theorem frag_borrowChecks_inner : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'x
  bcf_fresh 'y
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)
    rfl ?_ ?_ ?_ ?_ compat_τf
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcft_match
  all_goals
    bcf_end 'c
    bcf_clean
    bcf_end 'x 'y
    bcf_end 'a
    t6f_s1_activate
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      · exact .trans (BorrowCheck.BC.SubtypeM.resBorrowActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl)
            (by decide) (by bc_solve))
          (.mutBorrow (α := some ⟨"b"⟩) (β := some ⟨"b"⟩) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl .refl
            (.trans (.mutLoanRight (α := none) (by rfl) .refl)
              (.resLoanDeadRight (α := none) (β := none) (by rfl) (by rfl) (by decide) (by bc_solve) .refl .refl)))
      · refine BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl) (by decide)
          (by bc_solve) ?_ (by bc_solve)
        exact .symm (.resLoan (α := none) (β := none) (by rfl) .refl .refl (.symm (by bc_solve)))
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

/--
error: bc_solve: cannot prove the equality
  Opt = τf
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'x
  bc_fresh 'y
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bct_step_by BorrowCheck.BC.EvalRv.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)

/--
error: bc_solve: cannot prove the lifetime constraint
  BC.LftLe ?_ ?_ ?_
---
error: bc_solve: cannot prove the lifetime constraint
  BC.LftLe ?_ ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'x
  bc_fresh 'y
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bct_step_by BorrowCheck.BC.EvalRv.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)
    rfl ?_ ?_ ?_ ?_ compat_τf
  bc_fresh 'c
  t6_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) using compat_s
  bc_step
  all_goals
    bc_end 'c
    bc_clean
    bc_end 'x 'y
    bc_end 'a
    bc_clean

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T6 in
theorem frag_borrowChecks_of_match (h : S1Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'x
  bcf_fresh 'y
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)
    rfl ?_ ?_ ?_ ?_ compat_τf
  bcf_fresh 'c
  t6f_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) using compat_s
  bcft_match
  all_goals
    bcf_end 'c
    bcf_clean
    bcf_end 'x 'y
    bcf_end 'a
    t6f_s1_activate
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      · exact .trans (BorrowCheck.BC.SubtypeM.resBorrowActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl)
            (by decide) (by bc_solve))
          (.mutBorrow (α := some ⟨"b"⟩) (β := some ⟨"b"⟩) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl .refl
            (.trans (.mutLoanRight (α := none) (by rfl) .refl)
              (.resLoanDeadRight (α := none) (β := none) (by rfl) (by rfl) (by decide) (by bc_solve) .refl .refl)))
      · refine BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl) (by decide)
          (by bc_solve) ?_ (by bc_solve)
        exact .symm (.resLoan (α := none) (β := none) (by rfl) .refl .refl (.symm (by bc_solve)))
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem s1Cond_false : ¬ S1Cond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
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
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S1.compat_τf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compat_τf

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S1.compat_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compat_s

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S1.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S1.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S1.s1Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms s1Cond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S1.borrowChecks_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_inner

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S1.frag_borrowChecks_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_inner

end BorrowCheck.BL.Corpus.Ledger.T6.S1
