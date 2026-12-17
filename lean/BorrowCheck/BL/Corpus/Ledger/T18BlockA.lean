/- T18 group C (block A, `blocka-r6.md` §5.5): `b = box o; s = &'a b; match *b` is P-KREF's box variant, built in
   `T18Core.lean` (`T18.PKrefBox`: BC accepts, inside the fragment, closed). Here the case at the `match`, at BC's
   state: case 3 (`MatchOwnOk`) with the steps `ss = [box]` (`boxMatch_ownOk`), as the text; not case 2
   (`boxMatch_shrOk_false`: the place has no shared reference) and not case 1 (the path enters `⌊'a⌋`). `Ωb` is the
   fragment's state at the `match` (printed); the corpus solver closes that premise by itself. -/
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T18Core

set_option linter.unusedTactic false

namespace BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox

open BorrowCheck.BC in
abbrev Ωb : Env := ⟨[
  ("s", .shrBorrow (some (.free { name := "a" })) (.box (.adt "Opt" [] []))),
  ("b", .shrLoan (some (.free { name := "a" })) (.box (.adt "Opt" [] []))),
  ("o", .bot (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γb : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev πb : Path := ⟨1, [.loan, .deref]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem boxMatch_ownOk :
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γb Ωb ⟨"b", [.deref]⟩ πb Ty.Opt (.adt "Opt" [] []) := by
  refine ⟨({ pos := 1, projs := [] } : Path), some (.free { name := "a" }), .box (.adt "Opt" [] []), [.box], rfl, ?_,
    ?_⟩
  · exact .base rfl rfl rfl rfl (.base rfl rfl)
  · exact .box .base

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem boxMatch_shrOk_false :
    ¬ MatchShrOk (Env.PlaceProjF decls) decls Γb Ωb ⟨"b", [.deref]⟩ πb (.adt "Opt" [] []) := by
  rintro ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩
  rcases P₁ with _ | ⟨_, _⟩
  · cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      cases hτ <;> simp_all
  · simp at hp

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem boxMatch_noShrAt_false : ¬ Env.NoShrAt Ωb πb := fun h => h _ rfl

/--
info: s : &'a Box (Opt) ; b : ⌊'a (Box (Opt))⌋ ; o : ⊥(Opt)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T9 in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  t9f_show s b o
  bcf_step
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox.boxMatch_ownOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxMatch_ownOk

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox.boxMatch_shrOk_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxMatch_shrOk_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox.boxMatch_noShrAt_false' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxMatch_noShrAt_false

end BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox
