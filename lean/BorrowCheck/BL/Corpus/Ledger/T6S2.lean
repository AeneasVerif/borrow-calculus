/- T6 S2, controls of pay-closing-on-paper §3.5. (i) `p1 = &two_phase o; p2 = &two_phase o; match o`: BC accepts
   (`S2i.borrowChecks`) with `o : ⌊'a res (Opt | ⌊'c res (Opt | Opt) 'd Opt⌋) 'b Opt⌋` (the second reservation inside
   the first's current, one content step apart); the `match` enters both reserved loans. Completion `end 'c 'd`, then a
   Reorg-Subtype by hand (BC's clean leaves the dead inner reservation): Subtype-ReservedLoan on the outer loan,
   Activate + MutableLoan-Dead-Left on the inner; then `end 'a; end 'b; return`. The fragment replays it
   (`S2i.frag_borrowChecks`, closed). (ii) `p = &mut y; q = &two_phase *p; end 'a` (activation by BC's clean),
   `end 'b`, `r = &p; match *p`: BC accepts with the dead activated loan kept (`p : &'e mut (Opt | ⌊∅ mut Opt⌋)`,
   `S2ii.borrowChecks`) and after BC's clean (`S2ii.borrowChecks_clean`). The reservation is made inside `p`'s current.
   The fragment fails first at the `match` on both routes (`KCond`, `CCond`, both false). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac

crate BorrowCheck.BL.Corpus.Ledger.T6.S2i begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let p1: &'a mut Opt;
    let p2: &'c mut Opt;

    p1 = &two_phase o;
    p2 = &two_phase o;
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

namespace BorrowCheck.BL.Corpus.Ledger.T6.S2i

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bc_step with 'a 'b
  bc_fresh 'c
  bc_fresh 'd
  bc_constraint 'c 'd
  bc_step with 'c 'd
  bc_step
  all_goals
    bc_end 'c
    bc_clean
    bc_end 'd
    bc_clean
    t6_s2i_clean
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      refine .resLoan (α := some ⟨"a"⟩) (α' := some ⟨"a"⟩) (β := some ⟨"b"⟩) (β' := some ⟨"b"⟩) (by rfl) (by rfl)
        BorrowCheck.BC.LftLe.refl BorrowCheck.BC.LftLe.refl .refl ?_ .refl
      exact .trans (BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := none) (by rfl) (by rfl) (by decide)
          (by bc_solve) (by bc_solve) (by bc_solve))
        (.mutLoanDeadLeft (α := none) (by rfl) (by decide) (by bc_solve) .refl)
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T6 in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step with 'a 'b
  bcf_fresh 'c
  bcf_fresh 'd
  bcf_constraint 'c 'd
  bcf_step with 'c 'd
  bcft_match
  all_goals
    bcf_end 'c
    bcf_clean
    bcf_end 'd
    bcf_clean
    t6f_s2i_clean
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      refine .resLoan (α := some ⟨"a"⟩) (α' := some ⟨"a"⟩) (β := some ⟨"b"⟩) (β' := some ⟨"b"⟩) (by rfl) (by rfl)
        BorrowCheck.BC.LftLe.refl BorrowCheck.BC.LftLe.refl .refl ?_ .refl
      exact .trans (BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := none) (by rfl) (by rfl) (by decide)
          (by bc_solve) (by bc_solve) (by bc_solve))
        (.mutLoanDeadLeft (α := none) (by rfl) (by decide) (by bc_solve) .refl)
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S2i.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S2i.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T6.S2i

crate BorrowCheck.BL.Corpus.Ledger.T6.S2ii begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let q: &'a mut Opt;
    let r: &'s &'e mut Opt;

    p = &mut y;
    q = &two_phase *p;
    r = &p;
    match *p {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T6.S2ii

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bc_step with 'a 'b
  bc_end 'a
  bc_clean
  bc_end 'b
  bc_fresh 's
  bc_step with 's 's
  bc_step
  all_goals
    bc_end 's
    bc_clean
    bc_end 'e
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks_clean : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bc_step with 'a 'b
  bc_end 'a
  bc_clean
  bc_end 'b
  bc_clean
  bc_fresh 's
  bc_step with 's 's
  bc_step
  all_goals
    bc_end 's
    bc_clean
    bc_end 'e
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev τe (c : Ty) : Ty := .mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) c

open BorrowCheck.BC in
abbrev Ωk : Env := ⟨[
  ("r", .shrBorrow (some (.free { name := "s" })) (τe (.mutLoan none (.adt "Opt" [] [])))),
  ("q", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "s" })) (τe (.mutLoan none (.adt "Opt" [] [])))),
  ("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Ωc : Env := ⟨[
  ("r", .shrBorrow (some (.free { name := "s" })) (τe (.adt "Opt" [] []))),
  ("q", .bot (.mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] []))),
  ("p", .shrLoan (some (.free { name := "s" })) (τe (.adt "Opt" [] []))),
  ("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γm : LftCtx := Tactics.LftCtx.ofLists [{ name := "e" }, { name := "s" }] [] [] (by decide) (by decide)

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match *p`, the dead activated loan kept. -/
abbrev KCond : Prop :=
  Env.NoShrAt Ωk ⟨2, [.loan, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γm Ωk ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γm Ωk ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The same after BC's clean. -/
abbrev CCond : Prop :=
  Env.NoShrAt Ωc ⟨2, [.loan, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γm Ωc ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γm Ωc ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : KCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step with 'a 'b
  bcf_end 'a
  bcf_clean
  bcf_end 'b
  bcf_fresh 's
  bcf_step with 's 's
  bcft_match
  all_goals
    bcf_end 's
    bcf_clean
    bcf_end 'e
    bcf_clean
    bcf_step
    bcf_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_clean_of_match (h : CCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step with 'a 'b
  bcf_end 'a
  bcf_clean
  bcf_end 'b
  bcf_clean
  bcf_fresh 's
  bcf_step with 's 's
  bcft_match
  all_goals
    bcf_end 's
    bcf_clean
    bcf_end 'e
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem kCond_false : ¬ KCond := by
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

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem cCond_false : ¬ CCond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S2ii.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S2ii.borrowChecks_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_clean

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S2ii.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S2ii.frag_borrowChecks_clean_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_clean_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S2ii.kCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kCond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T6.S2ii.cCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cCond_false

end BorrowCheck.BL.Corpus.Ledger.T6.S2ii
