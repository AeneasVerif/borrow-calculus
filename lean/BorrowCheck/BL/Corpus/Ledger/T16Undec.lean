/- T16 item 3: the programs of core-r2's UNDECIDED row (T-B20 / T-B21 / T-B22 / T-K1). BC accepts all four (types
   printed). P-ORo (`read-node-r4-attack.md` (v) 2), P-ORp (`readnode-r4.md` §6.4, `y = (copy c, 0)`), S-1
   (`read-node-r4-attack.md` §7): the fragment replays each to the `match` and stops at the premise it adds to
   Eval-Match-Adt (with `h` only the branches are left, pinned); the premise is false (`poroCond_false`,
   `porpCond_false`, `s1Cond_false`). T-K1 (`stack-r2-attack.md` O-KEY, `o : Opt` an input): the whole program is in
   the fragment (`TK1.frag_borrowChecks'`, closed; the `match` through the live `&mut` and the live reservation is
   found by the corpus solver). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T14Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T16.PORo begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let n: &'n mut Opt;
    let r: &'r mut (Opt, Opt);
    let q: &'a (Opt, Opt);

    n = &mut y.0;
    r = &two_phase y;
    q = &y;
    match y.0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T16.PORo

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt, Opt) ; n : ⊥(&'n mut (Opt | Opt)) ; r : ⊥(&'r mut ((Opt, Opt) | (Opt, Opt))) ; q : ⊥(&'a (Opt, Opt))
---
info: y : (⌊'n mut Opt⌋, Opt) ; n : &'n mut (Opt | Opt) ; r : ⊥(&'r mut ((Opt, Opt) | (Opt, Opt))) ; q : ⊥(&'a (Opt, Opt))
---
info: y : ⌊'r res ((⌊'n mut Opt⌋, Opt) |
  (⌊'n mut Opt⌋,
    Opt))'t(⌊'n mut Opt⌋,
    Opt)⌋ ; n : &'n mut (Opt | Opt) ; r : &'r res (⌊'n mut Opt⌋, Opt)'t(⌊'n mut Opt⌋, Opt) ; q : ⊥(&'a (Opt, Opt))
---
info: y : ⌊'a
  (⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋, Opt) ; q : &'a ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋
---
info: y : ⌊'a
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : &'a ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : ⌊'a
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt::#0(u32)⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : &'a ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt::#0(u32)⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'t mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋, Opt)) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋, Opt))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'a
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt::#1()⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : &'a ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt::#1()⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'t mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋, Opt)) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋, Opt))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y n r q
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show y n r q
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show y n r q
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show y n r q
  bc_end 'n
  t9_show y n r q
  bc_step
  all_goals
    t9_show y n r q
    bc_end 'a
    bc_clean
    t9_show y n r q
    bc_end 'r
    bc_clean
    t9_show y n r q
    bc_end 't
    bc_clean
    t9_show y n r q
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Tup : Ty := .tuple [.mutLoan none (.adt "Opt" [] []), (.adt "Opt" [] [])]

open BorrowCheck.BC in
abbrev R : Ty := .resLoan (some (.free { name := "r" })) Tup Tup (some (.free { name := "t" })) Tup

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) R),
  ("r", .resBorrow (some (.free { name := "r" })) Tup (some (.free { name := "t" })) Tup),
  ("n", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("y", .shrLoan (some (.free { name := "a" })) R),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π1 : Path := ⟨3, [.loan, .loan, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PORoCond : Prop :=
  Env.NoShrAt Ω1 π1 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"y", [.tupleField 0]⟩ π1 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"y", [.tupleField 0]⟩ π1 Ty.Opt (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem poroCond_false : ¬ PORoCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · rcases P₁ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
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
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : PORoCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'n
  bcft_match
  t14_pin

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.PORo.poroCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms poroCond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.PORo.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T16.PORo

crate BorrowCheck.BL.Corpus.Ledger.T16.PORp begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(z: Opt) -> u32 {
    let c: &'c Opt;
    let y: (&'c Opt, u32);
    let n: &'n mut &'c Opt;
    let r: &'r mut (&'c Opt, u32);
    let q: &'a (&'c Opt, u32);

    c = &z;
    y = (copy c, 0u32);
    n = &mut y.0;
    r = &two_phase y;
    q = &y;
    match *y.0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T16.PORp

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: z : Opt ; c : ⊥(&'c
    Opt) ; y : ⊥((&'c Opt,
    u32)) ; n : ⊥(&'n mut (&'c Opt |
    &'c Opt)) ; r : ⊥(&'r mut ((&'c Opt, u32) | (&'c Opt, u32))) ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⊥((&'c Opt,
    u32)) ; n : ⊥(&'n mut (&'c Opt |
    &'c Opt)) ; r : ⊥(&'r mut ((&'c Opt, u32) | (&'c Opt, u32))) ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : (&'c Opt,
  u32) ; n : ⊥(&'n mut (&'c Opt |
    &'c Opt)) ; r : ⊥(&'r mut ((&'c Opt, u32) | (&'c Opt, u32))) ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : (⌊'n mut &'c Opt⌋,
  u32) ; n : &'n mut (&'c Opt | &'c Opt) ; r : ⊥(&'r mut ((&'c Opt, u32) | (&'c Opt, u32))) ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'r res ((⌊'n mut &'c Opt⌋, u32) |
  (⌊'n mut &'c Opt⌋,
    u32))'t(⌊'n mut &'c Opt⌋,
    u32)⌋ ; n : &'n mut (&'c Opt |
  &'c Opt) ; r : &'r res (⌊'n mut &'c Opt⌋, u32)'t(⌊'n mut &'c Opt⌋, u32) ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'a
  (⌊'r res ((⌊'n mut &'c Opt⌋, u32) |
    (⌊'n mut &'c Opt⌋,
      u32))'t(⌊'n mut &'c Opt⌋,
      u32)⌋)⌋ ; n : &'n mut (&'c Opt |
  &'c
    Opt) ; r : &'r res
  (⌊'n mut &'c Opt⌋,
    u32)'t(⌊'n mut &'c Opt⌋,
    u32) ; q : &'a ⌊'r res ((⌊'n mut &'c Opt⌋, u32) | (⌊'n mut &'c Opt⌋, u32))'t(⌊'n mut &'c Opt⌋, u32)⌋
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'a
  (⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))'t(⌊∅ mut &'c Opt⌋,
      u32)⌋)⌋ ; n : &∅ mut (&'c Opt |
  &'c
    Opt) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : &'a ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'a
  (⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt::#0(u32)⌋,
      u32))'t(⌊∅ mut &'c Opt⌋,
      u32)⌋)⌋ ; n : &∅ mut (&'c Opt |
  &'c
    Opt) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : &'a ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
  (⌊∅ mut &'c Opt::#0(u32)⌋,
    u32))'t(⌊∅ mut &'c Opt⌋,
    u32)⌋ ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'t mut
  (⌊∅ mut &'c Opt⌋,
    u32)⌋ ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : &'t mut ((⌊∅ mut &'c Opt⌋, u32) |
  (⌊∅ mut &'c Opt⌋, u32)) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : (&'c Opt,
  u32) ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : Opt ; c : ⊥(&∅
    Opt) ; y : (⊥(&∅ Opt),
  u32) ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'a
  (⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt::#1()⌋,
      u32))'t(⌊∅ mut &'c Opt⌋,
      u32)⌋)⌋ ; n : &∅ mut (&'c Opt |
  &'c
    Opt) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : &'a ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
  (⌊∅ mut &'c Opt::#1()⌋,
    u32))'t(⌊∅ mut &'c Opt⌋,
    u32)⌋ ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'t mut
  (⌊∅ mut &'c Opt⌋,
    u32)⌋ ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : &'t mut ((⌊∅ mut &'c Opt⌋, u32) |
  (⌊∅ mut &'c Opt⌋, u32)) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : (&'c Opt,
  u32) ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : Opt ; c : ⊥(&∅
    Opt) ; y : (⊥(&∅ Opt),
  u32) ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show z c y n r q
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show z c y n r q
  bc_step
  t9_show z c y n r q
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show z c y n r q
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show z c y n r q
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show z c y n r q
  bc_end 'n
  t9_show z c y n r q
  bc_step
  all_goals
    t9_show z c y n r q
    bc_end 'a
    bc_clean
    t9_show z c y n r q
    bc_end 'r
    bc_clean
    t9_show z c y n r q
    bc_end 't
    bc_clean
    t9_show z c y n r q
    bc_end 'c
    bc_clean
    t9_show z c y n r q
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev C : Ty := .shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])

open BorrowCheck.BC in
abbrev Tup : Ty := .tuple [.mutLoan none C, .lit (.int .u32)]

open BorrowCheck.BC in
abbrev R : Ty := .resLoan (some (.free { name := "r" })) Tup Tup (some (.free { name := "t" })) Tup

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) R),
  ("r", .resBorrow (some (.free { name := "r" })) Tup (some (.free { name := "t" })) Tup),
  ("n", .mutBorrow none C C),
  ("y", .shrLoan (some (.free { name := "a" })) R),
  ("c", C),
  ("z", .shrLoan (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "c" }, { name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π1 : Path := ⟨3, [.loan, .loan, .field 0, .loan, .deref]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PORpCond : Prop :=
  Env.NoShrAt Ω1 π1 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"y", [.tupleField 0, .deref]⟩ π1 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"y", [.tupleField 0, .deref]⟩ π1 Ty.Opt (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem porpCond_false : ¬ PORpCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · obtain ⟨rfl, rfl⟩ : P₁ = [.tupleField 0] ∧ P₂ = [] := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
    cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      cases hτ <;> simp_all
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
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : PORpCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'n
  bcft_match
  t14_pin

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.PORp.porpCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms porpCond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.PORp.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T16.PORp

crate BorrowCheck.BL.Corpus.Ledger.T16.S1 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let n: &'n mut Opt;
    let m: &'m mut (Opt, Opt);
    let r: &'r mut (Opt, Opt);
    let x: &'b &'m mut (Opt, Opt);
    let q: &'a &'b &'m mut (Opt, Opt);

    n = &mut y.0;
    m = &mut y;
    r = &two_phase *m;
    x = &m;
    q = &x;
    match (* *x).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T16.S1

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt,
  Opt) ; n : ⊥(&'n mut (Opt |
    Opt)) ; m : ⊥(&'m mut ((Opt, Opt) |
    (Opt,
      Opt))) ; r : ⊥(&'r mut ((Opt, Opt) |
    (Opt, Opt))) ; x : ⊥(&'b &'m mut ((Opt, Opt) | (Opt, Opt))) ; q : ⊥(&'a &'b &'m mut ((Opt, Opt) | (Opt, Opt)))
---
info: y : (⌊'n mut Opt⌋,
  Opt) ; n : &'n mut (Opt |
  Opt) ; m : ⊥(&'m mut ((Opt, Opt) |
    (Opt,
      Opt))) ; r : ⊥(&'r mut ((Opt, Opt) |
    (Opt, Opt))) ; x : ⊥(&'b &'m mut ((Opt, Opt) | (Opt, Opt))) ; q : ⊥(&'a &'b &'m mut ((Opt, Opt) | (Opt, Opt)))
---
info: y : ⌊'m mut
  (⌊'n mut Opt⌋,
    Opt)⌋ ; n : &'n mut (Opt |
  Opt) ; m : &'m mut ((⌊'n mut Opt⌋, Opt) |
  (⌊'n mut Opt⌋,
    Opt)) ; r : ⊥(&'r mut ((Opt, Opt) |
    (Opt, Opt))) ; x : ⊥(&'b &'m mut ((Opt, Opt) | (Opt, Opt))) ; q : ⊥(&'a &'b &'m mut ((Opt, Opt) | (Opt, Opt)))
---
info: y : ⌊'m mut
  (⌊'n mut Opt⌋,
    Opt)⌋ ; n : &'n mut (Opt |
  Opt) ; m : &'m mut ((⌊'n mut Opt⌋, Opt) |
  ⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : ⊥(&'b &'m mut ((Opt, Opt) | (Opt, Opt))) ; q : ⊥(&'a &'b &'m mut ((Opt, Opt) | (Opt, Opt)))
---
info: y : ⌊'m mut
  (⌊'n mut Opt⌋,
    Opt)⌋ ; n : &'n mut (Opt |
  Opt) ; m : ⌊'b
  (&'m mut ((⌊'n mut Opt⌋, Opt) |
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋))⌋ ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : &'b
  &'m mut ((⌊'n mut Opt⌋, Opt) |
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋) ; q : ⊥(&'a &'b &'m mut ((Opt, Opt) | (Opt, Opt)))
---
info: y : ⌊'m mut
  (⌊'n mut Opt⌋,
    Opt)⌋ ; n : &'n mut (Opt |
  Opt) ; m : ⌊'b
  (&'m mut ((⌊'n mut Opt⌋, Opt) |
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋))⌋ ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : ⌊'a
  (&'b
    &'m mut ((⌊'n mut Opt⌋, Opt) |
      ⌊'r res ((⌊'n mut Opt⌋, Opt) |
        (⌊'n mut Opt⌋,
          Opt))'t(⌊'n mut Opt⌋,
          Opt)⌋))⌋ ; q : &'a
  &'b &'m mut ((⌊'n mut Opt⌋, Opt) | ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋)
---
info: y : ⌊'m mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : &∅ mut (Opt |
  Opt) ; m : ⌊'b
  (&'m mut ((⌊∅ mut Opt⌋, Opt) |
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋))⌋ ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⌊'a
  (&'b
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋))⌋ ; q : &'a
  &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'m mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : &∅ mut (Opt |
  Opt) ; m : ⌊'b
  (&'m mut ((⌊∅ mut Opt⌋, Opt) |
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋))⌋ ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⌊'a
  (&'b
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#0(u32)⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋))⌋ ; q : &'a
  &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'m mut
  (Opt,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : ⌊'b
  (&'m mut ((⌊∅ mut Opt⌋, Opt) |
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋))⌋ ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : &'b
  &'m mut ((⌊∅ mut Opt⌋, Opt) |
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
---
info: y : ⌊'m mut
  (Opt,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : &'m mut ((⌊∅ mut Opt⌋, Opt) |
  ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⊥(&∅
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#0(u32)⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
---
info: y : ⌊'m mut
  (Opt,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : &'m mut ((⌊∅ mut Opt⌋, Opt) |
  ⌊'t mut
    (⌊∅ mut Opt⌋,
      Opt)⌋) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt)) ; x : ⊥(&∅
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#0(u32)⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
---
info: y : ⌊'m mut
  (Opt,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : &'m mut ((⌊∅ mut Opt⌋, Opt) |
  (Opt,
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#0(u32)⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (Opt,
      Opt))) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#0(u32)⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
---
info: y : ⌊'m mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : &∅ mut (Opt |
  Opt) ; m : ⌊'b
  (&'m mut ((⌊∅ mut Opt⌋, Opt) |
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋))⌋ ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⌊'a
  (&'b
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#1()⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋))⌋ ; q : &'a
  &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'m mut
  (Opt,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : ⌊'b
  (&'m mut ((⌊∅ mut Opt⌋, Opt) |
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋))⌋ ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : &'b
  &'m mut ((⌊∅ mut Opt⌋, Opt) |
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#1()⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
---
info: y : ⌊'m mut
  (Opt,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : &'m mut ((⌊∅ mut Opt⌋, Opt) |
  ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⊥(&∅
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#1()⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
---
info: y : ⌊'m mut
  (Opt,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : &'m mut ((⌊∅ mut Opt⌋, Opt) |
  ⌊'t mut
    (⌊∅ mut Opt⌋,
      Opt)⌋) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt)) ; x : ⊥(&∅
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#1()⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
---
info: y : ⌊'m mut
  (Opt,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : &'m mut ((⌊∅ mut Opt⌋, Opt) |
  (Opt,
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#1()⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; m : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (Opt,
      Opt))) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    &'m mut ((⌊∅ mut Opt⌋, Opt) |
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#1()⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; q : ⊥(&∅
    &'b &'m mut ((⌊∅ mut Opt⌋, Opt) | ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y n m r x q
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show y n m r x q
  bc_fresh 'm
  bc_step with 'm 'm
  t9_show y n m r x q
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show y n m r x q
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show y n m r x q
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y n m r x q
  bc_end 'n
  t9_show y n m r x q
  bc_step
  all_goals
    t9_show y n m r x q
    bc_end 'a
    bc_clean
    t9_show y n m r x q
    bc_end 'b
    bc_clean
    t9_show y n m r x q
    bc_end 'r
    bc_clean
    t9_show y n m r x q
    bc_end 't
    bc_clean
    t9_show y n m r x q
    bc_end 'm
    bc_clean
    t9_show y n m r x q
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Tup : Ty := .tuple [.mutLoan none (.adt "Opt" [] []), (.adt "Opt" [] [])]

open BorrowCheck.BC in
abbrev R : Ty := .resLoan (some (.free { name := "r" })) Tup Tup (some (.free { name := "t" })) Tup

open BorrowCheck.BC in
abbrev M : Ty := .mutBorrow (some (.free { name := "m" })) Tup R

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) M)),
  ("x", .shrLoan (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) M)),
  ("r", .resBorrow (some (.free { name := "r" })) Tup (some (.free { name := "t" })) Tup),
  ("m", .shrLoan (some (.free { name := "b" })) M),
  ("n", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("y", .mutLoan (some (.free { name := "m" })) Tup),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "m" }, { name := "r" },
  { name := "t" }] [] [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π1 : Path := ⟨1, [.loan, .deref, .deref, .loan, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev S1Cond : Prop :=
  Env.NoShrAt Ω1 π1 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"x", [.deref, .deref, .tupleField 0]⟩ π1 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"x", [.deref, .deref, .tupleField 0]⟩ π1 Ty.Opt
      (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem s1Cond_false : ¬ S1Cond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · have hP : (P₁ = [] ∧ P₂ = [.deref, .tupleField 0]) ∨ (P₁ = [.deref] ∧ P₂ = [.tupleField 0]) := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp_all
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      cases hok with
      | base he hπ' hpos hlk hτ =>
        simp at he; obtain ⟨rfl, rfl⟩ := he
        simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
        subst hpos
        simp at hlk
        subst hlk
        cases hτ <;> simp_all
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
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : S1Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'n
  bcft_match
  t14_pin

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.S1.s1Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms s1Cond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.S1.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T16.S1

crate BorrowCheck.BL.Corpus.Ledger.T16.TK1 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let x: (Opt, u32);
    let p: &'p mut Opt;
    let r: &'m mut (Opt, u32);

    x = (move o, 0u32);
    p = &two_phase x.0;
    r = &mut x;
    match (*r).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T16.TK1

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: o : Opt ; x : ⊥((Opt, u32)) ; p : ⊥(&'p mut (Opt | Opt)) ; r : ⊥(&'m mut ((Opt, u32) | (Opt, u32)))
---
info: o : ⊥(Opt) ; x : (Opt, u32) ; p : ⊥(&'p mut (Opt | Opt)) ; r : ⊥(&'m mut ((Opt, u32) | (Opt, u32)))
---
info: o : ⊥(Opt) ; x : (⌊'p res (Opt | Opt)'s Opt⌋, u32) ; p : &'p res Opt 's Opt ; r : ⊥(&'m mut ((Opt, u32) | (Opt, u32)))
---
info: o : ⊥(Opt) ; x : ⌊'m mut
  (⌊'p res (Opt | Opt)'s Opt⌋,
    u32)⌋ ; p : &'p res Opt 's Opt ; r : &'m mut ((⌊'p res (Opt | Opt)'s Opt⌋, u32) | (⌊'p res (Opt | Opt)'s Opt⌋, u32))
---
info: o : ⊥(Opt) ; x : ⌊'m mut
  (⌊'p res (Opt | Opt)'s Opt⌋,
    u32)⌋ ; p : &'p res
  Opt 's Opt ; r : &'m mut ((⌊'p res (Opt | Opt)'s Opt⌋, u32) | (⌊'p res (Opt | Opt::#0(u32))'s Opt⌋, u32))
---
info: o : ⊥(Opt) ; x : (⌊'p res (Opt | Opt)'s Opt⌋,
  u32) ; p : &'p res
  Opt 's Opt ; r : ⊥(&∅ mut ((⌊'p res (Opt | Opt)'s Opt⌋, u32) | (⌊'p res (Opt | Opt::#0(u32))'s Opt⌋, u32)))
---
info: o : ⊥(Opt) ; x : (⌊'s mut Opt⌋,
  u32) ; p : &'s mut (Opt |
  Opt) ; r : ⊥(&∅ mut ((⌊'p res (Opt | Opt)'s Opt⌋, u32) | (⌊'p res (Opt | Opt::#0(u32))'s Opt⌋, u32)))
---
info: o : ⊥(Opt) ; x : (Opt,
  u32) ; p : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊'p res (Opt | Opt)'s Opt⌋, u32) | (⌊'p res (Opt | Opt::#0(u32))'s Opt⌋, u32)))
---
info: o : ⊥(Opt) ; x : ⌊'m mut
  (⌊'p res (Opt | Opt)'s Opt⌋,
    u32)⌋ ; p : &'p res
  Opt 's Opt ; r : &'m mut ((⌊'p res (Opt | Opt)'s Opt⌋, u32) | (⌊'p res (Opt | Opt::#1())'s Opt⌋, u32))
---
info: o : ⊥(Opt) ; x : (⌊'p res (Opt | Opt)'s Opt⌋,
  u32) ; p : &'p res
  Opt 's Opt ; r : ⊥(&∅ mut ((⌊'p res (Opt | Opt)'s Opt⌋, u32) | (⌊'p res (Opt | Opt::#1())'s Opt⌋, u32)))
---
info: o : ⊥(Opt) ; x : (⌊'s mut Opt⌋,
  u32) ; p : &'s mut (Opt |
  Opt) ; r : ⊥(&∅ mut ((⌊'p res (Opt | Opt)'s Opt⌋, u32) | (⌊'p res (Opt | Opt::#1())'s Opt⌋, u32)))
---
info: o : ⊥(Opt) ; x : (Opt,
  u32) ; p : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊'p res (Opt | Opt)'s Opt⌋, u32) | (⌊'p res (Opt | Opt::#1())'s Opt⌋, u32)))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show o x p r
  bc_step
  t9_show o x p r
  bc_fresh 'p
  bc_fresh 's
  bc_constraint 'p 's
  bc_step with 'p 's
  t9_show o x p r
  bc_fresh 'm
  bc_step with 'm 'm
  t9_show o x p r
  bc_step
  all_goals
    t9_show o x p r
    bc_end 'm
    bc_clean
    t9_show o x p r
    bc_end 'p
    bc_clean
    t9_show o x p r
    bc_end 's
    bc_clean
    t9_show o x p r
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'p
  bcf_fresh 's
  bcf_constraint 'p 's
  bcf_step with 'p 's
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_step
  all_goals
    bcf_end 'm
    bcf_clean
    bcf_end 'p
    bcf_clean
    bcf_end 's
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.TK1.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.TK1.frag_borrowChecks'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks'

end BorrowCheck.BL.Corpus.Ledger.T16.TK1
