/- T7 L2, L1 without the detour through `f`: `y = Opt::A(0); p = &'e mut y` (promise `Opt::A(u32)`); widened;
   `r = &'m mut *p; end 'm; t = (move p, 0u32); qt = &'c t; match *(*qt).0 { A => { end 'c;
   match *(t.0) { A => { end 'e; return }, B => abort } }, B => abort }`.
   BC accepts it (`borrowChecks`): `qt` by BC's own choice, Fresh at the base of `t`,
   `t : ⌊'c (&'e mut (Opt::A(u32) | ⌊∅ mut Opt⌋), u32)⌋`; the first `match` walks Deref-SharedBorrow, Field-Tuple,
   Deref-MutableBorrow, Enter-MutableLoan(∅), scrutinee `Opt`, and narrows `qt`'s copy only; `t`'s copy is narrowed by
   the second `match` (Enter-SharedLoan(∅), Field-Tuple, Deref-MutableBorrow, Enter-MutableLoan(∅)).
   Without the second `match`, `end 'e` is refused (`t_not_endable`). The fragment: inside (`frag_borrowChecks`):
   the first `match` by MatchShrOk given by hand (`cond1`), and a clean after `end 'c` before the second `match`. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T4Tac
import BorrowCheck.BC.Proofs.TransFree

crate BorrowCheck.BL.Corpus.Ledger.T7.L2 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: Opt;
    let p: &'e mut Opt;
    let r: &'m mut Opt;
    let t: (&'e mut Opt, u32);
    let qt: &'c (&'e mut Opt, u32);

    y = Opt::A(0u32);
    p = &mut y;
    r = &mut *p;
    t = (move p, 0u32);
    qt = &t;
    match *((*qt).0) {
      Opt::A => {
        match *(t.0) {
          Opt::A => {
            @out = 0u32;
            return;
          },
          Opt::B => {
            abort;
          },
        }
      },
      Opt::B => {
        abort;
      },
    }
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T7.L2

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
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
  bc_end 'm
  bc_step
  bc_fresh 'c
  bc_step with 'c 'c
  bc_step
  bc_end 'c
  bc_step
  bc_end 'e
  bc_clean
  bc_step
  bc_run

open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
abbrev τe : Ty := .mutBorrow (some (.free { name := "e" })) tyA (.mutLoan none (.adt "Opt" [] []))

open BorrowCheck.BC in
abbrev τT : Ty := .tuple [τe, .lit (.int .u32)]

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "c" }, { name := "e" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("qt", .shrBorrow (some (.free { name := "c" })) τT),
  ("t", .shrLoan (some (.free { name := "c" })) τT),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .bot τe),
  ("y", .mutLoan (some (.free { name := "e" })) tyA),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev Cond1 : Prop :=
  Env.NoShrAt Ω1 ⟨0, [.deref, .field 0, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"qt", [.deref, .tupleField 0, .deref]⟩
      ⟨0, [.deref, .field 0, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"qt", [.deref, .tupleField 0, .deref]⟩
      ⟨0, [.deref, .field 0, .deref, .loan]⟩ Ty.Opt (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem cond1 : Cond1 :=
  Or.inr (Or.inl ⟨[], [.tupleField 0, .deref], ⟨0, []⟩, [.field 0, .deref, .loan], { name := "c" },
    τT, _, rfl, rfl, .base rfl rfl rfl rfl (.base rfl rfl),
    .field (i := 0) (by simp) (.mut (.mutLoan (α := none) (.emptyDead rfl) .base))⟩)

set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : Cond1) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcft_widen p
  bcf_fresh 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "m" } : Lifetime)) (β := ({ name := "m" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_end 'm
  bcf_step
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcft_match
  bcf_end 'c
  bcf_clean
  bcft_match
  bcf_end 'e
  bcf_clean
  bcf_step
  bcf_run

theorem frag_borrowChecks : decls.FragChecks := frag_borrowChecks_of_match cond1

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T7.L2.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T7.L2.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T7.L2

crate BorrowCheck.BL.Corpus.Ledger.T7.L2Ret begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: Opt;
    let p: &'e mut Opt;
    let r: &'m mut Opt;
    let t: (&'e mut Opt, u32);
    let qt: &'c (&'e mut Opt, u32);

    y = Opt::A(0u32);
    p = &mut y;
    r = &mut *p;
    t = (move p, 0u32);
    qt = &t;
    match *((*qt).0) {
      Opt::A => {
        @out = 0u32;
        return;
      },
      Opt::B => {
        abort;
      },
    }
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T7.L2Ret

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_solve: cannot prove the equality
  BC.Ty.replaceDead (killSetB Γ⟨live 'c 'e⟩ ['e].toFinset) ?_ Opt = BC.Ty.fnPtr ?_ ?_ ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_end 'm
  bc_step
  bc_fresh 'c
  bc_step with 'c 'c
  bc_step
  bc_end 'e

/--
error: bc_solve: cannot prove the equality
  BC.Ty.replaceDead (killSetB Γ⟨live 'e⟩ ['e].toFinset) ?_ Opt = BC.Ty.fnPtr ?_ ?_ ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_end 'm
  bc_step
  bc_fresh 'c
  bc_step with 'c 'c
  bc_step
  bc_end 'c
  bc_end 'e

open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
abbrev τe : Ty := .mutBorrow (some (.free { name := "e" })) tyA (.mutLoan none (.adt "Opt" [] []))

open BorrowCheck.BC in
abbrev τT : Ty := .tuple [τe, .lit (.int .u32)]

open BorrowCheck.BC in
theorem X_wf (Δ : TyVarCtx) : Ty.WellFormed decls Δ (.mutLoan none (.adt "Opt" [] [])) := by
  refine .mutLoan (α := none) rfl ?_
  exact .adt (αs := []) (T_d := Ty.Opt) rfl rfl rfl rfl (by simp)

open BorrowCheck.BC in
theorem X_not_le_A_tf (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) : ¬ SubtypeTF decls Δ Γ Α (.adt "Opt" [] []) tyA := by
  intro h
  cases h <;> simp_all [DeclCtx.HasTypeDecl]
  obtain ⟨-, rfl⟩ := ‹"Opt" = _ ∧ Ty.Opt = _›
  exact absurd ‹Ty.Opt.constructors.length = 1› (by decide)

open BorrowCheck.BC in
theorem X_not_le_A (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) : ¬ Subtype decls Δ Γ Α (.mutLoan none (.adt "Opt" [] [])) tyA := by
  intro h
  have h' := h.toTransFree wellFormed' (X_wf Δ)
  clear h
  cases h' <;> simp_all
  rename_i hs he ht
  obtain ⟨-, rfl⟩ := he
  subst ht
  exact X_not_le_A_tf Δ Γ Α hs

open BorrowCheck.BC in
theorem τe_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" })) :
    ¬ Ty.Endable decls Δ Γ τe := by
  intro h
  cases h with
  | @mutBorrow _ α' _ _ e hs _ =>
    simp only [Ty.mutBorrow.injEq] at e
    obtain ⟨hα, rfl, rfl⟩ := e
    cases α' with
    | none => simp at hα
    | some c' =>
      simp at hα
      subst hα
      exact X_not_le_A Δ Γ ∅ (hs hd)
  | _ => simp_all

open BorrowCheck.BC in
/-- `t`'s own copy, under its share live or ended, is not endable once `'e` is dead. -/
theorem t_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" })) (α : Option LftVar) :
    ¬ Ty.Endable decls Δ Γ (.shrLoan α τT) := by
  intro h
  cases h with
  | shrLoan e hc =>
    simp only [Ty.shrLoan.injEq] at e
    obtain ⟨-, rfl⟩ := e
    cases hc with
    | tuple e hs =>
      simp only [Ty.tuple.injEq] at e
      subst e
      exact τe_not_endable Δ Γ hd (hs 0 (by simp))
    | _ => simp_all
  | _ => simp_all

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T7.L2Ret.t_not_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t_not_endable

end BorrowCheck.BL.Corpus.Ledger.T7.L2Ret
