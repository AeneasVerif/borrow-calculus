/- T1 R-CDEAD (the paper's §7.3): `b = &'c mut z; *b = Opt::B; y = (Opt::A(1), move b); p = &'e mut y; r = &'m mut (*p).0;
   q = &'a p; end 'm; match (*p).0; end 'e; end 'a; w = move p`. Choices: `z : Opt` an input (with `z = Opt::A(0)`, `z`
   has type `Opt::A(u32)` and Eval-Assign refuses `*b = Opt::B`: `Compat Opt::B Opt::A`), the promises of `b`, `p`, `r`
   given by hand: `Opt::A(u32)`, `(Opt, &'c mut (Opt::A | Opt::B))` (with `y`'s own type, `end 'e` needs
   `Opt::B ≤ Opt::A(u32)` in the branch `B`), `Opt`. `CDead` returns: BC refuses `end 'c` in both branches, the borrow
   `&'c mut (Opt::A | Opt::B)` in the current types of `w`, `q` and `y`'s loan is not endable (`cdead_not_endable`, from
   `optB_not_le_optA`). `CDeadAbort` ends with `abort` after `w = move p`: BC accepts it (`borrowChecks`); the fragment
   only under `CDeadCond` at the `match` (false). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BC.Proofs.TransFree

crate BorrowCheck.BL.Corpus.Ledger.T1.CDead begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(z: Opt) -> u32 {
    let b: &'c mut Opt;
    let y: (Opt, &'c mut Opt);
    let p: &'e mut (Opt, &'c mut Opt);
    let r: &'m mut Opt;
    let q: &'a &'e mut (Opt, &'c mut Opt);
    let w: &'e mut (Opt, &'c mut Opt);

    b = &mut z;
    *b = Opt::B;
    y = (Opt::A(1u32), move b);
    p = &mut y;
    r = &mut (*p).0;
    q = &p;
    match (*p).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    w = move p;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T1.CDead

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_solve: cannot prove the equality
  [&'c mut (Opt::#0(u32) | Opt::#1())][_fvar.2364110] =
    BC.Ty.adt ?_ (List.map BC.LftVar.ofOpt ?_) ?_
---
error: bc_solve: cannot prove the equality
  [&'c mut (Opt::#0(u32) | Opt::#1())][_fvar.4702243] =
    BC.Ty.adt ?_ (List.map BC.LftVar.ofOpt ?_) ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'c
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bc_step
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .tuple [.adt "Opt" [] [],
      .mutBorrow (some (.free { name := "c" })) (.cons "Opt" 0 [] [.lit (.int .u32)]) (.cons "Opt" 1 [] [])])
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'm
  bc_step
  · bc_end 'e
    bc_end 'a
    bc_step
    bc_step
    bc_end 'c
  · bc_end 'e
    bc_end 'a
    bc_step
    bc_step
    bc_end 'c

open BorrowCheck.BC in
theorem optB_wf (Δ : TyVarCtx) : Ty.WellFormed decls Δ (.cons "Opt" 1 [] []) := by
  refine .cons (T_d := Ty.Opt) rfl (by simp) (by bc_solve) rfl (by decide) (by rfl) rfl (by simp) (by simp)

open BorrowCheck.BC in
theorem optB_not_le_optA (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) :
    ¬ Subtype decls Δ Γ Α (.cons "Opt" 1 [] []) (.cons "Opt" 0 [] [.lit (.int .u32)]) := by
  intro h
  have h' := h.toTransFree wellFormed' (optB_wf Δ)
  clear h
  cases h' <;> simp_all
  omega

open BorrowCheck.BC in
/-- The current type of `w` (and of `p`, `q`, `y`'s loan) holds `&'c mut (Opt::A | Opt::B)`: once `'c` is dead it is
    not endable, so Reorg-EndLifetimes refuses every set of lifetimes containing `'c`. -/
theorem cdead_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "c" }))
    (α : Option LftVar) (τ_p τ₀ : Ty) :
    ¬ Ty.Endable decls Δ Γ (.mutBorrow α τ_p (.tuple [τ₀, .mutBorrow (some (.free { name := "c" }))
      (.cons "Opt" 0 [] [.lit (.int .u32)]) (.cons "Opt" 1 [] [])])) := by
  intro h
  have h₁ : Ty.Endable decls Δ Γ (.tuple [τ₀, .mutBorrow (some (.free { name := "c" }))
      (.cons "Opt" 0 [] [.lit (.int .u32)]) (.cons "Opt" 1 [] [])]) := by
    cases h <;> simp_all
  have h₂ : Ty.Endable decls Δ Γ (.mutBorrow (some (.free { name := "c" }))
      (.cons "Opt" 0 [] [.lit (.int .u32)]) (.cons "Opt" 1 [] [])) := by
    cases h₁ with
    | tuple e hs => cases e; exact hs 1 (by simp)
    | _ => simp_all
  have h₃ : LftDead Γ (some { name := "c" }) → Subtype decls Δ Γ ∅ (.cons "Opt" 1 [] [])
      (.cons "Opt" 0 [] [.lit (.int .u32)]) := by
    cases h₂ with
    | @mutBorrow _ α' _ _ e hs _ =>
      simp only [Ty.mutBorrow.injEq] at e
      obtain ⟨hα, rfl, rfl⟩ := e
      cases α' with
      | none => simp at hα
      | some c' =>
        simp at hα
        subst hα
        exact hs
    | _ => simp_all
  exact optB_not_le_optA Δ Γ ∅ (h₃ hd)

end BorrowCheck.BL.Corpus.Ledger.T1.CDead

crate BorrowCheck.BL.Corpus.Ledger.T1.CDeadAbort begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(z: Opt) -> u32 {
    let b: &'c mut Opt;
    let y: (Opt, &'c mut Opt);
    let p: &'e mut (Opt, &'c mut Opt);
    let r: &'m mut Opt;
    let q: &'a &'e mut (Opt, &'c mut Opt);
    let w: &'e mut (Opt, &'c mut Opt);

    b = &mut z;
    *b = Opt::B;
    y = (Opt::A(1u32), move b);
    p = &mut y;
    r = &mut (*p).0;
    q = &p;
    match (*p).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    w = move p;
    abort;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T1.CDeadAbort

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'c
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bc_step
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .tuple [.adt "Opt" [] [],
      .mutBorrow (some (.free { name := "c" })) (.cons "Opt" 0 [] [.lit (.int .u32)]) (.cons "Opt" 1 [] [])])
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'm
  bc_step
  · bc_end 'e
    bc_end 'a
    bc_step
    bc_step
    bc_step
  · bc_end 'e
    bc_end 'a
    bc_step
    bc_step
    bc_step

open BorrowCheck.BC in
abbrev tyOpt : Ty := .adt "Opt" [] []

open BorrowCheck.BC in
abbrev tyAB : Ty := .mutBorrow (some (.free { name := "c" })) (.cons "Opt" 0 [] [.lit (.int .u32)]) (.cons "Opt" 1 [] [])

open BorrowCheck.BC in
abbrev tyE : Ty := .mutBorrow (some (.free { name := "e" })) (.tuple [tyOpt, tyAB]) (.tuple [.mutLoan none tyOpt, tyAB])

open BorrowCheck.BC in
abbrev Ωc : Env := ⟨[
  ("w", .bot (.mutBorrow (some (.free { name := "e" })) (.tuple [tyOpt, .mutBorrow (some (.free { name := "c" })) tyOpt tyOpt])
    (.tuple [tyOpt, .mutBorrow (some (.free { name := "c" })) tyOpt tyOpt]))),
  ("q", .shrBorrow (some (.free { name := "a" })) tyE),
  ("r", .mutBorrow none tyOpt (.cons "Opt" 0 [] [.lit (.int .u32)])),
  ("p", .shrLoan (some (.free { name := "a" })) tyE),
  ("y", .mutLoan (some (.free { name := "e" })) (.tuple [tyOpt, tyAB])),
  ("b", .bot tyAB),
  ("z", .mutLoan (some (.free { name := "c" })) (.cons "Opt" 0 [] [.lit (.int .u32)])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γc : LftCtx :=
  Tactics.LftCtx.ofLists [{ name := "a" }, { name := "c" }, { name := "e" }] [] [] (by decide) (by decide)

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match (*p).0`. -/
abbrev CDeadCond : Prop :=
  Env.NoShrAt Ωc ⟨3, [.loan, .deref, .field 0, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γc Ωc ⟨"p", [.deref, .tupleField 0]⟩
      ⟨3, [.loan, .deref, .field 0, .loan]⟩ tyOpt ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γc Ωc ⟨"p", [.deref, .tupleField 0]⟩
      ⟨3, [.loan, .deref, .field 0, .loan]⟩ Ty.Opt tyOpt

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : CDeadCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "c" } : Lifetime)) (β := ({ name := "c" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcf_step
  bcf_step
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .tuple [.adt "Opt" [] [],
      .mutBorrow (some (.free { name := "c" })) (.cons "Opt" 0 [] [.lit (.int .u32)]) (.cons "Opt" 1 [] [])])
  bcf_fresh 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "m" } : Lifetime)) (β := ({ name := "m" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'm
  bcft_match
  all_goals
    bcf_end 'e
    bcf_end 'a
    bcf_step
    bcf_step
    bcf_step


open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem cDeadCond_false : ¬ CDeadCond := by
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
    · simp only [List.cons_append, List.cons.injEq] at hp
      rcases P₁ with _ | ⟨y, P₁⟩ <;> simp at hp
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
info: 'BorrowCheck.BL.Corpus.Ledger.T1.CDeadAbort.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.CDeadAbort.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.CDeadAbort.cDeadCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cDeadCond_false

end BorrowCheck.BL.Corpus.Ledger.T1.CDeadAbort
