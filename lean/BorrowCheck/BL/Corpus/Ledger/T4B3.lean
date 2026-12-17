/- T4 B3, the neighbour: two borrows of B1's kind (promise `Opt::A(u32)`, current re-typed to `Opt`, each reborrowed
   and the reborrow ended), `t = (move p1, move p2)`, `q = &'a t`, `match *t.0`. With `return` in branch A only, BC
   refuses `end 'g` (`B3Single`, `t_not_endable`: the second borrow was never matched). Completed with a nested
   `match *t.1` in branch A, BC accepts it with distinct lifetimes (`B3`) and with one lifetime for both (`B3One`).
   The fragment refuses both at the first `match`: conditional on `TCond` at both matches (false, `tCond_false`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T4Tac
import BorrowCheck.BC.Proofs.TransFree

crate BorrowCheck.BL.Corpus.Ledger.T4.B3 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y1: Opt;
    let y2: Opt;
    let p1: &'e mut Opt;
    let p2: &'g mut Opt;
    let r1: &'m mut Opt;
    let r2: &'n mut Opt;
    let t: (&'e mut Opt, &'g mut Opt);
    let q: &'a (&'e mut Opt, &'g mut Opt);

    y1 = Opt::A(0u32);
    y2 = Opt::A(0u32);
    p1 = &mut y1;
    r1 = &mut *p1;
    p2 = &mut y2;
    r2 = &mut *p2;
    t = (move p1, move p2);
    q = &t;
    match *(t.0) {
      Opt::A => {
        match *(t.1) {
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

namespace BorrowCheck.BL.Corpus.Ledger.T4.B3

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p1
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_end 'm
  bc_fresh 'g
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "g" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "g" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p2
  bc_fresh 'n
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "n" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "n" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_end 'n
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_step
  bc_end 'e 'g
  bc_end 'a
  bc_clean
  bc_step
  bc_run


open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
abbrev τb (L : String) (c : Ty) : Ty := .mutBorrow (some (.free { name := L })) tyA c

open BorrowCheck.BC in
abbrev lOpt : Ty := .mutLoan none (.adt "Opt" [] [])

open BorrowCheck.BC in
abbrev lA : Ty := .mutLoan none tyA

open BorrowCheck.BC in
abbrev ΩT (L : String) (c₀ c₁ : Ty) : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.tuple [τb "e" lOpt, τb L lOpt])),
  ("t", .shrLoan (some (.free { name := "a" })) (.tuple [τb "e" c₀, τb L c₁])),
  ("r2", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("r1", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p2", .bot (τb L lOpt)),
  ("p1", .bot (τb "e" lOpt)),
  ("y2", .mutLoan (some (.free { name := L })) tyA),
  ("y1", .mutLoan (some (.free { name := "e" })) tyA),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match *t.k`. -/
abbrev TCond (Γ : LftCtx) (L : String) (c₀ : Ty) (k : Nat) : Prop :=
  Env.NoShrAt (ΩT L c₀ lOpt) ⟨1, [.loan, .field k, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ (ΩT L c₀ lOpt) ⟨"t", [.tupleField k, .deref]⟩
      ⟨1, [.loan, .field k, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ (ΩT L c₀ lOpt) ⟨"t", [.tupleField k, .deref]⟩
      ⟨1, [.loan, .field k, .deref, .loan]⟩ Ty.Opt (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem tCond_false (Γ : LftCtx) (L : String) (c₀ : Ty) (k : Nat) (hk : k < 2) : ¬ TCond Γ L c₀ k := by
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
    · rcases P₁ with _ | ⟨y, P₁⟩
      · simp at hp; obtain ⟨rfl, rfl⟩ := hp
        cases hok with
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
      rename_i hl
      rcases k with _ | _ | k
      · simp at hl; cases hl
      · simp at hl; cases hl
      · omega

open BorrowCheck.BC in
abbrev ΓT : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "e" }, { name := "g" }] [] [] (by decide) (by decide)

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h₀ : TCond ΓT "g" lOpt 0) (h₁ : TCond ΓT "g" lA 1) :
    decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_step
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcft_widen p1
  bcf_fresh 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "m" } : Lifetime)) (β := ({ name := "m" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_end 'm
  bcf_fresh 'g
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "g" } : Lifetime)) (β := ({ name := "g" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcft_widen p2
  bcf_fresh 'n
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "n" } : Lifetime)) (β := ({ name := "n" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_end 'n
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcft_match
  bcft_match
  bcf_end 'e 'g
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B3.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B3.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B3.tCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tCond_false

end BorrowCheck.BL.Corpus.Ledger.T4.B3

crate BorrowCheck.BL.Corpus.Ledger.T4.B3Single begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y1: Opt;
    let y2: Opt;
    let p1: &'e mut Opt;
    let p2: &'g mut Opt;
    let r1: &'m mut Opt;
    let r2: &'n mut Opt;
    let t: (&'e mut Opt, &'g mut Opt);
    let q: &'a (&'e mut Opt, &'g mut Opt);

    y1 = Opt::A(0u32);
    y2 = Opt::A(0u32);
    p1 = &mut y1;
    r1 = &mut *p1;
    p2 = &mut y2;
    r2 = &mut *p2;
    t = (move p1, move p2);
    q = &t;
    match *(t.0) {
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


namespace BorrowCheck.BL.Corpus.Ledger.T4.B3Single

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_solve: cannot prove the equality
  BC.Ty.replaceDead (killSetB Γ⟨live 'a 'g⟩ ['g].toFinset) ?_ Opt =
    BC.Ty.fnPtr ?_ ?_ ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p1
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_end 'm
  bc_fresh 'g
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "g" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "g" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p2
  bc_fresh 'n
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "n" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "n" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_end 'n
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_end 'e
  bc_end 'g

open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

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
theorem X_not_le_A (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) :
    ¬ Subtype decls Δ Γ Α (.mutLoan none (.adt "Opt" [] [])) tyA := by
  intro h
  have h' := h.toTransFree wellFormed' (X_wf Δ)
  clear h
  cases h' <;> simp_all
  rename_i hs he ht
  obtain ⟨-, rfl⟩ := he
  subst ht
  exact X_not_le_A_tf Δ Γ Α hs

open BorrowCheck.BC in
/-- `t`'s type at `end 'g`: its second field `&'g mut (Opt::A(u32) | ⌊∅ mut Opt⌋)` is not endable once `'g` is dead. -/
theorem t_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "g" })) (α : Option LftVar)
    (τ₀ : Ty) :
    ¬ Ty.Endable decls Δ Γ (.shrLoan α (.tuple [τ₀,
      .mutBorrow (some (.free { name := "g" })) tyA (.mutLoan none (.adt "Opt" [] []))])) := by
  intro h
  have h₁ : Ty.Endable decls Δ Γ (.tuple [τ₀,
      .mutBorrow (some (.free { name := "g" })) tyA (.mutLoan none (.adt "Opt" [] []))]) := by
    cases h <;> simp_all
  have h₂ : Ty.Endable decls Δ Γ (.mutBorrow (some (.free { name := "g" })) tyA (.mutLoan none (.adt "Opt" [] []))) := by
    cases h₁ with
    | tuple e hs => cases e; exact hs 1 (by simp)
    | _ => simp_all
  cases h₂ with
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

end BorrowCheck.BL.Corpus.Ledger.T4.B3Single

crate BorrowCheck.BL.Corpus.Ledger.T4.B3One begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y1: Opt;
    let y2: Opt;
    let p1: &'e mut Opt;
    let p2: &'e mut Opt;
    let r1: &'m mut Opt;
    let r2: &'n mut Opt;
    let t: (&'e mut Opt, &'e mut Opt);
    let q: &'a (&'e mut Opt, &'e mut Opt);

    y1 = Opt::A(0u32);
    y2 = Opt::A(0u32);
    p1 = &mut y1;
    r1 = &mut *p1;
    p2 = &mut y2;
    r2 = &mut *p2;
    t = (move p1, move p2);
    q = &t;
    match *(t.0) {
      Opt::A => {
        match *(t.1) {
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


namespace BorrowCheck.BL.Corpus.Ledger.T4.B3One

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p1
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_end 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p2
  bc_fresh 'n
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "n" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "n" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_end 'n
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_step
  bc_end 'e
  bc_end 'a
  bc_clean
  bc_step
  bc_run


open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
abbrev τb (L : String) (c : Ty) : Ty := .mutBorrow (some (.free { name := L })) tyA c

open BorrowCheck.BC in
abbrev lOpt : Ty := .mutLoan none (.adt "Opt" [] [])

open BorrowCheck.BC in
abbrev lA : Ty := .mutLoan none tyA

open BorrowCheck.BC in
abbrev ΩT (L : String) (c₀ c₁ : Ty) : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.tuple [τb "e" lOpt, τb L lOpt])),
  ("t", .shrLoan (some (.free { name := "a" })) (.tuple [τb "e" c₀, τb L c₁])),
  ("r2", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("r1", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p2", .bot (τb L lOpt)),
  ("p1", .bot (τb "e" lOpt)),
  ("y2", .mutLoan (some (.free { name := L })) tyA),
  ("y1", .mutLoan (some (.free { name := "e" })) tyA),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match *t.k`. -/
abbrev TCond (Γ : LftCtx) (L : String) (c₀ : Ty) (k : Nat) : Prop :=
  Env.NoShrAt (ΩT L c₀ lOpt) ⟨1, [.loan, .field k, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ (ΩT L c₀ lOpt) ⟨"t", [.tupleField k, .deref]⟩
      ⟨1, [.loan, .field k, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ (ΩT L c₀ lOpt) ⟨"t", [.tupleField k, .deref]⟩
      ⟨1, [.loan, .field k, .deref, .loan]⟩ Ty.Opt (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem tCond_false (Γ : LftCtx) (L : String) (c₀ : Ty) (k : Nat) (hk : k < 2) : ¬ TCond Γ L c₀ k := by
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
    · rcases P₁ with _ | ⟨y, P₁⟩
      · simp at hp; obtain ⟨rfl, rfl⟩ := hp
        cases hok with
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
      rename_i hl
      rcases k with _ | _ | k
      · simp at hl; cases hl
      · simp at hl; cases hl
      · omega

open BorrowCheck.BC in
abbrev ΓT : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "e" }] [] [] (by decide) (by decide)

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h₀ : TCond ΓT "e" lOpt 0) (h₁ : TCond ΓT "e" lA 1) :
    decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_step
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcft_widen p1
  bcf_fresh 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "m" } : Lifetime)) (β := ({ name := "m" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_end 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcft_widen p2
  bcf_fresh 'n
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "n" } : Lifetime)) (β := ({ name := "n" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_end 'n
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcft_match
  bcft_match
  bcf_end 'e
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B3One.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B3One.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B3One.tCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tCond_false

end BorrowCheck.BL.Corpus.Ledger.T4.B3One
