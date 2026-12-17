/- T14 item 4, P4′ and P4″ of `stack-attack.md` §5: `p = &two_phase o` (Rv-ReservedBorrow, `α = 'a ≤ β = 'b`, `τ_p = Opt`,
   `τ_f` a reservation `⌊'b res (Opt | Opt) 'y Opt⌋` (P4′) or `⌊'a res (Opt | Opt) 'y Opt⌋` (P4″)), `s = &'b o` by Fresh at
   the base (the share at `'b`), `match o` (Enter-SharedLoan('b), Enter-ReservedLoan('a)). BC accepts both
   (`borrowChecks`, types printed after each statement). By hand, as in T6S1: the `Compat` premises, the activations
   (`p4_act1`, `p4_act2`: Subtype-ReservedBorrow-Activate, Subtype-SharedLoan over Subtype-ReservedLoan-Activate), and
   in P4′ the `Endable` premise of `end 'b` (`Opt ≤ τ_f` with `'b` dead: Subtype-MutableLoan-Right, then
   Subtype-ReservedLoan-Dead-Right), which BC's solver does not find; in P4′ `'y` is ended before `'b`. The fragment
   replays the borrow and the share and stops at the `match`: the first open goal is the premise it adds there
   (pinned, `t14_pin`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T14Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T14.P4a begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let p: &'a mut Opt;
    let s: &'b Opt;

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

namespace BorrowCheck.BL.Corpus.Ledger.T14.P4a

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC in
abbrev τf : Ty := .resLoan (some (.free { name := "b" })) (.adt "Opt" [] []) (.adt "Opt" [] [])
  (some (.free { name := "y" })) (.adt "Opt" [] [])

open BorrowCheck.BC in
theorem compat_τf : Compat decls (.adt "Opt" [] []) τf := .symm (.resLoan (α := some ⟨"b"⟩) (β := some ⟨"y"⟩) (by rfl) .refl .refl .refl)

open BorrowCheck.BC in
theorem compat_s : Compat decls (.shrBorrow (some (.free { name := "b" }))
    (.resLoan (some (.free { name := "a" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "b" })) τf))
    (.bot (.shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] []))) :=
  .symm (.bot rfl (.shrBorrow (α := some ⟨"b"⟩) (β := some ⟨"b"⟩) (by rfl) (by rfl)
    (.symm (.resLoan (α := some ⟨"a"⟩) (β := some ⟨"b"⟩) (by rfl) .refl compat_τf .refl))))

open BorrowCheck.BC in
def act1 (Ω : Env) : Env :=
  T6.setTy "o" (.shrLoan (some (.free { name := "b" })) (.mutLoan (some (.free { name := "b" })) τf))
    (T6.setTy "p" (.mutBorrow (some (.free { name := "b" })) τf (.adt "Opt" [] [])) Ω)

elab "p4_act1" : tactic => T6.subtypeLeave act1

open BorrowCheck.BC in
def act2 (Ω : Env) : Env :=
  T6.setTy "o" (.shrLoan none (.mutLoan none (.mutLoan none (.adt "Opt" [] []))))
    (T6.setTy "p" (.mutBorrow none T6.τf0 T6.τf0) Ω)

elab "p4_act2" : tactic => T6.subtypeLeave act2

/--
info: o : ⌊'a res (Opt | Opt)'b⌊'b res (Opt | Opt)'y Opt⌋⌋ ; p : &'a res Opt 'b(⌊'b res (Opt | Opt)'y Opt⌋) ; s : ⊥(&'b Opt)
---
info: o : ⌊'b
  (⌊'a res (Opt |
    Opt)'b⌊'b res (Opt |
      Opt)'y
        Opt⌋⌋)⌋ ; p : &'a res
  Opt 'b(⌊'b res (Opt | Opt)'y Opt⌋) ; s : &'b ⌊'a res (Opt | Opt)'b⌊'b res (Opt | Opt)'y Opt⌋⌋
---
info: o : ⌊'b
  (⌊'b mut
    ⌊'b res (Opt |
      Opt)'y
        Opt⌋⌋)⌋ ; p : &'b mut (⌊'b res (Opt | Opt)'y Opt⌋ |
  Opt) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊'b res (Opt | Opt)'y Opt⌋⌋
---
info: o : ⌊'b
  (⌊'b mut
    ⌊'b res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &'b mut (⌊'b res (Opt | Opt)∅Opt⌋ |
  Opt) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊'b res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊∅
  (⌊∅ mut
    ⌊∅ res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ | Opt) ; s : &∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊∅
  (⌊∅ mut
    ⌊∅ mut
      Opt⌋⌋)⌋ ; p : &∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
  ⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : Opt ; p : ⊥(&∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
    ⌊∅ res (Opt | Opt)∅Opt⌋)) ; s : ⊥(&∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋)
---
info: o : ⌊'b
  (⌊'b mut
    ⌊'b res (Opt |
      Opt)'y
        Opt⌋⌋)⌋ ; p : &'b mut (⌊'b res (Opt | Opt)'y Opt⌋ |
  Opt) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊'b res (Opt | Opt)'y Opt⌋⌋
---
info: o : ⌊'b
  (⌊'b mut
    ⌊'b res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &'b mut (⌊'b res (Opt | Opt)∅Opt⌋ |
  Opt) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊'b res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊∅
  (⌊∅ mut
    ⌊∅ res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ | Opt) ; s : &∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊∅
  (⌊∅ mut
    ⌊∅ mut
      Opt⌋⌋)⌋ ; p : &∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
  ⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : Opt ; p : ⊥(&∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
    ⌊∅ res (Opt | Opt)∅Opt⌋)) ; s : ⊥(&∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'y
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bct_step_by BorrowCheck.BC.EvalRv.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)
    rfl ?_ ?_ ?_ ?_ compat_τf
  t9_show o p s
  t6_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) using compat_s
  t9_show o p s
  bc_step
  all_goals
    bc_end 'a
    p4_act1
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      · exact BorrowCheck.BC.SubtypeM.resBorrowActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl)
            (by decide) (by bc_solve)
      · refine BorrowCheck.BC.SubtypeM.shrLoan (α := some ⟨"b"⟩) (β := some ⟨"b"⟩) (by rfl) (by rfl)
          BorrowCheck.BC.LftLe.refl ?_
        refine BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl) (by decide)
          (by bc_solve) ?_ (by bc_solve)
        exact .symm (.resLoan (α := some ⟨"b"⟩) (β := some ⟨"y"⟩) (by rfl) .refl .refl (.symm (by bc_solve)))
    t9_show o p s
    bc_end 'y
    t9_show o p s
    t9_end_open 'b
    · intro x τ h
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · bc_solve
      · refine BorrowCheck.BC.Ty.Endable.mutBorrow (α := some { name := "b" }) rfl (fun _ => ?_) (by bc_solve)
        exact .trans (.mutLoanRight (α := none) (by rfl) .refl)
          (.resLoanDeadRight (α := some ⟨"b"⟩) (β := none) (by rfl) (by rfl) (by decide) (by bc_solve) .refl .refl)
      · bc_solve
      · bc_solve
    t9_show o p s
    p4_act2
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      · exact .mutBorrow (α := none) (β := none) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl .refl
          (.trans (.mutLoanRight (α := none) (by rfl) .refl)
            (.resLoanDeadRight (α := none) (β := none) (by rfl) (by rfl) (by decide) (by bc_solve) .refl .refl))
      · refine .shrLoan (α := none) (β := none) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl ?_
        refine .mutLoan (α := none) (β := none) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl ?_
        exact BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := none) (by rfl) (by rfl) (by decide)
          (by bc_solve) .refl (by bc_solve)
    t9_show o p s
    bc_clean
    t9_show o p s
    bc_step
    bc_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T14.P4a.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T14.P4a

crate BorrowCheck.BL.Corpus.Ledger.T14.P4b begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let p: &'a mut Opt;
    let s: &'b Opt;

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

namespace BorrowCheck.BL.Corpus.Ledger.T14.P4b

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC in
abbrev τf : Ty := .resLoan (some (.free { name := "a" })) (.adt "Opt" [] []) (.adt "Opt" [] [])
  (some (.free { name := "y" })) (.adt "Opt" [] [])

open BorrowCheck.BC in
theorem compat_τf : Compat decls (.adt "Opt" [] []) τf := .symm (.resLoan (α := some ⟨"a"⟩) (β := some ⟨"y"⟩) (by rfl) .refl .refl .refl)

open BorrowCheck.BC in
theorem compat_s : Compat decls (.shrBorrow (some (.free { name := "b" }))
    (.resLoan (some (.free { name := "a" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "b" })) τf))
    (.bot (.shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] []))) :=
  .symm (.bot rfl (.shrBorrow (α := some ⟨"b"⟩) (β := some ⟨"b"⟩) (by rfl) (by rfl)
    (.symm (.resLoan (α := some ⟨"a"⟩) (β := some ⟨"b"⟩) (by rfl) .refl compat_τf .refl))))

open BorrowCheck.BC in
def act1 (Ω : Env) : Env :=
  T6.setTy "o" (.shrLoan (some (.free { name := "b" })) (.mutLoan (some (.free { name := "b" })) T6.τf0))
    (T6.setTy "p" (.mutBorrow (some (.free { name := "b" })) T6.τf0 T6.τf0) Ω)

elab "p4_act1" : tactic => T6.subtypeLeave act1

open BorrowCheck.BC in
def act2 (Ω : Env) : Env :=
  T6.setTy "o" (.shrLoan none (.mutLoan none (.mutLoan none (.adt "Opt" [] [])))) Ω

elab "p4_act2" : tactic => T6.subtypeLeave act2

/--
info: o : ⌊'a res (Opt | Opt)'b⌊'a res (Opt | Opt)'y Opt⌋⌋ ; p : &'a res Opt 'b(⌊'a res (Opt | Opt)'y Opt⌋) ; s : ⊥(&'b Opt)
---
info: o : ⌊'b
  (⌊'a res (Opt |
    Opt)'b⌊'a res (Opt |
      Opt)'y
        Opt⌋⌋)⌋ ; p : &'a res
  Opt 'b(⌊'a res (Opt | Opt)'y Opt⌋) ; s : &'b ⌊'a res (Opt | Opt)'b⌊'a res (Opt | Opt)'y Opt⌋⌋
---
info: o : ⌊'b
  (⌊∅ res (Opt |
    Opt::#0(u32))'b⌊∅ res (Opt |
      Opt)'y
        Opt⌋⌋)⌋ ; p : &∅ res Opt 'b(⌊∅ res (Opt | Opt)'y Opt⌋) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊∅ res (Opt | Opt)'y Opt⌋⌋
---
info: o : ⌊'b
  (⌊∅ res (Opt |
    Opt::#0(u32))'b⌊∅ res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &∅ res Opt 'b(⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊'b
  (⌊'b mut
    ⌊∅ res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &'b mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
  ⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊∅
  (⌊∅ mut
    ⌊∅ res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
  ⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊∅
  (⌊∅ mut
    ⌊∅ mut
      Opt⌋⌋)⌋ ; p : &∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
  ⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : Opt ; p : ⊥(&∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
    ⌊∅ res (Opt | Opt)∅Opt⌋)) ; s : ⊥(&∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋)
---
info: o : ⌊'b
  (⌊∅ res (Opt |
    Opt::#1())'b⌊∅ res (Opt |
      Opt)'y
        Opt⌋⌋)⌋ ; p : &∅ res Opt 'b(⌊∅ res (Opt | Opt)'y Opt⌋) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊∅ res (Opt | Opt)'y Opt⌋⌋
---
info: o : ⌊'b
  (⌊∅ res (Opt |
    Opt::#1())'b⌊∅ res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &∅ res Opt 'b(⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊'b
  (⌊'b mut
    ⌊∅ res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &'b mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
  ⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &'b ⌊∅ res (Opt | Opt)'b⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊∅
  (⌊∅ mut
    ⌊∅ res (Opt |
      Opt)∅Opt⌋⌋)⌋ ; p : &∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
  ⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : ⌊∅
  (⌊∅ mut
    ⌊∅ mut
      Opt⌋⌋)⌋ ; p : &∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
  ⌊∅ res (Opt | Opt)∅Opt⌋) ; s : &∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋
---
info: o : Opt ; p : ⊥(&∅ mut (⌊∅ res (Opt | Opt)∅Opt⌋ |
    ⌊∅ res (Opt | Opt)∅Opt⌋)) ; s : ⊥(&∅ ⌊∅ res (Opt | Opt)∅⌊∅ res (Opt | Opt)∅Opt⌋⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'y
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bct_step_by BorrowCheck.BC.EvalRv.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)
    rfl ?_ ?_ ?_ ?_ compat_τf
  t9_show o p s
  t6_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) using compat_s
  t9_show o p s
  bc_step
  all_goals
    bc_end 'a
    t9_show o p s
    bc_end 'y
    t9_show o p s
    p4_act1
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      · exact .trans (BorrowCheck.BC.SubtypeM.resBorrowActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl)
            (by decide) (by bc_solve))
          (.mutBorrow (α := some ⟨"b"⟩) (β := some ⟨"b"⟩) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl .refl
            (.trans (.mutLoanRight (α := none) (by rfl) .refl)
              (.resLoanDeadRight (α := none) (β := none) (by rfl) (by rfl) (by decide) (by bc_solve) .refl .refl)))
      · refine .shrLoan (α := some ⟨"b"⟩) (β := some ⟨"b"⟩) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl ?_
        refine BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := some ⟨"b"⟩) (by rfl) (by rfl) (by decide)
          (by bc_solve) ?_ (by bc_solve)
        exact .symm (.resLoan (α := none) (β := none) (by rfl) .refl .refl (.symm (by bc_solve)))
    t9_show o p s
    bc_end 'b
    t9_show o p s
    p4_act2
    · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ .nil)))
      refine .shrLoan (α := none) (β := none) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl ?_
      refine .mutLoan (α := none) (β := none) (by rfl) (by rfl) BorrowCheck.BC.LftLe.refl ?_
      exact BorrowCheck.BC.SubtypeM.resLoanActivate (α := none) (β := none) (by rfl) (by rfl) (by decide)
        (by bc_solve) .refl (by bc_solve)
    t9_show o p s
    bc_clean
    t9_show o p s
    bc_step
    bc_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T14.P4b.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T14.P4b
