import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: `match` through two shared references (`InnerPath.shr`) and through a shared reference then a box
    (`InnerPath.box`); a copy of a constructor value with a shared-lent field (`Op-Copy`); a `match` inside an ended shared loan
    (`MatchOwnOk`, the share ended); a mutable borrow whose promise holds `∅` inside a declared type (the old ledger's L28,
    the end of `'a` written by hand where the driver's `end_Γ` rewrite gives up); through the general entry theorem. -/

crate BorrowCheck.BL.FragProg6.P31 begin
  enum E has Move {
    A(u32),
    B,
  }

  fn mk() -> E {
    @out = E::A(1u32);
    return;
  }

  fn main() {
    let e: E;
    let r1: &'a E;
    let r2: &'b &'a E;
    e = mk();
    r1 = &e;
    r2 = &r1;
    match *(*r2) {
      E::A => {
        @out = ();
        return;
      }
      E::B => {
        @out = ();
        return;
      }
    }
  }
end

namespace BorrowCheck.BL.FragProg6.P31

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
    bcf_fresh 'a
    bcf_step with 'a 'a
    bcf_fresh 'b
    bcf_step with 'b 'b
    bcf_step
    · bcf_step
      bcf_end 'b
      bcf_clean
      bcf_end 'a
      bcf_clean
      bcf_run
    · bcf_step
      bcf_end 'b
      bcf_clean
      bcf_end 'a
      bcf_clean
      bcf_run

/-- `P31` started from its frame is safe, and ends by a `return`. -/
theorem p31_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg6.P31

crate BorrowCheck.BL.FragProg6.P32 begin
  enum E has Move {
    A(u32),
    B,
  }

  fn mk() -> E {
    @out = E::A(1u32);
    return;
  }

  fn main() {
    let e: E;
    let bx: Box<E>;
    let r: &'r Box<E>;
    e = mk();
    bx = Box::new(move e);
    r = &bx;
    match *(*r) {
      E::A => {
        @out = ();
        return;
      }
      E::B => {
        @out = ();
        return;
      }
    }
  }
end

namespace BorrowCheck.BL.FragProg6.P32

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
    bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_step
    · bcf_step
      bcf_end 'r
      bcf_clean
      bcf_run
    · bcf_step
      bcf_end 'r
      bcf_clean
      bcf_run

/-- `P32` started from its frame is safe, and ends by a `return`. -/
theorem p32_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg6.P32

crate BorrowCheck.BL.FragProg6.P33 begin
  enum E has Move, has Copy {
    A(u32, u32),
  }

  fn main() {
    let o: E;
    let r: &'r u32;
    let y: E;
    o = E::A(1u32, 2u32);
    r = &(o as E::A).0;
    y = copy o;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg6.P33

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_step
    bcf_step
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P33` started from its frame is safe, and ends by a `return`. -/
theorem p33_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg6.P33

crate BorrowCheck.BL.FragProg6.P34 begin
  enum E has Move {
    A(u32),
    B,
  }

  fn mk() -> E {
    @out = E::A(1u32);
    return;
  }

  fn main() {
    let e: E;
    let x: (E, u32);
    let r: &'r (E, u32);
    e = mk();
    x = (move e, 2u32);
    r = &x;
    match x.0 {
      E::A => {
        @out = ();
        return;
      }
      E::B => {
        @out = ();
        return;
      }
    }
  }
end

namespace BorrowCheck.BL.FragProg6.P34

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
    bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_end 'r
    bcf_step
    · bcf_step
      bcf_clean
      bcf_run
    · bcf_step
      bcf_clean
      bcf_run

/-- `P34` started from its frame is safe, and ends by a `return`. -/
theorem p34_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg6.P34

crate BorrowCheck.BL.FragProg6.P35 begin
  struct W<+'a>(&'a u32, u32) has Move;

  fn main() {
    let x: u32;
    let w: W<'a>;
    let q: &'q mut W<'a>;
    let d: u32;
    let r: &'a u32;
    x = 1u32;
    r = &x;
    w = W(move r, 2u32);
    x = 3u32;
    q = &mut w;
    d = copy (w as W).1;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg6.P35

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'a
    bcf_step with 'a 'a
    bcf_step
    bcf_end 'a
    bcf_step
    bcf_fresh 'q
    bcf_step with 'q 'q
    bcf_end 'q
    bcf_run

/-- `P35` started from its frame is safe, and ends by a `return`. -/
theorem p35_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg6.P35

crate BorrowCheck.BL.FragProg6.P36 begin
  struct W<+'a>(&'a u32, u32) has Move;

  fn mk<'a>(r: &'a u32) -> W<'a> {
    @out = W(move r, 2u32);
    return;
  }

  fn main() {
    let x: u32;
    let w: W<'a>;
    let q: &'q mut W<'a>;
    let d: u32;
    let r: &'a u32;
    x = 1u32;
    r = &x;
    w = mk::<'a>(move r);
    x = 3u32;
    q = &mut w;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg6.P36

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 2000000 in
theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  apply BorrowCheck.BC.Tactics.Frag.wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.endLifetimes
    (Ω' := ⟨[("r", _), ("d", _), ("q", _), ("w", _), ("x", _), ("@out", _)]⟩) (Alpha := List.toFinset [(⟨"a"⟩ : BorrowCheck.BC.Lifetime)]) ?hctx ?hendable ?hend rfl)
  case hctx => simp only [BorrowCheck.BC.NoOutliveFrozen, killSet_eq_killSetB, BorrowCheck.BC.LftLive, BorrowCheck.BC.LftFrozen]; bc_decide
  case hend =>
    simp only [killSet_eq_killSetB]
    unfold BorrowCheck.BC.Env.EndLifetimes
    refine List.Forall₂.cons ⟨by dsimp only, ?e1⟩ (List.Forall₂.cons ⟨by dsimp only, ?e2⟩ (List.Forall₂.cons ⟨by dsimp only, ?e3⟩
      (List.Forall₂.cons ⟨by dsimp only, ?e4⟩ (List.Forall₂.cons ⟨by dsimp only, ?e5⟩ (List.Forall₂.cons ⟨by dsimp only, ?e6⟩ List.Forall₂.nil)))))
    · first
        | (refine BorrowCheck.BC.Ty.EndLifetimes.adt (αs := [some ⟨"a"⟩]) (αs' := [none]) (v' := BorrowCheck.BC.Ty.adt "W" ([none].map BorrowCheck.BC.LftVar.ofOpt) []) rfl rfl rfl ?_ rfl ?_
           · intro i hi
             rcases i with _ | i
             · show none = _
               rw [endLft_eq_endLftB]; bc_decide
             · simp at hi
           · intro j hj; simp at hj)
        | bc_solve
    · first
        | (refine BorrowCheck.BC.Ty.EndLifetimes.adt (αs := [some ⟨"a"⟩]) (αs' := [none]) (v' := BorrowCheck.BC.Ty.adt "W" ([none].map BorrowCheck.BC.LftVar.ofOpt) []) rfl rfl rfl ?_ rfl ?_
           · intro i hi
             rcases i with _ | i
             · show none = _
               rw [endLft_eq_endLftB]; bc_decide
             · simp at hi
           · intro j hj; simp at hj)
        | bc_solve
    · first
        | (refine BorrowCheck.BC.Ty.EndLifetimes.adt (αs := [some ⟨"a"⟩]) (αs' := [none]) (v' := BorrowCheck.BC.Ty.adt "W" ([none].map BorrowCheck.BC.LftVar.ofOpt) []) rfl rfl rfl ?_ rfl ?_
           · intro i hi
             rcases i with _ | i
             · show none = _
               rw [endLft_eq_endLftB]; bc_decide
             · simp at hi
           · intro j hj; simp at hj)
        | bc_solve
    · refine BorrowCheck.BC.Ty.EndLifetimes.adt (αs := [some ⟨"a"⟩]) (αs' := [none]) (v' := BorrowCheck.BC.Ty.adt "W" ([none].map BorrowCheck.BC.LftVar.ofOpt) []) rfl rfl rfl ?_ rfl ?_
      · intro i hi
        rcases i with _ | i
        · show none = _
          rw [endLft_eq_endLftB]; bc_decide
        · simp at hi
      · intro j hj; simp at hj
    · first
        | (refine BorrowCheck.BC.Ty.EndLifetimes.adt (αs := [some ⟨"a"⟩]) (αs' := [none]) (v' := BorrowCheck.BC.Ty.adt "W" ([none].map BorrowCheck.BC.LftVar.ofOpt) []) rfl rfl rfl ?_ rfl ?_
           · intro i hi
             rcases i with _ | i
             · show none = _
               rw [endLft_eq_endLftB]; bc_decide
             · simp at hi
           · intro j hj; simp at hj)
        | bc_solve
    · first
        | (refine BorrowCheck.BC.Ty.EndLifetimes.adt (αs := [some ⟨"a"⟩]) (αs' := [none]) (v' := BorrowCheck.BC.Ty.adt "W" ([none].map BorrowCheck.BC.LftVar.ofOpt) []) rfl rfl rfl ?_ rfl ?_
           · intro i hi
             rcases i with _ | i
             · show none = _
               rw [endLft_eq_endLftB]; bc_decide
             · simp at hi
           · intro j hj; simp at hj)
        | bc_solve
  case hendable =>
    simp only [killSet_eq_killSetB]
    bc_solve
  bcf_step
  bcf_fresh 'q
  bcf_step with 'q 'q
  bcf_end 'q
  bcf_run

/-- `P36` started from its frame is safe, and ends by a `return`. -/
theorem p36_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg6.P36
