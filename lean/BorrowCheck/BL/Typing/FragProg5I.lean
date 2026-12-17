import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: a copy of a tuple with a shared reference and a shared LOAN inside (`Op-Copy`); `match` on the owner's place inside a shared loan (`MatchOwnOk`); a read of a field of a
    constructor value whose other field is shared-lent; a read through a shared borrow of a tuple
    with an ENDED shared loan (`Lives` with the dead clause); through the general entry
    theorem. -/

crate BorrowCheck.BL.FragProg5.P21 begin
  fn main() {
    let a: u32;
    let r: &'r u32;
    let x: (&'r u32, u32);
    let p: &'p u32;
    let y: (&'r u32, u32);
    a = 1u32;
    r = &a;
    x = (copy r, 2u32);
    p = &x.1;
    y = copy x;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg5.P21

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_step
    bcf_fresh 'p
    bcf_step with 'p 'p
    bcf_step
    bcf_step
    bcf_end 'p
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P21` started from its frame is safe, and ends by a `return`. -/
theorem p21_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg5.P21

crate BorrowCheck.BL.FragProg5.P22 begin
  enum E has Move {
    A(u32),
    B,
  }

  fn mk() -> E {
    @out = E::A(1u32);
    return;
  }

  fn main() {
    let o: E;
    let r: &'r E;
    o = mk();
    r = &o;
    match o {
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

namespace BorrowCheck.BL.FragProg5.P22

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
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

/-- `P22` started from its frame is safe, and ends by a `return`. -/
theorem p22_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg5.P22

crate BorrowCheck.BL.FragProg5.P23 begin
  enum E {
    A(u32, u32),
  }

  fn main() {
    let o: E;
    let r: &'r u32;
    let q: &'q E;
    let y: u32;
    o = E::A(1u32, 2u32);
    r = &(o as E::A).0;
    q = &o;
    y = copy (*q as E::A).1;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg5.P23

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 'q
    bcf_step with 'q 'q
    bcf_step
    bcf_step
    bcf_end 'q
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P23` started from its frame is safe, and ends by a `return`. -/
theorem p23_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg5.P23

crate BorrowCheck.BL.FragProg5.P24 begin
  fn main() {
    let x: (u32, u32);
    let r: &'r u32;
    let q: &'q (u32, u32);
    let y: u32;
    x = (1u32, 2u32);
    r = &x.0;
    q = &x;
    y = copy (*q).1;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg5.P24

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_end 'r
    bcf_fresh 'q
    bcf_step with 'q 'q
    bcf_step
    bcf_step
    bcf_end 'q
    bcf_clean
    bcf_run

/-- `P24` started from its frame is safe, and ends by a `return`. -/
theorem p24_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg5.P24

crate BorrowCheck.BL.FragProg5.P25 begin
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

namespace BorrowCheck.BL.FragProg5.P25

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

/-- `P25` started from its frame is safe, and ends by a `return`. -/
theorem p25_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg5.P25

crate BorrowCheck.BL.FragProg5.P28 begin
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
    let y: (E, u32);
    let x: ((E, u32), u32);
    let r: &'r ((E, u32), u32);
    e = mk();
    y = (move e, 1u32);
    x = (move y, 2u32);
    r = &x;
    match x.0.0 {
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

namespace BorrowCheck.BL.FragProg5.P28

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
    bcf_step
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

/-- `P28` started from its frame is safe, and ends by a `return`. -/
theorem p28_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg5.P28

crate BorrowCheck.BL.FragProg5.P29 begin
  enum E has Move {
    A(u32),
    B,
  }

  enum G has Move {
    C(E),
  }

  fn mk() -> E {
    @out = E::A(1u32);
    return;
  }

  fn main() {
    let e: E;
    let g: G;
    let r: &'r G;
    e = mk();
    g = G::C(move e);
    r = &g;
    match (g as G::C).0 {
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

namespace BorrowCheck.BL.FragProg5.P29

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

/-- `P29` started from its frame is safe, and ends by a `return`. -/
theorem p29_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg5.P29

crate BorrowCheck.BL.FragProg5.P30 begin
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
    let x: (Box<E>, u32);
    let r: &'r (Box<E>, u32);
    e = mk();
    bx = Box::new(move e);
    x = (move bx, 2u32);
    r = &x;
    match *(x.0) {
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

namespace BorrowCheck.BL.FragProg5.P30

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
    bcf_step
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

/-- `P30` started from its frame is safe, and ends by a `return`. -/
theorem p30_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg5.P30
