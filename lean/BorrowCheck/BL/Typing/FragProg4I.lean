import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: a two-phase borrow of an uninitialised place (`Rv-ReservedBorrow` at `⊥`),
    through the general entry theorem. -/

crate BorrowCheck.BL.FragProg4.P17 begin
  fn main() {
    let x: u32;
    let p: &'b mut u32;
    let d: u32;
    p = &two_phase x;
    *p = 1u32;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P17

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_fresh 'a
    bcf_fresh 'b
    bcf_constraint 'a 'b
    bcf_step with 'a 'b
    bcf_end 'a
    bcf_clean
    bcf_step
    bcf_end 'b
    bcf_clean
    bcf_run

/-- `P17` (L27 of the ledger) started from its frame is safe, and ends by a `return`. -/
theorem p17_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P17

crate BorrowCheck.BL.FragProg4.P18 begin
  fn main() {
    let x: (u32, u32);
    let r: &'r mut u32;
    let s: &'s mut (u32, u32);
    x = (1u32, 2u32);
    r = &mut x.1;
    s = &mut x;
    *r = 3u32;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P18

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 's
    bcf_step with 's 's
    bcf_step
    bcf_end 's
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P18` (L7 of the ledger: a mutable borrow of a tuple with a mutable loan inside) started from its frame is
    safe, and ends by a `return`. -/
theorem p18_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P18

crate BorrowCheck.BL.FragProg4.P19 begin
  fn main() {
    let x: (u32, u32);
    let p: &'b mut u32;
    let q: &'q mut (u32, u32);
    x = (1u32, 2u32);
    p = &two_phase x.1;
    q = &mut x;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P19

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'a
    bcf_fresh 'b
    bcf_constraint 'a 'b
    bcf_step with 'a 'b
    bcf_fresh 'q
    bcf_step with 'q 'q
    bcf_end 'q
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_run

/-- `P19` (a mutable borrow of a tuple with a reservation inside) started from its frame is safe, and ends by a
    `return`. -/
theorem p19_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P19

crate BorrowCheck.BL.FragProg4.P20 begin
  fn main() {
    let x: u32;
    let r: &'r mut u32;
    let s: &'s mut u32;
    x = 1u32;
    r = &mut x;
    s = &mut x;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P20

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 's
    bcf_step with 's 's
    bcf_end 's
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P20` (a mutable borrow of a variable entirely mutably lent: `x : ⌊'r mut u32⌋`, `&mut x` again) started
    from its frame is safe, and ends by a `return`. -/
theorem p20_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P20

crate BorrowCheck.BL.FragProg4.P21 begin
  fn g<T>() {
    @out = ();
    return;
  }

  fn main() {
    let u: ();
    u = g::<⊥(u32)>();
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P21

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_run

/-- `P21` (the ledger's L1: a call with the type argument `⊥(u32)`) started from its frame is safe, and ends by a
    `return`. -/
theorem p21_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P21

crate BorrowCheck.BL.FragProg4.P22 begin
  fn main() {
    let y: (u32, u32);
    let x: ((u32, u32), u32);
    let r: &'r mut (u32, u32);
    let s: &'s mut ((u32, u32), u32);
    y = (1u32, 2u32);
    x = (move y, 3u32);
    r = &mut x.0;
    s = &mut x;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P22

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 's
    bcf_step with 's 's
    bcf_end 's
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P22` (a mutable borrow of a tuple with a mutable loan of a tuple inside) started from its frame is safe,
    and ends by a `return`. -/
theorem p22_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P22

crate BorrowCheck.BL.FragProg4.P23 begin
  fn main() {
    let y: u32;
    let b: Box<u32>;
    let x: (Box<u32>, u32);
    let r: &'r mut Box<u32>;
    let s: &'s mut (Box<u32>, u32);
    y = 1u32;
    b = Box::new(move y);
    x = (move b, 2u32);
    r = &mut x.0;
    s = &mut x;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P23

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 's
    bcf_step with 's 's
    bcf_end 's
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P23` (a mutable borrow of a tuple with a mutable loan of a `Box` inside) started from its frame is safe, and ends by a `return`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P23

crate BorrowCheck.BL.FragProg4.P24 begin
  enum E {
    A(u32),
    B(u32),
  }

  fn main() {
    let y: u32;
    let e: E;
    let x: (E, u32);
    let r: &'r mut E;
    let s: &'s mut (E, u32);
    y = 1u32;
    e = E::A(move y);
    x = (move e, 2u32);
    r = &mut x.0;
    s = &mut x;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P24

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 's
    bcf_step with 's 's
    bcf_end 's
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P24` (a mutable borrow of a tuple with a mutable loan of a constructor value inside) started from its frame is safe, and ends by a `return`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P24

crate BorrowCheck.BL.FragProg4.P25 begin
  fn main() {
    let x: (u32, u32);
    let r: &'r mut u32;
    let p: &'b mut (u32, u32);
    x = (1u32, 2u32);
    r = &mut x.1;
    p = &two_phase x;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P25

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 'a
    bcf_fresh 'b
    bcf_constraint 'a 'b
    bcf_step with 'a 'b
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P25` (a two-phase borrow of a tuple with a mutable loan inside) started from its frame is safe, and ends by
    a `return`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P25

crate BorrowCheck.BL.FragProg4.P26 begin
  enum E {
    A(u32),
    B(u32),
  }

  fn main() {
    let y: u32;
    let e: E;
    let r: &'r mut u32;
    let s: &'s mut E;
    y = 1u32;
    e = E::A(move y);
    r = &mut (e as E::A).0;
    s = &mut e;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P26

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 's
    bcf_step with 's 's
    bcf_end 's
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P26` (a mutable borrow of a constructor value with a mutable loan in its field) started from its frame is
    safe, and ends by a `return`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P26

crate BorrowCheck.BL.FragProg4.P27 begin
  fn main() {
    let x: u32;
    let r: &'r mut u32;
    let p: &'b mut u32;
    x = 1u32;
    r = &mut x;
    p = &two_phase x;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P27

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 'a
    bcf_fresh 'b
    bcf_constraint 'a 'b
    bcf_step with 'a 'b
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P27` (a two-phase borrow of a variable entirely mutably lent) started from its frame is safe, and ends by a
    `return`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P27

crate BorrowCheck.BL.FragProg4.P37 begin
  fn main() {
    let y: u32;
    let b: Box<u32>;
    let r: &'r mut u32;
    let s: &'s mut u32;
    y = 1u32;
    b = Box::new(move y);
    r = &mut *b;
    s = &mut *b;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P37

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 's
    bcf_step with 's 's
    bcf_end 's
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P37` (a mutable borrow of a box's pointee while it is mutably lent) started from its frame is safe, and ends by
    a `return`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P37

crate BorrowCheck.BL.FragProg4.P38 begin
  fn main() {
    let t: (u32, u32);
    let b: Box<(u32, u32)>;
    let r: &'r mut u32;
    let s: &'s mut u32;
    t = (1u32, 2u32);
    b = Box::new(move t);
    r = &mut (*b).0;
    s = &mut (*b).0;
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P38

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 's
    bcf_step with 's 's
    bcf_end 's
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P38` (a mutable borrow of a field of a box's pointee while it is mutably lent) started from its frame is safe,
    and ends by a `return`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P38

crate BorrowCheck.BL.FragProg4.P39 begin
  fn main() {
    let y: u32;
    let c: Box<u32>;
    let b: Box<Box<u32>>;
    let r: &'r mut u32;
    let s: &'s mut u32;
    y = 1u32;
    c = Box::new(move y);
    b = Box::new(move c);
    r = &mut *(*b);
    s = &mut *(*b);
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg4.P39

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_fresh 's
    bcf_step with 's 's
    bcf_end 's
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_run

/-- `P39` (a mutable borrow of the pointee of a box in a box while it is mutably lent) started from its frame is
    safe, and ends by a `return`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg4.P39
