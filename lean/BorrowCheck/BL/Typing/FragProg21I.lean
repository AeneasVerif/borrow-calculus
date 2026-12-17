import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: `match` on the owner's place inside its own shared loan (`MatchOwnOk`): after the share's end
    (`x : shr_loan ∅ E`, `P60`); a boxed `Opt<u32>` shared, `match *x`, in a context with a declaration that is not firm (`P61`: `FirmTy` fails by `FirmDecls`, `Forgettable` holds). -/

crate BorrowCheck.BL.FragProg21.P60 begin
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

namespace BorrowCheck.BL.FragProg21.P60

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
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

/-- `P60` started from its frame is safe, and ends by a `return`. -/
theorem p60_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg21.P60

crate BorrowCheck.BL.FragProg21.P61 begin
  enum Opt<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  struct W<+'a>(&'a mut u32);

  fn mk() -> Opt<u32> {
    @out = Opt::<u32>::Some(1u32);
    return;
  }

  fn main() {
    let o: Opt<u32>;
    let x: Box<Opt<u32>>;
    let r: &'r Box<Opt<u32>>;
    o = mk();
    x = Box::new(move o);
    r = &x;
    match *x {
      Opt::None => {
        @out = ();
        return;
      }
      Opt::Some => {
        @out = ();
        return;
      }
    }
  }
end

namespace BorrowCheck.BL.FragProg21.P61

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

/-- `P61` started from its frame is safe, and ends by a `return`. -/
theorem p61_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg21.P61

crate BorrowCheck.BL.FragProg21.P62 begin
  struct S(u32) has Move;

  fn main() {
    @out = ();
    return;
  }
end

namespace BorrowCheck.BL.FragProg21.P62

open BorrowCheck.BC BorrowCheck.BL.RulesI

/-- The study's instance (ii) (`x : shr_loan 'b (mut_loan ∅ S, u32)`, `match x.0`, the path `[loan, field 0, loan]`)
    at the condition: the fragment's producer refuses the share of a place holding a mutable loan, so it is stated
    here, where the rule lemma `stmtI_matchAdtLoan` takes it. -/
theorem p62_matchOwnOk (Γ : LftCtx) :
    MatchOwnOk (Env.PlaceProjF decls) decls TyVarCtx.empty Γ
      ⟨[("x", .shrLoan (some (.free ⟨"b"⟩)) (.tuple [.mutLoan none (.adt "S" [] []), .lit (.int .u32)]))]⟩
      ⟨"x", [.tupleField 0]⟩ ⟨0, [.loan, .field 0, .loan]⟩ Ty.S (.adt "S" [] []) :=
  ⟨⟨0, []⟩, some (.free ⟨"b"⟩), .tuple [.mutLoan none (.adt "S" [] []), .lit (.int .u32)], [.tup 0, .loan],
    rfl, .base rfl rfl rfl rfl (.base rfl rfl),
    .field (τs := [.mutLoan none (.adt "S" [] []), .lit (.int .u32)]) (i := 0) (by decide)
      (.mutLoan (α := none) (.emptyDead rfl) .base)⟩

end BorrowCheck.BL.FragProg21.P62
