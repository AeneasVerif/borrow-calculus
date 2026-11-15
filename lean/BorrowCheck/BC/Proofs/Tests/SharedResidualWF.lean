import BorrowCheck.BC.Tactics.WellFormed

/-! Scratch (never imported, never committed): `reports/shared-residual.md`. The whole
declaration context of the trace, `struct S<'l> { exists 'a, alloc : Box<mut_loan 'a u32>,
sb : &'l shr &'a mut u32 }`, is well formed (all conditions of `doc/BC/15-adt.typ`, including
the well-formed existential lifetimes). -/

namespace BorrowCheck.BC.Tests.SharedResidualWF
open BorrowCheck.BC

def A : Lifetime := ⟨"A"⟩
def L : Lifetime := ⟨"L"⟩
def tU32 : Value := .lit (.int .u32)

def S_d : TypeDecl :=
  TypeDecl.mk "S" [⟨L, .covariant⟩] []
    [{ name := none, «exists» := [A],
       fields := [{ name := some "alloc", type := .box (.mutLoan (some (.free A)) tU32) },
                  { name := some "sb",
                    type := .shrBorrow (some (.free L)) (.mutBorrow (some (.free A)) tU32 tU32) }] }]
    (some []) none [] [] ∅

def D : DeclCtx := ⟨[S_d], []⟩

theorem wfExists : S_d.WfExists := by
  intro n hn k hk
  simp only [S_d, List.length_cons, List.length_nil] at hn
  obtain rfl : n = 0 := by omega
  simp only [S_d, List.getElem_cons_zero, List.length_cons, List.length_nil] at hk ⊢
  match k, hk with
  | 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, tU32]
  | 1, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, tU32,
      Value.lifetimes]

theorem typeWellFormed : S_d.WellFormed D := by
  unfold TypeDecl.WellFormed
  refine ⟨?c, ?ctors, ?var, ?mv, ?cp, ?call, ?fg, wfExists⟩
  case c => unfold TypeDecl.Consistent S_d A L tU32; bc_solve
  case ctors => unfold D S_d A L tU32; bc_solve
  case var => unfold D S_d A L tU32; bc_solve
  case mv => unfold D S_d A L tU32; bc_solve
  case cp => unfold D S_d A L tU32; bc_solve
  case call => apply BorrowCheck.BC.Tactics.wfCall_of_tyvars; unfold S_d A L tU32; bc_solve
  case fg => unfold D S_d A L tU32; bc_solve

theorem wellFormed : D.WellFormed := by
  refine ⟨?_, by simp [D], by simp [D], by simp [D]⟩
  intro T_d h
  simp only [D, List.mem_singleton] at h
  subst h
  exact typeWellFormed

#print axioms wellFormed

def a0 : Lifetime := ⟨"a0"⟩
def al : Lifetime := ⟨"al"⟩

def Γ0 : LftCtx where
  live := {a0, al}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

abbrev xb (α : Option Lifetime) : Value := .mutBorrow (α.map .free) tU32 tU32

/-- `x = &mut *alloc` (Rv-MutableBorrow, `α = β = a0`). -/
theorem step0_borrow (Δ : TyVarCtx) :
    EvalRv D Δ Γ0 ⟨[("alloc", .box tU32)]⟩ (.mutBorrow ⟨"alloc", [.deref]⟩) (xb (some a0))
      ⟨[("alloc", .box (.mutLoan (some (.free a0)) tU32))]⟩ :=
  .mutBorrow (α := a0) (β := a0) (τ_c := tU32) (τ_p := tU32) (π := ⟨0, [.deref]⟩) rfl
    (.base (i := 0) (τ := .box tU32) rfl rfl (.derefBox rfl rfl rfl (.base rfl rfl rfl)) rfl)
    (by unfold tU32; bc_solve) (.lit rfl) (by simp [LftLive, Γ0]) (.refl rfl)
    (.base (τ := .box tU32) rfl (.derefBox rfl rfl rfl (.base rfl rfl)) rfl) rfl

/-- `S { alloc: move alloc, sb: move s }` (Op-Cons; `alloc` is moved with the loan of `x` inside). -/
theorem step1b_aggregate (Δ : TyVarCtx) :
    EvalOp D Δ Γ0
      ⟨[("alloc", .box (.mutLoan (some (.free a0)) tU32)), ("s", .shrBorrow (some (.free al)) (xb (some a0)))]⟩
      (.cons "S" 0 [] [.move ⟨"alloc", []⟩, .move ⟨"s", []⟩])
      (.cons "S" 0 [] [.box (.mutLoan (some (.free a0)) tU32), .shrBorrow (some (.free al)) (xb (some a0))])
      ⟨[("alloc", .bot (.box (.mutLoan (some (.free a0)) tU32))),
        ("s", .bot (.shrBorrow (some (.free al)) (xb (some a0))))]⟩ := by
  refine .cons (T_d := S_d) (Ωs := [
      ⟨[("alloc", .box (.mutLoan (some (.free a0)) tU32)), ("s", .shrBorrow (some (.free al)) (xb (some a0)))]⟩,
      ⟨[("alloc", .bot (.box (.mutLoan (some (.free a0)) tU32))), ("s", .shrBorrow (some (.free al)) (xb (some a0)))]⟩,
      ⟨[("alloc", .bot (.box (.mutLoan (some (.free a0)) tU32))),
        ("s", .bot (.shrBorrow (some (.free al)) (xb (some a0))))]⟩])
    rfl rfl (by simp [DeclCtx.HasTypeDecl, D, S_d]) (by simp [S_d]) (by simp [S_d])
    (by simp) rfl rfl rfl rfl ?ops rfl rfl ?compat
  case ops =>
    intro k hk
    match k, hk with
    | 0, _ =>
      exact .move (τ := .box (.mutLoan (some (.free a0)) tU32)) (π := ⟨0, []⟩) rfl
        (.base (i := 0) rfl rfl (.base rfl rfl rfl) rfl) (.box rfl)
        (.base rfl (.base rfl rfl) (by simp [Env.update]))
    | 1, _ =>
      exact .move (τ := .shrBorrow (some (.free al)) (xb (some a0))) (π := ⟨1, []⟩) rfl
        (.base (i := 1) rfl rfl (.base rfl rfl rfl) rfl) (.shrBorrow (α := some al) rfl)
        (.base rfl (.base rfl rfl) (by simp [Env.update]))
  case compat =>
    intro k hk
    match k, hk with
    | 0, _ => unfold S_d A L tU32 a0; bc_solve
    | 1, _ => unfold S_d A L tU32 a0 al; bc_solve

#print axioms step0_borrow
#print axioms step1b_aggregate

end BorrowCheck.BC.Tests.SharedResidualWF
