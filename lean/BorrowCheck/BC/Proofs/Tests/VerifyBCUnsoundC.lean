import BorrowCheck.BC
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver

open BorrowCheck.BC.Tactics

open Lean Elab Tactic in
/-- Normalize the environment and lifetime context of the main `WPBlock` goal. -/
elab "bc_norm" : tactic => do
  let g ← getMainGoal
  let gs ← getGoals
  let g' ← BorrowCheck.BC.Tactics.normGoal g
  setGoals (g' :: gs.tail)

namespace VerifyBCUnsoundC

/-! Anchored variant: `struct S { ∃'a, alloc : Box<mut_loan 'a u32>, alloc2 : Box<mut_loan 'a u32>,
  r : &'a mut u32 }` (every existential occurs as the lifetime of a borrow, the anchor condition of
  `self-referential.md` §VI.1). -/

crate V begin
  enum S { C(Box<u32>, Box<u32>, Box<u32>) }

  fn f<'r>(p: &'r mut S) {
    match *p {
      S::C => {
        *(*p).0 = 7u32;
        (*p).2 = &mut *(*p).0;
      }
    }
    @out = ();
    return;
  }

  fn main() {
    let b: Box<u32>;
    let c: Box<u32>;
    let x: &'h mut u32;
    let y: &'k mut u32;
    let r: &'h mut u32;
    let s: S;
    let q: &'r mut S;
    let u: ();

    b = Box::new(0u32);
    c = Box::new(1u32);
    x = &mut *b;
    y = &mut *x;
    r = &mut *c;
    s = S::C(move b, move c, move r);
    q = &mut s;
    u = f::<'r>(move q);
    *y = 3u32;
    abort;
  }
end

open BorrowCheck.BC in
def tU32 : Value := .lit (.int .u32)

open BorrowCheck.BC in
def tS : Value := .adt "S" [] []

open BorrowCheck.BC in
def la : Lifetime := ⟨"a"⟩

open BorrowCheck.BC in
@[reducible] def S_d : TypeDecl :=
  { V.Ty.S with
    constructors := [⟨some "C", [⟨"a"⟩],
      [⟨none, .box (.mutLoan (some (LftVar.free ⟨"a"⟩)) (.lit (.int .u32)))⟩,
       ⟨none, .box (.mutLoan (some (LftVar.free ⟨"a"⟩)) (.lit (.int .u32)))⟩,
       ⟨none, .mutBorrow (some (LftVar.free ⟨"a"⟩)) (.lit (.int .u32)) (.lit (.int .u32))⟩]⟩] }

open BorrowCheck.BC in
@[reducible] def D : DeclCtx := ⟨[S_d], [V.Fn.f, V.Fn.main]⟩

open BorrowCheck.BC in
/-- Eval-Match-Adt for a type with one constructor, whose existential lifetimes are
    instantiated with the fresh `γs` (the tactics only cover constructors without
    existential lifetimes). -/
theorem wpStmt_matchAdtEx {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ : Env}
    {p : Place} {π : Path} {T : String} {τs : List Value} {T_d : TypeDecl}
    {branches : PartialMap Nat Block} {b : Block} {αs : List (Option Lifetime)}
    {γs : List Lifetime} {Q : Outcome → Prop}
    (hacc : EnvAccess Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hdecl : D.HasTypeDecl T T_d)
    (hlt : ∀ k ∈ branches, k < T_d.constructors.length)
    (hcover : ∀ n < T_d.constructors.length, n ∈ branches)
    (hbr : ∀ k bb, branches[k]? = some bb → k = 0 ∧ bb = b)
    (hfresh : Fresh (T_d.ctorExists 0).length γs Γ.lifetimes)
    (hns : EnvNoShared Ω π)
    (hw : EnvWrite Ω π (.cons T 0 τs (T_d.fieldTypes 0 αs τs (γs.map some))) Ω₁)
    (hb : WPBlock D Δ (Γ.extend γs []) Ω₁ b Q) :
    WPStmt D Δ Γ Ω (.match p branches) Q := by
  obtain ⟨Out_b, hev, hall⟩ := hb
  refine ⟨Out_b, EvalStmt.matchAdt (γs := fun _ => γs) (Γs := fun _ => Γ.extend γs [])
    (Ωs := fun _ => Ω₁) (outs := fun _ => Out_b) rfl hacc hdecl hlt hcover ?_
    (fun _ _ _ => rfl) (fun _ _ _ _ => hns) ?_ ?_ (fun _ _ _ => subset_rfl), hall⟩
  · intro k bb hk
    obtain ⟨rfl, -⟩ := hbr k bb hk
    exact hfresh
  · intro k bb hk
    obtain ⟨rfl, -⟩ := hbr k bb hk
    exact hw
  · intro k bb hk
    obtain ⟨-, rfl⟩ := hbr k bb hk
    exact hev

open BorrowCheck.BC in
/-- `⟨c, H, ∅, Y⟩ = ⟨c, H, ∅, Y⟩ ⊎ ⟨c, ∅, ∅, Y ∪ H⟩`: the first binding gets the hidden set. -/
theorem split_two (c : LftCtx) (H Y : Finset Lifetime) :
    ExtLftCtx.Split ⟨c, H, ∅, Y⟩ [⟨c, H, ∅, Y⟩, ⟨c, ∅, ∅, Y ∪ H⟩] := by
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
  · match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨k, hk⟩, hx⟩ := hx
    match k, hk with
    | 0, _ => simpa using hx
    | 1, _ => simp at hx
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨k, hk⟩, hx⟩ := hx
    match k, hk with
    | 0, _ => simp at hx
    | 1, _ => simp at hx
  · intro k j hkj
    match k, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hkj
  · intro k
    match k with
    | ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩ => simp [ExtLftCtx.exists]

open BorrowCheck.BC in
/-- `⟨c, H, ∅, Y⟩ = ⟨c, ∅, ∅, Y ∪ H⟩ ⊎ ⟨c, H, ∅, Y⟩`: the first binding gets nothing. -/
theorem split_two' (c : LftCtx) (H Y : Finset Lifetime) :
    ExtLftCtx.Split ⟨c, H, ∅, Y⟩ [⟨c, ∅, ∅, Y ∪ H⟩, ⟨c, H, ∅, Y⟩] := by
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
  · match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨k, hk⟩, hx⟩ := hx
    match k, hk with
    | 0, _ => simp at hx
    | 1, _ => simpa using hx
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨k, hk⟩, hx⟩ := hx
    match k, hk with
    | 0, _ => simp at hx
    | 1, _ => simp at hx
  · intro k j hkj
    match k, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hkj
  · intro k
    match k with
    | ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩ => simp [ExtLftCtx.exists]


open BorrowCheck.BC in
theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [] [] [some γ] =
      [.box (.mutLoan ((some γ : Option Lifetime) : Option LftVar) tU32),
       .box (.mutLoan ((some γ : Option Lifetime) : Option LftVar) tU32),
       .mutBorrow ((some γ : Option Lifetime) : Option LftVar) tU32 tU32] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, tU32]

open BorrowCheck.BC in
/-- ExtSubtype-Cons-Adt for the anchored `S`, hiding `γ`, each field compared in the
    context `⟨Γ₀, ∅, ∅, ∅⟩`. -/
theorem fold3 {Dx : DeclCtx} (hD : Dx.HasTypeDecl "S" S_d) (Δ : TyVarCtx) (Γ₀ : LftCtx)
    (γ : Lifetime) (υ₀ υ₁ υ₂ : Value)
    (h₀ : ExtSubtype Dx Δ ⟨Γ₀, ∅, ∅, ∅⟩ ∅ .regular υ₀
      (.box (.mutLoan ((some γ : Option Lifetime) : Option LftVar) tU32)))
    (h₁ : ExtSubtype Dx Δ ⟨Γ₀, ∅, ∅, ∅⟩ ∅ .regular υ₁
      (.box (.mutLoan ((some γ : Option Lifetime) : Option LftVar) tU32)))
    (h₂ : ExtSubtype Dx Δ ⟨Γ₀, ∅, ∅, ∅⟩ ∅ .regular υ₂
      (.mutBorrow ((some γ : Option Lifetime) : Option LftVar) tU32 tU32)) :
    ExtSubtype Dx Δ ⟨Γ₀, {γ}, ∅, ∅⟩ ∅ .regular (.cons "S" 0 [] [υ₀, υ₁, υ₂]) tS := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [υ₀, υ₁, υ₂]) (γs := [γ])
    (Γs := [⟨Γ₀, ∅, ∅, ∅⟩, ⟨Γ₀, ∅, ∅, ∅⟩, ⟨Γ₀, ∅, ∅, ∅⟩]) rfl rfl hD rfl rfl
    (fun _ hj => by simp at hj) (by simp) rfl (by simp) (by simp)
    (fun _ hi => by simp at hi) (fun _ hj => by simp at hj) (fieldTypes_S γ) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    · intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨k, hk⟩, hx⟩ := hx
      match k, hk with
      | 0, _ => simp at hx
      | 1, _ => simp at hx
      | 2, _ => simp at hx
    · intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨k, hk⟩, hx⟩ := hx
      match k, hk with
      | 0, _ => simp at hx
      | 1, _ => simp at hx
      | 2, _ => simp at hx
    · rintro ⟨k, hk⟩ j _
      match k, hk with
      | 0, _ => simp [ExtLftCtx.exists]
      | 1, _ => simp [ExtLftCtx.exists]
      | 2, _ => simp [ExtLftCtx.exists]
    · intro k
      match k with
      | ⟨0, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
      | ⟨1, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
      | ⟨2, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact h₀
    | 1, _ => exact h₁
    | 2, _ => exact h₂

open BorrowCheck.BC in
theorem nf0 (Γ₀ : LftCtx) (τ : Value) : ExtLftCtx.NoForbidden ⟨Γ₀, ∅, ∅, ∅⟩ τ := by
  simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists]

open BorrowCheck.BC in
def lh : Lifetime := ⟨"h"⟩

open BorrowCheck.BC in
def lk : Lifetime := ⟨"k"⟩

open BorrowCheck.BC in
def lr : Lifetime := ⟨"r"⟩

open BorrowCheck.BC in
def sC : Value := .cons "S" 0 [] [.box (.mutLoan (some lh) tU32), .box (.mutLoan (some lh) tU32),
  .mutBorrow (some lh) tU32 tU32]

open BorrowCheck.BC in
def Ω₀ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)), ("s", sC),
  ("r", .bot (.mutBorrow (some lh) tU32 tU32)),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", .mutBorrow (some lh) tU32 (.mutLoan (some lk) tU32)),
  ("c", .bot (.box (.mutLoan (some lh) tU32))),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
def Ω₁ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)), ("s", sC),
  ("r", .bot (.mutBorrow (some lh) tU32 tU32)),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", .mutBorrow none tU32 (.mutLoan (some lk) tU32)),
  ("c", .bot (.box (.mutLoan (some lh) tU32))),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
def Ω₂ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)), ("s", tS),
  ("r", .bot (.mutBorrow (some lh) tU32 tU32)),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", .mutBorrow none tU32 (.mutLoan (some lk) tU32)),
  ("c", .bot (.box (.mutLoan (some lh) tU32))),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
theorem weaken_x (Dx : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (hvalid : Env.AllValidLifetimes Γ Ω₁) :
    DirectReorg Dx Δ Γ Ω₀ Γ Ω₁ := by
  refine .subtype rfl ?_ hvalid
  refine .cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, .refl rfl⟩
    (.cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl rfl⟩
    (.cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, .refl rfl⟩ .nil))))))))
  exact .mutBorrow (α := some lh) (β := none) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)

open BorrowCheck.BC in
theorem fold_env {Dx : DeclCtx} (hD : Dx.HasTypeDecl "S" S_d) (Δ : TyVarCtx) (c : LftCtx) :
    ExtEnvSubtype Dx Δ ⟨c, {lh}, ∅, ∅⟩ Ω₁ Ω₂ := by
  have nf : ∀ (Y : Finset Lifetime) (τ : Value), τ.lifetimes ∩ Y = ∅ →
      ExtLftCtx.NoForbidden ⟨c, ∅, ∅, Y⟩ τ := by
    intro Y τ h
    simpa [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists] using h
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two' _ _ _, .refl rfl rfl (nf _ _ (by simp [Value.lifetimes])), ?_⟩
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two' _ _ _, .refl rfl rfl (nf _ _ (by simp [Value.lifetimes])), ?_⟩
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two _ _ _, ?_, ?_⟩
  · exact fold3 hD _ _ lh _ _ _ (.refl rfl rfl (nf0 _ _)) (.refl rfl rfl (nf0 _ _))
      (.refl rfl rfl (nf0 _ _))
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two _ ∅ _, .refl rfl rfl (nf _ _ (by simp [Value.lifetimes])), ?_⟩
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two _ ∅ _, .refl rfl rfl (nf _ _ ?_), ?_⟩
  · simp [Value.lifetimes, tU32, lk, lh, LftVar.freeLifetimes, LftVar.toFree?]
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two _ ∅ _, .refl rfl rfl (nf _ _ ?_), ?_⟩
  · simp [Value.lifetimes, tU32, lk, lh, LftVar.freeLifetimes, LftVar.toFree?]
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two _ ∅ _, .refl rfl rfl (nf _ _ (by simp [Value.lifetimes])), ?_⟩
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two _ ∅ _, .refl rfl rfl (nf _ _ (by simp [Value.lifetimes])), ?_⟩
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two _ ∅ _, .refl rfl rfl (nf _ _ (by simp [Value.lifetimes])), ?_⟩
  unfold ExtEnvSubtype
  trivial

open BorrowCheck.BC in
/-- The declarations are well formed (in particular `S`'s existential `'a` occurs only
    under a mutable loan: Well-formed existential lifetimes). -/
theorem D_wf : D.WellFormed := by
  refine ⟨?types, ?funs, by decide, by decide⟩
  case types =>
    intro T_d hT
    simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hT
    subst hT
    unfold TypeDecl.WellFormed
    refine ⟨?c, ?ctors, ?var, ?mv, ?cp, ?call, ?fg, ?ex⟩
    case c => unfold TypeDecl.Consistent; bc_solve
    case ctors => bc_solve
    case var => bc_solve
    case mv => bc_solve
    case cp => bc_solve
    case call => apply wfCall_of_tyvars; bc_solve
    case fg => bc_solve
    case ex =>
      intro n hn k hk
      match n, hn, k, hk with
      | 0, _, 0, _ => simp [Value.restrictedLfts, tU32]
      | 0, _, 1, _ => simp [Value.restrictedLfts, tU32]
      | 0, _, 2, _ => simp [Value.restrictedLfts, tU32, Value.lifetimes]
  case funs =>
    intro f_d hf
    simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · unfold FunDecl.WellFormed
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals bc_solve
    · unfold FunDecl.WellFormed
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals bc_solve

open BorrowCheck.BC in
theorem D_borrowChecks : D.BorrowChecks := by
  bc_borrow_checks
  · bc_norm
    refine wpBlock_cons (Relation.ReflTransGen.refl) ?_
    apply wpStmt_matchAdtEx (γs := [⟨"g"⟩]) (T_d := S_d) (T := "S") (αs := []) (τs := [])
      (π := ⟨0, [.deref]⟩) (b := [bc_block| *(*p).0 = 7u32; (*p).2 = &mut *(*p).0; ])
    case hacc => bc_solve
    case hdecl => bc_solve
    case hlt => bc_decide
    case hcover => bc_decide
    case hbr =>
      intro k bb hk
      simp only [GetElem?.getElem?, PartialMap.lookup] at hk
      split at hk
      · rename_i h
        have h0 : k = 0 := by simpa [PartialMap.ofList] using h
        subst h0
        simp [PartialMap.ofList] at hk
        exact ⟨rfl, hk.symm⟩
      · cases hk
    case hfresh => refine ⟨rfl, by simp, ?_⟩; decide
    case hns => bc_solve
    case hw => bc_solve
    case hb =>
      bc_norm
      bc_end 'g
      bc_step
      bc_fresh 'd
      bc_step with 'd 'd
      bc_step
      bc_step
      refine wpBlock_directReorg
        (Ω' := ⟨[("p", .mutBorrow (some (LftVar.free ⟨"r"⟩)) tS tS), ("@out", .tuple [])]⟩)
        (DirectReorg.subtypeExists (Α := {⟨"d"⟩}) (Β := ∅) (C := ∅) ?a1 ?a2 ?a3 ?a4 ?a5 rfl
          ?asub rfl ?avalid rfl) ?_
      case a1 => bc_decide
      case a2 => bc_decide
      case a3 => bc_decide
      case a4 => simp
      case a5 => simp
      case asub =>
        unfold ExtEnvSubtype
        refine ⟨rfl, _, _, split_two _ {⟨"d"⟩} ∅, ?_, ?_⟩
        swap
        · unfold ExtEnvSubtype
          exact ⟨rfl, _, _, split_two _ ∅ (∅ ∪ {⟨"d"⟩}),
            .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Value.lifetimes]),
            by unfold ExtEnvSubtype; trivial⟩
        refine .mutBorrow (α := some ⟨"r"⟩) (β := some ⟨"r"⟩) rfl rfl (.refl rfl) ⟨?_, ?_⟩
          (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, tS, Value.lifetimes])) ?_
        · intro a ha; cases ha; simp [ExtLftCtx.forbidden, ExtLftCtx.exists]
        · intro a ha; cases ha; simp [ExtLftCtx.forbidden, ExtLftCtx.exists]
        · rw [show ∀ c α, LftSet.filterLe c α (∅ : LftSet) = ∅ from
            fun _ α => by cases α <;> simp [LftSet.filterLe]]
          refine fold3 (by simp [DeclCtx.HasTypeDecl]) _ _ ⟨"d"⟩ _ _ _ ?_ ?_
            (.refl rfl rfl (nf0 _ _))
          -- alloc : Box<mut_loan ∅ (mut_loan 'd u32)> (ExtSubtype-MutableLoan-Dead-Left)
          · exact .box rfl rfl (.mutLoanDeadLeft rfl rfl (by decide) .empty
              (.refl rfl rfl (nf0 _ _)))
          -- alloc2 : Box<mut_loan ∅ u32> (ExtSubtype-MutableLoan, ∅ ≤ 'd)
          · exact .box rfl rfl (.mutLoan rfl rfl (.deadLe .empty)
              ⟨fun _ h => (by cases h), fun _ _ => (by simp [ExtLftCtx.forbidden, ExtLftCtx.exists])⟩
              (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.seal, ExtLftCtx.forbidden,
                ExtLftCtx.exists])))
      case avalid => bc_solve
      bc_norm
      bc_forget p
      bc_step
  · bc_step
    bc_step
    bc_fresh 'h
    bc_step with 'h 'h
    bc_fresh 'k
    bc_step with 'k 'k
    bc_step with 'h 'h
    bc_step
    change WPBlock D _ _ Ω₀ _ _
    refine wpBlock_directReorg (weaken_x _ _ _ (by unfold Ω₁; bc_solve)) ?_
    refine wpBlock_directReorg (Ω' := Ω₂)
      (DirectReorg.subtypeExists (Α := {lh}) (Β := ∅) (C := ∅) ?b1 ?b2 ?b3 ?b4 ?b5 rfl
        (fold_env (by simp [DeclCtx.HasTypeDecl]) _ _) rfl ?bvalid rfl) ?_
    case b1 => bc_decide
    case b2 => bc_decide
    case b3 => bc_decide
    case b4 => simp
    case b5 => simp
    case bvalid => unfold Ω₂; bc_solve
    unfold Ω₂
    bc_norm
    bc_fresh 'r
    bc_step with 'r 'r
    bc_step
    bc_step
    bc_run

#print axioms D_wf
#print axioms D_borrowChecks

end VerifyBCUnsoundC
