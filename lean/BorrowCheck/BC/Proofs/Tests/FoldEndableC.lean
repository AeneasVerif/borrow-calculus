import BorrowCheck.BC
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver

/-! Scratch (never imported, never committed): `reports/fold-endable-investigation.md` §1.
Tuple variant of `VerifyBCUnsoundA`: `x` is weakened, then moved next to `s` in `t`; the fold
of `t.0` hides `'h`. BC accepts it today; premise (iv) (bindings receiving no hidden lifetime)
holds at both folds, (i) fails at main's fold. -/

open BorrowCheck.BC.Tactics

open Lean Elab Tactic in
/-- Normalize the environment and lifetime context of the main `WPBlock` goal. -/
elab "bc_norm" : tactic => do
  let g ← getMainGoal
  let gs ← getGoals
  let g' ← BorrowCheck.BC.Tactics.normGoal g
  setGoals (g' :: gs.tail)

namespace FoldEndableC

crate V begin
  enum S { C(Box<u32>) }

  fn f<'r>(p: &'r mut S) {
    match *p {
      S::C => {
        *(*p).0 = 7u32;
      }
    }
    @out = ();
    return;
  }

  fn main() {
    let b: Box<u32>;
    let x: &'h mut u32;
    let y: &'k mut u32;
    let s: S;
    let t: (S, &'h mut u32);
    let q: &'r mut S;
    let u: ();

    b = Box::new(0u32);
    x = &mut *b;
    y = &mut *x;
    s = S::C(move b);
    t = (move s, move x);
    q = &mut t.0;
    u = f::<'r>(move q);
    *y = 3u32;
    abort;
  }
end

open BorrowCheck.BC in
@[reducible] def S_d : TypeDecl :=
  { V.Ty.S with
    constructors := [⟨some "C", [⟨"a"⟩],
      [⟨none, .box (.mutLoan (some (LftVar.free ⟨"a"⟩)) (.lit (.int .u32)))⟩]⟩] }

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
def tU32 : Value := .lit (.int .u32)

open BorrowCheck.BC in
def tS : Value := .adt "S" [] []

open BorrowCheck.BC in
theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [] [] [some γ] =
      [.box (.mutLoan ((some γ : Option Lifetime) : Option LftVar) tU32)] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, tU32, V.Ty.S]

open BorrowCheck.BC in
/-- ExtSubtype-Cons-Adt: `S.C{Box<mut_loan α^? u32>} ≤ S`, hiding `γ ∈ Γ.hide`, when
    `Γ ⊢ α^? ≤ γ` (`α^? = γ`, or `α^? = ∅`). -/
theorem fold_S {Dx : DeclCtx} (hD : Dx.HasTypeDecl "S" S_d) (Δ : TyVarCtx) (Γ₀ : LftCtx)
    (α : Option Lifetime) (γ : Lifetime) (hle : LftLe Γ₀ α (some γ)) :
    ExtSubtype Dx Δ ⟨Γ₀, {γ}, ∅, ∅⟩ ∅ .regular
      (.cons "S" 0 [] [.box (.mutLoan (α : Option LftVar) tU32)]) tS := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (α : Option LftVar) tU32)])
    (τf := [.box (.mutLoan ((some γ : Option Lifetime) : Option LftVar) tU32)]) (γs := [γ])
    (Γs := [⟨Γ₀, ∅, ∅, ∅⟩]) rfl rfl hD rfl rfl
    (fun _ hj => by simp at hj) (by simp) rfl (by simp) (by simp)
    (fun _ hi => by simp at hi) (fun _ hj => by simp at hj) (fieldTypes_S γ) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
    · simp [ExtLftCtx.withHide]
    · simp [ExtLftCtx.withHide]
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    · intro k
      match k with
      | ⟨0, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ =>
      refine .box rfl rfl (.mutLoan rfl rfl hle ⟨?_, ?_⟩
        (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, tU32, Value.lifetimes])))
      · intro a _; simp [ExtLftCtx.forbidden, ExtLftCtx.exists]
      · intro a _; simp [ExtLftCtx.forbidden, ExtLftCtx.exists]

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
def lh : Lifetime := ⟨"h"⟩

open BorrowCheck.BC in
def lk : Lifetime := ⟨"k"⟩

open BorrowCheck.BC in
def lr : Lifetime := ⟨"r"⟩

open BorrowCheck.BC in
/-- `S.C{Box<mut_loan 'h u32>}`. -/
def sC : Value := .cons "S" 0 [] [.box (.mutLoan ((some lh : Option Lifetime) : Option LftVar) tU32)]

open BorrowCheck.BC in
def xDead : Value := .mutBorrow none tU32 (.mutLoan (some lk) tU32)

open BorrowCheck.BC in
def tTy : Value := .tuple [tS, .mutBorrow (some lh) tU32 tU32]

open BorrowCheck.BC in
/-- `main`'s environment before the weakening of `x`. -/
def Ω₀ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)),
  ("t", .bot tTy), ("s", sC),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", .mutBorrow (some lh) tU32 (.mutLoan (some lk) tU32)),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
/-- After Reorg-Subtype: `x : &∅ mut (u32 | mut_loan 'k u32)` (no kill-step checked). -/
def Ω₁ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)),
  ("t", .bot tTy), ("s", sC),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", xDead),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
theorem weaken_x (Dx : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (hvalid : Env.AllValidLifetimes Γ Ω₁) :
    DirectReorg Dx Δ Γ Ω₀ Γ Ω₁ := by
  refine .subtype rfl ?_ hvalid
  refine .cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, .refl rfl⟩
    (.cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl rfl⟩
    (.cons ⟨rfl, .refl rfl⟩ .nil)))))))
  exact .mutBorrow (α := some lh) (β := none) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)

open BorrowCheck.BC in
/-- Input of main's fold: `t = (S.C{Box<mut_loan 'h u32>}, x)`. -/
def Ω₂ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)),
  ("t", .tuple [sC, xDead]), ("s", .bot sC),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", .bot xDead),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
/-- Output of main's fold (Reorg-Subtype-Exists, `Α = {'h}`): `t = (S, x)`. -/
def Ω₃ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)),
  ("t", .tuple [tS, xDead]), ("s", .bot sC),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", .bot xDead),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
theorem fold_env_t {Dx : DeclCtx} (hD : Dx.HasTypeDecl "S" S_d) (Δ : TyVarCtx) (c : LftCtx) :
    ExtEnvSubtype Dx Δ ⟨c, {lh}, ∅, ∅⟩ Ω₂ Ω₃ := by
  have nf : ∀ (Y : Finset Lifetime) (τ : Value), τ.lifetimes ∩ Y = ∅ →
      ExtLftCtx.NoForbidden ⟨c, ∅, ∅, Y⟩ τ := by
    intro Y τ h
    simpa [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists] using h
  have nfx : ∀ Y, ExtLftCtx.NoForbidden ⟨c, ∅, ∅, Y⟩ xDead → True := fun _ _ => trivial
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two' _ _ _, .refl rfl rfl (nf _ _ (by simp [Value.lifetimes])), ?_⟩
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two' _ _ _, .refl rfl rfl (nf _ _ (by simp [Value.lifetimes])), ?_⟩
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two _ _ _, ?_, ?_⟩
  · refine .tuple rfl rfl rfl (split_two _ _ _) rfl ?_
    intro i hi
    match i, hi with
    | 0, _ => exact fold_S hD _ _ (some lh) lh (.refl rfl)
    | 1, _ =>
        refine .refl rfl rfl (nf _ _ ?_)
        simp [xDead, Value.lifetimes, tU32, lk, lh, LftVar.freeLifetimes, LftVar.toFree?]
  unfold ExtEnvSubtype
  refine ⟨rfl, _, _, split_two _ ∅ _, .refl rfl rfl (nf _ _ (by simp [Value.lifetimes])), ?_⟩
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
      (π := ⟨0, [.deref]⟩) (b := [bc_block| *(*p).0 = 7u32; ])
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
      bc_step
      bc_step
      bc_fresh 'd
      -- Reorg-Subtype-Exists, Α = {d}: p : &'r mut (S | S.C{Box<mut_loan ∅ u32>}) ≤ &'r mut (S | S)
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
          exact fold_S (by simp [DeclCtx.HasTypeDecl]) _ _ none ⟨"d"⟩ (.deadLe .empty)
      case avalid => bc_solve
      bc_norm
      bc_forget p
      bc_step
  · bc_step
    bc_fresh 'h
    bc_step with 'h 'h
    bc_fresh 'k
    bc_step with 'k 'k
    bc_step
    change WPBlock D _ _ Ω₀ _ _
    refine wpBlock_directReorg (weaken_x _ _ _ (by unfold Ω₁; bc_solve)) ?_
    unfold Ω₁
    bc_norm
    bc_step
    change WPBlock D _ _ Ω₂ _ _
    -- Reorg-Subtype-Exists, Α = {'h}: t.0 : S.C{Box<mut_loan 'h u32>} ≤ S; x (in t.1) unchecked
    refine wpBlock_directReorg (Ω' := Ω₃)
      (DirectReorg.subtypeExists (Α := {lh}) (Β := ∅) (C := ∅) ?b1 ?b2 ?b3 ?b4 ?b5 rfl
        (fold_env_t (by simp [DeclCtx.HasTypeDecl]) _ _) rfl ?bvalid rfl) ?_
    case b1 => bc_decide
    case b2 => bc_decide
    case b3 => bc_decide
    case b4 => simp
    case b5 => simp
    case bvalid => unfold Ω₃; bc_solve
    unfold Ω₃
    bc_norm
    bc_fresh 'r
    bc_step with 'r 'r
    bc_step
    bc_step
    bc_run


/-! The extra premise at main's fold, formulation (iv): every binding that receives no hidden
lifetime in the split of `fold_env_t` (all but `t`) is endable; formulation (i) fails on `t.1`. -/

open BorrowCheck.BC in
theorem fold_iv_holds (Δ : TyVarCtx) (Γ : LftCtx) (hk : lk ∈ Γ.live) :
    ∀ p ∈ Ω₂.bindings.eraseIdx 2, p.2.Endable D Δ Γ := by
  intro p hp
  simp only [Ω₂, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .bot rfl
  · exact .bot rfl
  · exact .bot rfl
  · refine .mutBorrow (α := some lk) rfl (fun hd => ?_) (.lit rfl)
    exact absurd hk (LftDead.not_live hd)
  · exact .bot rfl
  · exact .bot rfl
  · exact .bot rfl

end FoldEndableC

#print axioms FoldEndableC.D_wf
#print axioms FoldEndableC.D_borrowChecks
#print axioms FoldEndableC.fold_iv_holds
