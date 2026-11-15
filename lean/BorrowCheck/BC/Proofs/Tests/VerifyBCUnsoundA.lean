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

namespace VerifyBCUnsound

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
    let q: &'r mut S;
    let u: ();

    b = Box::new(0u32);
    x = &mut *b;
    y = &mut *x;
    s = S::C(move b);
    q = &mut s;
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
/-- `main`'s environment before the weakening of `x`. -/
def Ω₀ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)), ("s", sC),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", .mutBorrow (some lh) tU32 (.mutLoan (some lk) tU32)),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
/-- After Reorg-Subtype: `x : &∅ mut (u32 | mut_loan 'k u32)` (no kill-step checked). -/
def Ω₁ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)), ("s", sC),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", .mutBorrow none tU32 (.mutLoan (some lk) tU32)),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
/-- After Reorg-Subtype-Exists, `Α = {'h}`: `s : S`. -/
def Ω₂ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)), ("s", tS),
  ("y", .mutBorrow (some lk) tU32 tU32), ("x", .mutBorrow none tU32 (.mutLoan (some lk) tU32)),
  ("b", .bot (.box (.mutLoan (some lh) tU32))), ("@out", .bot (.tuple []))]⟩

open BorrowCheck.BC in
/-- Reorg-Subtype weakening `x : &'h mut (u32 | mut_loan 'k u32)` to `&∅ mut (…)`
    (Subtype-MutableBorrow, `'h ≥ ∅` by Lft-Dead-Le; the contents by reflexivity). -/
theorem weaken_x (Dx : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (hvalid : Env.AllValidLifetimes Γ Ω₁) :
    DirectReorg Dx Δ Γ Ω₀ Γ Ω₁ := by
  refine .subtype rfl ?_ hvalid
  refine .cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, .refl rfl⟩
    (.cons ⟨rfl, .refl rfl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl rfl⟩
    (.cons ⟨rfl, .refl rfl⟩ .nil))))))
  exact .mutBorrow (α := some lh) (β := none) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)

open BorrowCheck.BC in
/-- The extended environment subtyping of the fold: `s` gets the hidden `'h`; every other
    binding is compared by reflexivity (none mentions `'h`, up to layout annotations). -/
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
  · exact fold_S hD _ _ (some lh) lh (.refl rfl)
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
    -- Reorg-Subtype: x : &'h mut (u32 | mut_loan 'k u32) ≤ &∅ mut (u32 | mut_loan 'k u32)
    refine wpBlock_directReorg (weaken_x _ _ _ (by unfold Ω₁; bc_solve)) ?_
    -- Reorg-Subtype-Exists, Α = {'h}: s : S.C{Box<mut_loan 'h u32>} ≤ S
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

/-! ### Variant: the callee frees the box and allocates a new one (`y` dangles in PL) -/

crate W begin
  enum S { C(Box<u32>) }

  fn f<'r>(p: &'r mut S) {
    match *p {
      S::C => {
        free (*p).0;
        (*p).0 = Box::new(7u32);
      }
    }
    @out = ();
    return;
  }
end

open BorrowCheck.BC in
@[reducible] def DW : DeclCtx := ⟨[S_d], [W.Fn.f, V.Fn.main]⟩

open BorrowCheck.BC in
/-- ExtSubtype-Cons-Adt then ExtSubtype-MutableLoan-Same: `S.C{Box<u32>} ≤ S` hiding `γ`. -/
theorem fold_S_box (Δ : TyVarCtx) (Γ₀ : LftCtx) (γ : Lifetime) :
    ExtSubtype DW Δ ⟨Γ₀, {γ}, ∅, ∅⟩ ∅ .regular (.cons "S" 0 [] [.box tU32]) tS := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.box tU32])
    (τf := [.box (.mutLoan ((some γ : Option Lifetime) : Option LftVar) tU32)]) (γs := [γ])
    (Γs := [⟨Γ₀, ∅, ∅, ∅⟩]) rfl rfl (by simp [DeclCtx.HasTypeDecl]) rfl rfl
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
      refine .box rfl rfl (.mutLoanSame rfl rfl ?_
        (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.seal, tU32, Value.lifetimes])))
      intro a _; simp [ExtLftCtx.forbidden, ExtLftCtx.exists]

open BorrowCheck.BC in
theorem DW_wf : DW.WellFormed := by
  refine ⟨?types, ?funs, by decide, by decide⟩
  case types =>
    intro T_d hT
    simp only [DW, List.mem_cons, List.not_mem_nil, or_false] at hT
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
    simp only [DW, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · unfold FunDecl.WellFormed
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals bc_solve
    · unfold FunDecl.WellFormed
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals bc_solve

open BorrowCheck.BC in
theorem DW_borrowChecks : DW.BorrowChecks := by
  bc_borrow_checks
  · bc_norm
    refine wpBlock_cons (Relation.ReflTransGen.refl) ?_
    apply wpStmt_matchAdtEx (γs := [⟨"g"⟩]) (T_d := S_d) (T := "S") (αs := []) (τs := [])
      (π := ⟨0, [.deref]⟩) (b := [bc_block| free (*p).0; (*p).0 = Box::new(7u32); ])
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
          exact fold_S_box _ _ ⟨"d"⟩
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
    change WPBlock DW _ _ Ω₀ _ _
    -- Reorg-Subtype: x : &'h mut (u32 | mut_loan 'k u32) ≤ &∅ mut (u32 | mut_loan 'k u32)
    refine wpBlock_directReorg (weaken_x _ _ _ (by unfold Ω₁; bc_solve)) ?_
    -- Reorg-Subtype-Exists, Α = {'h}: s : S.C{Box<mut_loan 'h u32>} ≤ S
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

#print axioms DW_wf
#print axioms DW_borrowChecks

end VerifyBCUnsound
