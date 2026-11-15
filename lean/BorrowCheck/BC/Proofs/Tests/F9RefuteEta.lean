import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Proofs.ForgetInversion
import BorrowCheck.BC.Proofs.MoveTransport
import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype

/-! Scratch (never imported, never committed): F10 of `reports/f9-refute.md`. The loan clause
(second conjunct) of `self_cover` fails under 2∅ for a reachable formation.

    S⟨X⟩ ::= S ∃γ { b : &γ mut ((X) | (X)), l : Box<mut_loan γ ((mut_loan γ X))> }
    U⟨X⟩ ::= U { next : Box<U⟨X⟩>, s : S⟨X⟩ }
-/

namespace BorrowCheck.BC.F9Eta

abbrev γ : Lifetime := ⟨"γ"⟩

abbrev Sd : TypeDecl where
  name := "S"
  lifetimes := []
  typeVars := [⟨"X", .invariant⟩]
  constructors :=
    [{ name := none, «exists» := [γ],
       fields := [{ name := none,
                    type := .mutBorrow (some (.free γ)) (.tuple [.var "X"]) (.tuple [.var "X"]) },
                  { name := none,
                    type := .box (.mutLoan (some (.free γ))
                      (.tuple [.mutLoan (some (.free γ)) (.var "X")])) }] }]
  «move» := some [false]
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev Ud : TypeDecl where
  name := "U"
  lifetimes := []
  typeVars := [⟨"X", .invariant⟩]
  constructors :=
    [{ name := none, «exists» := [],
       fields := [{ name := none, type := .box (.adt "U" [] [.var "X"]) },
                  { name := none, type := .adt "S" [] [.var "X"] }] }]
  «move» := some [false]
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev D : DeclCtx := ⟨[Ud, Sd], []⟩

theorem wfS : Sd.WellFormed D := by
  unfold BorrowCheck.BC.TypeDecl.WellFormed
  refine ⟨?c, ?ctors, ?var, ?mv, ?cp, ?call, ?fg, ?ex⟩
  case c => unfold BorrowCheck.BC.TypeDecl.Consistent; bc_solve
  case ctors => bc_solve
  case var => bc_solve
  case mv => bc_solve
  case cp => bc_solve
  case call => apply BorrowCheck.BC.Tactics.wfCall_of_tyvars; bc_solve
  case fg => bc_solve
  case ex =>
    intro n hn k hk
    match n, hn, k, hk with
    | 0, _, 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, Value.lifetimes, LftVar.freeLifetimes]
    | 0, _, 1, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, Value.lifetimes, LftVar.freeLifetimes]

theorem wfU : Ud.WellFormed D := by
  unfold BorrowCheck.BC.TypeDecl.WellFormed
  refine ⟨?c, ?ctors, ?var, ?mv, ?cp, ?call, ?fg, ?ex⟩
  case c => unfold BorrowCheck.BC.TypeDecl.Consistent; bc_solve
  case ctors => bc_solve
  case var => bc_solve
  case mv => bc_solve
  case cp => bc_solve
  case call => apply BorrowCheck.BC.Tactics.wfCall_of_tyvars; bc_solve
  case fg => bc_solve
  case ex =>
    intro n hn k hk
    match n, hn, k, hk with
    | 0, _, 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor]
    | 0, _, 1, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor]

theorem wf : D.WellFormed := by
  refine ⟨?_, fun _ h => by simp at h, by decide, by decide⟩
  intro T_d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact wfU
  · exact wfS

theorem hasU : D.HasTypeDecl "U" Ud := by simp [DeclCtx.HasTypeDecl, List.find?]
theorem hasS : D.HasTypeDecl "S" Sd := by simp [DeclCtx.HasTypeDecl, List.find?]

/-! ### The types -/

abbrev P : Value := .var "P"
/-- The hidden lifetime of the folded `S` value. -/
abbrev η : Lifetime := ⟨"h"⟩
/-- The base future type of the cyclic loan, `U⟨P⟩`. -/
abbrev τf : Value := .adt "U" [] [P]
abbrev SP : Value := .adt "S" [] [P]
/-- The ghost formed at the end of `α` (`toBC(v'_c)`). -/
abbrev τc : Value := .cons "U" 0 [P] [.box (.mutLoan none τf), SP]
/-- The base future type of the live loan `ℓ₂` inside the folded `S` value: the promise of
    `b = &η mut *w` (`w : Box<(P)>`), chosen as `(mut_loan η P)` (Rv-MutableBorrow only asks
    `compat`, which ignores loans). -/
abbrev τ'f : Value := .tuple [.mutLoan (some (.free η)) P]

/-- `P` is `Move` but not `Forget`. -/
def Δ1 : LLBCA.TyVarCtx := ⟨fun a => if a = "P" then some (.var "P") else none, {⟨"P", .move⟩}⟩

/-! ### The hide of `η` (Reorg-Subtype-Exists on the local `s`, before the cycle forms) -/

section Hide

def Γη : LftCtx where
  live := {η}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

def Γx : ExtLftCtx := ⟨Γη, {η}, ∅, ∅⟩
def Γi : ExtLftCtx := ⟨Γη, ∅, ∅, ∅⟩

/-- `s = S::C_0{b : &η mut ((mut_loan η P) | (P)), l : Box(mut_loan η ((mut_loan η P)))}`, built
    from `w : Box<(P)>` by `b = &η mut *w` (promise `(mut_loan η P)`). -/
abbrev sExpl : Value :=
  .cons "S" 0 [P] [.mutBorrow (some (.free η)) τ'f (.tuple [P]),
    .box (.mutLoan (some (.free η)) τ'f)]

theorem fieldTypes_Sd_η :
    Sd.fieldTypes 0 [] [P] [some η] =
      [.mutBorrow (some (.free η)) (.tuple [P]) (.tuple [P]),
        .box (.mutLoan (some (.free η)) τ'f)] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    List.findIdx?_cons]

/-- **The hide is derivable**: `⟨Γη, {η}, ∅, ∅⟩ ⊢^∃ s ≤ S⟨P⟩` (ExtSubtype-Cons-Adt at `γ⃗ = [η]`;
    field `b`: ExtSubtype-MutableBorrow with the promise `P ≤ mut_loan η P` by
    ExtSubtype-MutableLoan-Same; field `l`: Refl). After it `η` occurs nowhere in BC's view. -/
theorem hide (Δ : TyVarCtx) : ExtSubtype D Δ Γx ∅ .regular sExpl SP := by
  refine .consAdt (T_d := Sd) (αs' := []) (γs := [η]) (Γs := [Γi, Γi]) rfl rfl hasS rfl rfl
    (fun j hj => ?_) (by decide) rfl (by simp [Γx]) (by simp) (fun i hi => by simp at hi)
    (fun j hj => ?_) fieldTypes_Sd_η rfl ?split rfl (fun k hk hk' => ?_)
  · match j, hj with
    | 0, _ => exact Compat.refl rfl
  · match j, hj with
    | 0, _ => simp [ExtLftCtx.NoForbidden, Value.lifetimes]
  case split =>
    refine ⟨fun k => ?_, ?_, ?_, ?_, fun k => ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · intro x hx
      simp [Γi] at hx
    · intro x hx
      simp [Γi] at hx
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
      | ⟨0, _⟩, ⟨1, _⟩ => simp [Γi, ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [Γi, ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hkj
    · match k with
      | ⟨0, _⟩ => simp [Γx, Γi, ExtLftCtx.withHide, ExtLftCtx.exists]
      | ⟨1, _⟩ => simp [Γx, Γi, ExtLftCtx.withHide, ExtLftCtx.exists]
  · match k, hk with
    | 0, _ =>
        refine .mutBorrow (α := some η) (β := some η) rfl rfl (.refl rfl)
          ⟨by simp [ExtLftCtx.NotForbidden, Γi, ExtLftCtx.forbidden, ExtLftCtx.exists],
           by simp [ExtLftCtx.NotForbidden, Γi, ExtLftCtx.forbidden, ExtLftCtx.exists]⟩ ?_ ?_
        · refine .tuple (Γs := [Γi.seal]) rfl rfl rfl ?_ rfl (fun i hi => ?_)
          · refine ⟨fun k => ?_, ?_, ?_, ?_, fun k => ?_⟩
            · match k with
              | ⟨0, _⟩ => rfl
            · intro x hx
              simp [Γi, ExtLftCtx.seal] at hx
            · intro x hx
              simp [Γi, ExtLftCtx.seal] at hx
            · intro k j hkj
              match k, j with
              | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
            · match k with
              | ⟨0, _⟩ => simp [Γi, ExtLftCtx.seal, ExtLftCtx.exists, ExtLftCtx.forbidden]
          · match i, hi with
            | 0, _ =>
                exact .mutLoanSame (α := some η) rfl rfl
                  (by simp [ExtLftCtx.NotForbidden, ExtLftCtx.seal, Γi, ExtLftCtx.forbidden,
                    ExtLftCtx.exists])
                  (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Value.lifetimes]))
        · exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Value.lifetimes])
    | 1, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Value.lifetimes,
        Γi, ExtLftCtx.forbidden, ExtLftCtx.exists])

end Hide

/-! ### Formation: BC accepts the end of `α` -/

section Formation

abbrev α : Lifetime := ⟨"a"⟩

def Γ0 : LftCtx where
  live := ∅
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

theorem fieldTypes_Ud0 : Ud.fieldTypes 0 [] [P] [] = [.box τf, SP] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    List.findIdx?_cons]

/-- BC's current of `l = &α mut *x` after `(*l).s = move s` (folded) and `(*l).next = move x`. -/
abbrev τcBC : Value := .cons "U" 0 [P] [.box (.mutLoan (some (.free α)) τf), SP]

/-- **Endable-MutBorrow at the end of `α`** (the step that forms the cycle). -/
theorem formation_endable (Δ : TyVarCtx) :
    Value.Endable D Δ Γ0 (.mutBorrow (some (.free α)) τf τcBC) := by
  refine .mutBorrow (α := some α) rfl (fun _ => ?_) ?_
  · refine .consAdt (T_d := Ud) (αs' := []) rfl rfl hasU rfl rfl (fun j hj => ?_) (by decide)
      rfl fieldTypes_Ud0 rfl (fun k hk => ?_)
    · match j, hj with
      | 0, _ => exact Compat.refl rfl
    · match k, hk with
      | 0, _ => exact .box rfl rfl (.mutLoanDeadLeft rfl rfl (by simp) (.mem (by simp [Γ0]))
          (.refl rfl))
      | 1, _ => exact .refl rfl
  · have hU : Value.Endable D Δ Γ0 τf :=
      .adt (αs := []) rfl hasU (fun ⟨i, hi, _⟩ => by simp at hi)
        (fun j hj _ => by
          match j, hj with
          | 0, _ => exact .var rfl)
    have hS : Value.Endable D Δ Γ0 SP :=
      .adt (αs := []) rfl hasS (fun ⟨i, hi, _⟩ => by simp at hi)
        (fun j hj _ => by
          match j, hj with
          | 0, _ => exact .var rfl)
    refine .cons rfl (fun k hk => ?_)
    match k, hk with
    | 0, _ => exact .box rfl (.mutLoan (α := some α) rfl hU)
    | 1, _ => exact hS

end Formation

/-! ### Option 2∅ and the loan clause

`URead0` is `SelfCover.URead` without the premise `cons_exists(T_d, n) = []` (all clauses). -/

section Option0
open BorrowCheck.LLBCA

inductive URead0 (D : DeclCtx) : Value → List SelfCover.UProj → Value → Prop where
  | nil : ∀ {τ τ' : Value}, τ' = τ → URead0 D τ [] τ'
  | mutLoan : ∀ {τ σ τ' : Value} {α : Option LftVar} {Q : List SelfCover.UProj},
      τ = .mutLoan α σ → Q ≠ [] → URead0 D σ Q τ' → URead0 D τ Q τ'
  | shrLoan : ∀ {τ σ τ' : Value} {α : Option LftVar} {Q : List SelfCover.UProj},
      τ = .shrLoan α σ → Q ≠ [] → URead0 D σ Q τ' → URead0 D τ Q τ'
  | resLoan : ∀ {τ τ_p τ_c τ_f τ' : Value} {α β : Option LftVar} {Q : List SelfCover.UProj},
      τ = .resLoan α τ_p τ_c β τ_f → Q ≠ [] → URead0 D τ_f Q τ' → URead0 D τ Q τ'
  | box : ∀ {τ σ τ' : Value} {Q Q' : List SelfCover.UProj},
      τ = .box σ → Q = .deref :: Q' → URead0 D σ Q' τ' → URead0 D τ Q τ'
  | mutBorrow : ∀ {τ τ_p τ_c τ' : Value} {α : Option LftVar} {Q Q' : List SelfCover.UProj},
      τ = .mutBorrow α τ_p τ_c → Q = .deref :: Q' → URead0 D τ_c Q' τ' → URead0 D τ Q τ'
  | resBorrow : ∀ {τ τ_p τ_f τ' : Value} {α β : Option LftVar} {Q Q' : List SelfCover.UProj},
      τ = .resBorrow α τ_p β τ_f → Q = .deref :: Q' → URead0 D τ_p Q' τ' → URead0 D τ Q τ'
  | tuple : ∀ {τ τ_k τ' : Value} {τs : List Value} {k : Nat} {Q Q' : List SelfCover.UProj},
      τ = .tuple τs → Q = .field k :: Q' → τs[k]? = some τ_k → URead0 D τ_k Q' τ' →
      URead0 D τ Q τ'
  | cons : ∀ {τ υ_k τ' : Value} {T : String} {n k : Nat} {τs υs : List Value}
      {Q Q' : List SelfCover.UProj},
      τ = .cons T n τs υs → Q = .ctorField n k :: Q' → υs[k]? = some υ_k →
      URead0 D υ_k Q' τ' → URead0 D τ Q τ'
  | adt : ∀ {τ τ_k τ' : Value} {T : String} {T_d : TypeDecl} {n k : Nat}
      {αs : List (Option Lifetime)} {τs : List Value} {Q Q' : List SelfCover.UProj},
      τ = .adt T (αs.map LftVar.ofOpt) τs → Q = .ctorField n k :: Q' →
      D.HasTypeDecl T T_d →
      (T_d.fieldTypes n αs τs (T_d.emptyExistsArgs n))[k]? = some τ_k →
      URead0 D τ_k Q' τ' → URead0 D τ Q τ'

/-- The loan clause of `self_cover` with `URead0`. -/
def LoanClause0 (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) (τ'_f τ_c : Value) :
    Prop :=
  SelfCover.Fallback D Δ Γ τ'_f ∨
    ∃ Q : List SelfCover.UProj, (∃ τ, URead0 D τ_c Q τ) ∧
      ∀ τ, URead0 D τ_c Q τ →
        ∃ (β' : Option LftVar) (σ : Value) (Α : LftSet),
          SelfCover.lview τ = Value.mutLoan β' σ ∧ Subtype D Δ.toBC Γ.toLftCtx Α τ'_f σ

theorem fieldTypes_U (n k : Nat) (x : Value)
    (h : (Ud.fieldTypes n [] [P] (Ud.emptyExistsArgs n))[k]? = some x) :
    x = .box τf ∨ x = SP := by
  rcases n with _ | n
  · have e : Ud.fieldTypes 0 [] [P] (Ud.emptyExistsArgs 0) = [.box τf, SP] := by
      simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
        Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
        TypeDecl.emptyExistsArgs, List.findIdx?_cons]
    rw [e] at h
    match k, h with
    | 0, h => simp at h; exact Or.inl h.symm
    | 1, h => simp at h; exact Or.inr h.symm
  · simp [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types] at h

/-- `S` read at `∅⃗` (2∅): `&∅ mut ((P) | (P))` and `Box(mut_loan ∅ ((mut_loan ∅ P)))`. -/
theorem fieldTypes_S (n k : Nat) (x : Value)
    (h : (Sd.fieldTypes n [] [P] (Sd.emptyExistsArgs n))[k]? = some x) :
    x = .mutBorrow none (.tuple [P]) (.tuple [P]) ∨
      x = .box (.mutLoan none (.tuple [.mutLoan none P])) := by
  rcases n with _ | n
  · have e : Sd.fieldTypes 0 [] [P] (Sd.emptyExistsArgs 0) =
        [.mutBorrow none (.tuple [P]) (.tuple [P]),
          .box (.mutLoan none (.tuple [.mutLoan none P]))] := by
      simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
        Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
        TypeDecl.emptyExistsArgs, List.findIdx?_cons]
    rw [e] at h
    match k, h with
    | 0, h => simp at h; exact Or.inl h.symm
    | 1, h => simp at h; exact Or.inr h.symm
  · simp [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types] at h

/-- Every type reachable by `uread` from `τ_c` under 2∅. -/
def Reach : List Value :=
  [τc, .box (.mutLoan none τf), .mutLoan none τf, τf, .box τf, SP,
    .mutBorrow none (.tuple [P]) (.tuple [P]), .tuple [P], P,
    .box (.mutLoan none (.tuple [.mutLoan none P])), .mutLoan none (.tuple [.mutLoan none P]),
    .tuple [.mutLoan none P], .mutLoan none P]

theorem reads_in {τ r : Value} {Q : List SelfCover.UProj} (h : URead0 D τ Q r) :
    τ ∈ Reach → r ∈ Reach := by
  induction h with
  | nil he => intro hτ; subst he; exact hτ
  | mutLoan he _ _ ih =>
      intro hτ; subst he; apply ih
      simp [Reach] at hτ ⊢
      rcases hτ with h | h | h <;> simp_all
  | shrLoan he _ _ ih =>
      intro hτ; subst he; simp [Reach] at hτ
  | resLoan he _ _ ih =>
      intro hτ; subst he; simp [Reach] at hτ
  | box he _ _ ih =>
      intro hτ; subst he; apply ih
      simp [Reach] at hτ ⊢
      rcases hτ with h | h | h <;> simp_all
  | mutBorrow he _ _ ih =>
      intro hτ; subst he; apply ih
      simp [Reach] at hτ ⊢
      rcases hτ with ⟨-, -, rfl⟩
      simp
  | resBorrow he _ _ ih =>
      intro hτ; subst he; simp [Reach] at hτ
  | @tuple τ0 τ_k τ' τs k Q Q' he _ hk _ ih =>
      intro hτ; subst he; apply ih
      simp [Reach] at hτ
      rcases hτ with rfl | rfl
      · match k, hk with
        | 0, hk => simp at hk; subst hk; simp [Reach]
      · match k, hk with
        | 0, hk => simp at hk; subst hk; simp [Reach]
  | @cons τ0 υ_k τ' T n k τs υs Q Q' he _ hk _ ih =>
      intro hτ; subst he; apply ih
      simp [Reach] at hτ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
      match k, hk with
      | 0, hk => simp at hk; subst hk; simp [Reach]
      | 1, hk => simp at hk; subst hk; simp [Reach]
  | @adt τ0 τ_k τ' T T_d n k αs τs Q Q' he _ hd hk _ ih =>
      intro hτ; subst he; apply ih
      simp only [Reach, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [reduceCtorEq, Value.adt.injEq] at h
      · obtain ⟨rfl, h1, rfl⟩ := h
        have : αs = [] := by simpa using h1.symm
        subst this
        simp [DeclCtx.HasTypeDecl, List.find?] at hd
        subst hd
        rcases fieldTypes_U n k τ_k hk with rfl | rfl <;> simp [Reach]
      · obtain ⟨rfl, h1, rfl⟩ := h
        have : αs = [] := by simpa using h1.symm
        subst this
        simp [DeclCtx.HasTypeDecl, List.find?] at hd
        subst hd
        rcases fieldTypes_S n k τ_k hk with rfl | rfl <;> simp [Reach]

/-- The `lview` of a reachable type is a mutable loan only with content `U⟨P⟩`, `(mut_loan ∅ P)`
    or `P`. -/
theorem lview_cases {r : Value} (hr : r ∈ Reach) {β : Option LftVar} {σ : Value}
    (h : SelfCover.lview r = .mutLoan β σ) :
    σ = τf ∨ σ = .tuple [.mutLoan none P] ∨ σ = P := by
  simp only [Reach, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SelfCover.lview, SelfCover.strip] at h
  · exact Or.inl h.2.symm
  · exact Or.inr (Or.inl h.2.symm)
  · exact Or.inr (Or.inr h.2.symm)

theorem P_wf : P.WellFormed D Δ1.toBC :=
  .var rfl (by simp [Δ1, LLBCA.TyVarCtx.toBC, LLBCA.TyVarCtx.Contains])

theorem ml_wf : (Value.mutLoan (some (.free η)) P).WellFormed D Δ1.toBC :=
  .mutLoan (α := some η) rfl P_wf

theorem τ'f_wf : τ'f.WellFormed D Δ1.toBC :=
  .tuple rfl (fun τ hτ => by simp at hτ; subst hτ; exact ml_wf)

theorem P_not_forget : ¬ TyVarForget Δ1.toBC "P" := by
  simp [TyVarForget, Δ1, LLBCA.TyVarCtx.toBC]

theorem ml_not_forgettable {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    (hf : Forgettable D Δ1.toBC Γ Α inside (.mutLoan (some (.free η)) P)) : False := by
  have hH := hf.forgetHead wf ml_wf
  simp only [ForgetHead] at hH
  exact P_not_forget hH.2.2

/-- `mut_loan η P` is not below any moveable type while `η` is live and `P` is not `Forget`
    (the mutable-loan inversion of `MoveTransport.lean`). -/
theorem no_sub_ml {Γ : LftCtx} {Α : LftSet} {σ : Value} (hη : η ∈ Γ.live)
    (hmv : σ.isMoveable D Δ1.toBC)
    (h : Subtype D Δ1.toBC Γ Α (.mutLoan (some (.free η)) P) σ) : False := by
  have htf := Subtype.toTransFree wf ml_wf h
  rcases Subtype.isMoveable_inv_mutLoan (α := some η) htf hmv with hf | ⟨hα, -⟩
  · exact ml_not_forgettable hf
  · rcases hα with hα | hα
    · simp at hα
    · cases hα with
      | mem hn => exact hn hη

/-- `(mut_loan η P)` is not below any moveable type (tuple inversion, then `no_sub_ml`). -/
theorem no_sub {Γ : LftCtx} {Α : LftSet} {σ : Value} (hη : η ∈ Γ.live)
    (hmv : σ.isMoveable D Δ1.toBC) (h : Subtype D Δ1.toBC Γ Α τ'f σ) : False := by
  have htf := Subtype.toTransFree wf τ'f_wf h
  rcases Subtype.isMoveable_inv_tuple htf hmv with hf | hc
  · have hH := hf.forgetHead wf τ'f_wf
    simp only [ForgetHead] at hH
    exact ml_not_forgettable (hH _ (by simp))
  · obtain ⟨ρ, hs, hρ⟩ := hc 0 (by simp)
    exact no_sub_ml hη hρ hs

theorem τf_moveable : τf.isMoveable D Δ1.toBC :=
  .adt (αs := []) rfl hasU rfl (fun j hj hC => by
    match j, hj with
    | 0, _ => simp at hC)

theorem P_moveable : P.isMoveable D Δ1.toBC :=
  .var rfl (by simp [TyVarMove, Δ1, LLBCA.TyVarCtx.toBC])

theorem tml_moveable : (Value.tuple [.mutLoan none P]).isMoveable D Δ1.toBC :=
  .tuple rfl (fun i hi => by
    match i, hi with
    | 0, _ => exact .mutLoan (α := none) rfl rfl P_moveable)

/-- **The loan clause fails under 2∅** for the live loan `ℓ₂` (future `mut_loan η P`, `η`
    hidden hence live) inside the content of the cyclic borrow whose ghost is `τ_c`, in every
    context where `η` is live: no fallback, and every 2∅ read whose `lview` is a mutable loan
    has content `U⟨P⟩` or `P`, neither above `mut_loan η P`. -/
theorem not_loanClause0 (Γ : LLBCA.LftCtx) (hη : η ∈ Γ.toLftCtx.live) :
    ¬ LoanClause0 D Δ1 Γ τ'f τc := by
  rintro (⟨τ', Α, Α', hs, hf⟩ | ⟨Q, ⟨τ, hτ⟩, hall⟩)
  · have hs' := SubtypeM.mono_alpha hs (Finset.subset_union_left (s₂ := Α'))
    have hf' := Forgettable.mono_alpha hf (Finset.subset_union_right (s₁ := Α))
    have hτ : Forgettable D Δ1.toBC Γ.toLftCtx (Α ∪ Α') true τ'f := .subtype hs' hf'
    have hH := hτ.forgetHead wf τ'f_wf
    simp only [ForgetHead] at hH
    exact ml_not_forgettable (hH _ (by simp))
  · obtain ⟨β', σ, Α, hl, hs⟩ := hall τ hτ
    have hr := reads_in hτ (by simp [Reach])
    rcases lview_cases hr hl with rfl | rfl | rfl
    · exact no_sub hη τf_moveable hs
    · exact no_sub hη tml_moveable hs
    · exact no_sub hη P_moveable hs

end Option0

end BorrowCheck.BC.F9Eta

/--
info: 'BorrowCheck.BC.F9Eta.not_loanClause0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Eta.not_loanClause0
/--
info: 'BorrowCheck.BC.F9Eta.hide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Eta.hide
/--
info: 'BorrowCheck.BC.F9Eta.formation_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Eta.formation_endable
/--
info: 'BorrowCheck.BC.F9Eta.wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Eta.wf
