import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Proofs.ForgetInversion
import BorrowCheck.BC.Proofs.MoveTransport
import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype

/-! Scratch (never imported, never committed): `reports/p19-cp21-review.md` Part 2.
L3-fold is false: a reachable formation whose cycle path crosses a folded value recording a
hidden `η` that occurs at a *loan* position of the formation loan's `τ_f`.

    V⟨'d, X⟩ ::= C_0 {}
               | C_1 ∃γ { s : Box<mut_loan 'd (Box<V⟨'d, X⟩>, Box<mut_loan γ X>)>,
                          b : &γ mut (X | X),
                          t : Box<mut_loan γ X> }

`τ_f = (Box<V⟨δ, P⟩>, Box<mut_loan η P>)`, ghost `τ_c = (Box<V⟨δ, P⟩>, Box<P>)`. -/

namespace BorrowCheck.BC.P19CP21F

abbrev d : Lifetime := ⟨"d"⟩
abbrev γ : Lifetime := ⟨"g"⟩
abbrev X : Value := .var "X"

abbrev Vd : TypeDecl where
  name := "V"
  lifetimes := [⟨d, .invariant⟩]
  typeVars := [⟨"X", .invariant⟩]
  constructors :=
    [{ name := none, «exists» := [], fields := [] },
     { name := none, «exists» := [γ],
       fields := [{ name := none,
                    type := .box (.mutLoan (some (.free d))
                      (.tuple [.box (.adt "V" [some (.free d)] [X]),
                               .box (.mutLoan (some (.free γ)) X)])) },
                  { name := none, type := .mutBorrow (some (.free γ)) X X },
                  { name := none, type := .box (.mutLoan (some (.free γ)) X) }] }]
  «move» := some [false]
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev D : DeclCtx := ⟨[Vd], []⟩

theorem wfV : Vd.WellFormed D := by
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
    | 1, _, 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts,
        Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
    | 1, _, 1, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts,
        Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
    | 1, _, 2, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts,
        Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]

theorem wf : D.WellFormed := by
  refine ⟨?_, fun _ h => by simp at h, by decide, by decide⟩
  intro T_d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exact wfV

theorem hasV : D.HasTypeDecl "V" Vd := by simp [DeclCtx.HasTypeDecl, List.find?]

/-! ### The types at the formation -/

abbrev P : Value := .var "P"
/-- The signature lifetime `δ` (with `α ≤ δ`), argument of every `V` header. -/
abbrev δ : Lifetime := ⟨"e"⟩
/-- The hidden lifetime recorded by the folded `V::C_1` value inside the cycle. -/
abbrev η : Lifetime := ⟨"h"⟩
abbrev VδP : Value := .adt "V" ([some δ].map LftVar.ofOpt) [P]
/-- `τ_f`: the type of `*x` when `l = &α mut *x` was created. -/
abbrev τf : Value := .tuple [.box VδP, .box (.mutLoan (some (.free η)) P)]
/-- The ghost `toBC(v'_c)`: the folded `V` value shows its header only. -/
abbrev τc : Value := .tuple [.box VδP, .box P]
/-- `τ_f` read through `V⟨δ, P⟩` at `∅⃗` (2∅). -/
abbrev C0 : Value := .tuple [.box VδP, .box (.mutLoan none P)]
abbrev s0 : Value := .box (.mutLoan (some (.free δ)) C0)
abbrev b0 : Value := .mutBorrow none P P
abbrev t0 : Value := .box (.mutLoan none P)

def Δ1 : LLBCA.TyVarCtx := ⟨fun a => if a = "P" then some (.var "P") else none, {⟨"P", .move⟩}⟩

theorem fieldTypes_V (n k : Nat) (x : Value)
    (h : (Vd.fieldTypes n [some δ] [P] (Vd.emptyExistsArgs n))[k]? = some x) :
    x = s0 ∨ x = b0 ∨ x = t0 := by
  rcases n with _ | _ | n
  · simp [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types] at h
  · have e : Vd.fieldTypes 1 [some δ] [P] (Vd.emptyExistsArgs 1) = [s0, b0, t0] := by
      simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
        Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
        TypeDecl.emptyExistsArgs, TypeDecl.substLftVar]
    rw [e] at h
    match k, h with
    | 0, h => simp at h; exact Or.inl h.symm
    | 1, h => simp at h; exact Or.inr (Or.inl h.symm)
    | 2, h => simp at h; exact Or.inr (Or.inr h.symm)
  · simp [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types] at h

open BorrowCheck.LLBCA in
/-- Every type `uread` (2∅) reaches from `τ_c`. -/
def Reach : List Value :=
  [τc, .box VδP, VδP, .box P, P, s0, .mutLoan (some (.free δ)) C0, C0, b0, t0, .mutLoan none P]

theorem reads_in {τ r : Value} {Q : List LLBCA.SelfCover.UProj}
    (h : LLBCA.SelfCover.URead D τ Q r) : τ ∈ Reach → r ∈ Reach := by
  induction h with
  | nil he => intro hτ; subst he; exact hτ
  | mutLoan he _ _ ih =>
      intro hτ; subst he; apply ih
      simp only [Reach, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [reduceCtorEq, Value.mutLoan.injEq] at h
      · rw [h.2]; simp [Reach]
      · rw [h.2]; simp [Reach]
  | shrLoan he _ _ ih =>
      intro hτ; subst he; simp [Reach] at hτ
  | resLoan he _ _ ih =>
      intro hτ; subst he; simp [Reach] at hτ
  | box he hQ _ ih =>
      intro hτ; subst he; apply ih
      simp only [Reach, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [reduceCtorEq, Value.box.injEq] at h <;> (rw [h]; simp [Reach])
  | mutBorrow he _ _ ih =>
      intro hτ; subst he; apply ih
      simp only [Reach, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [reduceCtorEq, Value.mutBorrow.injEq] at h
      rw [h.2.2]; simp [Reach]
  | resBorrow he _ _ ih =>
      intro hτ; subst he; simp [Reach] at hτ
  | @tuple τ0 τ_k τ' τs k Q Q' he _ hk _ ih =>
      intro hτ; subst he; apply ih
      simp only [Reach, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [reduceCtorEq, Value.tuple.injEq] at h
      · subst h
        match k, hk with
        | 0, hk => simp at hk; subst hk; simp [Reach]
        | 1, hk => simp at hk; subst hk; simp [Reach]
      · subst h
        match k, hk with
        | 0, hk => simp at hk; subst hk; simp [Reach]
        | 1, hk => simp at hk; subst hk; simp [Reach]
  | cons he _ _ _ ih =>
      intro hτ; subst he; simp [Reach] at hτ
  | @adt τ0 τ_k τ' T T_d n k αs τs Q Q' he _ hd hk _ ih =>
      intro hτ; subst he; apply ih
      simp only [Reach, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with h | h | h | h | h | h | h | h | h | h | h <;>
        simp only [reduceCtorEq, Value.adt.injEq] at h
      obtain ⟨rfl, h1, rfl⟩ := h
      have : αs = [some δ] := by
        have h2 := congrArg (List.map LftVar.toFree?) h1
        simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id',
          List.map_cons, List.map_nil] at h2
        exact h2.trans rfl
      subst this
      simp [DeclCtx.HasTypeDecl, List.find?] at hd
      subst hd
      rcases fieldTypes_V n k τ_k hk with rfl | rfl | rfl <;> simp [Reach]

theorem readsIter_in {Q : List LLBCA.SelfCover.UProj} {k : Nat} {r : Value}
    (h : LLBCA.SelfCover.UReadIter D τc Q k r) : r ∈ Reach := by
  induction h with
  | zero he => subst he; simp [Reach]
  | succ _ hr ih => exact reads_in hr ih

/-! ### No cover: no fallback, and every 2∅ read is below no supertype of `τ_f` -/

abbrev mlη : Value := .mutLoan (some (.free η)) P

theorem P_wf : P.WellFormed D Δ1.toBC :=
  .var rfl (by simp [Δ1, LLBCA.TyVarCtx.toBC, LLBCA.TyVarCtx.Contains])

theorem mlη_wf : mlη.WellFormed D Δ1.toBC := .mutLoan (α := some η) rfl P_wf

theorem P_not_forget : ¬ TyVarForget Δ1.toBC "P" := by
  simp [TyVarForget, Δ1, LLBCA.TyVarCtx.toBC]

theorem P_moveable : P.isMoveable D Δ1.toBC :=
  .var rfl (by simp [TyVarMove, Δ1, LLBCA.TyVarCtx.toBC])

theorem mlη_not_forgettable {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    (hf : Forgettable D Δ1.toBC Γ Α inside mlη) : False := by
  have hH := hf.forgetHead wf mlη_wf
  simp only [ForgetHead] at hH
  exact P_not_forget hH.2.2

/-- `mut_loan η P` is below no moveable type while `η` is live. -/
theorem no_sub_ml {Γ : LftCtx} {Α : LftSet} {σ : Value} (hη : η ∈ Γ.live)
    (hmv : σ.isMoveable D Δ1.toBC) (h : SubtypeTF D Δ1.toBC Γ Α mlη σ) : False := by
  rcases Subtype.isMoveable_inv_mutLoan (α := some η) h hmv with hf | ⟨hα, -⟩
  · exact mlη_not_forgettable hf
  · rcases hα with hα | hα
    · simp at hα
    · cases hα with
      | mem hn => exact hn hη

/-- `Box<mut_loan η P> ≤ Box<σ'>` fails for a moveable `σ'`. -/
theorem no_sub_box {Γ : LftCtx} {Α : LftSet} {σ' : Value} (hη : η ∈ Γ.live)
    (hmv : σ'.isMoveable D Δ1.toBC) (h : SubtypeTF D Δ1.toBC Γ Α (.box mlη) (.box σ')) :
    False := by
  cases h
  all_goals first
    | (simp at *; done)
    | skip
  case refl he =>
    simp only [Value.box.injEq] at he
    subst he
    cases hmv with
    | @mutLoan v α τ he' hn _ =>
        cases α with
        | none => simp at he'
        | some a => simp at hn
    | _ => simp_all
  case box =>
    simp only [Value.box.injEq] at *
    subst_vars
    exact no_sub_ml hη hmv ‹_›

theorem tf_wf : τf.WellFormed D Δ1.toBC := by
  refine .tuple rfl (fun τ hτ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · refine .box rfl (.adt (T_d := Vd) (αs := [some δ]) rfl hasV rfl rfl (fun τ hτ => ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    subst hτ
    exact P_wf
  · exact .box rfl mlη_wf

/-- `τ_f` is below none of the stripped 2∅ reads of `τ_c` while `η` is live. -/
theorem no_sub_read {Γ : LftCtx} {Α : LftSet} {r : Value} (hη : η ∈ Γ.live) (hr : r ∈ Reach)
    (h : Subtype D Δ1.toBC Γ Α τf (LLBCA.SelfCover.strip r)) : False := by
  have htf := Subtype.toTransFree wf tf_wf h
  simp only [Reach, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [LLBCA.SelfCover.strip] at htf
  all_goals
    cases htf
    all_goals first
      | (simp at *; done)
      | skip
  all_goals
    rename_i τs τs' _ hall e0 e1
    simp only [τf, τc, C0, Value.tuple.injEq] at e0 e1
    subst e0; subst e1
    have h1 := hall 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    first
      | exact no_sub_box hη P_moveable h1
      | exact no_sub_box hη (.mutLoan (α := none) rfl rfl P_moveable) h1

/-- **`covers(Γ, τ_f, τ_c)` fails at the formation**, in every context where `η` is live
    (hidden lifetimes are live): no fallback (`τ_f` would be forgettable, hence `P`), and
    every 2∅ read of `τ_c`, at every depth along every path, is above `τ_f` only if
    `mut_loan η P ≤ P` or `mut_loan η P ≤ mut_loan ∅ P`. -/
theorem not_covers (Γ : LLBCA.LftCtx) (hη : η ∈ Γ.toLftCtx.live) :
    ¬ LLBCA.SelfCover.Covers D Δ1 Γ τf τc := by
  rintro (⟨τ', Α, Α', hs, hf⟩ | ⟨Q, k₀, -, hall⟩)
  · have hs' := SubtypeM.mono_alpha hs (Finset.subset_union_left (s₂ := Α'))
    have hf' := Forgettable.mono_alpha hf (Finset.subset_union_right (s₁ := Α))
    have hτ : Forgettable D Δ1.toBC Γ.toLftCtx (Α ∪ Α') true τf := .subtype hs' hf'
    have hH := hτ.forgetHead wf tf_wf
    simp only [ForgetHead] at hH
    have hb := hH (.box mlη) (by simp)
    have hbw : (Value.box mlη).WellFormed D Δ1.toBC := .box rfl mlη_wf
    have hH2 := hb.forgetHead wf hbw
    simp only [ForgetHead] at hH2
    exact mlη_not_forgettable hH2
  · obtain ⟨⟨τ, hτ⟩, hgood⟩ := hall k₀ le_rfl
    obtain ⟨Α, hs⟩ := hgood τ hτ
    exact no_sub_read hη (readsIter_in hτ) hs

/-- info: 'BorrowCheck.BC.P19CP21F.not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_covers

/-! ### BC side: the hide of `η` (step 6) and the end of `α` (step 8)

`fn f<P: Move>(x : Box<(Box<V⟨δ, P⟩>, Box<P>)>, w : Box<P>)`, `x.0 = Box(V::C_0)`:
1. fresh `η`; `bη = &η mut *w`: `w : Box<mut_loan η P>`, `bη : &η mut (P | P)`.
2. fresh `α` with `α ≤ δ`; `l = &α mut *x` with the promise `τ_f = (Box<V⟨δ,P⟩>, Box<mut_loan η P>)`
   (Rv-MutableBorrow writes `mut_loan α τ_p` and asks only `compat(τ_p, τ_c)`, which ignores
   loans, and `all_valid`): `x : Box<mut_loan α τ_f>`; LLBCα's loan records `τ_f`.
3. Reorg-Subtype: `l : &α mut (cur | cur)` (`promise_weaken`).   4. `old = move (*l).0`.
5. `nv = V::C_1⟨P⟩{ s: move x, b: move bη, t: move w }`.
6. Reorg-Subtype-Exists `Α = {η}`: `nv : V⟨δ, P⟩` (`hide` below). `η` no longer occurs in BC's
   view (`l : &α mut (cur | (⊥, Box<P>))`, `old : Box<V⟨δ,P⟩>`).
7. `(*l).0 = Box::new(move nv)`: `l : &α mut (cur | cur)`, `cur = (Box<V⟨δ,P⟩>, Box<P>)`.
8. Reorg-EndLifetimes `{α}` (`formation_endable`, and `old` is endable likewise). LLBCα:
   ReorgEnd-MutableBorrow-Cyclic, the loan `ℓ` of `l` being in field `s` of the folded `nv`
   (recorded list `[η]`): ghost `τ_c = (Box<V⟨δ,P⟩>, Box<P>)`, base future type `τ_f`. -/

abbrev α : Lifetime := ⟨"a"⟩

def Γh : LftCtx where
  live := {α, δ, η}
  frozen := ∅
  constraints := {⟨α, δ⟩}
  frozenLive := by simp
  liveValid := by simp

def Γx : ExtLftCtx := ⟨Γh, {η}, ∅, ∅⟩
def Γi : ExtLftCtx := ⟨Γh, ∅, ∅, ∅⟩

abbrev nvExpl : Value :=
  .cons "V" 1 [P] [.box (.mutLoan (some (.free α)) τf), .mutBorrow (some (.free η)) P P,
    .box (.mutLoan (some (.free η)) P)]

/-- Read at the recorded list `[η]`, `V⟨δ, P⟩`'s slot is `Box<mut_loan δ τ_f>`: exactly `τ_f`
    after `strip`. -/
theorem fieldTypes_V_η :
    Vd.fieldTypes 1 [some δ] [P] [some η] =
      [.box (.mutLoan (some (.free δ)) τf), .mutBorrow (some (.free η)) P P,
        .box (.mutLoan (some (.free η)) P)] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    TypeDecl.substLftVar]

theorem hide (Δ : TyVarCtx) : ExtSubtype D Δ Γx ∅ .regular nvExpl VδP := by
  refine .consAdt (T_d := Vd) (αs' := [some δ]) (γs := [η]) (Γs := [Γi, Γi, Γi]) rfl rfl hasV
    rfl rfl (fun j hj => ?_) (by decide) rfl (by simp [Γx]) (by simp) (fun i hi => ?_)
    (fun j hj => ?_) fieldTypes_V_η rfl ?split rfl (fun k hk hk' => ?_)
  · match j, hj with
    | 0, _ => exact Compat.refl rfl
  · match i, hi with
    | 0, _ => simp [ExtLftCtx.NotForbidden, Γx, ExtLftCtx.forbidden, ExtLftCtx.exists]
  · match j, hj with
    | 0, _ => simp [ExtLftCtx.NoForbidden, Value.lifetimes]
  case split =>
    refine ⟨fun k => ?_, ?_, ?_, ?_, fun k => ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    · intro x hx
      obtain ⟨a, ha⟩ := hx
    · intro x hx
      obtain ⟨a, ha⟩ := hx
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hkj
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hkj
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩
      | ⟨2, _⟩, ⟨1, _⟩ => simp [Γi, ExtLftCtx.exists]
    · match k with
      | ⟨0, _⟩ => simp [Γx, Γi, ExtLftCtx.withHide, ExtLftCtx.exists]
      | ⟨1, _⟩ => simp [Γx, Γi, ExtLftCtx.withHide, ExtLftCtx.exists]
      | ⟨2, _⟩ => simp [Γx, Γi, ExtLftCtx.withHide, ExtLftCtx.exists]
  · match k, hk with
    | 0, _ =>
        refine .box rfl rfl (.mutLoan (α := some α) (β := some δ) rfl rfl
          (.assum (by simp [Γi, Γh])) ⟨?_, ?_⟩ (.refl rfl rfl ?_))
        · simp [ExtLftCtx.NotForbidden, Γi, ExtLftCtx.forbidden, ExtLftCtx.exists]
        · simp [ExtLftCtx.NotForbidden, Γi, ExtLftCtx.forbidden, ExtLftCtx.exists]
        · simp [ExtLftCtx.NoForbidden, Value.lifetimes, Γi, ExtLftCtx.seal,
            ExtLftCtx.forbidden, ExtLftCtx.exists]
    | 1, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Value.lifetimes,
        Γi, ExtLftCtx.forbidden, ExtLftCtx.exists])
    | 2, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Value.lifetimes,
        Γi, ExtLftCtx.forbidden, ExtLftCtx.exists])

/-- BC's context after `kill(·, {α})` (hidden lifetimes are not in BC's view). -/
def Γ0 : LftCtx where
  live := {δ}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

abbrev cur : Value := .tuple [.box VδP, .box P]

/-- **Endable-MutBorrow at the end of `α`**: `l : &α mut (cur | cur)`. -/
theorem formation_endable (Δ : TyVarCtx) :
    Value.Endable D Δ Γ0 (.mutBorrow (some (.free α)) cur cur) := by
  have hV : Value.Endable D Δ Γ0 VδP :=
    .adt (αs := [some δ]) rfl hasV (fun ⟨i, hi, hd⟩ => by
        match i, hi with
        | 0, _ => cases hd with | mem hn => exact hn (by simp [Γ0]))
      (fun j hj _ => by
        match j, hj with
        | 0, _ => exact .var rfl)
  refine .mutBorrow (α := some α) rfl (fun _ => .refl rfl) ?_
  refine .tuple rfl (fun i hi => ?_)
  match i, hi with
  | 0, _ => exact .box rfl hV
  | 1, _ => exact .box rfl (.var rfl)

/-- info: 'BorrowCheck.BC.P19CP21F.hide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hide
/-- info: 'BorrowCheck.BC.P19CP21F.formation_endable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms formation_endable

/-- Step 3: BC weakens `l`'s promise from `τ_f` to `cur` (Subtype-MutableBorrow: the new
    promise is below the old one, here by Subtype-MutableLoan-Same), so that `η` leaves `l`'s
    type; LLBCα's loan keeps the base future type `τ_f`. -/
theorem promise_weaken (Δ : TyVarCtx) (Γ : LftCtx) :
    Subtype D Δ Γ ∅ (.mutBorrow (some (.free α)) τf cur) (.mutBorrow (some (.free α)) cur cur) := by
  refine .mutBorrow (α := some α) (β := some α) rfl rfl (.refl rfl) ?_ (.refl rfl)
  refine .tuple rfl rfl rfl (fun i hi => ?_)
  match i, hi with
  | 0, _ => exact .refl rfl
  | 1, _ => exact .box rfl rfl (.mutLoanSame (α := some η) rfl rfl (.refl rfl))

/-- info: 'BorrowCheck.BC.P19CP21F.promise_weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms promise_weaken

end BorrowCheck.BC.P19CP21F
