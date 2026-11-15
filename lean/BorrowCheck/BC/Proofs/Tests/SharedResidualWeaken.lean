import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.DeclWellFormed
import BorrowCheck.BC.Proofs.TransFree
import BorrowCheck.BC.Proofs.Lifetime
import BorrowCheck.BC.Tactics.WellFormed

/-! Scratch (never imported, never committed): `reports/report-enddead.md` Checkpoint 7.
The trace of `SharedResidualBC.lean` with a lifetime in the borrowed type (`&'l shr u32`), and one
more caller step after the fold: Reorg-Subtype weakens the *current* type of the dead `x` below
its live shared loan (index `filter(Γ, ∅, Α) = ∅`), which breaks `x`'s kill-step. The callee
still reveals and ends `g`.

```
struct S<'l> { exists 'a,
  alloc : Box<mut_loan 'a (&'l shr u32)>,
  sb    : &'l shr &'a mut (&'l shr u32) }

let alloc = Box::new(&y);     // y shared at al
let x = &mut *alloc;          // α₀ = a0
let s = &x;                   // Rv-SharedBorrow-Fresh, loan and borrow at al
// Reorg-Subtype: x ↦ shr_loan al (&∅ mut (&al shr u32 | &al shr u32))
let a = S { alloc: move alloc, sb: move s };
// Reorg-Subtype-Exists, Α = {a0}: a ↦ S<al>
// Reorg-Subtype: x ↦ shr_loan al (&∅ mut (&al shr u32 | &∅ shr u32))
consume(move a);              // callee: unfold, end the revealed lifetime
```
-/

namespace BorrowCheck.BC.Tests.SharedResidualWeaken

def A : Lifetime := ⟨"A"⟩
def L : Lifetime := ⟨"L"⟩
def a0 : Lifetime := ⟨"a0"⟩
def al : Lifetime := ⟨"al"⟩
def g : Lifetime := ⟨"g"⟩

def tU32 : Value := .lit (.int .u32)

/-- The borrowed type, `&μ shr u32`. -/
abbrev t (μ : Option Lifetime) : Value := .shrBorrow (μ.map .free) tU32

/-- The declared borrowed type, `&'l shr u32`. -/
abbrev tL : Value := .shrBorrow (some (.free L)) tU32

def S_d : TypeDecl :=
  TypeDecl.mk "S" [⟨L, .invariant⟩] []
    [{ name := none, «exists» := [A],
       fields := [{ name := some "alloc", type := .box (.mutLoan (some (.free A)) tL) },
                  { name := some "sb",
                    type := .shrBorrow (some (.free L)) (.mutBorrow (some (.free A)) tL tL) }] }]
    (some []) none [] [] ∅

def D : DeclCtx := ⟨[S_d], []⟩

theorem hasTypeDecl_S : D.HasTypeDecl "S" S_d := by
  simp [DeclCtx.HasTypeDecl, D, S_d]

/-- **Task 1a.** Well-formed existential lifetimes (bc4 `WfExists`, the same `restricted_lfts`
    as bc3): the existential `'a` occurs in `sb : &'l shr &'a mut tU32` only as the lifetime of a
    mutable borrow below a shared borrow, which is not a restricted position. -/
theorem wfExists : S_d.WfExists := by
  intro n hn k hk
  simp only [S_d, List.length_cons, List.length_nil] at hn
  obtain rfl : n = 0 := by omega
  simp only [S_d, List.getElem_cons_zero, List.length_cons, List.length_nil] at hk ⊢
  match k, hk with
  | 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, tU32]
  | 1, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, tU32,
      Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?, A, L]

/-- The instantiated fields at `'l ↦ al`, `'a ↦ γ`. -/
theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [some al] [] ([γ].map some) =
      [.box (.mutLoan (some (.free γ)) (t (some al))),
       .shrBorrow (some (.free al)) (.mutBorrow (some (.free γ)) (t (some al)) (t (some al)))] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists, S_d,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, tU32, A, L,
    List.findIdx?_cons, LftVar.ofOpt]


/-! ### Types -/

/-- `&α₀ mut (tU32 | tU32)` at an optional current lifetime. -/
abbrev xb (α : Option Lifetime) : Value := .mutBorrow (α.map .free) (t (some al)) (t (some al))

/-- `x` after the second weakening: its current type `&∅ shr tU32`. -/
abbrev xw : Value := .mutBorrow none (t (some al)) (t none)

theorem tv {Γ : LftCtx} (h : al ∈ Γ.live) : Value.AllValidLifetimes Γ (t (some al)) :=
  .shrBorrow (α := some al) rfl (by simpa [LftLiveOpt, LftLive] using h) (.lit rfl)

/-- `a`'s constructor application, at the existential `γ`. -/
abbrev aCons (γ : Lifetime) : Value :=
  .cons "S" 0 [] [.box (.mutLoan (some (.free γ)) (t (some al))), .shrBorrow (some (.free al)) (xb (some γ))]

abbrev aAdt : Value := .adt "S" [some (.free al)] []

/-! ### Contexts -/

theorem LftCtx.ext' {Γ Γ' : LftCtx} (h₁ : Γ.live = Γ'.live) (h₂ : Γ.frozen = Γ'.frozen)
    (h₃ : Γ.constraints = Γ'.constraints) : Γ = Γ' := by
  cases Γ; cases Γ'; simp_all

/-- Before the fold: `a0` (the borrow `x`) and `al` (the shared loan of `x`, and `s`) live,
    **no constraint** (Rv-SharedBorrow-Fresh adds none on `a0`). -/
def Γ0 : LftCtx where
  live := {a0, al}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- After the fold: `a0` hidden. -/
def Γ3 : LftCtx where
  live := {al}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- After the unfold: `g` revealed. -/
def Γ4 : LftCtx where
  live := {al, g}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-! ### Environments -/

/-- Before `s = &x`. -/
def Ωpre : Env := ⟨[("x", xb (some a0)), ("s", .bot (.shrBorrow (some (.free al)) (xb (some a0))))]⟩

/-- After `s = &x`. -/
def Ωshr : Env := ⟨[("x", .shrLoan (some (.free al)) (xb (some a0))),
  ("s", .bot (.shrBorrow (some (.free al)) (xb (some a0))))]⟩

/-- After `let a = S { alloc: move alloc, sb: move s }` (only `x` and `a` kept). -/
def Ω1 : Env := ⟨[("x", .shrLoan (some (.free al)) (xb (some a0))), ("a", aCons a0)]⟩

/-- After Reorg-Subtype weakening `x` below its shared loan. -/
def Ω2 : Env := ⟨[("x", .shrLoan (some (.free al)) (xb none)), ("a", aCons a0)]⟩

/-- After the fold. -/
def Ω3 : Env := ⟨[("x", .shrLoan (some (.free al)) (xb none)), ("a", aAdt)]⟩

/-- After the unfold at `g`. -/
def Ω4 : Env := ⟨[("x", .shrLoan (some (.free al)) (xb none)), ("a", aCons g)]⟩

/-! ### Step 2: Reorg-Subtype weakens `x` to `&∅` below its live shared loan -/

theorem step2_weaken (Δ : TyVarCtx) : DirectReorg D Δ Γ0 Ω1 Γ0 Ω2 := by
  refine .subtype rfl ?_ ?_
  · refine List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, .refl rfl⟩ List.Forall₂.nil)
    exact .shrLoan (α := some al) (β := some al) rfl rfl (.refl rfl)
      (.mutBorrow (α := some a0) (β := none) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl))
  · intro p hp
    simp only [Ω2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .shrLoan (α := some al) rfl (by simp [LftLiveOpt, LftLive, Γ0, al])
        (.mutBorrow (α := none) rfl trivial (tv (by simp [Γ0, Γ3, al, a0])) (tv (by simp [Γ0, Γ3, al, a0])))
    · refine .cons rfl (fun k hk => ?_)
      match k, hk with
      | 0, _ =>
        exact .box (Γ := Γ0) rfl
          (.mutLoan (α := some a0) rfl (by simp [LftLiveOpt, LftLive, Γ0]) (tv (by simp [Γ0, Γ3, al, a0])))
      | 1, _ =>
        exact .shrBorrow (Γ := Γ0) (α := some al) rfl (by simp [LftLiveOpt, LftLive, Γ0])
          (.mutBorrow (α := some a0) rfl (by simp [LftLiveOpt, LftLive, Γ0]) (tv (by simp [Γ0, Γ3, al, a0])) (tv (by simp [Γ0, Γ3, al, a0])))


/-! ### Step 3: the fold, Reorg-Subtype-Exists with `Α = {a0}` -/

/-- The fold of `a`'s constructor application at the hidden `γ = a0`. -/
theorem fold_a (Δ : TyVarCtx) (K : LftCtx) :
    ExtSubtype D Δ ⟨K, {a0}, ∅, ∅⟩ ∅ .regular (aCons a0) aAdt := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := [some al]) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some (.free a0)) (t (some al))), .shrBorrow (some (.free al)) (xb (some a0))])
    (τf := [.box (.mutLoan (some (.free a0)) (t (some al))), .shrBorrow (some (.free al)) (xb (some a0))])
    (γs := [a0]) (Γs := [⟨K, ∅, ∅, ∅⟩, ⟨K, ∅, ∅, ∅⟩]) rfl rfl hasTypeDecl_S rfl rfl
    (fun _ hj => by simp at hj) (by simp [S_d]) rfl (by simp) (by simp)
    (fun i hi => by
      match i, hi with
      | 0, _ =>
        simp [ExtLftCtx.NotForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists, al, a0])
    (fun _ hj => by simp at hj) (fieldTypes_S a0) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
      match k with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
      match k with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    · intro k j _
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    · intro k
      match k with
      | ⟨0, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
      | ⟨1, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists])
    | 1, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists])

/-- `x`'s binding is outside `a`, so it gets no hidden lifetime: `a0` is consumed for it. It
    passes by ExtSubtype-Refl because its type `shr_loan al (&∅ mut (tU32|tU32))` no longer
    mentions `a0`. -/
theorem keep_x (Δ : TyVarCtx) (K : LftCtx) :
    ExtSubtype D Δ ⟨K, ∅, ∅, {a0}⟩ ∅ .regular (.shrLoan (some (.free al)) (xb none))
      (.shrLoan (some (.free al)) (xb none)) :=
  .refl rfl rfl (by
    simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists, Value.lifetimes, tU32,
      LftVar.freeLifetimes, LftVar.toFree?, al, a0])

theorem split2 (K : LftCtx) :
    ExtLftCtx.Split ⟨K, {a0}, ∅, ∅⟩ [⟨K, ∅, ∅, {a0}⟩, ⟨K, {a0}, ∅, ∅⟩] := by
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
  · match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
    match k with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
    match k with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  · intro k j hkj
    match k, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hkj
  · intro k
    match k with
    | ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩ => simp [ExtLftCtx.exists]

theorem split2' (K : LftCtx) :
    ExtLftCtx.Split ⟨K, {a0}, ∅, ∅⟩ [⟨K, {a0}, ∅, ∅⟩, ⟨K, ∅, ∅, {a0}⟩] := by
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
  · match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
    match k with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
    match k with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  · intro k j hkj
    match k, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
  · intro k
    match k with
    | ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩ => simp [ExtLftCtx.exists]

/-- **Step 3 (the hide is accepted).** Reorg-Subtype-Exists with `Α = {a0}`, `Β = ∅`: every
    premise holds — in particular `endable(Γ0, Ω2)` (the call-bug fix; `x`'s kill-step is
    `u32 ≤ tU32`), the constraint premise (there is no constraint), and `all_valid` after the
    hide (`x`'s view is `&∅`). -/
theorem step3_fold (Δ : TyVarCtx) : DirectReorg D Δ Γ0 Ω2 Γ3 Ω3 := by
  refine .subtypeExists (Α := {a0}) (Β := ∅) (C := ∅)
    (by simp [Γ0]) (by simp [Γ0]) ?endable (by simp [Γ0]) (by simp) (by simp) rfl ?sub rfl
    ?valid ?ctx
  case endable =>
    intro _ p hp
    simp only [Ω2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .shrLoan (α := some al) rfl (.mutBorrow (α := none) rfl (fun _ => .refl rfl) (.shrBorrow (α := some al) rfl))
    · refine .cons rfl (fun k hk => ?_)
      match k, hk with
      | 0, _ => exact .box rfl (.mutLoan (α := some a0) rfl (.shrBorrow (α := some al) rfl))
      | 1, _ => exact .shrBorrow (α := some al) rfl
  case sub =>
    simp only [Ω2, Ω3, ExtEnvSubtype]
    refine ⟨trivial, ⟨Γ0, ∅, ∅, {a0}⟩, ⟨Γ0, {a0}, ∅, ∅⟩, ?_, keep_x Δ Γ0, ?_⟩
    · simpa using split2 Γ0
    · refine ⟨trivial, ⟨Γ0, {a0}, ∅, ∅⟩, ⟨Γ0, ∅, ∅, {a0}⟩, ?_, fold_a Δ Γ0, trivial⟩
      simpa using split2' Γ0
  case valid =>
    intro p hp
    simp only [Ω3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .shrLoan (α := some al) rfl (by simp [LftLiveOpt, LftLive, Γ0, a0, al])
        (.mutBorrow (α := none) rfl trivial (tv (by simp [Γ0, Γ3, al, a0])) (tv (by simp [Γ0, Γ3, al, a0])))
    · exact .adt (αs := [some al]) rfl
        (fun i hi => by
          match i, hi with
          | 0, _ => simp [LftLiveOpt, LftLive, Γ0, a0, al])
        (fun _ hj => by simp at hj)
  case ctx =>
    apply LftCtx.ext'
    · ext x
      simp only [Γ3, Γ0, Finset.mem_singleton, Finset.union_empty, Finset.mem_sdiff,
        Finset.mem_insert]
      constructor
      · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
    · simp [Γ3, Γ0]
    · simp [Γ3, Γ0]


/-! ### The callee `fn consume<'l>(a : S<'l>)`, called at `'l = al`

At entry `al` is frozen (a signature lifetime of the callee) and `a ↦ S<al>`. -/

def Γc : LftCtx where
  live := {al}
  frozen := {al}
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

def Γc4 : LftCtx where
  live := {al, g}
  frozen := {al}
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

def Ωc : Env := ⟨[("a", aAdt)]⟩
def Ωc4 : Env := ⟨[("a", aCons g)]⟩

/-- `a` after `g` ends. -/
def Ωc5 : Env := ⟨[("a", .cons "S" 0 []
  [.box (.mutLoan none (t (some al))), .shrBorrow (some (.free al)) (xb none)])]⟩

theorem split_reveal (K : LftCtx) :
    ExtLftCtx.Split ⟨K, ∅, {g}, ∅⟩ [⟨K, ∅, {g}, ∅⟩, ⟨K, ∅, ∅, {g}⟩] := by
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
  · match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
    match k with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
    match k with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  · intro k j hkj
    match k, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
  · intro k
    match k with
    | ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩ => simp [ExtLftCtx.exists]

/-- The unfold of `S<al>` at the revealed `g`. -/
theorem unfold_a (Δ : TyVarCtx) (K : LftCtx) :
    ExtSubtype D Δ ⟨K, ∅, {g}, ∅⟩ ∅ .regular aAdt (aCons g) := by
  refine .adtStruct (T_d := S_d) (αs := [some al]) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some (.free g)) (t (some al))), .shrBorrow (some (.free al)) (xb (some g))])
    (τf := [.box (.mutLoan (some (.free g)) (t (some al))), .shrBorrow (some (.free al)) (xb (some g))])
    (γs := [g]) (Γs := [⟨K, ∅, ∅, ∅⟩, ⟨K, ∅, ∅, ∅⟩]) rfl rfl hasTypeDecl_S rfl rfl rfl
    (fun _ hj => by simp at hj) rfl (by simp) (by simp)
    (fun i hi => by
      match i, hi with
      | 0, _ => simp [ExtLftCtx.NotForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists, al, g])
    (fun _ hj => by simp at hj) (fieldTypes_S g) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
      match k with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
      match k with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    · intro k j _
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    · intro k
      match k with
      | ⟨0, _⟩ => simp [ExtLftCtx.withReveal, ExtLftCtx.exists]
      | ⟨1, _⟩ => simp [ExtLftCtx.withReveal, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists])
    | 1, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists])

/-- **Step 4 (callee).** Reorg-Subtype-Exists with `Α = ∅`, `Β = {g}` unfolds `a`. -/
theorem step4_unfold (Δ : TyVarCtx) : DirectReorg D Δ Γc Ωc Γc4 Ωc4 := by
  refine .subtypeExists (Α := ∅) (Β := {g}) (C := ∅)
    (by simp) (by simp) (fun h => absurd rfl h) (by simp [Γc])
    (by simp [Γc, LftCtx.lifetimes, LftConstraint.lifetimes, g, al]) (by simp) rfl ?sub rfl
    ?valid ?ctx
  case sub =>
    simp only [Ωc, Ωc4, ExtEnvSubtype]
    exact ⟨trivial, _, _, by simpa using split_reveal _, unfold_a Δ _, trivial⟩
  case valid =>
    intro p hp
    simp only [Ωc4, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    refine .cons rfl (fun k hk => ?_)
    match k, hk with
    | 0, _ =>
      exact .box (Γ := Γc4) rfl
        (.mutLoan (α := some g) rfl (by simp [LftLiveOpt, LftLive, Γc4]) (tv (by simp [Γ0, Γ3, Γc4, al, a0, g])))
    | 1, _ =>
      exact .shrBorrow (Γ := Γc4) (α := some al) rfl (by simp [LftLiveOpt, LftLive, Γc4])
        (.mutBorrow (α := some g) rfl (by simp [LftLiveOpt, LftLive, Γc4]) (tv (by simp [Γ0, Γ3, Γc4, al, a0, g])) (tv (by simp [Γ0, Γ3, Γc4, al, a0, g])))
  case ctx =>
    apply LftCtx.ext'
    · simp [Γc4, Γc]
    · simp [Γc4, Γc]
    · simp [Γc4, Γc]

/-- In a context with no constraint, `≤` relates only equal or dead lifetimes. -/
theorem le_inv {Γ : LftCtx} (hC : Γ.constraints = ∅) {x y : Option Lifetime}
    (h : LftLe Γ x y) : x = y ∨ LftDead Γ x := by
  induction h with
  | refl he => exact Or.inl he
  | assum hc => rw [hC] at hc; simp at hc
  | deadLe hd => exact Or.inr hd
  | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | hd
      · exact ih₂
      · exact Or.inr hd

theorem killg_live : (Γc4.killSet {g}).live = {al} := by
  ext y
  simp only [LftCtx.killSet, Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨hy, hn⟩
    simp [Γc4] at hy
    rcases hy with rfl | rfl
    · rfl
    · exact absurd (.refl rfl) hn
  · rintro rfl
    refine ⟨by simp [Γc4], ?_⟩
    intro hle
    rcases le_inv (Γ := Γc4) rfl hle with h | h
    · simp [al, g] at h
    · cases h with | mem hn => exact hn (by simp [Γc4])

theorem g_dead : LftDead (Γc4.killSet {g}) (some g) :=
  .mem (by rw [killg_live]; simp [al, g])

theorem al_live : LftLive (Γc4.killSet {g}) al := by
  simp [LftLive, killg_live]

/-- **Step 6 (callee).** Reorg-EndLifetimes ends the revealed `g`. In BC this only changes the
    callee's `a`; in LLBC(α) it ends the borrow `ℓ` of `x`, which lives in the **caller's**
    frame, under the caller's live shared loan of `x` (whose borrower `sb` is inside `a`). -/
theorem step6_end (Δ : TyVarCtx) : DirectReorg D Δ Γc4 Ωc4 (Γc4.killSet {g}) Ωc5 := by
  refine .endLifetimes ?nof ?endable ?ending rfl
  case nof =>
    rintro ⟨α, hf, hd⟩
    simp [Γc4] at hf
    subst hf
    cases hd with | mem hn => exact hn al_live
  case endable =>
    intro p hp
    simp only [Ωc4, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    refine .cons rfl (fun k hk => ?_)
    match k, hk with
    | 0, _ => exact .box rfl (.mutLoan (α := some g) rfl (.shrBorrow (α := some al) rfl))
    | 1, _ => exact .shrBorrow (α := some al) rfl
  case ending =>
    refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
    refine .cons rfl rfl rfl (fun _ hj => by simp at hj) rfl (fun k hk => ?_)
    match k, hk with
    | 0, _ => exact .box rfl rfl (.mutLoanDead (α := some g) rfl rfl g_dead (.shrBorrowLive (α := some al) rfl rfl al_live (.lit rfl rfl)))
    | 1, _ =>
      exact .shrBorrowLive (α := some al) rfl rfl al_live
        (.mutBorrowDead (α := some g) rfl rfl g_dead (.shrBorrowLive (α := some al) rfl rfl al_live (.lit rfl rfl)) (.shrBorrowLive (α := some al) rfl rfl al_live (.lit rfl rfl)))

/-! ### Step 3b (caller, after the fold): Reorg-Subtype weakens `x`'s current type -/

/-- After the second weakening: `x ↦ shr_loan al (&∅ mut (&al shr tU32 | &∅ shr tU32))`. -/
def Ω3w : Env := ⟨[("x", .shrLoan (some (.free al)) xw), ("a", aAdt)]⟩

/-- **Step 3b.** After the fold (`a0` hidden), the caller weakens the current type of the dead
    `x` below its live shared loan: Subtype-SharedLoan (index `{al}`), Subtype-MutableBorrow at
    `∅ ≥ ∅` whose current-type premise is at index `filter(Γ3, ∅, {al}) = ∅`, and
    Subtype-SharedBorrow at `al ≥ ∅` (Lft-Dead-Le). -/
theorem step3b_weaken (Δ : TyVarCtx) : DirectReorg D Δ Γ3 Ω3 Γ3 Ω3w := by
  refine .subtype rfl ?_ ?_
  · refine List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, .refl rfl⟩ List.Forall₂.nil)
    exact .shrLoan (α := some al) (β := some al) rfl rfl (.refl rfl)
      (.mutBorrow (α := none) (β := none) rfl rfl (.refl rfl) (.refl rfl)
        (.shrBorrow (α := some al) (β := none) rfl rfl (.deadLe .empty) (.refl rfl)))
  · intro p hp
    simp only [Ω3w, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .shrLoan (α := some al) rfl (by simp [LftLiveOpt, LftLive, Γ3])
        (.mutBorrow (α := none) rfl trivial (tv (by simp [Γ3]))
          (.shrBorrow (α := none) rfl trivial (.lit rfl)))
    · exact .adt (αs := [some al]) rfl
        (fun i hi => by
          match i, hi with
          | 0, _ => simp [LftLiveOpt, LftLive, Γ3])
        (fun _ hj => by simp at hj)

/-! ### The kill-step of `x` fails wherever `al` is live -/

set_option maxHeartbeats 4000000 in
theorem typeWellFormed : S_d.WellFormed D := by
  unfold TypeDecl.WellFormed
  refine ⟨?c, ?ctors, ?var, ?mv, ?cp, ?call, ?fg, wfExists⟩
  case c => unfold TypeDecl.Consistent S_d A L tL tU32; bc_solve
  case ctors => unfold D S_d A L tL tU32; bc_solve
  case var => unfold D S_d A L tL tU32; bc_solve
  case mv => unfold D S_d A L tL tU32; bc_solve
  case cp => unfold D S_d A L tL tU32; bc_solve
  case call => apply BorrowCheck.BC.Tactics.wfCall_of_tyvars; unfold S_d A L tL tU32; bc_solve
  case fg => unfold D S_d A L tL tU32; bc_solve

theorem declsWellFormed : D.WellFormed := by
  refine ⟨?_, by simp [D], by simp [D], by simp [D]⟩
  intro T_d h
  simp only [D, List.mem_singleton] at h
  subst h
  exact typeWellFormed

/-- **The kill-step `toBC(v_c) ≤ τ_p` of the weakened `x` is not derivable** in any context
    where `al` is live (in particular in the callee when it ends `g`, where `al` is frozen):
    `&∅ shr tU32 ≤ &al shr tU32` would need `∅ ≥ al`. -/
theorem ks_fails (Δ : TyVarCtx) {Γ : LftCtx} (hal : LftLive Γ al) :
    ¬ Subtype D Δ Γ ∅ (t none) (t (some al)) := by
  intro h
  have hwf : (t none).WellFormed D Δ := by
    simp [t, tU32]
  have htf := h.toTransFree declsWellFormed hwf
  cases htf with
  | @shrBorrow _ _ _ _ α β _ _ h₀ h₁ hge _ =>
      cases α with
      | some a => simp [t] at h₀
      | none =>
          cases β with
          | none => simp [t] at h₁
          | some b =>
              simp [t] at h₁
              obtain ⟨rfl, -⟩ := h₁
              exact LftLe.not_le_none hal hge
  | _ => simp_all [t]

/-- At the callee's Reorg-EndLifetimes of `g` (step 6, derivable), `al` is live: the kill-step
    that LLBCα's ReorgEnd-MutableBorrow-Kill of the caller's `x` needs (its subtyped sequence
    from `v_c`, of view `&∅ shr u32`, to the loan's `τ_f = &al shr u32`) is not derivable. -/
theorem ks_fails_at_end (Δ : TyVarCtx) :
    ¬ Subtype D Δ (Γc4.killSet {g}) ∅ (t none) (t (some al)) :=
  ks_fails Δ al_live

#print axioms step3b_weaken
#print axioms step6_end
#print axioms ks_fails_at_end

end BorrowCheck.BC.Tests.SharedResidualWeaken
