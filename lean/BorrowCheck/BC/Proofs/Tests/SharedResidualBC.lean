module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.DeclWellFormed

@[expose] public section

/-! Scratch (never imported, never committed): `reports/shared-residual.md`.
The trace of `reports/report-enddead.md` Checkpoint 6, in BC.

```
struct S<'l> { exists 'a,
  alloc : Box<mut_loan 'a u32>,
  sb    : &'l shr &'a mut u32 }

let alloc = Box::new(0);
let x = &mut *alloc;          // α₀ = a0
let s = &x;                   // Rv-SharedBorrow-Fresh, loan and borrow at al
// Reorg-Subtype: x ↦ shr_loan al (&∅ mut (u32|u32))
let a = S { alloc: move alloc, sb: move s };
// Reorg-Subtype-Exists, Α = {a0}: a ↦ S<al>
consume(move a);              // callee: unfold, read **a.sb, end the revealed lifetime
```
-/

namespace BorrowCheck.BC.Tests.SharedResidual

def A : Lifetime := ⟨"A"⟩
def L : Lifetime := ⟨"L"⟩
def a0 : Lifetime := ⟨"a0"⟩
def al : Lifetime := ⟨"al"⟩
def g : Lifetime := ⟨"g"⟩

def u32 : Value := .lit (.int .u32)

def S_d : TypeDecl where
  name := "S"
  lifetimes := [⟨L, .covariant⟩]
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [A],
       fields := [{ name := some "alloc", type := .box (.mutLoan (some (.free A)) u32) },
                  { name := some "sb",
                    type := .shrBorrow (some (.free L)) (.mutBorrow (some (.free A)) u32 u32) }] }]
  move := some []
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[S_d], []⟩

theorem hasTypeDecl_S : D.HasTypeDecl "S" S_d := by
  simp [DeclCtx.HasTypeDecl, D, S_d]

/-- **Task 1a.** Well-formed existential lifetimes (bc4 `WfExists`, the same `restricted_lfts`
    as bc3): the existential `'a` occurs in `sb : &'l shr &'a mut u32` only as the lifetime of a
    mutable borrow below a shared borrow, which is not a restricted position. -/
theorem wfExists : S_d.WfExists := by
  intro n hn k hk
  simp only [S_d, List.length_cons, List.length_nil] at hn
  obtain rfl : n = 0 := by omega
  simp only [S_d, List.getElem_cons_zero, List.length_cons, List.length_nil] at hk ⊢
  match k, hk with
  | 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, u32]
  | 1, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, u32,
      Value.lifetimes]

/-- The instantiated fields at `'l ↦ al`, `'a ↦ γ`. -/
theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [some al] [] ([γ].map some) =
      [.box (.mutLoan (some (.free γ)) u32),
       .shrBorrow (some (.free al)) (.mutBorrow (some (.free γ)) u32 u32)] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists, S_d,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, u32, A, L,
    List.findIdx?_cons, LftVar.ofOpt]


/-! ### Types -/

/-- `&α₀ mut (u32 | u32)` at an optional current lifetime. -/
abbrev xb (α : Option Lifetime) : Value := .mutBorrow (α.map .free) u32 u32

/-- `a`'s constructor application, at the existential `γ`. -/
abbrev aCons (γ : Lifetime) : Value :=
  .cons "S" 0 [] [.box (.mutLoan (some (.free γ)) u32), .shrBorrow (some (.free al)) (xb (some γ))]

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

/-! ### Step 1: `s = &x`, Rv-SharedBorrow-Fresh with `α = β = al`, no constraint on `a0` -/

theorem step1_share (Δ : TyVarCtx) :
    EvalRv D Δ Γ0 Ωpre (.shrBorrow ⟨"x", []⟩)
      (.shrBorrow (some (.free al)) (xb (some a0))) ⟨[("x", .shrLoan (some (.free al)) (xb (some a0))),
        ("s", .bot (.shrBorrow (some (.free al)) (xb (some a0))))]⟩ :=
  .shrBorrowFresh (α := al) (β := al) (τ_a := xb (some a0)) (τ_c := xb (some a0))
    (π := ⟨0, []⟩) rfl
    (.base (i := 0) (τ := xb (some a0)) rfl (by simp [Ωpre, Env.lookup]) (.base rfl rfl rfl) rfl)
    (by simp [LftLive, Γ0]) (.refl rfl) (.refl rfl)
    (.mutBorrow (α := some a0) rfl (by simp [LftLiveOpt, LftLive, Γ0]) (.lit rfl) (.lit rfl))
    (.base (τ := xb (some a0)) (by simp [Ωpre, Env.lookup]) (.base rfl rfl) (by simp [Ωpre, Env.update]))
    rfl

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
        (.mutBorrow (α := none) rfl trivial (.lit rfl) (.lit rfl))
    · refine .cons rfl (fun k hk => ?_)
      match k, hk with
      | 0, _ =>
        exact .box (Γ := Γ0) rfl
          (.mutLoan (α := some a0) rfl (by simp [LftLiveOpt, LftLive, Γ0]) (.lit rfl))
      | 1, _ =>
        exact .shrBorrow (Γ := Γ0) (α := some al) rfl (by simp [LftLiveOpt, LftLive, Γ0])
          (.mutBorrow (α := some a0) rfl (by simp [LftLiveOpt, LftLive, Γ0]) (.lit rfl) (.lit rfl))


/-! ### Step 3: the fold, Reorg-Subtype-Exists with `Α = {a0}` -/

/-- The fold of `a`'s constructor application at the hidden `γ = a0`. -/
theorem fold_a (Δ : TyVarCtx) (K : LftCtx) :
    ExtSubtype D Δ ⟨K, {a0}, ∅, ∅⟩ ∅ .regular (aCons a0) aAdt := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := [some al]) (τs := []) (τs' := [])
    (υs := [.box (.mutLoan (some (.free a0)) u32), .shrBorrow (some (.free al)) (xb (some a0))])
    (τf := [.box (.mutLoan (some (.free a0)) u32), .shrBorrow (some (.free al)) (xb (some a0))])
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
    passes by ExtSubtype-Refl because its type `shr_loan al (&∅ mut (u32|u32))` no longer
    mentions `a0`. -/
theorem keep_x (Δ : TyVarCtx) (K : LftCtx) :
    ExtSubtype D Δ ⟨K, ∅, ∅, {a0}⟩ ∅ .regular (.shrLoan (some (.free al)) (xb none))
      (.shrLoan (some (.free al)) (xb none)) :=
  .refl rfl rfl (by
    simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists, Value.lifetimes, u32,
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
    `u32 ≤ u32`), the constraint premise (there is no constraint), and `all_valid` after the
    hide (`x`'s view is `&∅`). -/
theorem step3_fold (Δ : TyVarCtx) : DirectReorg D Δ Γ0 Ω2 Γ3 Ω3 := by
  refine .subtypeExists (Α := {a0}) (Β := ∅) (C := ∅)
    (by simp [Γ0]) (by simp [Γ0]) ?endable (by simp [Γ0]) (by simp) (by simp) rfl ?sub rfl
    ?valid ?ctx
  case endable =>
    intro _ p hp
    simp only [Ω2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .shrLoan (α := some al) rfl (.mutBorrow (α := none) rfl (fun _ => .refl rfl) (.lit rfl))
    · refine .cons rfl (fun k hk => ?_)
      match k, hk with
      | 0, _ => exact .box rfl (.mutLoan (α := some a0) rfl (.lit rfl))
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
        (.mutBorrow (α := none) rfl trivial (.lit rfl) (.lit rfl))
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
  [.box (.mutLoan none u32), .shrBorrow (some (.free al)) (xb none)])]⟩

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
    (υs := [.box (.mutLoan (some (.free g)) u32), .shrBorrow (some (.free al)) (xb (some g))])
    (τf := [.box (.mutLoan (some (.free g)) u32), .shrBorrow (some (.free al)) (xb (some g))])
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
        (.mutLoan (α := some g) rfl (by simp [LftLiveOpt, LftLive, Γc4]) (.lit rfl))
    | 1, _ =>
      exact .shrBorrow (Γ := Γc4) (α := some al) rfl (by simp [LftLiveOpt, LftLive, Γc4])
        (.mutBorrow (α := some g) rfl (by simp [LftLiveOpt, LftLive, Γc4]) (.lit rfl) (.lit rfl))
  case ctx =>
    apply LftCtx.ext'
    · simp [Γc4, Γc]
    · simp [Γc4, Γc]
    · simp [Γc4, Γc]

/-- **Step 5 (callee).** `**a.sb` is readable (`imm`) through `sb`'s own type
    `&al shr &g mut u32`: it reaches `u32`. -/
theorem step5_read :
    EnvAccess Γc4 Ωc4 ⟨"a", [.field 1, .deref, .deref]⟩ .immut u32
      ⟨0, [.field 1, .deref, .deref]⟩ :=
  .base (i := 0) (τ := aCons g) rfl rfl
    (.fieldCons (f := 1) rfl rfl rfl rfl
      (.derefSharedBorrow (α := al) rfl rfl rfl (.inl rfl)
        (.derefMutBorrow (α := g) rfl rfl rfl (.inr (.inl rfl)) (.base rfl rfl rfl))))
    rfl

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
    | 0, _ => exact .box rfl (.mutLoan (α := some g) rfl (.lit rfl))
    | 1, _ => exact .shrBorrow (α := some al) rfl
  case ending =>
    refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
    refine .cons rfl rfl rfl (fun _ hj => by simp at hj) rfl (fun k hk => ?_)
    match k, hk with
    | 0, _ => exact .box rfl rfl (.mutLoanDead (α := some g) rfl rfl g_dead (.lit rfl rfl))
    | 1, _ =>
      exact .shrBorrowLive (α := some al) rfl rfl al_live
        (.mutBorrowDead (α := some g) rfl rfl g_dead (.lit rfl rfl) (.lit rfl rfl))

/-- **Step 7 (callee).** After the end, `*a.alloc` is reachable with `mut` through the dead loan
    (PlaceProj-Enter-MutableLoan): the callee may overwrite the target of the caller's `x`. -/
theorem step7_write :
    EnvAccess (Γc4.killSet {g}) Ωc5 ⟨"a", [.field 0, .deref]⟩ .mut u32
      ⟨0, [.field 0, .deref, .loan]⟩ :=
  .base (i := 0) rfl rfl
    (.fieldCons (f := 0) rfl rfl rfl rfl
      (.derefBox rfl rfl rfl
        (.enterMutableLoan (α := none) rfl .empty rfl rfl (.base rfl rfl rfl))))
    rfl

/-- In the caller, `x` itself gives no access: PlaceProj has no rule for dereferencing a dead
    mutable borrow (`PlaceProj-Deref-MutableBorrow` needs a non-empty lifetime). -/
theorem caller_x_no_deref (Γ : LftCtx) (k : Capa) (τ : Value) (Pi : PathElems) :
    ¬ Access Γ (xb none) [.deref] k τ Pi := by
  intro h
  cases h with
  | base h => simp at h
  | derefBox h => simp at h
  | derefMutBorrow h => simp at h
  | derefSharedBorrow h => simp at h
  | enterMutableLoan h => simp at h
  | enterSharedLoan h => simp at h
  | enterReservedLoan h => simp at h
  | fieldTuple h => simp at h
  | fieldCons h => simp at h

end BorrowCheck.BC.Tests.SharedResidual
