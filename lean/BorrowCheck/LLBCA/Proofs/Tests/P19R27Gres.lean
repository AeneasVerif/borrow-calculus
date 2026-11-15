import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Proofs.ForgetInversion
import BorrowCheck.BC.Proofs.HR.Ctx
import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype

/-! Scratch (never imported, never committed): `reports/p19-refute-cp27.md`, O-γres.

    E⟨Y⟩ ::= C_0 ∃e { f : Y }
    T⟨'a, 'b⟩ where 'b ≤ 'a ::= C_0 {}
                             | C_1 { s : Box<mut_loan 'b (&'b mut (⊥(Cd) | Cd))> }
      with Cd = E::C_0⟨Box<T⟨'a, 'b⟩>⟩{Box<T⟨'a, 'b⟩>}          ('a, 'b invariant)

A cyclic pair with `τ_f = X1 = &β mut (⊥ | E::C_0{Box<T⟨γ, β⟩>})` and ghost `τ_c = X1`. A
ghost step of Reorg-Subtype-Exists that hides `γ` forgets the whole ghost (ExtSubtype-Bot):
ExtForgettable-MutableBorrow descends into the current with `α^? := β`, and
ExtForgettable-Cons-Exists on the explicit `E::C_0` assumes `β ≤ γ`, which is exactly the
declared constraint `'b ≤ 'a` of `T⟨γ, β⟩`. After the step the ghost is `⊥`. -/

set_option linter.unusedSimpArgs false

namespace BorrowCheck.BC.P19R27Gres

abbrev a : Lifetime := ⟨"a"⟩
abbrev b : Lifetime := ⟨"b"⟩
abbrev e : Lifetime := ⟨"e"⟩

abbrev Ed : TypeDecl where
  name := "E"
  lifetimes := []
  typeVars := [⟨"Y", .invariant⟩]
  constructors := [{ name := none, «exists» := [e], fields := [{ name := none, type := .var "Y" }] }]
  «move» := some [true]
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev Tab : Value := .adt "T" [some (.free a), some (.free b)] []
abbrev Cdd : Value := .cons "E" 0 [.box Tab] [.box Tab]
abbrev Xd : Value := .mutBorrow (some (.free b)) (.bot Cdd) Cdd

abbrev Td : TypeDecl where
  name := "T"
  lifetimes := [⟨a, .invariant⟩, ⟨b, .invariant⟩]
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [], fields := [] },
     { name := none, «exists» := [],
       fields := [{ name := none, type := .box (.mutLoan (some (.free b)) Xd) }] }]
  «move» := some []
  «copy» := none
  forget := []
  call := []
  lifetimeConstraints := {Lifetime.le b a}

abbrev D : DeclCtx := ⟨[Ed, Td], []⟩

theorem hasE : D.HasTypeDecl "E" Ed := by simp [DeclCtx.HasTypeDecl, List.find?]
theorem hasT : D.HasTypeDecl "T" Td := by simp [DeclCtx.HasTypeDecl, List.find?]

/-! ### The instantiated types -/

abbrev γ : Lifetime := ⟨"g"⟩
abbrev β : Lifetime := ⟨"bb"⟩
abbrev Tγβ : Value := .adt "T" ([some γ, some β].map LftVar.ofOpt) []
abbrev Cd : Value := .cons "E" 0 [.box Tγβ] [.box Tγβ]
abbrev X1 : Value := .mutBorrow (some (.free β)) (.bot Cd) Cd

theorem fieldTypes_T1 :
    Td.fieldTypes 1 [some γ, some β] [] [] = [.box (.mutLoan (some (.free β)) X1)] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    TypeDecl.substLftVar, TypeDecl.lftArg, List.findIdx?_cons]


open LLBCA in
/-- The cover path: the current of the `β` borrow, field `f` of `E::C_0` (explicit), its box,
    field `s` of `T::C_1` (no existential: instantiation `[]`), its box. -/
abbrev Pi0 : List SelfCover.UProj :=
  [.deref, .ctorField 0 0 [], .deref, .ctorField 1 0 [], .deref]

abbrev m : Value := .mutLoan (some (.free β)) X1

open LLBCA in
theorem read_X1 : SelfCover.URead D X1 Pi0 m := by
  refine .mutBorrow (α := some β) (τ_p := .bot Cd) (τ_c := Cd) (by simp) rfl ?_
  refine .cons (T := "E") (n := 0) (k := 0) (τs := [.box Tγβ]) (υs := [.box Tγβ]) rfl rfl rfl ?_
  refine .box rfl rfl ?_
  refine .adt (T_d := Td) (αs := [some γ, some β]) (τs := []) (ηs := []) rfl rfl hasT
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor]) (by rw [List.map_nil, fieldTypes_T1]; rfl) ?_
  exact .box rfl rfl (.nil rfl)

open LLBCA in
theorem read_m : SelfCover.URead D m Pi0 m :=
  .mutLoan (α := some β) (σ := X1) (by simp) (by simp) read_X1

open LLBCA in
theorem iter_m : ∀ k ≥ 1, SelfCover.UReadIter D X1 Pi0 k m
  | 0, h => absurd h (by decide)
  | 1, _ => .succ (.zero rfl) read_X1
  | k + 2, _ => .succ (iter_m (k + 1) (by omega)) read_m

theorem strip_m : LLBCA.SelfCover.strip m = X1 := by simp [LLBCA.SelfCover.strip]

/-- **Before the step**: `covers(Γ, X1, X1)` holds in every context (deep clause, `k₀ = 1`,
    the path has no instantiation). -/
theorem covers_before (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) :
    LLBCA.SelfCover.Covers D Δ Γ X1 X1 := by
  refine .inr ⟨Pi0, 1, by simp, fun hm => ?_, fun k hk => ⟨⟨m, iter_m k hk⟩, fun τ hτ => ?_⟩⟩
  · simp only [Pi0, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false,
      LLBCA.SelfCover.UProj.ctorField.injEq] at hm
    rcases hm with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
  · obtain rfl := hτ.det (iter_m k hk)
    exact ⟨∅, by rw [strip_m]; exact .refl rfl⟩

open LLBCA in
theorem uread_bot {τ r : Value} {Q : List SelfCover.UProj} (h : SelfCover.URead D (.bot τ) Q r) :
    Q = [] := by
  cases h with
  | nil => rfl
  | mutLoan he => simp at he
  | shrLoan he => simp at he
  | resLoan he => simp at he
  | box he => simp at he
  | mutBorrow he => simp at he
  | resBorrow he => simp at he
  | tuple he => simp at he
  | cons he => simp at he
  | adt he => simp at he

open LLBCA in
theorem iter_bot {τ r : Value} {Q : List SelfCover.UProj} (hQ : Q ≠ []) :
    ∀ k, ¬ SelfCover.UReadIter D (.bot τ) Q (k + 1) r := by
  intro k
  induction k generalizing r with
  | zero =>
      intro h
      cases h with
      | succ h0 h1 =>
          cases h0 with
          | zero he => subst he; exact hQ (uread_bot h1)
  | succ k ih =>
      intro h
      cases h with
      | succ h0 _ => exact ih h0

/-- **After the step** the ghost is `⊥(X1)`: `covers` reduces to its fallback. -/
theorem covers_after {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    (h : LLBCA.SelfCover.Covers D Δ Γ X1 (.bot X1)) : LLBCA.SelfCover.Fallback D Δ Γ X1 := by
  rcases h with h | ⟨Q, k₀, hQ, -, hall⟩
  · exact h
  · obtain ⟨⟨τ, hτ⟩, -⟩ := hall (k₀ + 1) (by omega)
    exact absurd hτ (iter_bot hQ k₀)


/-! ### The BC step: Reorg-Subtype-Exists hides `γ` by forgetting the ghost -/

/-- `γ` and `β` live, unrelated (after the end of `α`). -/
def Γh : LftCtx where
  live := {β, γ}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- The extended context of the step: `γ` may be hidden. -/
def Γx : ExtLftCtx := ⟨Γh, {γ}, ∅, ∅⟩

theorem le_Γh {x y : Option Lifetime} (h : LftLe Γh x y) : x = y ∨ LftDead Γh x := by
  induction h with
  | refl he => exact Or.inl he
  | assum hc => simp [Γh] at hc
  | trans h₁ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | hd
      · exact ih₂
      · exact Or.inr hd
  | deadLe hd => exact Or.inr hd

theorem dead_some_iff {Γ : LftCtx} {x : Lifetime} : LftDead Γ (some x) ↔ x ∉ Γ.live := by
  constructor
  · intro h; cases h with | mem hn => exact hn
  · exact .mem

theorem mem_filter_any {α : Type} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} {x : α}
    (h : x ∈ @Finset.filter α p inst s) : x ∈ s := Finset.mem_of_mem_filter x h

theorem split_self (Γ : ExtLftCtx) : Γ.Split [Γ] := by
  have h0 : ∀ k : Fin [Γ].length, k = ⟨0, by simp⟩ := fun ⟨k, hk⟩ => by
    simp at hk; subst hk; rfl
  refine ⟨fun k => ?_, ?_, ?_, fun k j hkj => ?_, fun k => ?_⟩
  · rw [h0 k]; rfl
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨k, hk⟩ := hx
    rw [h0 k] at hk; exact hk
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨k, hk⟩ := hx
    rw [h0 k] at hk; exact hk
  · exact absurd ((h0 k).trans (h0 j).symm) hkj
  · rw [h0 k]; simp

/-- The kill-step premise of ExtForgettable-MutableBorrow: in `kill(Γ, β)`, ExtSubtype-Bot
    forgets `E::C_0{Box<T⟨γ, β⟩>}` (Cons-Exists hides `γ`; `T⟨γ, β⟩` is forgettable since `β`
    is dead). -/
theorem kill_step (Δ : TyVarCtx) :
    ExtSubtype D Δ ⟨(Γx.kill (some β)).ctx, (Γx.kill (some β)).hide, ∅,
      Γx.consumed ∪ Γx.reveal⟩ ∅ .regular Cd (.bot Cd) := by
  have hγK : γ ∈ (Γh.kill (some β)).live := by
    simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter]
    refine ⟨by simp [Γh], ?_⟩
    rintro ⟨x, hx, hle⟩
    simp only [Finset.mem_singleton] at hx
    subst hx
    rcases le_Γh hle with h | h
    · simp at h
    · exact (dead_some_iff.mp h) (by simp [Γh])
  have hβK : β ∉ (Γh.kill (some β)).live := by
    simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter, not_and, not_not]
    intro _
    exact ⟨β, by simp, LftLe.refl rfl⟩
  refine .bot rfl rfl ?_ (Compat.refl rfl) (by simp)
  refine .consExists (T_d := Ed) (n := 0) (γs := [γ]) rfl hasE rfl (by simp) rfl rfl ?_ (by simp)
    rfl (split_self _) rfl ?_
  · intro x hx
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx
    subst hx
    simp [ExtLftCtx.kill, Γx, hγK]
  · intro k hk
    match k, hk with
    | 0, _ =>
      refine .box rfl (.adt (T_d := Td) rfl hasT rfl rfl ?_ (fun j hj => by simp at hj) ?_
        (fun j hj => by simp at hj))
      · intro i hi x hx hmem
        simp [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.extendC, ExtLftCtx.extend,
          ExtLftCtx.withHide, ExtLftCtx.kill, Γx] at hmem
        obtain ⟨⟨⟨h1, -⟩, h2⟩, -⟩ := hmem
        exact h2 h1
      · refine ⟨Td, hasT, fun c hc => ?_⟩
        simp only [Finset.mem_singleton] at hc
        subst hc
        refine .deadLe (.mem ?_)
        simp (config := {decide := true}) only [TypeDecl.lftArg, List.findIdx?_cons]
        simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withHide, ExtLftCtx.kill, Γx,
          LftCtx.extend, LftCtx.killSet]
        intro h
        exact hβK (by simpa using mem_filter_any h)


/-- The forgettable premise of ExtForgettable-MutableBorrow, with `α^? := β`: Cons-Exists hides
    `γ` and assumes `β ≤ γ`, which is the declared constraint `'b ≤ 'a` of `T⟨γ, β⟩`. -/
theorem forget_current (Δ : TyVarCtx) :
    ExtForgettable D Δ Γx (some β) (LftSet.filterLe Γx.ctx (some β) ∅) true Cd := by
  refine .consExists (T_d := Ed) (n := 0) (γs := [γ]) rfl hasE rfl (by simp) rfl rfl
    (by simp [Γx]) (by simp) rfl (split_self _) rfl ?_
  intro k hk
  match k, hk with
  | 0, _ =>
    refine .box rfl (.adt (T_d := Td) rfl hasT rfl rfl ?_ (fun j hj => by simp at hj) ?_
      (fun j hj => by simp at hj))
    · intro i hi x hx hmem
      simp [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.extendC, ExtLftCtx.extend,
        ExtLftCtx.withHide, Γx] at hmem
    · refine ⟨Td, hasT, fun c hc => ?_⟩
      simp only [Finset.mem_singleton] at hc
      subst hc
      simp (config := {decide := true}) only [TypeDecl.lftArg, List.findIdx?_cons]
      have h := LftCtx.extend_satisfies_of_mem Γx.ctx [] (C := LftOptConstraint.leEach (some β) [γ])
        (c := ⟨some β, some γ⟩) (by simp [LftOptConstraint.leEach])
      simpa [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withHide] using h

/-- **The BC step is derivable**: in the extended context of Reorg-Subtype-Exists with
    `Α = {γ}` (`γ` live and unconstrained), the ghost `X1` is ExtForgettable at `α^? = ∅`,
    hence `X1 ≤ ⊥(X1)` by ExtSubtype-Bot. -/
theorem step (Δ : TyVarCtx) : ExtSubtype D Δ Γx ∅ .regular X1 (.bot X1) := by
  refine .bot rfl rfl ?_ (Compat.refl rfl) (by simp)
  refine .mutBorrow (β := some β) (τ_p := .bot Cd) (τ_c := Cd) (by simp) ?_ ?_ ?_ (forget_current Δ)
  · intro x hx hmem
    simp only [Option.some.injEq] at hx
    subst hx
    simp [ExtLftCtx.forbidden, ExtLftCtx.exists, Γx] at hmem
  · simp [ExtLftCtx.NoForbidden, Value.lifetimes]
  · simpa [Γx] using kill_step Δ

/-- info: 'BorrowCheck.BC.P19R27Gres.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step


/-- After the step (`γ` hidden, no constraint), `T⟨γ, β⟩` violates its declared constraint:
    Forgettable-Adt is unavailable (and `T` has two constructors, so Forgettable-Struct too). -/
theorem not_adt : ¬ AdtLftForgettable D Γh "T" [some γ, some β] := by
  rintro ⟨T_d, hd, h⟩
  obtain rfl := hd.unique hasT
  have hle := h (Lifetime.le b a) (by simp)
  simp (config := {decide := true}) [TypeDecl.lftArg, List.findIdx?_cons, Lifetime.le] at hle
  rcases le_Γh hle with h | h
  · simp at h
  · exact (dead_some_iff.mp h) (by simp [Γh])

theorem wfE : Ed.WellFormed D := by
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
    | 0, _, 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts]

set_option maxHeartbeats 1000000 in
theorem wfT : Td.WellFormed D := by
  unfold BorrowCheck.BC.TypeDecl.WellFormed
  refine ⟨?c, ?ctors, ?var, ?mv, ?cp, ?call, ?fg, ?ex⟩
  case c => unfold BorrowCheck.BC.TypeDecl.Consistent; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [Constructor.types, Value.allLifetimes, Value.typeVars, Value.noEmptyLifetime, Value.symbols, TypeDecl.boundLifetimes, TypeDecl.boundTypeVars, LftVar.freeLifetimes]
  case ctors => bc_solve
  case var => bc_solve
  case mv => bc_solve
  case cp => bc_solve
  case call => apply BorrowCheck.BC.Tactics.wfCall_of_tyvars; bc_solve
  case fg =>
    intro n hn τ hτ
    have hTab : ∀ (Γ : LftCtx) (Α : LftSet) (ins : Bool), LftLe Γ (some b) (some a) →
        Forgettable D Td.tyVarCtx Γ Α ins Tab := fun Γ Α ins h =>
      .adt (αs := [some a, some b]) (τs := []) (by simp) hasT rfl rfl
        ⟨Td, hasT, fun c hc => by
          simp only [Finset.mem_singleton] at hc
          subst hc
          simpa (config := {decide := true}) [TypeDecl.lftArg, List.findIdx?_cons] using h⟩
        (fun j hj => by simp at hj)
    match n, hn with
    | 0, _ => simp [TypeDecl.ctor, Constructor.types] at hτ
    | 1, _ =>
      simp [TypeDecl.ctor, Constructor.types] at hτ
      subst hτ
      refine .box rfl (.mutLoan (β := some b) (τ := Xd) (by simp) ?_ (Or.inl rfl))
      refine .mutBorrow (β := some b) (τ_p := .bot Cdd) (τ_c := Cdd) (by simp) ?_ ?_
      · refine .bot rfl rfl ?_ (Compat.refl rfl) (by simp)
        refine .cons (T_d := Ed) rfl hasE rfl (by simp) rfl (fun k hk => ?_)
        match k, hk with
        | 0, _ =>
          refine .box rfl (hTab _ _ _ (.deadLe (.mem ?_)))
          simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter, not_and, not_not]
          intro _
          exact ⟨b, by simp, LftLe.refl rfl⟩
      · refine .cons (T_d := Ed) rfl hasE rfl (by simp) rfl (fun k hk => ?_)
        match k, hk with
        | 0, _ =>
          refine .box rfl (hTab _ _ _ (.assum ?_))
          simp only [TypeDecl.ctorLftCtx]
          rw [LftConstraint.mem_toFinset]
          rfl
  case ex =>
    intro n hn k hk
    match n, hn, k, hk with
    | 1, _, 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor]

theorem wf : D.WellFormed := by
  refine ⟨?_, fun _ h => by simp at h, by decide, by decide⟩
  intro T_d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact wfE
  · exact wfT

/-- info: 'BorrowCheck.BC.P19R27Gres.wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wf

end BorrowCheck.BC.P19R27Gres
