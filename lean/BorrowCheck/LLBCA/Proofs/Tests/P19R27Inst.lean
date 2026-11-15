import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-! Scratch (never imported, never committed): `reports/p19-refute-cp27.md` §2.
The `inst_forgettable` alternative `live(τ_d) ∨ adt_lft_forgettable` (Checkpoint 27.3) is unsound
without `all_valid(T_d.lifetimes ∪ T_d.lifetimeConstraints, τ_d)`: a lifetime that `T_d` does not
bind is dead in the declaration context, so it may carry the dead borrow of the counterexample of
`P19CP21Constraint.lean` while `τ_d` has no `∅`; `substDecl` then sends it to `∅`.
(The first part of this file is a copy of `P19CP21Constraint.lean`.) -/

set_option linter.unusedSimpArgs false

namespace BorrowCheck.BC.P19R27Inst

abbrev a : Lifetime := ⟨"a"⟩
abbrev b : Lifetime := ⟨"b"⟩
abbrev γ : Lifetime := ⟨"γ"⟩
abbrev tU32 : Value := .lit (.int IntTy.u32)

abbrev Td : TypeDecl where
  name := "T"
  lifetimes := [⟨a, .invariant⟩, ⟨b, .invariant⟩]
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [γ],
       fields := [{ name := none,
                    type := .mutBorrow (some (.free γ)) (.shrBorrow (some (.free a)) tU32)
                      (.shrBorrow (some (.free b)) tU32) }] }]
  «move» := some []
  «copy» := none
  forget := []
  call := []
  lifetimeConstraints := {Lifetime.le a b}

abbrev D : DeclCtx := ⟨[Td], []⟩

theorem hasT : D.HasTypeDecl "T" Td := by simp [DeclCtx.HasTypeDecl, List.find?]

/-- In a context whose only constraint is `a ≤ b` (with `b` live), `≤` relates only equal
    lifetimes, dead lifetimes, or `a` to `b`. -/
theorem le_inv {Γ : LftCtx} {a' b' : Lifetime} (hC : ∀ c ∈ Γ.constraints, c = ⟨a', b'⟩)
    (hb : b' ∈ Γ.live) (hab : a' ≠ b') {x y : Option Lifetime} (h : LftLe Γ x y) :
    x = y ∨ LftDead Γ x ∨ (x = some a' ∧ y = some b') := by
  induction h with
  | refl he => exact Or.inl he
  | assum hc =>
      have hcc := hC _ hc
      simp only [LftConstraint.mk.injEq] at hcc
      obtain ⟨h1, h2⟩ := hcc
      subst h1; subst h2
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | deadLe hd => exact Or.inr (Or.inl hd)
  | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | hd | ⟨rfl, rfl⟩
      · exact ih₂
      · exact Or.inr (Or.inl hd)
      · rcases ih₂ with rfl | hd | ⟨h1, -⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · cases hd with
          | mem hn => exact absurd hb hn
        · exact absurd (Option.some.inj h1).symm hab

theorem consT : Td.Consistent := by
  unfold BorrowCheck.BC.TypeDecl.Consistent
  refine ⟨by bc_solve, by bc_solve, ?_, by bc_solve, ?_, by bc_solve, by bc_solve, by bc_solve,
    by bc_solve, by bc_solve, by bc_solve, by bc_solve⟩
  · intro c hc
    simp only [Set.mem_singleton_iff] at hc
    subst hc
    simp [Lifetime.le, TypeDecl.boundLifetimes]
  · intro c hc C hC
    simp only [Set.mem_singleton_iff] at hc
    subst hc
    simp at hC
    subst hC
    simp [Lifetime.le]

theorem wfT : Td.WellFormed D := by
  unfold BorrowCheck.BC.TypeDecl.WellFormed
  refine ⟨?c, ?ctors, ?var, ?mv, ?cp, ?call, ?fg, ?ex⟩
  case c => exact consT
  case ctors => bc_solve
  case var => bc_solve
  case mv => bc_solve
  case cp => bc_solve
  case call => apply BorrowCheck.BC.Tactics.wfCall_of_tyvars; bc_solve
  case fg =>
    intro n hn τ hτ
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [TypeDecl.ctor, Constructor.types] at hτ
    subst hτ
    refine .mutBorrow (β := some γ) rfl ?_ (.shrBorrow (β := some b) (τ := tU32) rfl)
    refine .shrBorrow (α := some b) (β := some a) (τ := tU32) (τ' := tU32) rfl rfl ?_ (.refl rfl)
    refine .assum ?_
    simp only [LftCtx.kill]
    unfold LftCtx.killSet
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [TypeDecl.ctorLftCtx]
      rw [LftConstraint.mem_toFinset]
      rfl
    rintro ⟨g, hg, hle⟩
    simp only [Finset.mem_singleton] at hg
    subst hg
    have hC : ∀ c ∈ (Td.ctorLftCtx 0 consT).constraints, c = ⟨a, b⟩ := by
      intro c hc
      simp only [TypeDecl.ctorLftCtx, LftConstraint.mem_toFinset] at hc
      simpa [Lifetime.le] using hc
    have hbl : b ∈ (Td.ctorLftCtx 0 consT).live := by
      simp [TypeDecl.ctorLftCtx, TypeDecl.boundLifetimes]
    have hlive : ∀ x ∈ ({a, b, γ} : Finset Lifetime), x ∈ (Td.ctorLftCtx 0 consT).live := by
      intro x hx
      simp [TypeDecl.ctorLftCtx, TypeDecl.boundLifetimes, TypeDecl.ctorExists, TypeDecl.ctor] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    rcases hle with hle | hle
    · rcases le_inv hC hbl (by decide) hle with h | h | h
      · simp at h
      · cases h with
        | mem hn => exact hn (hlive a (by simp))
      · simp at h
    · rcases le_inv hC hbl (by decide) hle with h | h | h
      · simp at h
      · cases h with
        | mem hn => exact hn (hlive b (by simp))
      · simp at h
  case ex =>
    intro n hn k hk
    match n, hn, k, hk with
    | 0, _, 0, _ => simp [TypeDecl.ctorExists, TypeDecl.ctor, Value.restrictedLfts, Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]

theorem wf : D.WellFormed := by
  refine ⟨?_, fun _ h => by simp at h, by decide, by decide⟩
  intro T_d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  exact wfT

/-! ### The header `T⟨x₁, x₂⟩` in a context where `x₁`, `x₂` are live and unrelated -/

abbrev x₁ : Lifetime := ⟨"x1"⟩
abbrev x₂ : Lifetime := ⟨"x2"⟩

def Γ1 : LftCtx where
  live := {x₁, x₂}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

abbrev αs : List (Option Lifetime) := [some x₁, some x₂]
abbrev hdr : Value := .adt "T" (αs.map LftVar.ofOpt) []
abbrev Δ0 : LLBCA.TyVarCtx := LLBCA.TyVarCtx.empty

/-- The field at `γ ↦ ∅`. -/
abbrev fld : Value :=
  .mutBorrow none (.shrBorrow (some (.free x₁)) tU32) (.shrBorrow (some (.free x₂)) tU32)

theorem fieldTypes_T : Td.fieldTypes 0 αs [] [none] = [fld] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.substLftVar,
    List.findIdx?_cons]

theorem killSet_empty : Γ1.killSet ∅ = Γ1 := by
  simp [LftCtx.killSet, Γ1]

theorem hdr_wf : hdr.WellFormed D Δ0.toBC := by bc_solve

theorem fld_wf : fld.WellFormed D Δ0.toBC := by bc_solve

/-- The hypotheses of `BCEndableSource_adt_fieldType` hold: the header is endable
    (Endable-Adt: no lifetime argument is dead, no type argument). -/
theorem hdr_source : LLBCA.BCEndableSource D Δ0 Γ1 ∅ hdr := by
  refine Or.inl ⟨∅, hdr, .refl rfl, ?_, ?_⟩
  · rw [killSet_empty]
    refine .adt (T_d := Td) rfl hasT ?_ (fun j hj => by simp at hj)
    rintro ⟨i, hi, hd⟩
    match i, hi with
    | 0, _ => cases hd with | mem hn => exact hn (by simp [Γ1])
    | 1, _ => cases hd with | mem hn => exact hn (by simp [Γ1])
  · bc_solve

/-- In `Γ1`, `x₁ ≤ x₂` is not derivable. -/
theorem not_le : ¬ LftLe Γ1 (some x₁) (some x₂) := by
  intro h
  rcases le_inv (a' := x₂) (b' := x₁) (fun c hc => by simp [Γ1] at hc) (by simp [Γ1])
    (by decide) h with h | h | h
  · simp at h
  · cases h with | mem hn => exact hn (by simp [Γ1])
  · simp at h

/-- `&x₂ u32 ≤ &x₁ u32` is not derivable in `Γ1`. -/
theorem not_sub : ¬ Subtype D Δ0.toBC Γ1 ∅ (.shrBorrow (some (.free x₂)) tU32)
    (.shrBorrow (some (.free x₁)) tU32) := by
  intro h
  have htf := h.toTransFree wf (by bc_solve)
  cases htf
  all_goals first
    | (simp at *; done)
    | skip
  rename_i α β τ τ' hge _ h0 h1
  have hα := congrArg (fun v => match v with | .shrBorrow l _ => LftVar.toFree? l | _ => none) h0
  have hβ := congrArg (fun v => match v with | .shrBorrow l _ => LftVar.toFree? l | _ => none) h1
  simp only [LftVar.toFree?_bind_free] at hα hβ
  subst hα; subst hβ
  exact not_le hge

open private BCValueEndableSource_pending_mutBorrow from
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-- **The field at `γ ↦ ∅` has no endable source.** Any endable source of a dead mutable
    borrow gives `current ≤ promise` in the killed context (the in-tree
    `BCValueEndableSource_pending_mutBorrow`), here `&x₂ u32 ≤ &x₁ u32`: false. -/
theorem fld_no_source : ¬ LLBCA.BCEndableSource D Δ0 Γ1 ∅ fld := by
  intro hs
  have hsub := BCValueEndableSource_pending_mutBorrow (D := D) (Δ := Δ0) (Γ := Γ1)
    (Alpha := ∅) (α := none) (τ_p := .shrBorrow (some (.free x₁)) tU32)
    (τ_c := .shrBorrow (some (.free x₂)) tU32) wf fld_wf (BC.Value.WellFormed.closed _ fld_wf)
    (by rw [killSet_empty]; exact .empty) hs
  rw [killSet_empty] at hsub
  exact not_sub hsub

/-- **O7-gen as stated (`BCEndableSource_adt_fieldType`) is false**: all its hypotheses hold
    at `T⟨x₁, x₂⟩`, `n = k = 0`, `γ⃗ = [∅]`, and its conclusion fails. -/
theorem o7gen_false :
    ¬ LLBCA.BCEndableSource D Δ0 Γ1 ∅ (Td.fieldTypes 0 αs [] [none])[0] := by
  simp only [fieldTypes_T, List.getElem_cons_zero]
  exact fld_no_source

/-- info: 'BorrowCheck.BC.P19R27Inst.o7gen_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms o7gen_false

/-! ### The current LLBCα `inst_forgettable` already admits `fld`

`τ_d = &∅ mut (&'a u32 | &'b u32)` is forgettable in `T_d.lifetimes ∪ T_d.lifetimeConstraints`
(the dead borrow's `&'b ≤ &'a` holds by `'a ≤ 'b`), `σ = {'a ↦ x₁, 'b ↦ x₂}` maps to non-dead
lifetimes, and `σ(τ_d) = fld`. Nothing asks `σ` to satisfy the declared constraint. -/

abbrev τd : Value :=
  .mutBorrow none (.shrBorrow (some (.free a)) tU32) (.shrBorrow (some (.free b)) tU32)

theorem τd_forgettable : Forgettable D Td.tyVarCtx (Td.lftCtx consT) ∅ false τd := by
  refine .mutBorrow (β := none) rfl ?_ (.shrBorrow (β := some b) (τ := tU32) rfl)
  refine .shrBorrow (α := some b) (β := some a) (τ := tU32) (τ' := tU32) rfl rfl ?_ (.refl rfl)
  refine .assum ?_
  simp only [LftCtx.kill, TypeDecl.lftCtx]
  rw [LftConstraint.mem_toFinset]
  rfl

def Γ1A : LLBCA.LftCtx := { Γ1 with hidden := ∅ }

/-- The dead borrow of `fld` cannot give back in `Γ1`: `&x₂ u32 ≤ &x₁ u32` fails. -/
theorem fld_cannot_give_back : ¬ Subtype D Δ0.toBC Γ1 ∅ (.shrBorrow (some (.free x₂)) tU32)
    (.shrBorrow (some (.free x₁)) tU32) := not_sub




/-! ### The alternative of Checkpoint 27.3 -/

open LLBCA in
/-- `inst_forgettable` with `(live(τ_d) ∨ adt_lft_forgettable)` instead of `adt_lft_forgettable`;
    the validity premise `all_valid(T_d.lifetimes ∪ T_d.lifetimeConstraints, τ_d)` is kept only
    when `val = true`. -/
def InstForgettableAlt (val : Bool) (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (τ : Value) : Prop :=
  ∃ (T : String) (T_d : TypeDecl) (τ_d : Value) (Α_d : LftSet) (inside : Bool)
    (αs : List (Option Lifetime)) (τs : List Value),
    D.HasTypeDecl T T_d ∧
    T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length ∧
    (∃ hc : T_d.Consistent,
      Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside τ_d ∧
      (val = true → τ_d.AllValidLifetimes (T_d.lftCtx hc))) ∧
    (∀ i (hi : i < αs.length), ¬ LftDead Γ αs[i]) ∧
    (τ_d.noEmptyLifetime ∨ AdtLftForgettable D Γ T αs) ∧
    (∀ j (hj : j < τs.length), T_d.forget[j]? = some true → Value.Endable D Δ.toBC Γ τs[j]) ∧
    τ = τ_d.substDecl T_d (αs.map LftVar.ofOpt) τs

/-- A lifetime that `T` does not bind: dead in `T_d.lifetimes ∪ T_d.lifetimeConstraints`. -/
abbrev x₃ : Lifetime := ⟨"x3"⟩

/-- `τ_d = &x₃ mut (&'a u32 | &'b u32)`: no `∅`, forgettable in the declaration context
    (the give-back `&'b ≤ &'a` holds by `'a ≤ 'b` in `kill(…, x₃)`). -/
abbrev τd3 : Value :=
  .mutBorrow (some (.free x₃)) (.shrBorrow (some (.free a)) tU32) (.shrBorrow (some (.free b)) tU32)

theorem τd3_forgettable : Forgettable D Td.tyVarCtx (Td.lftCtx consT) ∅ false τd3 := by
  refine .mutBorrow (β := some x₃) rfl ?_ (.shrBorrow (β := some b) (τ := tU32) rfl)
  refine .shrBorrow (α := some b) (β := some a) (τ := tU32) (τ' := tU32) rfl rfl ?_ (.refl rfl)
  refine LftLe.killSet_mono _ (.assum ?_)
  simp only [TypeDecl.lftCtx]
  rw [LftConstraint.mem_toFinset]
  rfl

theorem τd3_noEmpty : τd3.noEmptyLifetime := by
  simp [Value.noEmptyLifetime]

/-- `x₃` is not valid in the declaration context: the validity premise excludes `τd3`. -/
theorem τd3_not_valid : ¬ τd3.AllValidLifetimes (Td.lftCtx consT) := by
  intro h
  rw [Value.AllValidLifetimes_mutBorrow] at h
  obtain ⟨⟨x, hx, hl⟩, -, -⟩ := h
  cases x with
  | none => simp [LftVar.ofOpt] at hx
  | some y =>
      simp [LftVar.ofOpt] at hx
      subst hx
      simp [LftLiveOpt, LftLive, TypeDecl.lftCtx, TypeDecl.boundLifetimes] at hl

/-- **Without validity, the alternative admits `fld`**, the dead borrow that cannot give back
    (`fld_cannot_give_back`): `σ(τd3) = &∅ mut (&x₁ u32 | &x₂ u32)` since `substDecl` sends the
    unbound `x₃` to `∅`. -/
theorem alt_noval_fld : InstForgettableAlt false D Δ0 Γ1A fld := by
  refine ⟨"T", Td, τd3, ∅, false, αs, [], hasT, rfl, rfl, ⟨consT, τd3_forgettable, by simp⟩,
    ?_, Or.inl τd3_noEmpty, ?_, ?_⟩
  · intro i hi hd
    match i, hi with
    | 0, _ => cases hd with | mem hn => exact hn (by simp [Γ1A, Γ1])
    | 1, _ => cases hd with | mem hn => exact hn (by simp [Γ1A, Γ1])
  · intro j hj; simp at hj
  · simp (config := {decide := true}) [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg,
      List.findIdx?_cons]

/-- info: 'BorrowCheck.BC.P19R27Inst.alt_noval_fld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alt_noval_fld


/-- With the validity premise, the reviewer's instance `τ_d = &∅ mut (&'a u32 | &'b u32)` at
    `[x₁, x₂]` is excluded by the alternative too: `τ_d` has an `∅`, and the declared constraint
    fails at `[x₁, x₂]` in `Γ1`. -/
theorem τd_has_empty : ¬ τd.noEmptyLifetime := by
  simp [Value.noEmptyLifetime]

theorem not_adt_x : ¬ AdtLftForgettable D Γ1A.toLftCtx "T" αs := by
  rintro ⟨T_d, hd, h⟩
  obtain rfl := hd.unique hasT
  have hle := h (Lifetime.le a b) (by simp)
  simp (config := {decide := true}) [TypeDecl.lftArg, List.findIdx?_cons, Lifetime.le] at hle
  exact not_le hle

end BorrowCheck.BC.P19R27Inst
