import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Proofs.TransFree

/-! Scratch (never imported, never committed): `reports/bc-fold-constraints.md`, §2.
After an unfold of a header `T⟨x₁, x₂⟩` that violates `'a ≤ 'b`, BC checks the field's
real requirement directly: the revealed borrow `&γ' mut (&x₁ u32 | &x₂ u32)` cannot be ended
(Endable, mutable-borrow clause: `&x₂ u32 ≤ &x₁ u32` fails) unless `x₁ ≤ x₂` is in `Γ`.
Declarations and well-formedness copied from
`borrow-check4-vre/lean/BorrowCheck/LLBCA/Proofs/Tests/P19CP21Constraint.lean`. -/

namespace BorrowCheck.BC.FoldConstraintsUnfold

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


abbrev x₁ : Lifetime := ⟨"x1"⟩
abbrev x₂ : Lifetime := ⟨"x2"⟩
abbrev γ' : Lifetime := ⟨"g1"⟩

/-- `Γ_k = Γ1 ∪ {γ', ∅}` of Eval-Match-Adt (fresh `γ'`, **no constraint added**). -/
def Γ2 : LftCtx where
  live := {x₁, x₂, γ'}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

theorem le_inv0 {Γ : LftCtx} (hC : Γ.constraints = ∅) {x y : Option Lifetime}
    (h : LftLe Γ x y) : x = y ∨ LftDead Γ x := by
  induction h with
  | refl he => exact Or.inl he
  | assum hc => rw [hC] at hc; simp at hc
  | deadLe hd => exact Or.inr hd
  | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | hd
      · exact ih₂
      · exact Or.inr hd

theorem kill_constraints : (Γ2.kill (some γ')).constraints = ∅ := by
  simp only [LftCtx.kill, LftCtx.killSet]
  ext c
  simp only [Finset.mem_filter]
  simp [Γ2]

theorem x₁_live : x₁ ∈ (Γ2.kill (some γ')).live := by
  simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter]
  refine ⟨by simp [Γ2], ?_⟩
  rintro ⟨z, hz, hle⟩
  simp only [Finset.mem_singleton] at hz
  subst hz
  rcases le_inv0 (Γ := Γ2) rfl hle with h | h
  · simp at h
  · cases h with | mem hn => exact hn (by simp [Γ2])

theorem not_le : ¬ LftLe (Γ2.kill (some γ')) (some x₁) (some x₂) := by
  intro h
  have hl := x₁_live
  rcases le_inv0 kill_constraints h with h | h
  · simp at h
  · generalize Γ2.kill (some γ') = Γk at h hl
    cases h with | mem hn => exact hn hl

abbrev Δ0 : TyVarCtx := .empty

theorem not_sub : ¬ Subtype D Δ0 (Γ2.kill (some γ')) ∅ (.shrBorrow (some (.free x₂)) tU32)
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

/-- **Ending the revealed `γ'` is rejected** (Reorg-EndLifetimes needs `endable` in
    `kill(Γ, γ')`), because `x₁ ≤ x₂` is not in `Γ`: BC never assumes the declared
    constraint on unfold. -/
theorem not_endable :
    ¬ Value.Endable D Δ0 (Γ2.kill (some γ'))
      (.mutBorrow (some (.free γ')) (.shrBorrow (some (.free x₁)) tU32)
        (.shrBorrow (some (.free x₂)) tU32)) := by
  intro h
  have hdead : LftDead (Γ2.kill (some γ')) (some γ') := by
    refine .mem ?_
    simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter, not_and, not_not]
    intro _
    exact ⟨γ', by simp, .refl rfl⟩
  cases h with
  | mutBorrow heq hsub _ =>
      simp only [Value.mutBorrow.injEq] at heq
      obtain ⟨h1, h2, h3⟩ := heq
      subst h2; subst h3
      rename_i α _
      cases α with
      | none => simp at h1
      | some a =>
          simp at h1
          subst h1
          exact not_sub (hsub hdead)
  | lit heq => simp at heq
  | var heq => simp at heq
  | tuple heq => simp at heq
  | shrBorrow heq => simp at heq
  | mutLoan heq => simp at heq
  | shrLoan heq => simp at heq
  | resBorrow heq => simp at heq
  | resLoan heq => simp at heq
  | box heq => simp at heq
  | bot heq => simp at heq
  | fnPtr heq => simp at heq
  | adtPending heq => simp at heq
  | adt heq => simp at heq
  | cons heq => simp at heq
  | symbolic heq => simp at heq
  | ifThenElse heq => simp at heq

#print axioms not_endable

end BorrowCheck.BC.FoldConstraintsUnfold
