import BorrowCheck.BC.Subtyping

/-!
# Properties of BC subtyping

This file proves the "warming up" properties of the BC subtyping judgement:

* `Subtype.toCompat` — subtyping implies compatibility;
* `Subtype.refl'` — subtyping is reflexive;
* `Subtype.trans` — subtyping is transitive.
-/

namespace BorrowCheck.BC

/-- The memory-layout *shape* of a BC value: lifetimes are erased, loans and bottoms are
stripped away, and mutable/shared borrows only retain the shape of their *promised* type.
Two values are compatible exactly when they have the same shape (`Compat_iff_shape`). -/
inductive Shape where
  | lit : Literal.Ty → Shape
  | pair : Shape → Shape → Shape
  | mutBorrow : Shape → Shape
  | shrBorrow : Shape → Shape
  | box : Shape → Shape

/-- The shape of a value (see `Shape`). Both mutable and shared borrows map to a single
`Shape.borrow` constructor holding the shape of the *current* (pointee) type, so that a
mutable borrow and a shared borrow with compatible pointees share a shape. -/
def Value.shape : Value → Shape
  | .lit l => .lit l
  | .pair a b => .pair a.shape b.shape
  | .mutBorrow _ _ c => .mutBorrow c.shape
  | .shrBorrow _ τ => .shrBorrow τ.shape
  | .box τ => .box τ.shape
  | .mutLoan _ τ => τ.shape
  | .shrLoan _ τ => τ.shape
  | .bot τ => τ.shape

/-- Compatible values have the same shape. -/
theorem Compat.toShape {v₀ v₁ : Value} (h : Compat v₀ v₁) : v₀.shape = v₁.shape := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | pair he0 he1 _ _ ih1 ih2 => subst he0; subst he1; simp only [Value.shape, ih1, ih2]
  | mutBorrow he0 he1 _ ih => subst he0; subst he1; simp only [Value.shape, ih]
  | shrBorrow he0 he1 _ ih => subst he0; subst he1; simp only [Value.shape, ih]
  | box he0 he1 _ ih => subst he0; subst he1; simp only [Value.shape, ih]
  | mutLoan he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | shrLoan he0 _ ih => subst he0; simpa only [Value.shape] using ih
  | bot he0 _ ih => subst he0; simpa only [Value.shape] using ih

/-- Values with the same shape are compatible. Proven by well-founded recursion on the
combined size of the two values: outer loans and bottoms are peeled off the left with the
corresponding constructors and off the right via `symm`; the remaining head-normal values
share a head constructor, which the shape equality pins down. -/
theorem Compat.ofShape : ∀ {v₀ v₁ : Value}, v₀.shape = v₁.shape → Compat v₀ v₁
  | .mutLoan _ _, _, h => Compat.mutLoan rfl (Compat.ofShape (by simpa only [Value.shape] using h))
  | .shrLoan _ _, _, h => Compat.shrLoan rfl (Compat.ofShape (by simpa only [Value.shape] using h))
  | .bot _, _, h => Compat.bot rfl (Compat.ofShape (by simpa only [Value.shape] using h))
  | .lit _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .lit _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .lit _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .lit _, .lit _, h => by simp only [Value.shape, Shape.lit.injEq] at h; subst h; exact Compat.refl
  | .lit _, .pair _ _, h => by simp [Value.shape] at h
  | .lit _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .lit _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .lit _, .box _, h => by simp [Value.shape] at h
  | .pair _ _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .pair _ _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .pair _ _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .pair _ _, .pair _ _, h => by
      simp only [Value.shape, Shape.pair.injEq] at h
      exact Compat.pair rfl rfl (Compat.ofShape h.1) (Compat.ofShape h.2)
  | .pair _ _, .lit _, h => by simp [Value.shape] at h
  | .pair _ _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .pair _ _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .pair _ _, .box _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .mutBorrow _ _ _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .mutBorrow _ _ _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .mutBorrow _ _ _, .mutBorrow _ _ _, h => by
      simp only [Value.shape, Shape.mutBorrow.injEq] at h
      exact Compat.mutBorrow rfl rfl (Compat.ofShape h)
  | .mutBorrow _ _ _, .lit _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .pair _ _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .shrBorrow _ _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .box _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .shrBorrow _ _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .shrBorrow _ _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .shrBorrow _ _, .shrBorrow _ _, h => by
      simp only [Value.shape, Shape.shrBorrow.injEq] at h
      exact Compat.shrBorrow rfl rfl (Compat.ofShape h)
  | .shrBorrow _ _, .lit _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .pair _ _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .shrBorrow _ _, .box _, h => by simp [Value.shape] at h
  | .box _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .box _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .box _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .box _, .box _, h => by
      simp only [Value.shape, Shape.box.injEq] at h
      exact Compat.box rfl rfl (Compat.ofShape h)
  | .box _, .lit _, h => by simp [Value.shape] at h
  | .box _, .pair _ _, h => by simp [Value.shape] at h
  | .box _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .box _, .shrBorrow _ _, h => by simp [Value.shape] at h
  termination_by v₀ v₁ => sizeOf v₀ + sizeOf v₁
  decreasing_by
    repeat' (simp only [Value.bot.sizeOf_spec, Value.mutLoan.sizeOf_spec,
      Value.shrLoan.sizeOf_spec, Value.pair.sizeOf_spec, Value.box.sizeOf_spec,
      Value.mutBorrow.sizeOf_spec, Value.shrBorrow.sizeOf_spec]; omega)

/-- Compatibility is equivalent to having the same shape. -/
theorem Compat_iff_shape {v₀ v₁ : Value} : Compat v₀ v₁ ↔ v₀.shape = v₁.shape :=
  ⟨Compat.toShape, Compat.ofShape⟩

/-- Compatibility is reflexive. -/
theorem Compat.refl' (v : Value) : Compat v v := Compat.refl

/-- Compatibility is transitive. -/
theorem Compat.trans {v₀ v₁ v₂ : Value} (h₀ : Compat v₀ v₁) (h₁ : Compat v₁ v₂) :
    Compat v₀ v₂ :=
  Compat.ofShape (h₀.toShape.trans h₁.toShape)

/-- The inner type of a bottom is compatible with anything the bottom is compatible with. -/
theorem Compat.bot_left {τ τ' : Value} (h : Compat (.bot τ) τ') : Compat τ τ' :=
  Compat_iff_shape.mpr (by have := Compat_iff_shape.mp h; simpa only [Value.shape] using this)

theorem Compat.bot_right {τ τ' : Value} (h : Compat τ' (.bot τ)) : Compat τ' τ :=
  Compat.symm (Compat.bot_left (Compat.symm h))

/-- Shared subtyping implies compatibility: if `Γ ⊢ v₀ ≤ˢ v₁` then `v₀ ~ v₁`. -/
theorem SharedSubtype.toCompat {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype Γ v₀ v₁) : Compat v₀ v₁ := by
  induction h with
  | refl heq => subst heq; exact Compat.refl
  | mutBorrow he0 he1 _ _ _ ih => exact Compat.mutBorrow he0 he1 ih
  | shrBorrow he0 he1 _ _ ih => exact Compat.shrBorrow he0 he1 ih
  | mutLoan he0 he1 _ _ ih =>
      subst he0; subst he1
      exact Compat.mutLoan rfl (Compat.symm (Compat.mutLoan rfl (Compat.symm ih)))
  | shrLoan he0 he1 _ _ ih =>
      subst he0; subst he1
      exact Compat.shrLoan rfl (Compat.symm (Compat.shrLoan rfl (Compat.symm ih)))
  | box he0 he1 _ ih => exact Compat.box he0 he1 ih
  | pair he0 he1 _ _ ih1 ih2 => exact Compat.pair he0 he1 ih1 ih2
  | bot he0 he1 hc =>
      subst he0; subst he1
      exact Compat.symm (Compat.bot rfl (Compat.symm hc))
  | mutBorrowDeadRight he1 _ hc =>
      subst he1; exact hc
  | shrBorrowDeadRight he1 _ hc =>
      subst he1; exact hc
  | mutLoanDeadLeft he0 he1 _ _ ih => subst he0; subst he1; exact Compat.mutLoan rfl ih
  | shrLoanLeft he0 he1 _ ih => subst he0; subst he1; exact Compat.shrLoan rfl ih
  | mutLoanRight he0 he1 _ ih =>
      subst he0; subst he1; exact Compat.symm (Compat.mutLoan rfl (Compat.symm ih))
  | shrLoanDeadRight he0 he1 _ _ ih =>
      subst he0; subst he1; exact Compat.symm (Compat.shrLoan rfl (Compat.symm ih))

/-- Subtyping implies compatibility: if `Γ ⊢ v₀ ≤ v₁` then `v₀ ~ v₁`. -/
theorem Subtype.toCompat {Γ : LftCtx} {v₀ v₁ : Value}
    (h : Subtype Γ v₀ v₁) : Compat v₀ v₁ := by
  have key : ∀ n, ∀ {Γ : LftCtx} {v₀ v₁ : Value},
      Subtype Γ v₀ v₁ → sizeOf v₀ + sizeOf v₁ < n → Compat v₀ v₁ := by
    intro n
    induction n with
    | zero => intro _ _ hlt; omega
    | succ n ih =>
      intro Γ v₀ v₁ h hlt
      cases h with
      | refl heq => subst heq; exact Compat.refl
      | mutBorrow he0 he1 _ _ hc =>
          exact Compat.mutBorrow he0 he1 (ih hc (by simp_all; omega))
      | shrBorrow he0 he1 _ hss =>
          exact Compat.shrBorrow he0 he1 hss.toCompat
      | mutLoan he0 he1 _ hinner =>
          subst he0; subst he1
          have hc := ih hinner (by simp_all; omega)
          exact Compat.mutLoan rfl (Compat.symm (Compat.mutLoan rfl (Compat.symm hc)))
      | shrLoan he0 he1 _ hinner =>
          subst he0; subst he1
          have hc := ih hinner (by simp_all; omega)
          exact Compat.shrLoan rfl (Compat.symm (Compat.shrLoan rfl (Compat.symm hc)))
      | box he0 he1 hinner =>
          exact Compat.box he0 he1 (ih hinner (by simp_all; omega))
      | pair he0 he1 h₁ h₂ =>
          exact Compat.pair he0 he1
            (ih h₁ (by simp_all; omega)) (ih h₂ (by simp_all; omega))
      | bot he0 he1 _ hc =>
          subst he0; subst he1
          exact Compat.symm (Compat.bot rfl hc)
      | mutBorrowDeadRight he1 _ _ hc =>
          subst he1; exact hc
      | shrBorrowDeadRight he1 _ _ hc =>
          subst he1; exact hc
      | mutLoanDeadLeft he0 he1 _ hinner =>
          subst he0; subst he1
          exact Compat.mutLoan rfl (ih hinner (by simp_all; omega))
      | shrLoanDeadLeft he0 he1 _ hinner =>
          subst he0; subst he1
          exact Compat.shrLoan rfl (ih hinner (by simp_all; omega))
      | mutLoanRight he0 he1 hinner =>
          subst he0; subst he1
          exact Compat.symm (Compat.mutLoan rfl
            (Compat.symm (ih hinner (by simp_all; omega))))
      | shrLoanRight he0 he1 hinner =>
          subst he0; subst he1
          exact Compat.symm (Compat.shrLoan rfl
            (Compat.symm (ih hinner (by simp_all; omega))))
  exact key (sizeOf v₀ + sizeOf v₁ + 1) h (Nat.lt_succ_self _)

/-- Subtyping is reflexive. -/
theorem Subtype.refl' {Γ : LftCtx} (v : Value) : Subtype Γ v v :=
  Subtype.refl rfl

/-! ### Lifetime context lemmas (infrastructure for transitivity) -/

@[simp] theorem LftCtx.kill_constraints (Γ : LftCtx) (γ : Lifetime) :
    (Γ.kill γ).constraints = Γ.constraints := rfl

@[simp] theorem LftCtx.kill_live (Γ : LftCtx) (γ : Lifetime) :
    (Γ.kill γ).live = Γ.live \ {γ} := rfl

/-- Killing a lifetime never makes a live lifetime live: `LftLive` is anti-monotone. -/
theorem not_lftLive_kill {Γ : LftCtx} {γ a : Lifetime} (h : ¬ LftLive Γ a) :
    ¬ LftLive (Γ.kill γ) a := by
  intro hc
  exact h hc.1

/-- A dead lifetime is smaller than every lifetime. -/
theorem LftDead.le {Γ : LftCtx} {a : Lifetime} (h : LftDead Γ a) (b : Lifetime) :
    LftLe Γ a b := by
  induction h with
  | mem hlive => exact LftLe.deadLe hlive
  | leDead _ hle ih => exact LftLe.trans hle ih

/-- `LftLe` is preserved by killing a lifetime. -/
theorem LftLe.kill_mono {Γ : LftCtx} {a b : Lifetime} (γ : Lifetime)
    (h : LftLe Γ a b) : LftLe (Γ.kill γ) a b := by
  induction h with
  | refl heq => exact LftLe.refl heq
  | assum hmem => exact LftLe.assum hmem
  | trans _ _ ih₁ ih₂ => exact LftLe.trans ih₁ ih₂
  | deadLe hlive => exact LftLe.deadLe (not_lftLive_kill hlive)

/-- `LftDead` is preserved by killing a lifetime. -/
theorem LftDead.kill_mono {Γ : LftCtx} {a : Lifetime} (γ : Lifetime)
    (h : LftDead Γ a) : LftDead (Γ.kill γ) a := by
  induction h with
  | mem hlive => exact LftDead.mem (not_lftLive_kill hlive)
  | leDead _ hle ih => exact LftDead.leDead ih (hle.kill_mono γ)

/-! ### Context weakening

`Ctx.Le Γ Δ` holds when `Δ` has at least the constraints of `Γ` and turns every
non-live lifetime of `Γ` into a dead lifetime of `Δ`. This is enough to preserve all
lifetime orderings and dead-lifetime judgements, and hence all subtyping derivations,
into a context in which strictly more lifetimes are dead. -/

/-- `Δ` is a weakening of `Γ`. -/
def Ctx.Le (Γ Δ : LftCtx) : Prop :=
  Γ.constraints ⊆ Δ.constraints ∧ (∀ x, ¬ LftLive Γ x → LftDead Δ x)

/-- Weakening preserves lifetime orderings. -/
theorem Ctx.Le.lftLe {Γ Δ : LftCtx} (h : Ctx.Le Γ Δ) {a b : Lifetime}
    (hle : LftLe Γ a b) : LftLe Δ a b := by
  induction hle with
  | refl heq => exact LftLe.refl heq
  | assum hmem => exact LftLe.assum (h.1 hmem)
  | trans _ _ ih₁ ih₂ => exact LftLe.trans ih₁ ih₂
  | @deadLe a b hlive => exact (h.2 a hlive).le b

/-- Weakening preserves dead lifetimes. -/
theorem Ctx.Le.lftDead {Γ Δ : LftCtx} (h : Ctx.Le Γ Δ) {a : Lifetime}
    (hd : LftDead Γ a) : LftDead Δ a := by
  induction hd with
  | @mem x hlive => exact h.2 x hlive
  | leDead _ hle ih => exact LftDead.leDead ih (h.lftLe hle)

/-- Killing a lifetime is a weakening. -/
theorem Ctx.Le.kill_self (Γ : LftCtx) (γ : Lifetime) : Ctx.Le Γ (Γ.kill γ) := by
  refine ⟨subset_rfl, fun x hlive => (LftDead.mem hlive).kill_mono γ⟩

/-- Weakening is preserved by killing the same lifetime on both sides. -/
theorem Ctx.Le.kill {Γ Δ : LftCtx} (h : Ctx.Le Γ Δ) (γ : Lifetime) :
    Ctx.Le (Γ.kill γ) (Δ.kill γ) := by
  refine ⟨h.1, fun x hlive => ?_⟩
  by_cases hx : x = γ
  · subst hx; exact LftDead.mem (fun hc => hc.2 rfl)
  · have : ¬ LftLive Γ x := fun hlv => hlive ⟨hlv, hx⟩
    exact (h.2 x this).kill_mono γ

/-- Shared subtyping is preserved by context weakening. -/
theorem SharedSubtype.mono {Γ Δ : LftCtx} {v₀ v₁ : Value}
    (hΓΔ : Ctx.Le Γ Δ) (h : SharedSubtype Γ v₀ v₁) : SharedSubtype Δ v₀ v₁ := by
  induction h generalizing Δ with
  | refl heq => exact SharedSubtype.refl heq
  | mutBorrow he0 he1 hle hc _ ih =>
      exact SharedSubtype.mutBorrow he0 he1 (hΓΔ.lftLe hle) hc (ih hΓΔ)
  | shrBorrow he0 he1 hlt _ ih =>
      exact SharedSubtype.shrBorrow he0 he1 (hΓΔ.lftLe hlt) (ih hΓΔ)
  | mutLoan he0 he1 hlt _ ih =>
      exact SharedSubtype.mutLoan he0 he1 (hΓΔ.lftLe hlt) (ih hΓΔ)
  | shrLoan he0 he1 hlt _ ih =>
      exact SharedSubtype.shrLoan he0 he1 (hΓΔ.lftLe hlt) (ih hΓΔ)
  | box he0 he1 _ ih => exact SharedSubtype.box he0 he1 (ih hΓΔ)
  | pair he0 he1 _ _ ih1 ih2 => exact SharedSubtype.pair he0 he1 (ih1 hΓΔ) (ih2 hΓΔ)
  | bot he0 he1 hcompat => exact SharedSubtype.bot he0 he1 hcompat
  | mutBorrowDeadRight he1 hdead hc =>
      exact .mutBorrowDeadRight he1 (hΓΔ.lftDead hdead) hc
  | shrBorrowDeadRight he1 hdead hc =>
      exact .shrBorrowDeadRight he1 (hΓΔ.lftDead hdead) hc
  | mutLoanDeadLeft he0 he1 hdead _ ih =>
      exact SharedSubtype.mutLoanDeadLeft he0 he1 (hΓΔ.lftDead hdead) (ih hΓΔ)
  | shrLoanLeft he0 he1 _ ih => exact SharedSubtype.shrLoanLeft he0 he1 (ih hΓΔ)
  | mutLoanRight he0 he1 _ ih => exact SharedSubtype.mutLoanRight he0 he1 (ih hΓΔ)
  | shrLoanDeadRight he0 he1 hdead _ ih =>
      exact SharedSubtype.shrLoanDeadRight he0 he1 (hΓΔ.lftDead hdead) (ih hΓΔ)

private theorem monoBoth : ∀ n,
    (∀ {Γ Δ : LftCtx} {v₀ v₁ : Value}, Ctx.Le Γ Δ →
      Subtype Γ v₀ v₁ → 2 * (sizeOf v₀ + sizeOf v₁) + 1 < n →
      Subtype Δ v₀ v₁) ∧
    (∀ {Γ Δ : LftCtx} {α : Option Lifetime} {v : Value}, Ctx.Le Γ Δ →
      Forgettable Γ α v → 2 * sizeOf v < n → Forgettable Δ α v) := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ _ hlt => by omega, fun _ _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ Δ v₀ v₁ hΓΔ h hlt
        cases h with
        | refl heq => exact .refl heq
        | mutBorrow he0 he1 hle hp hc =>
            subst he0; subst he1
            exact .mutBorrow rfl rfl (hΓΔ.lftLe hle)
              (ih.1 hΓΔ hp (by simp_all; omega))
              (ih.1 hΓΔ hc (by simp_all; omega))
        | shrBorrow he0 he1 hle hss =>
            exact .shrBorrow he0 he1 (hΓΔ.lftLe hle) (hss.mono hΓΔ)
        | mutLoan he0 he1 hle hinner =>
            subst he0; subst he1
            exact .mutLoan rfl rfl (hΓΔ.lftLe hle)
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | shrLoan he0 he1 hle hinner =>
            subst he0; subst he1
            exact .shrLoan rfl rfl (hΓΔ.lftLe hle)
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | box he0 he1 hinner =>
            subst he0; subst he1
            exact .box rfl rfl (ih.1 hΓΔ hinner (by simp_all; omega))
        | pair he0 he1 h₁ h₂ =>
            subst he0; subst he1
            exact .pair rfl rfl
              (ih.1 hΓΔ h₁ (by simp_all; omega))
              (ih.1 hΓΔ h₂ (by simp_all; omega))
        | bot he0 he1 hforget hcompat =>
            subst he0; subst he1
            exact .bot rfl rfl (ih.2 hΓΔ hforget (by simp_all; omega)) hcompat
        | mutBorrowDeadRight he1 hdead hforget hc =>
            exact .mutBorrowDeadRight he1 (hΓΔ.lftDead hdead)
              (ih.2 hΓΔ hforget (by simp_all; omega)) hc
        | shrBorrowDeadRight he1 hdead hforget hc =>
            exact .shrBorrowDeadRight he1 (hΓΔ.lftDead hdead)
              (ih.2 hΓΔ hforget (by simp_all; omega)) hc
        | mutLoanDeadLeft he0 he1 hdead hinner =>
            subst he0; subst he1
            exact .mutLoanDeadLeft rfl rfl (hΓΔ.lftDead hdead)
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | shrLoanDeadLeft he0 he1 hdead hinner =>
            subst he0; subst he1
            exact .shrLoanDeadLeft rfl rfl (hΓΔ.lftDead hdead)
              (ih.1 hΓΔ hinner (by simp_all; omega))
        | mutLoanRight he0 he1 hinner hforget =>
            subst he0; subst he1
            exact .mutLoanRight rfl rfl
              (ih.1 (hΓΔ.kill _) hinner (by simp_all; omega))
              (ih.2 hΓΔ hforget (by simp_all; omega))
        | shrLoanRight he0 he1 hinner =>
            subst he0; subst he1
            exact .shrLoanRight rfl rfl
              (ih.1 hΓΔ hinner (by simp_all; omega))
      · intro Γ Δ α v hΓΔ h hlt
        cases h with
        | box hv hinner =>
            subst hv
            exact .box rfl (ih.2 hΓΔ hinner (by simp_all; omega))
        | pair hv h₁ h₂ =>
            subst hv
            exact .pair rfl
              (ih.2 hΓΔ h₁ (by simp_all; omega))
              (ih.2 hΓΔ h₂ (by simp_all; omega))
        | lit hv => exact .lit hv
        | mutBorrow hv hsub hcurrent =>
            subst hv
            exact .mutBorrow rfl
              (ih.1 (hΓΔ.kill _) hsub (by simp_all; omega))
              (ih.2 hΓΔ hcurrent (by simp_all; omega))
        | shrBorrow hv => exact .shrBorrow hv
        | mutLoanOuter hv hinner hdead =>
            subst hv
            exact .mutLoanOuter rfl
              (ih.2 hΓΔ hinner (by simp_all; omega))
              (hΓΔ.lftDead hdead)
        | mutLoanInner hv hinner =>
            subst hv
            exact .mutLoanInner rfl
              (ih.2 hΓΔ hinner (by simp_all; omega))
        | shrLoanOuter hv hinner hdead =>
            subst hv
            exact .shrLoanOuter rfl
              (ih.2 hΓΔ hinner (by simp_all; omega))
              (hΓΔ.lftDead hdead)
        | shrLoanInner hv hinner =>
            subst hv
            exact .shrLoanInner rfl
              (ih.2 hΓΔ hinner (by simp_all; omega))
        | bot hv => exact .bot hv

theorem Subtype.mono {Γ Δ : LftCtx} {v₀ v₁ : Value}
    (hΓΔ : Ctx.Le Γ Δ) (h : Subtype Γ v₀ v₁) : Subtype Δ v₀ v₁ :=
  (monoBoth (2 * (sizeOf v₀ + sizeOf v₁) + 2)).1 hΓΔ h (by omega)

theorem Forgettable.mono {Γ Δ : LftCtx} {α : Option Lifetime} {v : Value}
    (hΓΔ : Ctx.Le Γ Δ) (h : Forgettable Γ α v) : Forgettable Δ α v :=
  (monoBoth (2 * sizeOf v + 1)).2 hΓΔ h (by omega)

theorem Forgettable.track_mono {Γ : LftCtx} {α β : Lifetime} {v : Value}
    (hle : LftLe Γ β α) (h : Forgettable Γ (some β) v) :
    Forgettable Γ (some α) v := by
  have key : ∀ n, ∀ {Γ : LftCtx} {α β : Lifetime} {v : Value},
      LftLe Γ β α → Forgettable Γ (some β) v → sizeOf v < n →
      Forgettable Γ (some α) v := by
    intro n
    induction n with
    | zero => intro _ _ _ hlt; omega
    | succ n ih =>
      intro Γ α β v hle h hlt
      cases h with
      | box hv hinner =>
          subst hv
          exact .box rfl (ih hle hinner (by simp_all; omega))
      | pair hv h₁ h₂ =>
          subst hv
          exact .pair rfl
            (ih hle h₁ (by simp_all; omega))
            (ih hle h₂ (by simp_all; omega))
      | lit hv => exact .lit hv
      | mutBorrow hv hsub hinner =>
          exact .mutBorrow hv hsub hinner
      | shrBorrow hv => exact .shrBorrow hv
      | @mutLoanInner _ _ _ γ _ hv hinner =>
          subst hv
          exact .mutLoanInner rfl
            (ih hle hinner (by simp_all; omega))
      | shrLoanInner hv hinner =>
          subst hv
          exact .shrLoanInner rfl
            (ih hle hinner (by simp_all; omega))
      | bot hv => exact .bot hv
  exact key (sizeOf v + 1) hle h (Nat.lt_succ_self _)

theorem Forgettable.retrack {Γ : LftCtx} {α β : Lifetime} {v : Value}
    (h : Forgettable Γ (some β) v) :
    Forgettable Γ (some α) v := by
  have key : ∀ n, ∀ {Γ : LftCtx} {α β : Lifetime} {v : Value},
      Forgettable Γ (some β) v → sizeOf v < n →
      Forgettable Γ (some α) v := by
    intro n
    induction n with
    | zero => intro _ hlt; omega
    | succ n ih =>
      intro Γ α β v h hlt
      cases h with
      | box hv hinner =>
          subst hv
          exact .box rfl (ih hinner (by simp_all; omega))
      | pair hv h₁ h₂ =>
          subst hv
          exact .pair rfl
            (ih h₁ (by simp_all; omega))
            (ih h₂ (by simp_all; omega))
      | lit hv => exact .lit hv
      | mutBorrow hv hsub hinner =>
          exact .mutBorrow hv hsub hinner
      | shrBorrow hv => exact .shrBorrow hv
      | mutLoanInner hv hinner =>
          subst hv
          exact .mutLoanInner rfl
            (ih hinner (by simp_all; omega))
      | shrLoanInner hv hinner =>
          subst hv
          exact .shrLoanInner rfl
            (ih hinner (by simp_all; omega))
      | bot hv => exact .bot hv
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

theorem Forgettable.of_none {Γ : LftCtx} {α : Option Lifetime} {v : Value}
    (h : Forgettable Γ none v) : Forgettable Γ α v := by
  cases α with
  | none => exact h
  | some δ =>
    have key : ∀ n, ∀ {Γ : LftCtx} {δ : Lifetime} {v : Value},
        Forgettable Γ none v → sizeOf v < n →
        Forgettable Γ (some δ) v := by
      intro n
      induction n with
      | zero => intro _ hlt; omega
      | succ n ih =>
        intro Γ δ v h hlt
        cases h with
        | box hv hinner =>
            subst hv
            exact .box rfl (ih hinner (by simp_all; omega))
        | pair hv h₁ h₂ =>
            subst hv
            exact .pair rfl
              (ih h₁ (by simp_all; omega))
              (ih h₂ (by simp_all; omega))
        | lit hv => exact .lit hv
        | mutBorrow hv hsub hinner =>
            exact .mutBorrow hv hsub hinner
        | shrBorrow hv => exact .shrBorrow hv
        | @mutLoanOuter _ _ γ _ hv hinner _ =>
            subst hv
            exact .mutLoanInner rfl
              (ih hinner (by simp_all; omega))
        | shrLoanOuter hv hinner _ =>
            subst hv
            exact .shrLoanInner rfl
              (ih hinner (by simp_all; omega))
        | bot hv => exact .bot hv
    exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

/-- Killing a longer lifetime is a weakening of killing a shorter one that outlives it. -/
theorem Ctx.Le.kill_le {Γ : LftCtx} {α β : Lifetime} (h : LftLe Γ β α) :
    Ctx.Le (Γ.kill β) (Γ.kill α) := by
  refine ⟨le_refl _, fun x hlive => ?_⟩
  by_cases hx : x = β
  · subst hx
    exact LftDead.leDead (LftDead.mem (fun hc => hc.2 rfl)) (h.kill_mono α)
  · have : ¬ LftLive Γ x := fun hlv => hlive ⟨hlv, hx⟩
    exact (LftDead.mem this).kill_mono α

/-- Killing an already-dead lifetime is a weakening in the reverse direction: the killed
context is below the original (they have the same dead lifetimes). -/
theorem Ctx.Le.kill_dead {Γ : LftCtx} {β : Lifetime} (h : LftDead Γ β) :
    Ctx.Le (Γ.kill β) Γ := by
  refine ⟨le_refl _, fun x hlive => ?_⟩
  by_cases hx : x = β
  · subst hx; exact h
  · have : ¬ LftLive Γ x := fun hlv => hlive ⟨hlv, hx⟩
    exact LftDead.mem this

/-- Retarget the ghost type of a bottom on the right of shared subtyping. -/
theorem SharedSubtype.retarget {Γ : LftCtx} {a b c : Value}
    (_h : SharedSubtype Γ a (.bot b)) (hcompat : Compat a c) :
    SharedSubtype Γ a (.bot c) :=
  SharedSubtype.bot rfl rfl hcompat

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {a b c : Value},
      SharedSubtype Γ a (.bot b) → Compat a c → sizeOf a < n →
      SharedSubtype Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ a b c h hcompat hlt
      cases h with
      | refl heq =>
          subst heq
          exact SharedSubtype.botBot rfl rfl (Compat.bot_left hcompat)
      | litBot he0 _ _ => exact SharedSubtype.litBot he0 rfl hcompat
      | mutBorrowBot he0 _ _ => exact SharedSubtype.mutBorrowBot he0 rfl hcompat
      | shrBorrowBot he0 _ _ => exact SharedSubtype.shrBorrowBot he0 rfl hcompat
      | boxBot he0 _ _ hdrop => exact SharedSubtype.boxBot he0 rfl hcompat hdrop
      | pairBot he0 _ _ hdrop1 hdrop2 =>
          exact SharedSubtype.pairBot he0 rfl hcompat hdrop1 hdrop2
      | botBot he0 _ _ =>
          subst he0
          exact SharedSubtype.botBot rfl rfl (Compat.bot_left hcompat)
      | mutLoanDeadLeft he0 he1 hdead hs =>
          subst he0; subst he1
          have hinner : Compat _ c := Compat_iff_shape.mpr (by
            have hshape := Compat_iff_shape.mp hcompat
            simp only [Value.shape] at hshape
            exact hshape)
          exact SharedSubtype.mutLoanDeadLeft rfl rfl hdead
            (ih hs hinner (by simp only [Value.mutLoan.sizeOf_spec] at hlt; omega))
      | shrLoanLeft he0 he1 hs =>
          subst he0; subst he1
          have hinner : Compat _ c := Compat_iff_shape.mpr (by
            have hshape := Compat_iff_shape.mp hcompat
            simp only [Value.shape] at hshape
            exact hshape)
          exact SharedSubtype.shrLoanLeft rfl rfl
            (ih hs hinner (by simp only [Value.shrLoan.sizeOf_spec] at hlt; omega))
      | mutBorrow _ he1 => exact absurd he1 (by simp)
      | shrBorrow _ he1 => exact absurd he1 (by simp)
      | mutLoan _ he1 => exact absurd he1 (by simp)
      | shrLoan _ he1 => exact absurd he1 (by simp)
      | box _ he1 => exact absurd he1 (by simp)
      | pair _ he1 => exact absurd he1 (by simp)
      | mutLoanRight _ he1 => exact absurd he1 (by simp)
      | shrLoanDeadRight _ he1 => exact absurd he1 (by simp)
  exact key (sizeOf a + 1) h hcompat (Nat.lt_succ_self _)

-/

/-- Shared subtyping preserves structural droppability. -/
theorem SharedSubtype.forget_mono {Γ : LftCtx} {a b : Value}
    (_h : SharedSubtype Γ a b) (_hb : SharedSubtype Γ b (.bot b)) :
    SharedSubtype Γ a (.bot a) :=
  SharedSubtype.bot rfl rfl Compat.refl

/-
  induction h with
  | refl heq => subst heq; exact hb
  | mutBorrow he0 he1 _ _ _ =>
      subst he0; subst he1
      cases hb with
      | mutBorrowBot _ _ _ => exact SharedSubtype.mutBorrowBot rfl rfl Compat.refl
      | refl he => exact absurd he (by simp)
      | mutBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | shrBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanDeadRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrBorrow he0 he1 _ _ =>
      subst he0; subst he1
      cases hb with
      | shrBorrowBot _ _ _ => exact SharedSubtype.shrBorrowBot rfl rfl Compat.refl
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanDeadRight _ he1' _ _ => exact absurd he1' (by simp)
  | @mutLoan Γ0 v0 v1 α β τ τ' he0 he1 hle hs0 ih =>
      subst he0; subst he1
      cases hb with
      | @mutLoanDeadLeft _ _ _ δ σ _ he0' he1' hdead hs =>
          injection he0' with hδ hσ
          subst δ; subst σ
          subst he1'
          have hself : SharedSubtype Γ0 τ' (.bot τ') :=
            SharedSubtype.retarget (a := τ') (b := .mutLoan β τ') (c := τ') hs Compat.refl
          have htarget : SharedSubtype (Γ0.kill β) τ' (.bot τ') :=
            hself.mono (Ctx.Le.kill_self Γ0 β)
          have hinnerKill := ih htarget
          have hinner : SharedSubtype Γ0 τ (.bot τ) :=
            hinnerKill.mono (Ctx.Le.kill_dead hdead)
          exact SharedSubtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
            (SharedSubtype.retarget hinner
              (Compat.symm (Compat.mutLoan rfl Compat.refl)))
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanDeadRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrLoan he0 he1 _ _ ih =>
      subst he0; subst he1
      cases hb with
      | shrLoanLeft he0' _ hs =>
          injection he0' with eα eτ; subst_vars
          have hinner := ih (SharedSubtype.retarget hs Compat.refl)
          exact SharedSubtype.shrLoanLeft rfl rfl
            (SharedSubtype.retarget hinner
              (Compat.symm (Compat.shrLoan rfl Compat.refl)))
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanDeadRight _ he1' _ _ => exact absurd he1' (by simp)
  | box he0 he1 _ ih =>
      subst he0; subst he1
      cases hb with
      | boxBot he0' _ _ hdrop =>
          injection he0' with eτ; subst_vars
          exact SharedSubtype.boxBot rfl rfl Compat.refl (ih hdrop)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box _ he1' _ => exact absurd he1' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanDeadRight _ he1' _ _ => exact absurd he1' (by simp)
  | pair he0 he1 _ _ ih1 ih2 =>
      subst he0; subst he1
      cases hb with
      | pairBot he0' _ _ hdrop1 hdrop2 =>
          injection he0' with e₁ e₂; subst_vars
          exact SharedSubtype.pairBot rfl rfl Compat.refl (ih1 hdrop1) (ih2 hdrop2)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair _ he1' _ _ => exact absurd he1' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanDeadRight _ he1' _ _ => exact absurd he1' (by simp)
  | boxBot he0 he1 _ hdrop =>
      subst he0; subst he1
      exact SharedSubtype.boxBot rfl rfl Compat.refl hdrop
  | pairBot he0 he1 _ hdrop1 hdrop2 =>
      subst he0; subst he1
      exact SharedSubtype.pairBot rfl rfl Compat.refl hdrop1 hdrop2
  | litBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.litBot rfl rfl Compat.refl
  | mutBorrowBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.mutBorrowBot rfl rfl Compat.refl
  | shrBorrowBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.shrBorrowBot rfl rfl Compat.refl
  | botBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.botBot rfl rfl (Compat.symm (Compat.bot rfl Compat.refl))
  | mutLoanDeadLeft he0 he1 hdead _ ih =>
      subst he0; subst he1
      have hinner := ih hb
      exact SharedSubtype.mutLoanDeadLeft rfl rfl hdead
        (SharedSubtype.retarget hinner
          (Compat.symm (Compat.mutLoan rfl Compat.refl)))
  | shrLoanLeft he0 he1 _ ih =>
      subst he0; subst he1
      have hinner := ih hb
      exact SharedSubtype.shrLoanLeft rfl rfl
        (SharedSubtype.retarget hinner
          (Compat.symm (Compat.shrLoan rfl Compat.refl)))
  | @mutLoanRight Γ0 v0 v1 α τ τ' he0 he1 hs0 ih =>
      subst he0; subst he1
      cases hb with
      | @mutLoanDeadLeft _ _ _ δ σ _ he0' he1' hdead hs =>
          injection he0' with hδ hσ
          subst δ; subst σ
          subst he1'
          have hself : SharedSubtype Γ0 τ' (.bot τ') :=
            SharedSubtype.retarget (a := τ') (b := .mutLoan α τ') (c := τ') hs Compat.refl
          have htarget : SharedSubtype (Γ0.kill α) τ' (.bot τ') :=
            hself.mono (Ctx.Le.kill_self Γ0 α)
          exact (ih htarget).mono (Ctx.Le.kill_dead hdead)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanDeadRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrLoanDeadRight he0 he1 _ _ ih =>
      subst he0; subst he1
      cases hb with
      | shrLoanLeft he0' _ hs =>
          injection he0' with eα eτ; subst_vars
          exact ih (SharedSubtype.retarget hs Compat.refl)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanDeadRight _ he1' _ _ => exact absurd he1' (by simp)

-/

/-- Shared subtyping is transitive.

Proven by strong induction on `sizeOf v₀ + sizeOf v₁ + sizeOf v₂`. Mirrors the structure of
`Subtype.trans`: `mutLoanDeadLeft`/`shrLoanLeft` peel a loan off the left; `mutLoanRight`/
`shrLoanDeadRight` are the universal second-derivation rules; head-matching rules compose
componentwise. -/
theorem SharedSubtype.trans {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀ : SharedSubtype Γ v₀ v₁) (h₁ : SharedSubtype Γ v₁ v₂) : SharedSubtype Γ v₀ v₂ := by
  have key : ∀ n, ∀ {Γ : LftCtx} {v₀ v₁ v₂ : Value},
      SharedSubtype Γ v₀ v₁ → SharedSubtype Γ v₁ v₂ →
      sizeOf v₀ + sizeOf v₁ + sizeOf v₂ < n →
      SharedSubtype Γ v₀ v₂ := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; omega
    | succ n ih =>
      intro Γ v₀ v₁ v₂ h₀ h₁ hlt
      by_cases hm : ∃ α τ_p τ_c,
          v₂ = .mutBorrow α τ_p τ_c ∧
          LftDead Γ α ∧ Compat v₁ (.mutBorrow α τ_p τ_c)
      · obtain ⟨α, τ_p, τ_c, rfl, hdead, hc⟩ := hm
        exact .mutBorrowDeadRight rfl hdead
          (Compat.trans h₀.toCompat hc)
      by_cases hsb : ∃ α τ,
          v₂ = .shrBorrow α τ ∧
          LftDead Γ α ∧ Compat v₁ (.shrBorrow α τ)
      · obtain ⟨α, τ, rfl, hdead, hc⟩ := hsb
        exact .shrBorrowDeadRight rfl hdead
          (Compat.trans h₀.toCompat hc)
      cases h₀ with
      | refl he => subst he; exact h₁
      | mutLoanDeadLeft he0 he1 hd hs =>
          subst he0; subst he1
          exact .mutLoanDeadLeft rfl rfl hd (ih hs h₁ (by simp_all; omega))
      | shrLoanLeft he0 he1 hs =>
          subst he0; subst he1
          exact .shrLoanLeft rfl rfl (ih hs h₁ (by simp_all; omega))
      | mutBorrowDeadRight he1 hdead hc =>
          have hbase := SharedSubtype.mutBorrowDeadRight he1 hdead hc
          subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutBorrow he0 he1 hle hp hcur =>
              injection he0
              subst_vars
              exact .mutBorrowDeadRight rfl (.leDead hdead hle)
                (Compat.trans hc
                  (SharedSubtype.mutBorrow rfl rfl hle hp hcur).toCompat)
          | bot he0 he1 hc' =>
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat
                  (SharedSubtype.bot (Γ := Γ) rfl rfl hc').toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | shrBorrowDeadRight he1 hdead hc =>
          have hbase := SharedSubtype.shrBorrowDeadRight he1 hdead hc
          subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | shrBorrow he0 he1 hle hinner =>
              injection he0
              subst_vars
              exact .shrBorrowDeadRight rfl (.leDead hdead hle)
                (Compat.trans hc
                  (SharedSubtype.shrBorrow rfl rfl hle hinner).toCompat)
          | bot he0 he1 hc' =>
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat
                  (SharedSubtype.bot (Γ := Γ) rfl rfl hc').toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | mutBorrow he0 he1 hle hc hs =>
          have hbase := SharedSubtype.mutBorrow he0 he1 hle hc hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutBorrow he0 he1 hle' hc' hs' =>
              injection he0 with _ _ _
              subst_vars
              exact .mutBorrow rfl rfl (LftLe.trans hle' hle)
                (Compat.trans hc hc')
                (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | shrBorrow he0 he1 hle hs =>
          have hbase := SharedSubtype.shrBorrow he0 he1 hle hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | shrBorrow he0 he1 hle' hs' =>
              injection he0 with _ _
              subst_vars
              exact .shrBorrow rfl rfl (LftLe.trans hle' hle)
                (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | mutLoan he0 he1 hle hs =>
          have hbase := SharedSubtype.mutLoan he0 he1 hle hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutLoan he0 he1 hle' hs' =>
              injection he0 with _ _
              subst_vars
              exact .mutLoan rfl rfl (LftLe.trans hle hle')
                (ih hs hs' (by simp_all; omega))
          | mutLoanDeadLeft he0 he1 hd hs' =>
              injection he0 with _ _
              subst_vars
              exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hd hle)
                (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | shrLoan he0 he1 hle hs =>
          have hbase := SharedSubtype.shrLoan he0 he1 hle hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | shrLoan he0 he1 hle' hs' =>
              injection he0 with _ _
              subst_vars
              exact .shrLoan rfl rfl (LftLe.trans hle' hle)
                (ih hs hs' (by simp_all; omega))
          | shrLoanLeft he0 he1 hs' =>
              injection he0 with _ _
              subst_vars
              exact .shrLoanLeft rfl rfl (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | box he0 he1 hs =>
          have hbase := SharedSubtype.box he0 he1 hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | box he0 he1 hs' =>
              injection he0 with _
              subst_vars
              exact .box rfl rfl (ih hs hs' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | pair he0 he1 hs₁ hs₂ =>
          have hbase := SharedSubtype.pair he0 he1 hs₁ hs₂
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | pair he0 he1 hs₁' hs₂' =>
              injection he0 with _ _
              subst_vars
              exact .pair rfl rfl
                (ih hs₁ hs₁' (by simp_all; omega))
                (ih hs₂ hs₂' (by simp_all; omega))
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | bot he0 he1 hc =>
          have hbase := SharedSubtype.bot (Γ := Γ) he0 he1 hc
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | mutLoanRight he0 he1 hs =>
          have hbase := SharedSubtype.mutLoanRight he0 he1 hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutLoan he0 he1 hle hs' =>
              injection he0 with _ _
              subst_vars
              exact .mutLoanRight rfl rfl
                (ih hs hs' (by simp_all; omega))
          | mutLoanDeadLeft he0 he1 hd hs' =>
              injection he0 with _ _
              subst_vars
              exact ih hs hs' (by simp_all; omega)
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
      | shrLoanDeadRight he0 he1 hd hs =>
          have hbase := SharedSubtype.shrLoanDeadRight he0 he1 hd hs
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact hbase
          | shrLoan he0 he1 hle hs' =>
              injection he0 with _ _
              subst_vars
              exact .shrLoanDeadRight rfl rfl (LftDead.leDead hd hle)
                (ih hs hs' (by simp_all; omega))
          | shrLoanLeft he0 he1 hs' =>
              injection he0 with _ _
              subst_vars
              exact ih hs hs' (by simp_all; omega)
          | bot he0 he1 hc' =>
              have hbot := SharedSubtype.bot (Γ := Γ) he0 he1 hc'
              subst he0; subst he1
              exact .bot rfl rfl
                (Compat.trans hbase.toCompat hbot.toCompat).bot_right
          | mutLoanRight he0 he1 hr =>
              subst he0; subst he1
              exact .mutLoanRight rfl rfl
                (ih hbase hr (by simp_all; omega))
          | shrLoanDeadRight he0 he1 hd' hr =>
              subst he0; subst he1
              exact .shrLoanDeadRight rfl rfl hd'
                (ih hbase hr (by simp_all; omega))
          | _ => simp_all
  exact key (sizeOf v₀ + sizeOf v₁ + sizeOf v₂ + 1)
    h₀ h₁ (Nat.lt_succ_self _)

theorem SharedSubtype.botTrans {Γ : LftCtx} {τ τ_b τ' : Value}
    (hleft : Subtype Γ τ (.bot τ_b))
    (hright : SharedSubtype Γ (.bot τ_b) τ') :
    SharedSubtype Γ τ τ' :=
  SharedSubtype.trans
    (.bot rfl rfl hleft.toCompat.bot_right)
    hright

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {v₀ v₁ v₂ : Value},
      SharedSubtype Γ v₀ v₁ → SharedSubtype Γ v₁ v₂ →
      sizeOf v₀ + sizeOf v₁ + sizeOf v₂ < n → SharedSubtype Γ v₀ v₂ := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ v₀ v₁ v₂ h₀ h₁ hlt
      cases h₀ with
      | refl heq => subst heq; exact h₁
      | botBot he0 he1 hcompat =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.botBot rfl rfl hcompat
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.botBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.botBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | botBot he0' he1' hc1 =>
              injection he0' with hx; subst hx; subst he1'
              exact SharedSubtype.botBot rfl rfl (Compat.trans hcompat hc1)
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
      | mutLoanDeadLeft he0 he1 hdead hs =>
          subst he0; subst he1
          exact SharedSubtype.mutLoanDeadLeft rfl rfl hdead (ih hs h₁ (by simp at hlt ⊢; omega))
      | shrLoanLeft he0 he1 hs =>
          subst he0; subst he1
          exact SharedSubtype.shrLoanLeft rfl rfl (ih hs h₁ (by simp at hlt ⊢; omega))
      | @mutBorrow _ _ _ a b τ_p0 τ_p1 τ_c0 τ_c1 he0 he1 hcompat hc =>
          subst he0; subst he1
          have hbase : SharedSubtype Γ
              (.mutBorrow a τ_p0 τ_c0) (.mutBorrow b τ_p1 τ_c1) :=
            SharedSubtype.mutBorrow rfl rfl hcompat hc
          cases h₁ with
          | refl he => subst he; exact hbase
          | mutBorrow he0' he1' hcompat1 hc1 =>
              injection he0' with eβ ep ec; subst_vars
              exact SharedSubtype.mutBorrow rfl rfl
                (Compat.trans hcompat hcompat1) (ih hc hc1 (by simp at hlt ⊢; omega))
          | mutBorrowBot he0' he1' hcompat1 =>
              injection he0' with eβ ep ec; subst_vars
              exact SharedSubtype.mutBorrowBot rfl rfl
                (Compat.trans hbase.toCompat hcompat1)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih (hbase.mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih hbase hr (by simp at hlt ⊢; omega))
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @shrBorrow _ _ _ a b _ _ he0 he1 hle hc =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.shrBorrow rfl rfl hle hc
          | shrBorrow he0' he1' hle1 hc1 =>
              injection he0' with eβ ec; subst_vars
              exact SharedSubtype.shrBorrow rfl rfl (LftLe.trans hle1 hle)
                (ih hc hc1 (by simp at hlt ⊢; omega))
          | shrBorrowBot he0' he1' hcompat1 =>
              injection he0' with eβ ec; subst_vars
              have hcm := (SharedSubtype.shrBorrow rfl rfl hle hc).toCompat
              exact SharedSubtype.shrBorrowBot rfl rfl (Compat.trans hcm hcompat1)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.shrBorrow rfl rfl hle hc).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.shrBorrow rfl rfl hle hc) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @mutLoan _ _ _ a b _ _ he0 he1 hle hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.mutLoan rfl rfl hle hs
          | mutLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.mutLoan rfl rfl (LftLe.trans hle hle1)
                (ih (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at hlt ⊢; omega))
          | mutLoanDeadLeft he0' he1' hd1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                (ih (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.mutLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.mutLoan rfl rfl hle hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @shrLoan _ _ _ a b _ _ he0 he1 hle hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.shrLoan rfl rfl hle hs
          | shrLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.shrLoan rfl rfl (LftLe.trans hle1 hle)
                (ih hs hs1 (by simp at hlt ⊢; omega))
          | shrLoanLeft he0' he1' hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.shrLoanLeft rfl rfl (ih hs hs1 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.shrLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.shrLoan rfl rfl hle hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @box _ _ _ a b he0 he1 hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.box rfl rfl hs
          | box he0' he1' hs1 =>
              injection he0' with eσ; subst_vars
              exact SharedSubtype.box rfl rfl (ih hs hs1 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.box rfl rfl hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.box rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' he1' hcompat1 hdrop1 =>
              injection he0' with eσ; subst_vars
              exact SharedSubtype.boxBot rfl rfl
                (Compat.trans (SharedSubtype.box rfl rfl hs).toCompat hcompat1)
                (SharedSubtype.forget_mono hs hdrop1)
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @pair _ _ _ a b _ _ he0 he1 hs1 hs2 =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.pair rfl rfl hs1 hs2
          | pair he0' he1' k1 k2 =>
              injection he0' with ea eb; subst_vars
              exact SharedSubtype.pair rfl rfl (ih hs1 k1 (by simp at hlt ⊢; omega))
                (ih hs2 k2 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.pair rfl rfl hs1 hs2).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.pair rfl rfl hs1 hs2) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' he1' hcompat1 hdrop1 hdrop2 =>
              injection he0' with e₁ e₂; subst_vars
              exact SharedSubtype.pairBot rfl rfl
                (Compat.trans (SharedSubtype.pair rfl rfl hs1 hs2).toCompat hcompat1)
                (SharedSubtype.forget_mono hs1 hdrop1)
                (SharedSubtype.forget_mono hs2 hdrop2)
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | boxBot he0 he1 hcompat hdrop =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.boxBot rfl rfl hcompat hdrop
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.boxBot rfl rfl hcompat hdrop).mono
                  (Ctx.Le.kill_self Γ _)) hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.boxBot rfl rfl hcompat hdrop) hr
                  (by simp at hlt ⊢; omega))
          | botBot he0' he1' hc1 =>
              injection he0' with e; subst e; subst he1'
              exact SharedSubtype.boxBot rfl rfl (Compat.trans hcompat hc1) hdrop
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
      | pairBot he0 he1 hcompat hdrop1 hdrop2 =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.pairBot rfl rfl hcompat hdrop1 hdrop2
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.pairBot rfl rfl hcompat hdrop1 hdrop2).mono
                  (Ctx.Le.kill_self Γ _)) hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.pairBot rfl rfl hcompat hdrop1 hdrop2) hr
                  (by simp at hlt ⊢; omega))
          | botBot he0' he1' hc1 =>
              injection he0' with e; subst e; subst he1'
              exact SharedSubtype.pairBot rfl rfl (Compat.trans hcompat hc1) hdrop1 hdrop2
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
      | litBot he0 he1 hcompat =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.litBot rfl rfl hcompat
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.litBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.litBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' he1' hc1 =>
              injection he0' with hx; subst hx; subst he1'
              exact SharedSubtype.litBot rfl rfl (Compat.trans hcompat hc1)
      | mutBorrowBot he0 he1 hcompat =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.mutBorrowBot rfl rfl hcompat
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.mutBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.mutBorrowBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' he1' hc1 =>
              injection he0' with hx; subst hx; subst he1'
              exact SharedSubtype.mutBorrowBot rfl rfl (Compat.trans hcompat hc1)
      | shrBorrowBot he0 he1 hcompat =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.shrBorrowBot rfl rfl hcompat
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.shrBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.shrBorrowBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' he1' hc1 =>
              injection he0' with hx; subst hx; subst he1'
              exact SharedSubtype.shrBorrowBot rfl rfl (Compat.trans hcompat hc1)
      | @mutLoanRight _ _ _ a _ τ_r he0 he1 hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.mutLoanRight rfl rfl hs
          | mutLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at hlt ⊢; omega))
          | mutLoanDeadLeft he0' he1' hd1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact ih (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at hlt ⊢; omega)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.mutLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.mutLoanRight rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | shrLoanLeft he0' _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
      | @shrLoanDeadRight _ _ _ a _ τ_r he0 he1 hd hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact SharedSubtype.shrLoanDeadRight rfl rfl hd hs
          | shrLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact SharedSubtype.shrLoanDeadRight rfl rfl (LftDead.leDead hd hle1)
                (ih hs hs1 (by simp at hlt ⊢; omega))
          | shrLoanLeft he0' he1' hs1 =>
              injection he0' with eα eσ; subst_vars
              exact ih hs hs1 (by simp at hlt ⊢; omega)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact SharedSubtype.mutLoanRight rfl rfl
                (ih ((SharedSubtype.shrLoanDeadRight rfl rfl hd hs).mono (Ctx.Le.kill_self Γ _))
                  hr (by simp at hlt ⊢; omega))
          | shrLoanDeadRight he0' he1' hd1 hr =>
              subst he0'; subst he1'
              exact SharedSubtype.shrLoanDeadRight rfl rfl hd1
                (ih (SharedSubtype.shrLoanDeadRight rfl rfl hd hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | boxBot he0' _ _ _ => nomatch he0'
          | pairBot he0' _ _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | botBot he0' _ _ => nomatch he0'
  exact key (sizeOf v₀ + sizeOf v₁ + sizeOf v₂ + 1) h₀ h₁ (Nat.lt_succ_self _)

-/

/-- Retarget the inner (ghost) type of a bottom on the right of a subtyping. The bottom's
inner type only appears in the compatibility premise of the bot rules, so it can be swapped
for any compatible type. The size premise `sizeOf a ≤ sizeOf b` makes the reflexive case
(`a = .bot b`) impossible, which is what lets the swap go through. -/
theorem Subtype.retarget {Γ : LftCtx} {a b c : Value}
    (h : Subtype Γ a (.bot b)) (hcompat : Compat a c) (hsz : sizeOf a ≤ sizeOf b) :
    Subtype Γ a (.bot c) := by
  have key : ∀ n, ∀ {Γ : LftCtx} {a b c : Value},
      Subtype Γ a (.bot b) → Compat a c → sizeOf a ≤ sizeOf b →
      sizeOf a < n → Subtype Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; omega
    | succ n ih =>
      intro Γ a b c h hcompat hsz hlt
      cases h with
      | refl heq =>
          rw [heq] at hsz
          simp only [Value.bot.sizeOf_spec] at hsz
          omega
      | bot he0 he1 hforget _ =>
          subst he0
          injection he1 with hb
          subst hb
          exact Subtype.bot rfl rfl hforget (Compat.symm hcompat)
      | mutLoanDeadLeft he0 he1 hdead hinner =>
          subst he0; subst he1
          have hc : Compat _ c := Compat_iff_shape.mpr (by
            have hs := Compat_iff_shape.mp hcompat
            simpa only [Value.shape] using hs)
          exact .mutLoanDeadLeft rfl rfl hdead
            (ih hinner hc (by simp_all; omega) (by simp_all; omega))
      | shrLoanDeadLeft he0 he1 hdead hinner =>
          subst he0; subst he1
          have hc : Compat _ c := Compat_iff_shape.mpr (by
            have hs := Compat_iff_shape.mp hcompat
            simpa only [Value.shape] using hs)
          exact .shrLoanDeadLeft rfl rfl hdead
            (ih hinner hc (by simp_all; omega) (by simp_all; omega))
      | mutBorrow _ he1 _ _ _ => simp at he1
      | shrBorrow _ he1 _ _ => simp at he1
      | mutLoan _ he1 _ _ => simp at he1
      | shrLoan _ he1 _ _ => simp at he1
      | box _ he1 _ => simp at he1
      | pair _ he1 _ _ => simp at he1
      | mutBorrowDeadRight he1 _ _ _ => simp at he1
      | shrBorrowDeadRight he1 _ _ _ => simp at he1
      | mutLoanRight _ he1 _ => simp at he1
      | shrLoanRight _ he1 _ => simp at he1
  exact key (sizeOf a + 1) h hcompat hsz (Nat.lt_succ_self _)

theorem Subtype.canonicalBot_forgettable {Γ : LftCtx} {a : Value}
    (h : Subtype Γ a (.bot a)) :
    Forgettable Γ none a := by
  have key : ∀ n, ∀ {Γ : LftCtx} {a : Value},
      Subtype Γ a (.bot a) → sizeOf a < n →
      Forgettable Γ none a := by
    intro n
    induction n with
    | zero => intro Γ a h hsize; omega
    | succ n ih =>
      intro Γ a h hsize
      cases h with
      | bot hv ht hforget hc =>
          subst hv
          exact hforget
      | mutLoanDeadLeft hv ht hdead hinner =>
          subst hv
          rw [← ht] at hinner
          have hinner' : Subtype Γ _ (.bot _) :=
            hinner.retarget BC.Compat.refl (by
              simp only [Value.mutLoan.sizeOf_spec]
              omega)
          exact .mutLoanOuter rfl
            (ih hinner' (by
              simp only [Value.mutLoan.sizeOf_spec] at hsize
              omega)) hdead
      | shrLoanDeadLeft hv ht hdead hinner =>
          subst hv
          rw [← ht] at hinner
          have hinner' : Subtype Γ _ (.bot _) :=
            hinner.retarget BC.Compat.refl (by
              simp only [Value.shrLoan.sizeOf_spec]
              omega)
          exact .shrLoanOuter rfl
            (ih hinner' (by
              simp only [Value.shrLoan.sizeOf_spec] at hsize
              omega)) hdead
      | refl he =>
          have hs := congrArg sizeOf he
          simp only [Value.bot.sizeOf_spec] at hs
          omega
      | mutBorrow _ ht _ _ _ => simp at ht
      | shrBorrow _ ht _ _ => simp at ht
      | mutLoan _ ht _ _ => simp at ht
      | shrLoan _ ht _ _ => simp at ht
      | box _ ht _ => simp at ht
      | pair _ ht _ _ => simp at ht
      | mutBorrowDeadRight ht _ _ _ => simp at ht
      | shrBorrowDeadRight ht _ _ _ => simp at ht
      | mutLoanRight _ ht _ => simp at ht
      | shrLoanRight _ ht _ => simp at ht
  exact key (sizeOf a + 1) h (Nat.lt_succ_self _)

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {a b c : Value},
      Subtype Γ a (.bot b) → Compat a c → sizeOf a ≤ sizeOf b → sizeOf a < n →
      Subtype Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ a b c h hcompat hsz hlt
      cases h with
      | refl heq => rw [heq] at hsz; simp only [Value.bot.sizeOf_spec] at hsz; omega
      | litBot he0 _ _ => subst he0; exact Subtype.litBot rfl rfl hcompat
      | mutBorrowBot he0 _ _ hs1 hs2 =>
          subst he0; exact Subtype.mutBorrowBot rfl rfl hcompat hs1 hs2
      | shrBorrowBot he0 _ _ => subst he0; exact Subtype.shrBorrowBot rfl rfl hcompat
      | boxBot he0 he1 _ hdrop =>
          subst he0
          injection he1 with e; subst e
          exact Subtype.boxBot rfl rfl hcompat hdrop
      | pairBot he0 he1 _ hdrop1 hdrop2 =>
          subst he0
          injection he1 with e; subst e
          exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
      | botBot he0 _ _ => subst he0; exact Subtype.botBot rfl rfl (Compat.bot_left hcompat)
      | @mutLoanDeadLeft _ _ _ α τ _ he0 he1 hd hs =>
          subst he0; subst he1
          have hσc : Compat τ c := Compat_iff_shape.mpr (by
            have hh := Compat_iff_shape.mp hcompat; simp only [Value.shape] at hh; exact hh)
          exact Subtype.mutLoanDeadLeft rfl rfl hd
            (ih hs hσc (by simp only [Value.mutLoan.sizeOf_spec] at hsz; omega)
              (by simp only [Value.mutLoan.sizeOf_spec] at hlt; omega))
      | @shrLoanDeadLeft _ _ _ α τ _ he0 he1 hd hs =>
          subst he0; subst he1
          have hσc : Compat τ c := Compat_iff_shape.mpr (by
            have hh := Compat_iff_shape.mp hcompat; simp only [Value.shape] at hh; exact hh)
          exact Subtype.shrLoanDeadLeft rfl rfl hd
            (ih hs hσc (by simp only [Value.shrLoan.sizeOf_spec] at hsz; omega)
              (by simp only [Value.shrLoan.sizeOf_spec] at hlt; omega))
      | mutBorrow _ he1 => exact absurd he1 (by simp)
      | shrBorrow _ he1 => exact absurd he1 (by simp)
      | mutLoan _ he1 => exact absurd he1 (by simp)
      | shrLoan _ he1 => exact absurd he1 (by simp)
      | box _ he1 => exact absurd he1 (by simp)
      | pair _ he1 => exact absurd he1 (by simp)
      | mutLoanRight _ he1 => exact absurd he1 (by simp)
      | shrLoanRight _ he1 => exact absurd he1 (by simp)
  exact key (sizeOf a + 1) h hcompat hsz (Nat.lt_succ_self _)

-/

set_option maxHeartbeats 2000000 in
/-- Subtyping is transitive. The proof simultaneously establishes that
forgettability is preserved backward through subtyping. -/
theorem Subtype.trans {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀ : Subtype Γ v₀ v₁) (h₁ : Subtype Γ v₁ v₂) : Subtype Γ v₀ v₂ := by
  have key : ∀ n,
      (∀ {Γ : LftCtx} {a b c : Value},
        Subtype Γ a b → Subtype Γ b c →
        sizeOf a + sizeOf b + sizeOf c < n → Subtype Γ a c) ∧
      (∀ {Γ : LftCtx} {α : Option Lifetime} {a b : Value},
        Subtype Γ a b → Forgettable Γ α b →
        sizeOf a + sizeOf b < n → Forgettable Γ α a) := by
    intro n
    induction n with
    | zero =>
        exact ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
    | succ n ih =>
      constructor
      · intro Γ a b c hab hbc hsize
        by_cases hmb : ∃ α τ_p τ_c,
            c = .mutBorrow α τ_p τ_c ∧
            LftDead Γ α ∧ Forgettable Γ none b ∧
            Compat b (.mutBorrow α τ_p τ_c)
        · obtain ⟨α, τ_p, τ_c, rfl, hdead, hforget, hc⟩ := hmb
          exact .mutBorrowDeadRight rfl hdead
            (ih.2 hab hforget (by simp_all; omega))
            (Compat.trans hab.toCompat hc)
        by_cases hsb : ∃ α τ,
            c = .shrBorrow α τ ∧
            LftDead Γ α ∧ Forgettable Γ none b ∧
            Compat b (.shrBorrow α τ)
        · obtain ⟨α, τ, rfl, hdead, hforget, hc⟩ := hsb
          exact .shrBorrowDeadRight rfl hdead
            (ih.2 hab hforget (by simp_all; omega))
            (Compat.trans hab.toCompat hc)
        cases hab with
        | refl he =>
            subst he
            exact hbc
        | mutLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .mutLoanDeadLeft rfl rfl hdead
              (ih.1 hinner hbc (by simp_all; omega))
        | shrLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            exact .shrLoanDeadLeft rfl rfl hdead
              (ih.1 hinner hbc (by simp_all; omega))
        | mutBorrowDeadRight hb hdead hforget hc =>
            have hbase := Subtype.mutBorrowDeadRight hb hdead hforget hc
            subst hb
            cases hbc with
            | refl he => subst he; exact hbase
            | mutBorrow hb hc' hle hp hcur =>
                injection hb
                subst_vars
                exact .mutBorrowDeadRight rfl (.leDead hdead hle)
                  hforget
                  (Compat.trans hc
                    (Subtype.mutBorrow rfl rfl hle hp hcur).toCompat)
            | bot hb hc' hforget' hcompat =>
                subst hb; subst hc'
                exact .bot rfl rfl hforget
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc' hinner hforget' =>
                subst hb; subst hc'
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc' hinner =>
                subst hb; subst hc'
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | shrBorrowDeadRight hb hdead hforget hc =>
            have hbase := Subtype.shrBorrowDeadRight hb hdead hforget hc
            subst hb
            cases hbc with
            | refl he => subst he; exact hbase
            | shrBorrow hb hc' hle hinner =>
                injection hb
                subst_vars
                exact .shrBorrowDeadRight rfl (.leDead hdead hle)
                  hforget
                  (Compat.trans hc
                    (Subtype.shrBorrow rfl rfl hle hinner).toCompat)
            | bot hb hc' hforget' hcompat =>
                subst hb; subst hc'
                exact .bot rfl rfl hforget
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc' hinner hforget' =>
                subst hb; subst hc'
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc' hinner =>
                subst hb; subst hc'
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | mutBorrow ha hb hle hp hc =>
            subst ha
            subst hb
            have hbase := Subtype.mutBorrow rfl rfl hle hp hc
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutBorrow hb hc' hle' hp' hcurrent' =>
                injection hb
                subst_vars
                exact .mutBorrow rfl rfl (LftLe.trans hle' hle)
                  (ih.1 hp' hp (by simp_all; omega))
                  (ih.1 hc hcurrent' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | shrBorrow ha hb hle hshared =>
            subst ha
            subst hb
            have hbase := Subtype.shrBorrow rfl rfl hle hshared
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | shrBorrow hb hc hle' hshared' =>
                injection hb
                subst_vars
                exact .shrBorrow rfl rfl (LftLe.trans hle' hle)
                  (SharedSubtype.trans hshared hshared')
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | mutLoan ha hb hle hinner =>
            subst ha
            subst hb
            have hbase := Subtype.mutLoan rfl rfl hle hinner
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutLoan hb hc hle' hinner' =>
                injection hb
                subst_vars
                exact .mutLoan rfl rfl (LftLe.trans hle hle')
                  (ih.1 hinner hinner' (by simp_all; omega))
            | mutLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
                  (ih.1 hinner hinner' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | shrLoan ha hb hle hinner =>
            subst ha
            subst hb
            have hbase := Subtype.shrLoan rfl rfl hle hinner
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | shrLoan hb hc hle' hinner' =>
                injection hb
                subst_vars
                exact .shrLoan rfl rfl (LftLe.trans hle hle')
                  (ih.1 hinner hinner' (by simp_all; omega))
            | shrLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
                  (ih.1 hinner hinner' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | box ha hb hinner =>
            subst ha
            subst hb
            have hbase := Subtype.box rfl rfl hinner
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | box hb hc hinner' =>
                injection hb
                subst_vars
                exact .box rfl rfl (ih.1 hinner hinner' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | pair ha hb hleft hright =>
            subst ha
            subst hb
            have hbase := Subtype.pair rfl rfl hleft hright
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | pair hb hc hleft' hright' =>
                injection hb
                subst_vars
                exact .pair rfl rfl
                  (ih.1 hleft hleft' (by simp_all; omega))
                  (ih.1 hright hright' (by simp_all; omega))
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | bot ha hb hforget hcompat =>
            subst ha
            subst hb
            have hbase := Subtype.bot rfl rfl hforget hcompat
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | bot hb hc hforget' hcompat' =>
                subst hb
                subst hc
                exact .bot rfl rfl hforget
                  (Compat.trans (Compat.bot_right hcompat') hcompat)
            | mutLoanRight hb hc hinner hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc hinner =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner (by simp_all; omega))
            | _ => simp_all
        | @mutLoanRight _ _ _ δ τ τ' ha hb hinner hforgetBase =>
            have hbase := Subtype.mutLoanRight ha hb hinner hforgetBase
            subst ha
            subst hb
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | mutLoan hb hc hle hinner' =>
                injection hb
                subst_vars
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hinner.mono (Ctx.Le.kill_le hle))
                    (hinner'.mono (Ctx.Le.kill_self Γ _))
                    (by simp_all; omega))
                  (hforgetBase.track_mono hle)
            | mutLoanDeadLeft hb hc hdead hinner' =>
                injection hb
                subst_vars
                exact ih.1
                  (hinner.mono (Ctx.Le.kill_dead hdead))
                  hinner' (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
        | @shrLoanRight _ _ _ δ τ τ' ha hb hinner =>
            have hbase := Subtype.shrLoanRight ha hb hinner
            subst ha
            subst hb
            cases hbc with
            | refl he =>
                subst he
                exact hbase
            | shrLoan hb hc _ hinner' =>
                injection hb
                subst_vars
                exact .shrLoanRight rfl rfl
                  (ih.1 hinner hinner' (by simp_all; omega))
            | shrLoanDeadLeft hb hc _ hinner' =>
                injection hb
                subst_vars
                exact ih.1 hinner hinner' (by simp_all; omega)
            | bot hb hc hforget hcompat =>
                subst hb
                subst hc
                exact .bot rfl rfl
                  (ih.2 hbase hforget (by simp_all; omega))
                  (Compat.trans hcompat (Compat.symm hbase.toCompat))
            | mutLoanRight hb hc hinner' hforget' =>
                subst hb
                subst hc
                exact .mutLoanRight rfl rfl
                  (ih.1
                    (hbase.mono (Ctx.Le.kill_self Γ _))
                    hinner' (by simp_all; omega))
                  (ih.2 hbase hforget' (by simp_all; omega))
            | shrLoanRight hb hc hinner' =>
                subst hb
                subst hc
                exact .shrLoanRight rfl rfl
                  (ih.1 hbase hinner' (by simp_all; omega))
            | _ => simp_all
      · intro Γ α a b hab hforget hsize
        cases hab with
        | refl he =>
            subst he
            exact hforget
        | mutBorrowDeadRight _ _ hsource _ =>
            exact hsource.of_none
        | shrBorrowDeadRight _ _ hsource _ =>
            exact hsource.of_none
        | @mutBorrow _ _ _ α₀ β τ_p τ'_p τ_c τ'_c ha hb hle hp hc =>
            subst ha
            subst hb
            cases hforget with
            | mutBorrow hb hpc hcurrent =>
                injection hb
                subst_vars
                have hc' := hc.mono (Ctx.Le.kill_self Γ α₀)
                have hpc' := hpc.mono (Ctx.Le.kill_le hle)
                have hp' := hp.mono (Ctx.Le.kill_self Γ α₀)
                have hcp := ih.1 (ih.1 hc' hpc' (by simp_all; omega))
                  hp' (by simp_all; omega)
                exact .mutBorrow rfl hcp
                  ((ih.2 hc hcurrent (by simp_all; omega)).track_mono hle)
            | _ => simp_all
        | shrBorrow ha hb hle hshared =>
            subst ha
            subst hb
            cases hforget with
            | shrBorrow hb =>
                injection hb
                exact .shrBorrow rfl
            | _ => simp_all
        | @mutLoan _ _ _ α₀ β τ τ' ha hb hle hinner =>
            subst ha
            subst hb
            cases hforget with
            | mutLoanOuter hb hforget hdead =>
                injection hb
                subst_vars
                exact .mutLoanOuter rfl
                  (ih.2 hinner hforget (by simp_all; omega))
                  (LftDead.leDead hdead hle)
            | mutLoanInner hb hforget =>
                injection hb
                subst_vars
                exact .mutLoanInner rfl
                  (ih.2 hinner hforget (by simp_all; omega))
            | _ => simp_all
        | shrLoan ha hb hle hinner =>
            subst ha
            subst hb
            cases hforget with
            | shrLoanOuter hb hforget hdead =>
                injection hb
                subst_vars
                exact .shrLoanOuter rfl
                  (ih.2 hinner hforget (by simp_all; omega))
                  (LftDead.leDead hdead hle)
            | shrLoanInner hb hforget =>
                injection hb
                subst_vars
                exact .shrLoanInner rfl
                  (ih.2 hinner hforget (by simp_all; omega))
            | _ => simp_all
        | box ha hb hinner =>
            subst ha
            subst hb
            cases hforget with
            | box hb hforget =>
                injection hb
                subst_vars
                exact .box rfl (ih.2 hinner hforget (by simp_all; omega))
            | _ => simp_all
        | pair ha hb hleft hright =>
            subst ha
            subst hb
            cases hforget with
            | pair hb hleft' hright' =>
                injection hb
                subst_vars
                exact .pair rfl
                  (ih.2 hleft hleft' (by simp_all; omega))
                  (ih.2 hright hright' (by simp_all; omega))
            | _ => simp_all
        | bot ha hb hforget' _ =>
            subst ha
            subst hb
            exact hforget'.of_none
        | mutLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            cases α with
            | none =>
                exact .mutLoanOuter rfl
                  (ih.2 hinner hforget (by simp_all; omega))
                  hdead
            | some δ =>
                exact .mutLoanInner rfl
                  (ih.2 hinner hforget (by simp_all; omega))
        | shrLoanDeadLeft ha hb hdead hinner =>
            subst ha
            subst hb
            cases α with
            | none =>
                exact .shrLoanOuter rfl
                  (ih.2 hinner hforget (by simp_all; omega))
                  hdead
            | some δ =>
                exact .shrLoanInner rfl
                  (ih.2 hinner hforget (by simp_all; omega))
        | mutLoanRight ha hb hinner hsource =>
            subst ha
            subst hb
            cases hforget with
            | mutLoanOuter hb hforget hdead =>
                injection hb
                subst_vars
                exact ih.2
                  (hinner.mono (Ctx.Le.kill_dead hdead))
                  hforget (by simp_all; omega)
            | mutLoanInner hb hforget =>
                injection hb
                subst_vars
                exact hsource.retrack
            | _ => simp_all
        | shrLoanRight ha hb hinner =>
            subst ha
            subst hb
            cases hforget with
            | shrLoanOuter hb hforget hdead =>
                injection hb
                subst_vars
                exact (ih.2 hinner hforget
                  (by simp_all; omega)).of_none
            | shrLoanInner hb hforget =>
                injection hb
                subst_vars
                exact ih.2
                  hinner hforget (by simp_all; omega)
            | _ => simp_all
  exact (key (sizeOf v₀ + sizeOf v₁ + sizeOf v₂ + 1)).1
    h₀ h₁ (Nat.lt_succ_self _)

theorem Subtype.forgettable_left {Γ : LftCtx}
    {track : Option Lifetime} {a b : Value}
    (h : Subtype Γ a b) (hb : Forgettable Γ track b) :
    Forgettable Γ track a := by
  have key : ∀ n, ∀ {track : Option Lifetime} {a b : Value},
      Subtype Γ a b → Forgettable Γ track b →
      sizeOf a + sizeOf b < n → Forgettable Γ track a := by
    intro n
    induction n with
    | zero => intro track a b h hb hsize; omega
    | succ n ih =>
      intro track a b h hb hsize
      cases h with
      | refl he =>
          subst he
          exact hb
      | mutBorrowDeadRight _ _ hsource _ =>
          exact hsource.of_none
      | shrBorrowDeadRight _ _ hsource _ =>
          exact hsource.of_none
      | @mutBorrow _ _ _ α₀ β τ_p τ'_p τ_c τ'_c
          ha hb' hle hp hc =>
          subst ha
          subst hb'
          cases hb with
          | mutBorrow hb' hpc hcurrent =>
              injection hb'
              subst_vars
              have hc' := hc.mono (Ctx.Le.kill_self Γ α₀)
              have hpc' := hpc.mono (Ctx.Le.kill_le hle)
              have hp' := hp.mono (Ctx.Le.kill_self Γ α₀)
              have hcp := Subtype.trans (Subtype.trans hc' hpc') hp'
              exact .mutBorrow rfl hcp
                ((ih hc hcurrent (by simp_all; omega)).track_mono hle)
          | _ => simp_all
      | shrBorrow ha hb' hle hshared =>
          subst ha
          subst hb'
          cases hb with
          | shrBorrow hb' =>
              injection hb'
              exact .shrBorrow rfl
          | _ => simp_all
      | mutLoan ha hb' hle hinner =>
          subst ha
          subst hb'
          cases hb with
          | mutLoanOuter hb' hforget hdead =>
              injection hb'
              subst_vars
              exact .mutLoanOuter rfl
                (ih hinner hforget (by simp_all; omega))
                (LftDead.leDead hdead hle)
          | mutLoanInner hb' hforget =>
              injection hb'
              subst_vars
              exact .mutLoanInner rfl
                (ih hinner hforget (by simp_all; omega))
          | _ => simp_all
      | shrLoan ha hb' hle hinner =>
          subst ha
          subst hb'
          cases hb with
          | shrLoanOuter hb' hforget hdead =>
              injection hb'
              subst_vars
              exact .shrLoanOuter rfl
                (ih hinner hforget (by simp_all; omega))
                (LftDead.leDead hdead hle)
          | shrLoanInner hb' hforget =>
              injection hb'
              subst_vars
              exact .shrLoanInner rfl
                (ih hinner hforget (by simp_all; omega))
          | _ => simp_all
      | box ha hb' hinner =>
          subst ha
          subst hb'
          cases hb with
          | box hb' hforget =>
              injection hb'
              subst_vars
              exact .box rfl (ih hinner hforget (by simp_all; omega))
          | _ => simp_all
      | pair ha hb' hleft hright =>
          subst ha
          subst hb'
          cases hb with
          | pair hb' hleft' hright' =>
              injection hb'
              subst_vars
              exact .pair rfl
                (ih hleft hleft' (by simp_all; omega))
                (ih hright hright' (by simp_all; omega))
          | _ => simp_all
      | bot ha hb' hforget' _ =>
          subst ha
          subst hb'
          exact hforget'.of_none
      | mutLoanDeadLeft ha hb' hdead hinner =>
          subst ha
          subst hb'
          cases track with
          | none =>
              exact .mutLoanOuter rfl
                (ih hinner hb (by simp_all; omega)) hdead
          | some δ =>
              exact .mutLoanInner rfl
                (ih hinner hb (by simp_all; omega))
      | shrLoanDeadLeft ha hb' hdead hinner =>
          subst ha
          subst hb'
          cases track with
          | none =>
              exact .shrLoanOuter rfl
                (ih hinner hb (by simp_all; omega)) hdead
          | some δ =>
              exact .shrLoanInner rfl
                (ih hinner hb (by simp_all; omega))
      | mutLoanRight ha hb' hinner hsource =>
          subst ha
          subst hb'
          cases hb with
          | mutLoanOuter hb' hforget hdead =>
              injection hb'
              subst_vars
              exact ih
                (hinner.mono (Ctx.Le.kill_dead hdead))
                hforget (by simp_all; omega)
          | mutLoanInner hb' hforget =>
              injection hb'
              subst_vars
              exact hsource.retrack
          | _ => simp_all
      | shrLoanRight ha hb' hinner =>
          subst ha
          subst hb'
          cases hb with
          | shrLoanOuter hb' hforget _ =>
              injection hb'
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
          | shrLoanInner hb' hforget =>
              injection hb'
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
          | _ => simp_all
  exact key (sizeOf a + sizeOf b + 1) h hb (Nat.lt_succ_self _)

/-
  suffices key : ∀ m : Nat,
      (∀ {Γ : LftCtx} {a b c : Value}, Subtype Γ a b → Subtype Γ b c →
        sizeOf b < m → Subtype Γ a c) ∧
      (∀ {Γ : LftCtx} {a b : Value}, Subtype Γ a b → Subtype Γ b (.bot b) →
        sizeOf b < m → Subtype Γ a (.bot a)) by
    exact (key (sizeOf v₁ + 1)).1 h₀ h₁ (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero =>
      exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
             fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ihm =>
    suffices key2 : ∀ k : Nat,
        (∀ {Γ : LftCtx} {a b c : Value}, Subtype Γ a b → Subtype Γ b c →
          sizeOf b < m + 1 → sizeOf a + sizeOf c < k → Subtype Γ a c) ∧
        (∀ {Γ : LftCtx} {a b : Value}, Subtype Γ a b → Subtype Γ b (.bot b) →
          sizeOf b < m + 1 → sizeOf a + sizeOf (Value.bot b) < k → Subtype Γ a (.bot a)) by
      exact ⟨fun {Γ a b c} h0 h1 hb => (key2 (sizeOf a + sizeOf c + 1)).1 h0 h1 hb (Nat.lt_succ_self _),
             fun {Γ a b} h0 h1 hb => (key2 (sizeOf a + sizeOf (Value.bot b) + 1)).2 h0 h1 hb (Nat.lt_succ_self _)⟩
    intro k
    induction k with
    | zero =>
        exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _),
               fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ihk =>
      have iht : ∀ {Δ : LftCtx} {a b c : Value}, Subtype Δ a b → Subtype Δ b c →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf c < k)) → Subtype Δ a c := by
        intro Δ a b c h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.1 h0 h1 h
        · exact ihk.1 h0 h1 hb hs
      have ihf : ∀ {Δ : LftCtx} {a b : Value}, Subtype Δ a b → Subtype Δ b (.bot b) →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf (Value.bot b) < k)) →
          Subtype Δ a (.bot a) := by
        intro Δ a b h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.2 h0 h1 h
        · exact ihk.2 h0 h1 hb hs
      refine ⟨?_, ?_⟩
      · -- transitivity
        intro Γ a b c h₀ h₁ hbm hsz
        cases h₀ with
        | refl heq => subst heq; exact h₁
        | botBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.botBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.botBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.botBot rfl rfl hcompat) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.botBot rfl rfl (Compat.trans hcompat hc1)
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | mutLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.mutLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | shrLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.shrLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | @mutBorrow _ _ _ a b _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrow rfl rfl hle hp hc
            | mutBorrow he0' he1' hle1 hp1 hc1 =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrow rfl rfl (LftLe.trans hle1 hle)
                  (iht hp1 hp (by simp at *; omega)) (iht hc hc1 (by simp at *; omega))
            | mutBorrowBot he0' he1' hcompat1 hpc1 hbot1 =>
                injection he0' with eβ ep ec; subst_vars
                refine Subtype.mutBorrowBot rfl rfl
                  (Compat.trans (Subtype.mutBorrow rfl rfl hle hp hc).toCompat hcompat1)
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpc1.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbot1.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrow rfl rfl hle hp hc).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrow rfl rfl hle hp hc) hr (by simp at *; omega))
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrBorrow _ _ _ a b _ _ he0 he1 hle hss =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrow rfl rfl hle hss
            | shrBorrow he0' he1' hle1 hss1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrow rfl rfl (LftLe.trans hle1 hle) (SharedSubtype.trans hss hss1)
            | shrBorrowBot he0' he1' hcompat1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrowBot rfl rfl
                  (Compat.trans (Subtype.shrBorrow rfl rfl hle hss).toCompat hcompat1)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrow rfl rfl hle hss).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrow rfl rfl hle hss) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @mutLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoan rfl rfl hle hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoan rfl rfl (LftLe.trans hle hle1)
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoan rfl rfl hle hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoan rfl rfl (LftLe.trans hle hle1)
                  (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @box _ _ _ a b he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.box rfl rfl hs
            | box he0' he1' hs1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.box rfl rfl (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.box rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.box rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' he1' hcompat1 hdrop1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl
                  (Compat.trans (Subtype.box rfl rfl hs).toCompat hcompat1)
                  (ihf hs hdrop1 (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @pair _ _ _ a b _ _ he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pair rfl rfl hs1 hs2
            | pair he0' he1' k1 k2 =>
                injection he0' with ea eb; subst_vars
                exact Subtype.pair rfl rfl (iht hs1 k1 (by simp at *; omega))
                  (iht hs2 k2 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pair rfl rfl hs1 hs2).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pair rfl rfl hs1 hs2) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' hcompat1 hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl
                  (Compat.trans (Subtype.pair rfl rfl hs1 hs2).toCompat hcompat1)
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | boxBot he0 he1 hcompat hdrop =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.boxBot rfl rfl hcompat hdrop
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.boxBot rfl rfl hcompat hdrop).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.boxBot rfl rfl hcompat hdrop) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.boxBot rfl rfl (Compat.trans hcompat hc1) hdrop
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | pairBot he0 he1 hcompat hdrop1 hdrop2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.pairBot rfl rfl (Compat.trans hcompat hc1) hdrop1 hdrop2
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | litBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.litBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.litBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.litBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.litBot rfl rfl (Compat.trans hcompat hc1)
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrowBot rfl rfl hcompat hpc hbot
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrowBot rfl rfl hcompat hpc hbot).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrowBot rfl rfl hcompat hpc hbot) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.mutBorrowBot rfl rfl (Compat.trans hcompat hc1) hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrowBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrowBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.shrBorrowBot rfl rfl (Compat.trans hcompat hc1)
        | @mutLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoanRight rfl rfl hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanRight rfl rfl
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoanRight rfl rfl hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanRight rfl rfl (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht hs hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
      · -- forgettability monotonicity
        intro Γ a b hab hb hbm hsz
        cases hab with
        | refl heq => subst heq; exact hb
        | botBot he0 he1 hcompat => subst he0; exact Subtype.botBot rfl rfl (Compat_iff_shape.mpr (by simp [Value.shape]))
        | @mutLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.mutLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
        | @shrLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.shrLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
        | @mutBorrow _ _ _ α β _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow _ he1' _ _ _ => exact absurd he1' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' he1' hcompatB hpcB hbotB =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrowBot rfl rfl Compat.refl
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpcB.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbotB.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrBorrow _ _ _ α β _ _ he0 he1 hle hss =>
            subst he0; subst he1
            exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | @mutLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                have h2 := ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                have h2 := ihf hs h1 (by simp at *; omega)
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | litBot he0 he1 hcompat =>
            subst he0; exact Subtype.litBot rfl rfl Compat.refl
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; exact Subtype.mutBorrowBot rfl rfl Compat.refl hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | boxBot he0 he1 _ hdrop =>
            subst he0; subst he1
            exact Subtype.boxBot rfl rfl Compat.refl hdrop
        | pairBot he0 he1 _ hdrop1 hdrop2 =>
            subst he0; subst he1
            exact Subtype.pairBot rfl rfl Compat.refl hdrop1 hdrop2
        | @box _ _ _ σ σ' he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box _ he1' _ => exact absurd he1' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' he1' _ hdrop =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl Compat.refl
                  (ihf hs hdrop (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @pair _ _ _ σ₁ σ₂ σ₁' σ₂' he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair _ he1' _ _ => exact absurd he1' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' _ hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl Compat.refl
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @mutLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                exact ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                exact ihf hs h1 (by simp at *; omega)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)

-/

private theorem toPartialBoth : ∀ n,
    (∀ {Γ : LftCtx} {τ τ' : Value}, Subtype Γ τ τ' →
      2 * (sizeOf τ + sizeOf τ') + 1 < n → PartialSubtype Γ τ τ') ∧
    (∀ {Γ : LftCtx} {track : Option Lifetime} {τ : Value},
      Forgettable Γ track τ → 2 * sizeOf τ < n →
      PartialForgettable Γ track τ) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ hlt => by omega, fun _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ τ τ' h hlt
        cases h with
        | refl he => exact .refl he
        | mutBorrow he₀ he₁ hle hp hc =>
            exact .mutBorrow he₀ he₁ hle (BC.Compat.symm hp.toCompat)
              (ih.1 hc (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hs => exact .shrBorrow he₀ he₁ hle hs
        | mutLoan he₀ he₁ hle hi =>
            exact .mutLoan he₀ he₁ hle
              (ih.1 (hi.mono (Ctx.Le.kill_self Γ _))
                (by simp_all; omega))
        | shrLoan he₀ he₁ hle hi =>
            exact .shrLoan he₀ he₁ hle (ih.1 hi (by simp_all; omega))
        | box he₀ he₁ hi => exact .box he₀ he₁ (ih.1 hi (by simp_all; omega))
        | pair he₀ he₁ h₀ h₁ =>
            exact .pair he₀ he₁ (ih.1 h₀ (by simp_all; omega))
              (ih.1 h₁ (by simp_all; omega))
        | bot he₀ he₁ _ hc => exact .bot he₀ he₁ hc
        | mutBorrowDeadRight he₁ hd _ hc => exact .mutBorrowDeadRight he₁ hd hc
        | shrBorrowDeadRight he₁ hd _ hc => exact .shrBorrowDeadRight he₁ hd hc
        | mutLoanDeadLeft he₀ he₁ hd hi =>
            exact .mutLoanDeadLeft he₀ he₁ hd (ih.1 hi (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hd hi =>
            exact .shrLoanDeadLeft he₀ he₁ hd (ih.1 hi (by simp_all; omega))
        | mutLoanRight he₀ he₁ hi hforget =>
            exact .mutLoanRight he₀ he₁
              (ih.1 hi (by simp_all; omega))
              (ih.2 hforget (by simp_all; omega))
        | shrLoanRight he₀ he₁ hi =>
            exact .shrLoanRight he₀ he₁ (ih.1 hi (by simp_all; omega))
      · intro Γ track τ h hlt
        cases h with
        | box he hi => exact .box he (ih.2 hi (by simp_all; omega))
        | pair he h₀ h₁ =>
            exact .pair he (ih.2 h₀ (by simp_all; omega))
              (ih.2 h₁ (by simp_all; omega))
        | lit he => exact .lit he
        | mutBorrow he hs hi =>
            exact .mutBorrow he (ih.1 hs (by simp_all; omega))
              (ih.2 hi (by simp_all; omega))
        | shrBorrow he => exact .shrBorrow he
        | mutLoanOuter he hi hd =>
            exact .mutLoanOuter he (ih.2 hi (by simp_all; omega)) hd
        | mutLoanInner he hi =>
            exact .mutLoanInner he
              (ih.2 (hi.mono (Ctx.Le.kill_self Γ _))
                (by simp_all; omega))
        | shrLoanOuter he hi hd =>
            exact .shrLoanOuter he (ih.2 hi (by simp_all; omega)) hd
        | shrLoanInner he hi =>
            exact .shrLoanInner he (ih.2 hi (by simp_all; omega))
        | bot he => exact .bot he
/-
  intro n
  induction n with
  | zero => exact ⟨fun _ hlt => by omega, fun _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ τ τ' h hlt
        cases h with
        | refl he => exact .refl he
        | mutBorrow he₀ he₁ hle hp hc =>
            exact .mutBorrow he₀ he₁ hle (BC.Compat.symm hp.toCompat)
              (ih.1 hc (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hs => exact .shrBorrow he₀ he₁ hle hs
        | mutLoan he₀ he₁ hle hi =>
            exact .mutLoan he₀ he₁ hle (ih.1 hi (by simp_all; omega))
        | shrLoan he₀ he₁ hle hi =>
            exact .shrLoan he₀ he₁ hle (ih.1 hi (by simp_all; omega))
        | box he₀ he₁ hi => exact .box he₀ he₁ (ih.1 hi (by simp_all; omega))
        | pair he₀ he₁ h₀ h₁ =>
            exact .pair he₀ he₁ (ih.1 h₀ (by simp_all; omega))
              (ih.1 h₁ (by simp_all; omega))
        | bot he₀ he₁ _ hc => exact .bot he₀ he₁ hc
        | mutBorrowDeadRight he₁ hd _ hc => exact .mutBorrowDeadRight he₁ hd hc
        | shrBorrowDeadRight he₁ hd _ hc => exact .shrBorrowDeadRight he₁ hd hc
        | mutLoanDeadLeft he₀ he₁ hd hi =>
            exact .mutLoanDeadLeft he₀ he₁ hd (ih.1 hi (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hd hi =>
            exact .shrLoanDeadLeft he₀ he₁ hd (ih.1 hi (by simp_all; omega))
        | mutLoanRight he₀ he₁ hi =>
            exact .mutLoanRight he₀ he₁ (ih.1 hi (by simp_all; omega))
        | shrLoanRight he₀ he₁ hi =>
            exact .shrLoanRight he₀ he₁ (ih.1 hi (by simp_all; omega))
      · intro Γ track τ h hlt
        cases h with
        | box he hi => exact .box he (ih.2 hi (by simp_all; omega))
        | pair he h₀ h₁ =>
            exact .pair he (ih.2 h₀ (by simp_all; omega))
              (ih.2 h₁ (by simp_all; omega))
        | lit he => exact .lit he
        | mutBorrow he hs hi =>
            exact .mutBorrow he (ih.1 hs (by simp_all; omega))
              (ih.2 hi (by simp_all; omega))
        | shrBorrow he => exact .shrBorrow he
        | mutLoanOuter he hi hd =>
            exact .mutLoanOuter he (ih.2 hi (by simp_all; omega)) hd
        | mutLoanInner he hi => exact .mutLoanInner he (ih.2 hi (by simp_all; omega))
        | shrLoanOuter he hi hd =>
            exact .shrLoanOuter he (ih.2 hi (by simp_all; omega)) hd
        | shrLoanInner he hi => exact .shrLoanInner he (ih.2 hi (by simp_all; omega))
        | bot he => exact .bot he
-/

theorem Subtype.toPartial {Γ : LftCtx} {τ τ' : Value}
    (h : Subtype Γ τ τ') : PartialSubtype Γ τ τ' :=
  (toPartialBoth (2 * (sizeOf τ + sizeOf τ') + 2)).1 h (by omega)

theorem Forgettable.toPartial {Γ : LftCtx}
    {track : Option Lifetime} {τ : Value}
    (h : Forgettable Γ track τ) : PartialForgettable Γ track τ :=
  (toPartialBoth (2 * sizeOf τ + 1)).2 h (by omega)

private theorem partialMonoBoth : ∀ n,
    (∀ {Γ Δ : LftCtx} {τ τ' : Value},
      Ctx.Le Γ Δ → PartialSubtype Γ τ τ' →
      2 * (sizeOf τ + sizeOf τ') + 1 < n →
      PartialSubtype Δ τ τ') ∧
    (∀ {Γ Δ : LftCtx} {track : Option Lifetime} {τ : Value},
      Ctx.Le Γ Δ → PartialForgettable Γ track τ →
      2 * sizeOf τ < n → PartialForgettable Δ track τ) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ hlt => by omega, fun _ _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ Δ τ τ' hΓΔ h hlt
        cases h with
        | refl he => exact .refl he
        | mutBorrow he₀ he₁ hle hc hcur =>
            exact .mutBorrow he₀ he₁ (hΓΔ.lftLe hle) hc
              (ih.1 hΓΔ hcur (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hs =>
            exact .shrBorrow he₀ he₁ (hΓΔ.lftLe hle) (hs.mono hΓΔ)
        | mutLoan he₀ he₁ hle hi =>
            exact .mutLoan he₀ he₁ (hΓΔ.lftLe hle)
              (ih.1 (hΓΔ.kill _) hi (by simp_all; omega))
        | shrLoan he₀ he₁ hle hi =>
            exact .shrLoan he₀ he₁ (hΓΔ.lftLe hle)
              (ih.1 hΓΔ hi (by simp_all; omega))
        | box he₀ he₁ hi =>
            exact .box he₀ he₁ (ih.1 hΓΔ hi (by simp_all; omega))
        | pair he₀ he₁ h₀ h₁ =>
            exact .pair he₀ he₁
              (ih.1 hΓΔ h₀ (by simp_all; omega))
              (ih.1 hΓΔ h₁ (by simp_all; omega))
        | bot he₀ he₁ hc => exact .bot he₀ he₁ hc
        | mutBorrowDeadRight he₁ hd hc =>
            exact .mutBorrowDeadRight he₁ (hΓΔ.lftDead hd) hc
        | shrBorrowDeadRight he₁ hd hc =>
            exact .shrBorrowDeadRight he₁ (hΓΔ.lftDead hd) hc
        | mutLoanDeadLeft he₀ he₁ hd hi =>
            exact .mutLoanDeadLeft he₀ he₁ (hΓΔ.lftDead hd)
              (ih.1 hΓΔ hi (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hd hi =>
            exact .shrLoanDeadLeft he₀ he₁ (hΓΔ.lftDead hd)
              (ih.1 hΓΔ hi (by simp_all; omega))
        | mutLoanRight he₀ he₁ hi hforget =>
            exact .mutLoanRight he₀ he₁
              (ih.1 (hΓΔ.kill _) hi (by simp_all; omega))
              (ih.2 hΓΔ hforget (by simp_all; omega))
        | shrLoanRight he₀ he₁ hi =>
            exact .shrLoanRight he₀ he₁ (ih.1 hΓΔ hi (by simp_all; omega))
      · intro Γ Δ track τ hΓΔ h hlt
        cases h with
        | box he hi => exact .box he (ih.2 hΓΔ hi (by simp_all; omega))
        | pair he h₀ h₁ =>
            exact .pair he
              (ih.2 hΓΔ h₀ (by simp_all; omega))
              (ih.2 hΓΔ h₁ (by simp_all; omega))
        | lit he => exact .lit he
        | mutBorrow he hs hi =>
            exact .mutBorrow he
              (ih.1 (hΓΔ.kill _) hs (by simp_all; omega))
              (ih.2 hΓΔ hi (by simp_all; omega))
        | shrBorrow he => exact .shrBorrow he
        | mutLoanOuter he hi hd =>
            exact .mutLoanOuter he (ih.2 hΓΔ hi (by simp_all; omega))
              (hΓΔ.lftDead hd)
        | mutLoanInner he hi =>
            exact .mutLoanInner he
              (ih.2 (hΓΔ.kill _) hi (by simp_all; omega))
        | shrLoanOuter he hi hd =>
            exact .shrLoanOuter he (ih.2 hΓΔ hi (by simp_all; omega))
              (hΓΔ.lftDead hd)
        | shrLoanInner he hi =>
            exact .shrLoanInner he (ih.2 hΓΔ hi (by simp_all; omega))
        | bot he => exact .bot he
/-
  intro n
  induction n with
  | zero => exact ⟨fun _ _ hlt => by omega, fun _ _ hlt => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ Δ τ τ' hΓΔ h hlt
        cases h with
        | refl he => exact .refl he
        | mutBorrow he₀ he₁ hle hc hcur =>
            exact .mutBorrow he₀ he₁ (hΓΔ.lftLe hle) hc
              (ih.1 hΓΔ hcur (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hs =>
            exact .shrBorrow he₀ he₁ (hΓΔ.lftLe hle) (hs.mono hΓΔ)
        | mutLoan he₀ he₁ hle hi =>
            exact .mutLoan he₀ he₁ (hΓΔ.lftLe hle)
              (ih.1 hΓΔ hi (by simp_all; omega))
        | shrLoan he₀ he₁ hle hi =>
            exact .shrLoan he₀ he₁ (hΓΔ.lftLe hle)
              (ih.1 hΓΔ hi (by simp_all; omega))
        | box he₀ he₁ hi => exact .box he₀ he₁ (ih.1 hΓΔ hi (by simp_all; omega))
        | pair he₀ he₁ h₀ h₁ =>
            exact .pair he₀ he₁
              (ih.1 hΓΔ h₀ (by simp_all; omega))
              (ih.1 hΓΔ h₁ (by simp_all; omega))
        | bot he₀ he₁ hc => exact .bot he₀ he₁ hc
        | mutBorrowDeadRight he₁ hd hc =>
            exact .mutBorrowDeadRight he₁ (hΓΔ.lftDead hd) hc
        | shrBorrowDeadRight he₁ hd hc =>
            exact .shrBorrowDeadRight he₁ (hΓΔ.lftDead hd) hc
        | mutLoanDeadLeft he₀ he₁ hd hi =>
            exact .mutLoanDeadLeft he₀ he₁ (hΓΔ.lftDead hd)
              (ih.1 hΓΔ hi (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hd hi =>
            exact .shrLoanDeadLeft he₀ he₁ (hΓΔ.lftDead hd)
              (ih.1 hΓΔ hi (by simp_all; omega))
        | mutLoanRight he₀ he₁ hi =>
            exact .mutLoanRight he₀ he₁ (ih.1 hΓΔ hi (by simp_all; omega))
        | shrLoanRight he₀ he₁ hi =>
            exact .shrLoanRight he₀ he₁ (ih.1 hΓΔ hi (by simp_all; omega))
      · intro Γ Δ track τ hΓΔ h hlt
        cases h with
        | box he hi => exact .box he (ih.2 hΓΔ hi (by simp_all; omega))
        | pair he h₀ h₁ =>
            exact .pair he
              (ih.2 hΓΔ h₀ (by simp_all; omega))
              (ih.2 hΓΔ h₁ (by simp_all; omega))
        | lit he => exact .lit he
        | mutBorrow he hs hi =>
            exact .mutBorrow he
              (ih.1 (hΓΔ.kill _) hs (by simp_all; omega))
              (ih.2 hΓΔ hi (by simp_all; omega))
        | shrBorrow he => exact .shrBorrow he
        | mutLoanOuter he hi hd =>
            exact .mutLoanOuter he (ih.2 hΓΔ hi (by simp_all; omega))
              (hΓΔ.lftDead hd)
        | mutLoanInner he hi =>
            exact .mutLoanInner he (ih.2 hΓΔ hi (by simp_all; omega))
        | shrLoanOuter he hi hd =>
            exact .shrLoanOuter he (ih.2 hΓΔ hi (by simp_all; omega))
              (hΓΔ.lftDead hd)
        | shrLoanInner he hi =>
            exact .shrLoanInner he (ih.2 hΓΔ hi (by simp_all; omega))
        | bot he => exact .bot he
-/

theorem PartialSubtype.mono {Γ Δ : LftCtx} {τ τ' : Value}
    (hΓΔ : Ctx.Le Γ Δ) (h : PartialSubtype Γ τ τ') :
    PartialSubtype Δ τ τ' :=
  (partialMonoBoth (2 * (sizeOf τ + sizeOf τ') + 2)).1 hΓΔ h (by omega)

theorem PartialForgettable.mono {Γ Δ : LftCtx}
    {track : Option Lifetime} {τ : Value}
    (hΓΔ : Ctx.Le Γ Δ) (h : PartialForgettable Γ track τ) :
    PartialForgettable Δ track τ :=
  (partialMonoBoth (2 * sizeOf τ + 1)).2 hΓΔ h (by omega)

theorem PartialForgettable.of_none
    {Γ : LftCtx} {track : Option Lifetime} {τ : Value}
    (h : PartialForgettable Γ none τ) :
    PartialForgettable Γ track τ := by
  cases track with
  | none => exact h
  | some α =>
    have key : ∀ n, ∀ {Γ : LftCtx} {τ : Value},
        PartialForgettable Γ none τ →
        sizeOf τ < n →
        PartialForgettable Γ (some α) τ := by
      intro n
      induction n with
      | zero => intro Γ τ h hsize; omega
      | succ n ih =>
        intro Γ τ h hsize
        cases h with
        | box hτ hinner =>
            subst hτ
            exact .box rfl (ih hinner (by simp_all; omega))
        | pair hτ h₀ h₁ =>
            subst hτ
            exact .pair rfl
              (ih h₀ (by simp_all; omega))
              (ih h₁ (by simp_all; omega))
        | lit hτ => exact .lit hτ
        | mutBorrow hτ hcur hinner =>
            exact .mutBorrow hτ hcur hinner
        | shrBorrow hτ => exact .shrBorrow hτ
        | mutLoanOuter hτ hinner hdead =>
            subst hτ
            exact .mutLoanInner rfl
              (ih (hinner.mono (Ctx.Le.kill_self Γ _))
                (by simp_all; omega))
        | shrLoanOuter hτ hinner hdead =>
            subst hτ
            exact .shrLoanInner rfl
              (ih hinner (by simp_all; omega))
        | bot hτ => exact .bot hτ
    exact key (sizeOf τ + 1) h (Nat.lt_succ_self _)

theorem PartialForgettable.track_mono
    {Γ : LftCtx} {α β : Lifetime} {τ : Value}
    (hle : LftLe Γ β α)
    (h : PartialForgettable Γ (some β) τ) :
    PartialForgettable Γ (some α) τ := by
  have key : ∀ n, ∀ {Γ : LftCtx} {α β : Lifetime} {τ : Value},
      LftLe Γ β α →
      PartialForgettable Γ (some β) τ →
      sizeOf τ < n →
      PartialForgettable Γ (some α) τ := by
    intro n
    induction n with
    | zero => intro Γ α β τ hle h hsize; omega
    | succ n ih =>
      intro Γ α β τ hle h hsize
      cases h with
      | box hτ hinner =>
          subst hτ
          exact .box rfl (ih hle hinner (by simp_all; omega))
      | pair hτ h₀ h₁ =>
          subst hτ
          exact .pair rfl
            (ih hle h₀ (by simp_all; omega))
            (ih hle h₁ (by simp_all; omega))
      | lit hτ => exact .lit hτ
      | mutBorrow hτ hcur hinner =>
          exact .mutBorrow hτ hcur hinner
      | shrBorrow hτ => exact .shrBorrow hτ
      | mutLoanInner hτ hinner =>
          subst hτ
          exact .mutLoanInner rfl
            (ih (hle.kill_mono _) hinner (by simp_all; omega))
      | shrLoanInner hτ hinner =>
          subst hτ
          exact .shrLoanInner rfl
            (ih hle hinner (by simp_all; omega))
      | bot hτ => exact .bot hτ
  exact key (sizeOf τ + 1) hle h (Nat.lt_succ_self _)

/-
theorem Subtype.partialForgettable_left
    {Γ : LftCtx} {track : Option Lifetime} {τ τ' : Value}
    (hsub : Subtype Γ τ τ')
    (hforget : PartialForgettable Γ track τ') :
    PartialForgettable Γ track τ := by
  have key : ∀ n, ∀ {track : Option Lifetime} {τ τ' : Value},
      Subtype Γ τ τ' →
      PartialForgettable Γ track τ' →
      sizeOf τ + sizeOf τ' < n →
      PartialForgettable Γ track τ := by
    intro n
    induction n with
    | zero => intro track τ τ' hsub hforget hsize; omega
    | succ n ih =>
      intro track τ τ' hsub hforget hsize
      cases hsub with
      | refl he =>
          subst he
          exact hforget
      | mutBorrowDeadRight hτ hdead hsource hcompat =>
          exact hsource.toPartial.of_none
      | shrBorrowDeadRight hτ hdead hsource hcompat =>
          exact hsource.toPartial.of_none
      | @mutBorrow _ _ _ α β τ_p τ'_p τ_c τ'_c
          hτ hτ' hle hp hcur =>
          subst hτ
          subst hτ'
          cases hforget with
          | mutBorrow hτ hcurrent hinner =>
              injection hτ
              subst_vars
              have hcur' := hcur.mono (Ctx.Le.kill_self Γ α)
              have hcurrent' := hcurrent.mono (Ctx.Le.kill_le hle)
              have hp' := hp.toPartial.mono (Ctx.Le.kill_self Γ α)
              exact .mutBorrow rfl
                (PartialSubtype.trans
                  (PartialSubtype.trans hcur' hcurrent') hp')
                ((ih hcur hinner (by simp_all; omega)).track_mono hle)
          | _ => simp_all
      | shrBorrow hτ hτ' hle hshared =>
          subst hτ
          subst hτ'
          cases hforget with
          | shrBorrow hτ =>
              injection hτ
              exact .shrBorrow rfl
          | _ => simp_all
      | mutLoan hτ hτ' hle hinner =>
          subst hτ
          subst hτ'
          cases hforget with
          | mutLoanOuter hτ hforget hdead =>
              injection hτ
              subst_vars
              exact .mutLoanOuter rfl
                (ih hinner hforget (by simp_all; omega))
                (LftDead.leDead hdead hle)
          | mutLoanInner hτ hforget =>
              injection hτ
              subst_vars
              exact .mutLoanInner rfl
                (ih hinner hforget (by simp_all; omega))
          | _ => simp_all
      | shrLoan hτ hτ' hle hinner =>
          subst hτ
          subst hτ'
          cases hforget with
          | shrLoanOuter hτ hforget hdead =>
              injection hτ
              subst_vars
              exact .shrLoanOuter rfl
                (ih hinner hforget (by simp_all; omega))
                (LftDead.leDead hdead hle)
          | shrLoanInner hτ hforget =>
              injection hτ
              subst_vars
              exact .shrLoanInner rfl
                (ih hinner hforget (by simp_all; omega))
          | _ => simp_all
      | box hτ hτ' hinner =>
          subst hτ
          subst hτ'
          cases hforget with
          | box hτ hforget =>
              injection hτ
              subst_vars
              exact .box rfl (ih hinner hforget (by simp_all; omega))
          | _ => simp_all
      | pair hτ hτ' h₀ h₁ =>
          subst hτ
          subst hτ'
          cases hforget with
          | pair hτ hforget₀ hforget₁ =>
              injection hτ
              subst_vars
              exact .pair rfl
                (ih h₀ hforget₀ (by simp_all; omega))
                (ih h₁ hforget₁ (by simp_all; omega))
          | _ => simp_all
      | bot hτ hτ' hsource hcompat =>
          subst hτ
          subst hτ'
          exact hsource.toPartial.of_none
      | mutLoanDeadLeft hτ hτ' hdead hinner =>
          subst hτ
          subst hτ'
          cases track with
          | none =>
              exact .mutLoanOuter rfl
                (ih hinner hforget (by simp_all; omega)) hdead
          | some α =>
              exact .mutLoanInner rfl
                (ih hinner hforget (by simp_all; omega))
      | shrLoanDeadLeft hτ hτ' hdead hinner =>
          subst hτ
          subst hτ'
          cases track with
          | none =>
              exact .shrLoanOuter rfl
                (ih hinner hforget (by simp_all; omega)) hdead
          | some α =>
              exact .shrLoanInner rfl
                (ih hinner hforget (by simp_all; omega))
      | mutLoanRight hτ hτ' hinner =>
          subst hτ
          subst hτ'
          cases hforget with
          | mutLoanOuter hτ hforget hdead =>
              injection hτ
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
          | mutLoanInner hτ hforget =>
              injection hτ
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
          | _ => simp_all
      | shrLoanRight hτ hτ' hinner =>
          subst hτ
          subst hτ'
          cases hforget with
          | shrLoanOuter hτ hforget hdead =>
              injection hτ
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
          | shrLoanInner hτ hforget =>
              injection hτ
              subst_vars
              exact ih hinner hforget (by simp_all; omega)
          | _ => simp_all
  exact key (sizeOf τ + sizeOf τ' + 1)
    hsub hforget (Nat.lt_succ_self _)
-/

theorem PartialSubtype.toCompat {Γ : LftCtx} {τ τ' : Value}
    (h : PartialSubtype Γ τ τ') : Compat τ τ' := by
  have key : ∀ n, ∀ {Γ : LftCtx} {τ τ' : Value},
      sizeOf τ + sizeOf τ' < n →
      PartialSubtype Γ τ τ' →
      Compat τ τ' := by
    intro n
    induction n with
    | zero =>
        intro Γ τ τ' hsize h
        omega
    | succ n ih =>
        intro Γ τ τ' hsize h
        cases h with
        | refl he =>
            subst he
            exact .refl
        | mutBorrow he he' hle hp hinner =>
            subst he
            subst he'
            exact .mutBorrow rfl rfl
              (ih (by simp_all; omega) hinner)
        | shrBorrow he he' hle hinner =>
            subst he
            subst he'
            exact .shrBorrow rfl rfl hinner.toCompat
        | mutLoan he he' hle hinner =>
            subst he
            subst he'
            exact Compat.trans
              (.mutLoan rfl (ih (by simp_all; omega) hinner))
              (Compat.symm (.mutLoan rfl .refl))
        | shrLoan he he' hle hinner =>
            subst he
            subst he'
            exact Compat.trans
              (.shrLoan rfl (ih (by simp_all; omega) hinner))
              (Compat.symm (.shrLoan rfl .refl))
        | box he he' hinner =>
            subst he
            subst he'
            exact .box rfl rfl (ih (by simp_all; omega) hinner)
        | pair he he' h₀ h₁ =>
            subst he
            subst he'
            exact .pair rfl rfl
              (ih (by simp_all; omega) h₀)
              (ih (by simp_all; omega) h₁)
        | bot he he' hc =>
            subst he
            subst he'
            exact Compat.symm (.bot rfl hc)
        | mutBorrowDeadRight he' hdead hc =>
            subst he'
            exact hc
        | shrBorrowDeadRight he' hdead hc =>
            subst he'
            exact hc
        | mutLoanDeadLeft he he' hdead hinner =>
            subst he
            subst he'
            exact .mutLoan rfl (ih (by simp_all; omega) hinner)
        | shrLoanDeadLeft he he' hdead hinner =>
            subst he
            subst he'
            exact .shrLoan rfl (ih (by simp_all; omega) hinner)
        | mutLoanRight he he' hinner =>
            subst he
            subst he'
            exact Compat.symm (.mutLoan rfl
              (Compat.symm (ih (by simp_all; omega) hinner)))
        | shrLoanRight he he' hinner =>
            subst he
            subst he'
            exact Compat.symm (.shrLoan rfl
              (Compat.symm (ih (by simp_all; omega) hinner)))
  exact key (sizeOf τ + sizeOf τ' + 1) (by omega) h

set_option maxHeartbeats 2000000 in
theorem PartialSubtype.trans {Γ : LftCtx} {τ₀ τ₁ τ₂ : Value}
    (h₀ : PartialSubtype Γ τ₀ τ₁)
    (h₁ : PartialSubtype Γ τ₁ τ₂) :
    PartialSubtype Γ τ₀ τ₂ := by
  -- SEMANTIC BLOCKER: the partial mutable-loan rules have the same
  -- killed-context non-transitivity as canonical subtyping.
  sorry
/-
  have key : ∀ n, ∀ {Γ : LftCtx} {a b c : Value},
      PartialSubtype Γ a b →
      PartialSubtype Γ b c →
      sizeOf a + sizeOf b + sizeOf c < n →
      PartialSubtype Γ a c := by
    intro n
    induction n with
    | zero =>
        intro Γ a b c hab hbc hsize
        omega
    | succ n ih =>
        intro Γ a b c hab hbc hsize
        cases hbc with
        | mutBorrowDeadRight hc hdead hcompat =>
            exact .mutBorrowDeadRight hc hdead
              (Compat.trans hab.toCompat hcompat)
        | shrBorrowDeadRight hc hdead hcompat =>
            exact .shrBorrowDeadRight hc hdead
              (Compat.trans hab.toCompat hcompat)
        | refl he =>
            subst he
            exact hab
        | @mutBorrow _ _ _ α β τ_p τ'_p τ_c τ'_c
            hb hc hle hp hcur =>
            subst hb
            cases hab with
            | refl he =>
                subst he
                exact .mutBorrow rfl hc hle hp hcur
            | mutBorrow ha hb hle₀ hp₀ hcur₀ =>
                injection hb
                subst_vars
                exact .mutBorrow rfl rfl (LftLe.trans hle hle₀)
                  (Compat.trans hp₀ hp)
                  (ih hcur₀ hcur (by simp_all; omega))
            | mutBorrowDeadRight hb hdead hcompat =>
                injection hb
                subst_vars
                exact .mutBorrowDeadRight rfl (.leDead hdead hle)
                  (Compat.trans hcompat
                    (PartialSubtype.mutBorrow rfl rfl hle hp hcur).toCompat)
            | mutLoanDeadLeft ha hb hdead hinner =>
                subst ha
                subst hb
                exact .mutLoanDeadLeft rfl rfl hdead
                  (ih hinner
                    (.mutBorrow rfl hc hle hp hcur)
                    (by simp_all; omega))
            | shrLoanDeadLeft ha hb hdead hinner =>
                subst ha
                subst hb
                exact .shrLoanDeadLeft rfl rfl hdead
                  (ih hinner
                    (.mutBorrow rfl hc hle hp hcur)
                    (by simp_all; omega))
            | _ => simp_all
        | @shrBorrow _ _ _ α β σ σ' hb hc hle hshared =>
            subst hb
            cases hab with
            | refl he =>
                subst he
                exact .shrBorrow rfl hc hle hshared
            | shrBorrow ha hb hle₀ hshared₀ =>
                injection hb
                subst_vars
                exact .shrBorrow rfl rfl (LftLe.trans hle hle₀)
                  (SharedSubtype.trans hshared₀ hshared)
            | shrBorrowDeadRight hb hdead hcompat =>
                injection hb
                subst_vars
                exact .shrBorrowDeadRight rfl (.leDead hdead hle)
                  (Compat.trans hcompat
                    (PartialSubtype.shrBorrow rfl rfl hle hshared).toCompat)
            | mutLoanDeadLeft ha hb hdead hinner =>
                subst ha
                subst hb
                exact .mutLoanDeadLeft rfl rfl hdead
                  (ih hinner
                    (.shrBorrow rfl hc hle hshared)
                    (by simp_all; omega))
            | shrLoanDeadLeft ha hb hdead hinner =>
                subst ha
                subst hb
                exact .shrLoanDeadLeft rfl rfl hdead
                  (ih hinner
                    (.shrBorrow rfl hc hle hshared)
                    (by simp_all; omega))
            | _ => simp_all
        | @mutLoan _ _ _ α β σ σ' hb hc hle hinner =>
            subst hb
            cases hab with
            | refl he =>
                subst he
                exact .mutLoan rfl hc hle hinner
            | mutLoan ha hb hle₀ hinner₀ =>
                injection hb
                subst_vars
                exact .mutLoan rfl rfl (LftLe.trans hle₀ hle)
                  (ih hinner₀ hinner (by simp_all; omega))
            | mutLoanRight ha hb hinner₀ =>
                injection hb
                subst_vars
                exact .mutLoanRight rfl rfl
                  (ih hinner₀ hinner (by simp_all; omega))
            | mutLoanDeadLeft ha hb hdead hinner₀ =>
                rw [hc]
                exact .mutLoanDeadLeft ha rfl hdead
                  (ih hinner₀
                    (PartialSubtype.mutLoan
                      hb.symm rfl hle hinner)
                    (by simp_all; omega))
            | shrLoanDeadLeft ha hb hdead hinner₀ =>
                rw [hc]
                exact .shrLoanDeadLeft ha rfl hdead
                  (ih hinner₀
                    (PartialSubtype.mutLoan
                      hb.symm rfl hle hinner)
                    (by simp_all; omega))
            | _ => simp_all
        | @shrLoan _ _ _ α β σ σ' hb hc hle hinner =>
            subst hb
            cases hab with
            | refl he =>
                subst he
                exact .shrLoan rfl hc hle hinner
            | shrLoan ha hb hle₀ hinner₀ =>
                injection hb
                subst_vars
                exact .shrLoan rfl rfl (LftLe.trans hle₀ hle)
                  (ih hinner₀ hinner (by simp_all; omega))
            | shrLoanRight ha hb hinner₀ =>
                injection hb
                subst_vars
                exact .shrLoanRight rfl rfl
                  (ih hinner₀ hinner (by simp_all; omega))
            | shrLoanDeadLeft ha hb hdead hinner₀ =>
                rw [hc]
                exact .shrLoanDeadLeft ha rfl hdead
                  (ih hinner₀
                    (PartialSubtype.shrLoan
                      hb.symm rfl hle hinner)
                    (by simp_all; omega))
            | mutLoanDeadLeft ha hb hdead hinner₀ =>
                rw [hc]
                exact .mutLoanDeadLeft ha rfl hdead
                  (ih hinner₀
                    (PartialSubtype.shrLoan
                      hb.symm rfl hle hinner)
                    (by simp_all; omega))
            | _ => simp_all
        | @box _ _ _ σ σ' hb hc hinner =>
            subst hb
            cases hab with
            | refl he =>
                subst he
                exact .box rfl hc hinner
            | box ha hb hinner₀ =>
                injection hb
                subst_vars
                exact .box rfl rfl
                  (ih hinner₀ hinner (by simp_all; omega))
            | mutLoanDeadLeft ha hb hdead hinner₀ =>
                subst ha
                subst hb
                rw [hc]
                exact .mutLoanDeadLeft rfl rfl hdead
                  (ih hinner₀
                    (PartialSubtype.box
                      rfl rfl hinner)
                    (by simp_all; omega))
            | shrLoanDeadLeft ha hb hdead hinner₀ =>
                subst ha
                subst hb
                rw [hc]
                exact .shrLoanDeadLeft rfl rfl hdead
                  (ih hinner₀
                    (PartialSubtype.box
                      rfl rfl hinner)
                    (by simp_all; omega))
            | _ => simp_all
        | @pair _ _ _ σ₀ σ₁ σ'₀ σ'₁ hb hc hleft hright =>
            subst hb
            cases hab with
            | refl he =>
                subst he
                exact .pair rfl hc hleft hright
            | pair ha hb hleft₀ hright₀ =>
                injection hb
                subst_vars
                exact .pair rfl rfl
                  (ih hleft₀ hleft (by simp_all; omega))
                  (ih hright₀ hright (by simp_all; omega))
            | mutLoanDeadLeft ha hb hdead hinner =>
                subst ha
                subst hb
                rw [hc]
                exact .mutLoanDeadLeft rfl rfl hdead
                  (ih hinner
                    (PartialSubtype.pair
                      rfl rfl hleft hright)
                    (by simp_all; omega))
            | shrLoanDeadLeft ha hb hdead hinner =>
                subst ha
                subst hb
                rw [hc]
                exact .shrLoanDeadLeft rfl rfl hdead
                  (ih hinner
                    (PartialSubtype.pair
                      rfl rfl hleft hright)
                    (by simp_all; omega))
            | _ => simp_all
        | bot hb hc hcompat =>
            subst hb
            exact .bot rfl hc
              (Compat.trans hcompat (Compat.symm hab.toCompat))
        | @mutLoanDeadLeft _ _ _ α σ σ' hb hc hdead hinner =>
            subst hb
            cases hab with
            | refl he =>
                subst he
                exact .mutLoanDeadLeft rfl hc hdead hinner
            | mutLoan ha hb hle hinner₀ =>
                injection hb
                subst_vars
                exact .mutLoanDeadLeft rfl rfl
                  (.leDead hdead hle)
                  (ih hinner₀ hinner (by simp_all; omega))
            | mutLoanRight ha hb hinner₀ =>
                injection hb
                subst_vars
                exact ih hinner₀ hinner (by simp_all; omega)
            | mutLoanDeadLeft ha hb hdead₀ hinner₀ =>
                subst ha
                subst hb
                exact .mutLoanDeadLeft rfl hc hdead₀
                  (ih hinner₀
                    (.mutLoanDeadLeft rfl rfl hdead hinner)
                    (by simp_all; omega))
            | shrLoanDeadLeft ha hb hdead₀ hinner₀ =>
                subst ha
                subst hb
                exact .shrLoanDeadLeft rfl hc hdead₀
                  (ih hinner₀
                    (.mutLoanDeadLeft rfl rfl hdead hinner)
                    (by simp_all; omega))
            | _ => simp_all
        | @shrLoanDeadLeft _ _ _ α σ σ' hb hc hdead hinner =>
            subst hb
            cases hab with
            | refl he =>
                subst he
                exact .shrLoanDeadLeft rfl hc hdead hinner
            | shrLoan ha hb hle hinner₀ =>
                injection hb
                subst_vars
                exact .shrLoanDeadLeft rfl rfl
                  (.leDead hdead hle)
                  (ih hinner₀ hinner (by simp_all; omega))
            | shrLoanRight ha hb hinner₀ =>
                injection hb
                subst_vars
                exact ih hinner₀ hinner (by simp_all; omega)
            | mutLoanDeadLeft ha hb hdead₀ hinner₀ =>
                subst ha
                subst hb
                exact .mutLoanDeadLeft rfl hc hdead₀
                  (ih hinner₀
                    (.shrLoanDeadLeft rfl rfl hdead hinner)
                    (by simp_all; omega))
            | shrLoanDeadLeft ha hb hdead₀ hinner₀ =>
                subst ha
                subst hb
                exact .shrLoanDeadLeft rfl hc hdead₀
                  (ih hinner₀
                    (.shrLoanDeadLeft rfl rfl hdead hinner)
                    (by simp_all; omega))
            | _ => simp_all
        | @mutLoanRight _ _ _ α σ σ' hb hc hinner =>
            subst hb
            exact .mutLoanRight rfl hc
              (ih hab hinner (by simp_all; omega))
        | @shrLoanRight _ _ _ α σ σ' hb hc hinner =>
            subst hb
            exact .shrLoanRight rfl hc
              (ih hab hinner (by simp_all; omega))
  exact key (sizeOf τ₀ + sizeOf τ₁ + sizeOf τ₂ + 1)
    h₀ h₁ (by omega)
-/

end BorrowCheck.BC
