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

/-- The shape of a value (see `Shape`). -/
def Value.shape : Value → Shape
  | .lit l => .lit l
  | .pair a b => .pair a.shape b.shape
  | .mutBorrow _ p _ => .mutBorrow p.shape
  | .shrBorrow _ p _ => .shrBorrow p.shape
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
  | .lit _, .shrBorrow _ _ _, h => by simp [Value.shape] at h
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
  | .pair _ _, .shrBorrow _ _ _, h => by simp [Value.shape] at h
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
  | .mutBorrow _ _ _, .shrBorrow _ _ _, h => by simp [Value.shape] at h
  | .mutBorrow _ _ _, .box _, h => by simp [Value.shape] at h
  | .shrBorrow _ _ _, .mutLoan _ _, h =>
      Compat.symm (Compat.mutLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .shrBorrow _ _ _, .shrLoan _ _, h =>
      Compat.symm (Compat.shrLoan rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .shrBorrow _ _ _, .bot _, h =>
      Compat.symm (Compat.bot rfl (Compat.symm (Compat.ofShape (by simpa only [Value.shape] using h))))
  | .shrBorrow _ _ _, .shrBorrow _ _ _, h => by
      simp only [Value.shape, Shape.shrBorrow.injEq] at h
      exact Compat.shrBorrow rfl rfl (Compat.ofShape h)
  | .shrBorrow _ _ _, .lit _, h => by simp [Value.shape] at h
  | .shrBorrow _ _ _, .pair _ _, h => by simp [Value.shape] at h
  | .shrBorrow _ _ _, .mutBorrow _ _ _, h => by simp [Value.shape] at h
  | .shrBorrow _ _ _, .box _, h => by simp [Value.shape] at h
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
  | .box _, .shrBorrow _ _ _, h => by simp [Value.shape] at h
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

/-- Subtyping implies compatibility: if `Γ ⊢ v₀ ≤ v₁` then `v₀ ~ v₁`. -/
theorem Subtype.toCompat {Γ : LftCtx} {v₀ v₁ : Value}
    (h : Subtype Γ v₀ v₁) : Compat v₀ v₁ := by
  induction h with
  | refl heq => subst heq; exact Compat.refl
  | mutBorrow he0 he1 _ _ _ ihp _ => exact Compat.mutBorrow he0 he1 (Compat.symm ihp)
  | shrBorrow he0 he1 _ _ _ ihp _ => exact Compat.shrBorrow he0 he1 (Compat.symm ihp)
  | mutLoan he0 he1 _ _ ih =>
      subst he0; subst he1
      exact Compat.mutLoan rfl (Compat.symm (Compat.mutLoan rfl (Compat.symm ih)))
  | shrLoan he0 he1 _ _ ih =>
      subst he0; subst he1
      exact Compat.shrLoan rfl (Compat.symm (Compat.shrLoan rfl (Compat.symm ih)))
  | box he0 he1 _ ih => exact Compat.box he0 he1 ih
  | pair he0 he1 _ _ ih1 ih2 => exact Compat.pair he0 he1 ih1 ih2
  | litBot _ _ hc => exact hc
  | mutBorrowBot _ _ hc _ _ => exact hc
  | shrBorrowBot _ _ hc _ _ => exact hc
  | mutLoanDeadLeft he0 he1 _ _ ih =>
      subst he0; subst he1; exact Compat.mutLoan rfl ih
  | shrLoanDeadLeft he0 he1 _ _ ih =>
      subst he0; subst he1; exact Compat.shrLoan rfl ih
  | mutLoanRight he0 he1 _ ih =>
      subst he0; subst he1; exact Compat.symm (Compat.mutLoan rfl (Compat.symm ih))
  | shrLoanRight he0 he1 _ ih =>
      subst he0; subst he1; exact Compat.symm (Compat.shrLoan rfl (Compat.symm ih))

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

/-- Subtyping is preserved by context weakening. -/
theorem Subtype.mono {Γ Δ : LftCtx} {v₀ v₁ : Value}
    (hΓΔ : Ctx.Le Γ Δ) (h : Subtype Γ v₀ v₁) : Subtype Δ v₀ v₁ := by
  induction h generalizing Δ with
  | refl heq => exact Subtype.refl heq
  | mutBorrow he0 he1 hlt _ _ ihp ihc =>
      exact Subtype.mutBorrow he0 he1 (hΓΔ.lftLe hlt) (ihp hΓΔ) (ihc hΓΔ)
  | shrBorrow he0 he1 hlt _ _ ihp ihc =>
      exact Subtype.shrBorrow he0 he1 (hΓΔ.lftLe hlt) (ihp hΓΔ) (ihc hΓΔ)
  | mutLoan he0 he1 hlt _ ih =>
      exact Subtype.mutLoan he0 he1 (hΓΔ.lftLe hlt) (ih hΓΔ)
  | shrLoan he0 he1 hlt _ ih =>
      exact Subtype.shrLoan he0 he1 (hΓΔ.lftLe hlt) (ih hΓΔ)
  | box he0 he1 _ ih => exact Subtype.box he0 he1 (ih hΓΔ)
  | pair he0 he1 _ _ ih1 ih2 => exact Subtype.pair he0 he1 (ih1 hΓΔ) (ih2 hΓΔ)
  | litBot he0 he1 hcompat => exact Subtype.litBot he0 he1 hcompat
  | mutBorrowBot he0 he1 hcompat _ ih =>
      exact Subtype.mutBorrowBot he0 he1 hcompat (ih (hΓΔ.kill _))
  | shrBorrowBot he0 he1 hcompat _ ih =>
      exact Subtype.shrBorrowBot he0 he1 hcompat (ih (hΓΔ.kill _))
  | mutLoanDeadLeft he0 he1 hdead _ ih =>
      exact Subtype.mutLoanDeadLeft he0 he1 (hΓΔ.lftDead hdead) (ih hΓΔ)
  | shrLoanDeadLeft he0 he1 hdead _ ih =>
      exact Subtype.shrLoanDeadLeft he0 he1 (hΓΔ.lftDead hdead) (ih hΓΔ)
  | mutLoanRight he0 he1 _ ih => exact Subtype.mutLoanRight he0 he1 (ih hΓΔ)
  | shrLoanRight he0 he1 _ ih => exact Subtype.shrLoanRight he0 he1 (ih hΓΔ)

/-- Killing a longer lifetime is a weakening of killing a shorter one that outlives it. -/
theorem Ctx.Le.kill_le {Γ : LftCtx} {α β : Lifetime} (h : LftLe Γ β α) :
    Ctx.Le (Γ.kill β) (Γ.kill α) := by
  refine ⟨le_refl _, fun x hlive => ?_⟩
  by_cases hx : x = β
  · subst hx
    exact LftDead.leDead (LftDead.mem (fun hc => hc.2 rfl)) (h.kill_mono α)
  · have : ¬ LftLive Γ x := fun hlv => hlive ⟨hlv, hx⟩
    exact (LftDead.mem this).kill_mono α

/-- Subtyping is transitive.

Proven by strong induction on `sizeOf v₀ + sizeOf v₁ + sizeOf v₂`. We case on the first
derivation; the loan-dead-left rules peel a loan off the left uniformly, and every other
rule inverts the second derivation. The universal second-derivation rules (`refl`,
`mutLoanRight`, `shrLoanRight`) are handled uniformly by reconstructing the first
derivation, while the head-matching rules compose componentwise. The borrow/bot cross
cases move a subderivation across lifetime contexts using `Subtype.mono` together with
`Ctx.Le.kill_self`/`Ctx.Le.kill_le`, and rebuild the compatibility premise with
`Compat.trans`. -/
theorem Subtype.trans {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀ : Subtype Γ v₀ v₁) (h₁ : Subtype Γ v₁ v₂) : Subtype Γ v₀ v₂ := by
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {v₀ v₁ v₂ : Value},
      Subtype Γ v₀ v₁ → Subtype Γ v₁ v₂ → sizeOf v₀ + sizeOf v₁ + sizeOf v₂ < n →
      Subtype Γ v₀ v₂ := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ v₀ v₁ v₂ h₀ h₁ hlt
      cases h₀ with
      | refl heq => subst heq; exact h₁
      | mutLoanDeadLeft he0 he1 hdead hs =>
          subst he0; subst he1
          exact Subtype.mutLoanDeadLeft rfl rfl hdead (ih hs h₁ (by simp at hlt ⊢; omega))
      | shrLoanDeadLeft he0 he1 hdead hs =>
          subst he0; subst he1
          exact Subtype.shrLoanDeadLeft rfl rfl hdead (ih hs h₁ (by simp at hlt ⊢; omega))
      | @mutBorrow _ _ _ a b _ _ _ _ he0 he1 hle hp hc =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.mutBorrow rfl rfl hle hp hc
          | mutBorrow he0' he1' hle1 hp1 hc1 =>
              injection he0' with eβ ep ec; subst_vars
              exact Subtype.mutBorrow rfl rfl (LftLe.trans hle1 hle)
                (ih hp1 hp (by simp at hlt ⊢; omega)) (ih hc hc1 (by simp at hlt ⊢; omega))
          | mutBorrowBot he0' he1' hcompat1 hs1 =>
              injection he0' with eβ ep ec; subst_vars
              have hcm := (Subtype.mutBorrow rfl rfl hle hp hc).toCompat
              have d1 := hc.mono (Ctx.Le.kill_self Γ a)
              have d2 := hs1.mono (Ctx.Le.kill_le hle)
              have d3 := ih d1 d2 (by simp at hlt ⊢; omega)
              have d4 := hp.mono (Ctx.Le.kill_self Γ a)
              exact Subtype.mutBorrowBot rfl rfl (Compat.trans hcm hcompat1)
                (ih d3 d4 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.mutBorrow rfl rfl hle hp hc) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.mutBorrow rfl rfl hle hp hc) hr (by simp at hlt ⊢; omega))
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
      | @shrBorrow _ _ _ a b _ _ _ _ he0 he1 hle hp hc =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.shrBorrow rfl rfl hle hp hc
          | shrBorrow he0' he1' hle1 hp1 hc1 =>
              injection he0' with eβ ep ec; subst_vars
              exact Subtype.shrBorrow rfl rfl (LftLe.trans hle1 hle)
                (ih hp1 hp (by simp at hlt ⊢; omega)) (ih hc hc1 (by simp at hlt ⊢; omega))
          | shrBorrowBot he0' he1' hcompat1 hs1 =>
              injection he0' with eβ ep ec; subst_vars
              have hcm := (Subtype.shrBorrow rfl rfl hle hp hc).toCompat
              have d1 := hc.mono (Ctx.Le.kill_self Γ a)
              have d2 := hs1.mono (Ctx.Le.kill_le hle)
              exact Subtype.shrBorrowBot rfl rfl (Compat.trans hcm hcompat1)
                (ih d1 d2 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.shrBorrow rfl rfl hle hp hc) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.shrBorrow rfl rfl hle hp hc) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
      | mutLoan he0 he1 hle hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.mutLoan rfl rfl hle hs
          | mutLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact Subtype.mutLoan rfl rfl (LftLe.trans hle hle1) (ih hs hs1 (by simp at hlt ⊢; omega))
          | mutLoanDeadLeft he0' he1' hd1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                (ih hs hs1 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.mutLoan rfl rfl hle hs) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.mutLoan rfl rfl hle hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
      | shrLoan he0 he1 hle hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.shrLoan rfl rfl hle hs
          | shrLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact Subtype.shrLoan rfl rfl (LftLe.trans hle hle1) (ih hs hs1 (by simp at hlt ⊢; omega))
          | shrLoanDeadLeft he0' he1' hd1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                (ih hs hs1 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.shrLoan rfl rfl hle hs) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.shrLoan rfl rfl hle hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
      | box he0 he1 hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.box rfl rfl hs
          | box he0' he1' hs1 =>
              injection he0' with eσ; subst_vars
              exact Subtype.box rfl rfl (ih hs hs1 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.box rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.box rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
      | pair he0 he1 hs1 hs2 =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.pair rfl rfl hs1 hs2
          | pair he0' he1' k1 k2 =>
              injection he0' with ea eb; subst_vars
              exact Subtype.pair rfl rfl (ih hs1 k1 (by simp at hlt ⊢; omega))
                (ih hs2 k2 (by simp at hlt ⊢; omega))
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.pair rfl rfl hs1 hs2) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.pair rfl rfl hs1 hs2) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
      | litBot he0 he1 hcompat =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.litBot rfl rfl hcompat
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.litBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.litBot rfl rfl hcompat) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
      | mutBorrowBot he0 he1 hcompat hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.mutBorrowBot rfl rfl hcompat hs
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.mutBorrowBot rfl rfl hcompat hs) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.mutBorrowBot rfl rfl hcompat hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
      | shrBorrowBot he0 he1 hcompat hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.shrBorrowBot rfl rfl hcompat hs
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.shrBorrowBot rfl rfl hcompat hs) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.shrBorrowBot rfl rfl hcompat hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
          | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
      | mutLoanRight he0 he1 hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.mutLoanRight rfl rfl hs
          | mutLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact Subtype.mutLoanRight rfl rfl (ih hs hs1 (by simp at hlt ⊢; omega))
          | mutLoanDeadLeft he0' he1' hd1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact ih hs hs1 (by simp at hlt ⊢; omega)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.mutLoanRight rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.mutLoanRight rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | shrLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
      | shrLoanRight he0 he1 hs =>
          subst he0; subst he1
          cases h₁ with
          | refl he => subst he; exact Subtype.shrLoanRight rfl rfl hs
          | shrLoan he0' he1' hle1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact Subtype.shrLoanRight rfl rfl (ih hs hs1 (by simp at hlt ⊢; omega))
          | shrLoanDeadLeft he0' he1' hd1 hs1 =>
              injection he0' with eα eσ; subst_vars
              exact ih hs hs1 (by simp at hlt ⊢; omega)
          | mutLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.mutLoanRight rfl rfl
                (ih (Subtype.shrLoanRight rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | shrLoanRight he0' he1' hr =>
              subst he0'; subst he1'
              exact Subtype.shrLoanRight rfl rfl
                (ih (Subtype.shrLoanRight rfl rfl hs) hr (by simp at hlt ⊢; omega))
          | mutBorrow he0' _ _ _ _ => nomatch he0'
          | shrBorrow he0' _ _ _ _ => nomatch he0'
          | mutLoan he0' _ _ _ => nomatch he0'
          | box he0' _ _ => nomatch he0'
          | pair he0' _ _ _ => nomatch he0'
          | litBot he0' _ _ => nomatch he0'
          | mutBorrowBot he0' _ _ _ => nomatch he0'
          | shrBorrowBot he0' _ _ _ => nomatch he0'
          | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
  exact key (sizeOf v₀ + sizeOf v₁ + sizeOf v₂ + 1) h₀ h₁ (Nat.lt_succ_self _)

end BorrowCheck.BC
