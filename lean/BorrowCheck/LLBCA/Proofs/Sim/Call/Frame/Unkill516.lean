module

public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.WeakenExceptLifetimes

@[expose] public section

open scoped Classical

/-!
# Un-killing a lifetime the compared types do not name (W7; round m516A)

Ported from the attacker scratch `M513CW7Scratch.lean` (`reports/bc3-wC-m513.md` cp. 1, W7 of
`reports/bc3-wI-m511.md` cp. 4c): a subtyping (or a forgettability) derived in `kill(Γ, {a})`
between types that do not name `a` holds in `Γ` itself, when no non-reflexive constraint of `Γ`
ends at `a`. Corollary of the weakening except on `Z = {a}` (`subtypeMBlock_leExcept`,
`subtype_leExcept_lifetimes`). The hide rules (Reorg-Fold, Reorg-Forget-MutableBorrow) give the
stronger "no non-reflexive constraint mentions `a`" (`hide_side_m513C`).
-/

namespace BorrowCheck.BC

/-- Below `a` there is only `a` and the dead lifetimes, when no non-reflexive constraint ends at `a`. -/
theorem LftLe.below_m513C {Γ : LftCtx} {a : Lifetime}
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ a)
    {s t : Option Lifetime} (h : LftLe Γ s t) : t = some a → s = some a ∨ LftDead Γ s := by
  induction h with
  | refl he => exact fun ht => .inl (he.trans ht)
  | @assum α β hc =>
      intro ht
      cases ht
      by_cases hαβ : α = a
      · exact .inl (by rw [hαβ])
      · exact absurd rfl (hnc _ hc (by simpa using hαβ))
  | trans h₁ _ ih₁ ih₂ =>
      intro ht
      rcases ih₂ ht with hm | hd
      · exact ih₁ hm
      · exact .inr (hd.leDead h₁)
  | deadLe hd => exact fun _ => .inr hd

/-- `Γ` weakens `kill(Γ, {a})` except on `{a}`, when no non-reflexive constraint ends at `a`. -/
theorem Ctx.LeExcept.kill_single_m513C {Γ : LftCtx} {a : Lifetime}
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ a) :
    Ctx.LeExcept {a} (Γ.kill {a}) Γ := by
  refine ⟨fun c hc => LftLe.assum (And.left (Finset.mem_filter.mp hc)), fun x hx hl => ?_⟩
  have hxa : x ≠ a := fun h => hx (Finset.mem_singleton.mpr h)
  by_cases hlx : x ∈ Γ.live
  · have hle : LftLe Γ (some x) (some a) := by
      by_contra hn
      apply hl
      have : LftLive (Γ.killOpt (some a)) x := LftLive.kill_some_iff.mpr ⟨hlx, hn⟩
      simpa [LftCtx.killOpt] using this
    rcases LftLe.below_m513C hnc hle rfl with h | h
    · exact absurd (Option.some.inj h) hxa
    · exact h
  · exact .dead rfl hlx

theorem not_live_kill_single_m513C (Γ : LftCtx) (a : Lifetime) : ∀ z ∈ ({a} : Finset Lifetime),
    z ∉ (Γ.kill {a}).live := by
  intro z hz hl
  rw [Finset.mem_singleton] at hz
  subst hz
  have : LftLive (Γ.killOpt (some z)) z := by simpa [LftCtx.killOpt, LftLive] using hl
  exact And.right (LftLive.kill_some_iff.mp this) (.reflOld rfl)

theorem avoids_single_m513C {a : Lifetime} {X : Finset Lifetime} (h : a ∉ X) :
    ∀ z ∈ ({a} : Finset Lifetime), z ∉ X := by
  intro z hz
  rw [Finset.mem_singleton] at hz
  exact hz ▸ h

/-- **W7 (all modes, `fullLifetimes`).** -/
theorem SubtypeM.unkill_m513C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime}
    {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ a)
    (h : SubtypeM D Δ (Γ.kill {a}) Α m v₀ v₁)
    (h₀ : a ∉ v₀.fullLifetimes) (h₁ : a ∉ v₁.fullLifetimes) (hA : a ∉ Α.lifetimes) :
    SubtypeM D Δ Γ Α m v₀ v₁ :=
  And.left (subtypeMBlock_leExcept (D := D) (Δ := Δ)) h Γ {a} (Ctx.LeExcept.kill_single_m513C hnc)
    (not_live_kill_single_m513C Γ a) (avoids_single_m513C h₀) (avoids_single_m513C h₁)
    (avoids_single_m513C hA)

/-- **W7 for forgettability.** -/
theorem Forgettable.unkill_m513C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime}
    {Α : LftSet} {inside : Bool} {v : Ty}
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ a)
    (h : Forgettable D Δ (Γ.kill {a}) Α inside v)
    (h₀ : a ∉ v.fullLifetimes) (hA : a ∉ Α.lifetimes) :
    Forgettable D Δ Γ Α inside v :=
  And.right (subtypeMBlock_leExcept (D := D) (Δ := Δ)) h Γ {a} (Ctx.LeExcept.kill_single_m513C hnc)
    (not_live_kill_single_m513C Γ a) (avoids_single_m513C h₀) (avoids_single_m513C hA)

/-- **W7, regular subtyping, `a` avoiding only `lifetimes_nl`** (layout annotations may name `a`), for
    closed well-formed types. -/
theorem Subtype.unkill_nl_m513C {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {Α : LftSet} {v₀ v₁ : Ty}
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ a)
    (hw₀ : v₀.WellFormedL D Δ) (hc₀ : v₀.Closed) (hw₁ : v₁.WellFormedL D Δ) (hc₁ : v₁.Closed)
    (h : Subtype D Δ (Γ.kill {a}) Α v₀ v₁)
    (h₀ : a ∉ v₀.lifetimes) (h₁ : a ∉ v₁.lifetimes) (hA : a ∉ Α.lifetimes) :
    Subtype D Δ Γ Α v₀ v₁ :=
  subtype_leExcept_lifetimes hD hw₀ hc₀ hw₁ hc₁ h (Ctx.LeExcept.kill_single_m513C hnc)
    (not_live_kill_single_m513C Γ a) (avoids_single_m513C h₀) (avoids_single_m513C h₁)
    (avoids_single_m513C hA)

/-- The hide side condition (Reorg-Fold / Reorg-Forget-MutableBorrow: no non-reflexive constraint
    mentions a hidden lifetime) gives W7's premise. -/
theorem hide_side_m513C {Γ : LftCtx} {H : Finset Lifetime} {a : Lifetime} (ha : a ∈ H)
    (hside : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) :
    ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ a :=
  fun c hc hne he => And.right (hside c hc hne) (he ▸ ha)

end BorrowCheck.BC

end
