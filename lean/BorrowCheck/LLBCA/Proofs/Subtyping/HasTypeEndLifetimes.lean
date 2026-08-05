import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed
import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.BC.Proofs.Reorganization

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem BC.LftLe.toEnded
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (α : Option Lifetime) :
    BC.LftLe (Γ.killSet Alpha) α (BC.endLifetime Alpha α) := by
  cases α with
  | none => exact .refl rfl
  | some α =>
      by_cases hα : α ∈ Alpha
      · exact .deadLe (.mem (by
          simp [BC.LftLive, BC.LftCtx.killSet, hα]))
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          (BC.LftLe.refl rfl :
            BC.LftLe (Γ.killSet Alpha) (some α) (some α))

private theorem BC.LftLe.fromEnded
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (α : Option Lifetime) :
    BC.LftLe (Γ.killSet Alpha) (BC.endLifetime Alpha α) α := by
  cases α with
  | none => exact .refl rfl
  | some α =>
      by_cases hα : α ∈ Alpha
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          (BC.LftLe.deadLe BC.LftDead.empty :
            BC.LftLe (Γ.killSet Alpha) none (some α))
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          (BC.LftLe.refl rfl :
            BC.LftLe (Γ.killSet Alpha) (some α) (some α))

private theorem latestFuture.endLifetimes
    {Alpha : Finset Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hf : τ_f.EndLifetimes Alpha τ'_f)
    (hs : List.Forall₂ (BC.Value.EndLifetimes Alpha) τs τs') :
    (latestFuture τ_f τs).EndLifetimes Alpha
      (latestFuture τ'_f τs') := by
  induction hs generalizing τ_f τ'_f with
  | nil => exact hf
  | cons hhead htail ih => exact ih hhead

private def Value.endRank : Value → Nat
  | .lit _ => 1
  | .pair v₀ v₁ => 1 + v₀.endRank + v₁.endRank
  | .mutLoan .. => 1
  | .mutBorrow _ _ _ _ v => 1 + v.endRank
  | .deadMutBorrow _ _ _ none => 1
  | .deadMutBorrow _ _ _ (some v) => 1 + v.endRank
  | .virtualMutLoan _ _ v _ _ => 1 + v.endRank
  | .fakeMutLoan _ v => 1 + v.endRank
  | .shrLoan _ _ v => 1 + v.endRank
  | .shrBorrow .. => 1
  | .deadShrBorrow _ _ none => 1
  | .deadShrBorrow _ _ (some v) => 1 + v.endRank
  | .box v => 1 + v.endRank
  | .bot none _ => 1
  | .bot (some v) _ => 1 + v.endRank

private theorem Value.EndLifetimes.toBCSubtype
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v v' : Value} {τ' : BC.Value},
      v.EndLifetimes Alpha v' →
      v.toBC.EndLifetimes Alpha τ' →
      BC.Subtype (Γ.killSet Alpha) v'.toBC τ' := by
  intro v v' τ' hend hbc
  induction hdepth : v.endRank using Nat.strong_induction_on
      generalizing v v' τ' with
  | h n ih =>
    cases v with
  | lit l =>
      simp only [Value.EndLifetimes] at hend
      subst v'
      subst τ'
      exact .refl rfl
  | pair v₀ v₁ =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'₀, v'₁, rfl, hend₀, hend₁⟩ := hend
      obtain ⟨τ'₀, τ'₁, rfl, hbc₀, hbc₁⟩ := hbc
      exact .pair rfl rfl
        (ih v₀.endRank (by
          simp [Value.endRank] at hdepth ⊢
          omega) hend₀ hbc₀ rfl)
        (ih v₁.endRank (by
          simp [Value.endRank] at hdepth ⊢
          omega) hend₁ hbc₁ rfl)
  | mutLoan ℓ α₀ α τ_f τs =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'_f, τs', rfl, hf, hs⟩ := hend
      have hlatest := latestFuture.endLifetimes hf hs
      let expected :=
        BC.Value.mutLoan
          (BC.endLifetime Alpha (some α))
          (latestFuture τ'_f τs')
      have hexpected :
          (BC.Value.mutLoan (some α)
            (latestFuture τ_f τs)).EndLifetimes Alpha expected := by
        by_cases hα : α ∈ Alpha
        · simp [expected, BC.Value.EndLifetimes, BC.endLifetime,
            BC.LftMem, hα, hlatest]
        · simp [expected, BC.Value.EndLifetimes, BC.endLifetime,
            BC.LftMem, hα, hlatest]
      have heq := BC.Value.EndLifetimes.unique hbc hexpected
      subst τ'
      exact .mutLoan rfl rfl (BC.LftLe.toEnded (some α))
        (.refl rfl)
  | mutBorrow ℓ α₀ α τ_p v_c =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'_p, v'_c, rfl, hp, hc⟩ := hend
      obtain ⟨τ''_p, τ''_c, rfl, hp', hc'⟩ :=
        hbc.mutBorrow_inv
      exact .mutBorrow rfl rfl
        (BC.LftLe.fromEnded α)
        (.refl (BC.Value.EndLifetimes.unique hp' hp))
        (ih v_c.endRank (by
          simp [Value.endRank] at hdepth ⊢
          omega) hc hc' rfl)
  | deadMutBorrow α τ_p τ_c inner =>
      cases inner with
      | none =>
          simp only [Value.EndLifetimes] at hend
          obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
          obtain ⟨τ''_p, τ''_c, rfl, hp', hc'⟩ :=
            hbc.mutBorrow_inv
          exact .mutBorrow rfl rfl
            (BC.LftLe.fromEnded α)
            (.refl (BC.Value.EndLifetimes.unique hp' hp))
            (.refl (BC.Value.EndLifetimes.unique hc hc'))
      | some v_inner =>
          simp only [Value.EndLifetimes] at hend
          obtain ⟨τ'_p, τ'_c, v'_inner, rfl,
            hp, hc, hinner⟩ := hend
          obtain ⟨τ''_p, τ''_c, rfl, hp', hc'⟩ :=
            hbc.mutBorrow_inv
          exact .mutBorrow rfl rfl
            (BC.LftLe.fromEnded α)
            (.refl (BC.Value.EndLifetimes.unique hp' hp))
            (.refl (BC.Value.EndLifetimes.unique hc hc'))
  | virtualMutLoan α₀ α v_inner τ_f τs =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'_inner, τ'_f, τs', rfl,
        hinner, hf, hs⟩ := hend
      have hlatest := latestFuture.endLifetimes hf hs
      let expected :=
        BC.Value.mutLoan
          (BC.endLifetime Alpha (some α))
          (latestFuture τ'_f τs')
      have hexpected :
          (BC.Value.mutLoan (some α)
            (latestFuture τ_f τs)).EndLifetimes Alpha expected := by
        by_cases hα : α ∈ Alpha
        · simp [expected, BC.Value.EndLifetimes, BC.endLifetime,
            BC.LftMem, hα, hlatest]
        · simp [expected, BC.Value.EndLifetimes, BC.endLifetime,
            BC.LftMem, hα, hlatest]
      have heq := BC.Value.EndLifetimes.unique hbc hexpected
      subst τ'
      exact .mutLoan rfl rfl (BC.LftLe.toEnded (some α))
        (.refl rfl)
  | fakeMutLoan α v_inner =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'_inner, rfl, hinner⟩ := hend
      obtain ⟨τ'_inner, rfl, hbcInner⟩ := hbc.mutLoan_inv
      exact .mutLoan rfl rfl
        (BC.LftLe.toEnded α)
        (ih v_inner.endRank (by
          simp [Value.endRank] at hdepth ⊢
          omega) hinner hbcInner rfl)
  | shrLoan ℓ α v_inner =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'_inner, rfl, hinner⟩ := hend
      obtain ⟨τ'_inner, rfl, hbcInner⟩ := hbc.shrLoan_inv
      exact .shrLoan rfl rfl
        (BC.LftLe.toEnded α)
        (ih v_inner.endRank (by
          simp [Value.endRank] at hdepth ⊢
          omega) hinner hbcInner rfl)
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'₀, τ'_b, rfl, h₀, hb⟩ := hend
      obtain ⟨τ'', rfl, hbcInner⟩ := hbc.shrBorrow_inv
      exact .shrBorrow rfl rfl
        (BC.LftLe.fromEnded α)
        (BC.SharedSubtype.refl
          (BC.Value.EndLifetimes.unique hb hbcInner))
  | deadShrBorrow α τ inner =>
      cases inner with
      | none =>
          simp only [Value.EndLifetimes] at hend
          obtain ⟨τ'_b, rfl, hb⟩ := hend
          obtain ⟨τ'', rfl, hbcInner⟩ := hbc.shrBorrow_inv
          exact .shrBorrow rfl rfl
            (BC.LftLe.fromEnded α)
            (BC.SharedSubtype.refl
              (BC.Value.EndLifetimes.unique hb hbcInner))
      | some v_inner =>
          simp only [Value.EndLifetimes] at hend
          obtain ⟨τ'_b, v'_inner, rfl, hb, hinner⟩ := hend
          obtain ⟨τ'', rfl, hbcInner⟩ := hbc.shrBorrow_inv
          exact .shrBorrow rfl rfl
            (BC.LftLe.fromEnded α)
            (BC.SharedSubtype.refl
              (BC.Value.EndLifetimes.unique hb hbcInner))
  | box v_inner =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨v'_inner, rfl, hinner⟩ := hend
      obtain ⟨τ'_inner, rfl, hbcInner⟩ := hbc
      exact .box rfl rfl
        (ih v_inner.endRank (by
          simp [Value.endRank] at hdepth ⊢
          omega) hinner hbcInner rfl)
  | bot inner τ =>
      cases inner with
      | none =>
          simp only [Value.EndLifetimes] at hend
          simp only [Value.toBC, BC.Value.EndLifetimes] at hbc
          subst v'
          subst τ'
          exact .refl rfl
      | some v_inner =>
          simp only [Value.EndLifetimes] at hend
          simp only [Value.toBC, BC.Value.EndLifetimes] at hbc
          obtain ⟨v'_inner, rfl, hinner⟩ := hend
          subst τ'
          exact .refl rfl

private theorem BC.Value.existsEndLifetimes
    (Alpha : Finset Lifetime) :
    ∀ τ : BC.Value, ∃ τ', τ.EndLifetimes Alpha τ'
  | .lit l => ⟨.lit l, rfl⟩
  | .pair τ₀ τ₁ => by
      obtain ⟨τ'₀, h₀⟩ := BC.Value.existsEndLifetimes Alpha τ₀
      obtain ⟨τ'₁, h₁⟩ := BC.Value.existsEndLifetimes Alpha τ₁
      exact ⟨.pair τ'₀ τ'₁, τ'₀, τ'₁, rfl, h₀, h₁⟩
  | .mutBorrow α τ_p τ_c => by
      obtain ⟨τ'_p, hp⟩ := BC.Value.existsEndLifetimes Alpha τ_p
      obtain ⟨τ'_c, hc⟩ := BC.Value.existsEndLifetimes Alpha τ_c
      refine ⟨.mutBorrow (BC.endLifetime Alpha α) τ'_p τ'_c, ?_⟩
      by_cases hα : BC.LftMem α Alpha
      · simp [BC.Value.EndLifetimes, BC.endLifetime, hα, hp, hc]
      · simp [BC.Value.EndLifetimes, BC.endLifetime, hα, hp, hc]
  | .shrBorrow α τ => by
      obtain ⟨τ', hτ⟩ := BC.Value.existsEndLifetimes Alpha τ
      refine ⟨.shrBorrow (BC.endLifetime Alpha α) τ', ?_⟩
      by_cases hα : BC.LftMem α Alpha
      · simp [BC.Value.EndLifetimes, BC.endLifetime, hα, hτ]
      · simp [BC.Value.EndLifetimes, BC.endLifetime, hα, hτ]
  | .mutLoan α τ => by
      obtain ⟨τ', hτ⟩ := BC.Value.existsEndLifetimes Alpha τ
      refine ⟨.mutLoan (BC.endLifetime Alpha α) τ', ?_⟩
      by_cases hα : BC.LftMem α Alpha
      · simp [BC.Value.EndLifetimes, BC.endLifetime, hα, hτ]
      · simp [BC.Value.EndLifetimes, BC.endLifetime, hα, hτ]
  | .shrLoan α τ => by
      obtain ⟨τ', hτ⟩ := BC.Value.existsEndLifetimes Alpha τ
      refine ⟨.shrLoan (BC.endLifetime Alpha α) τ', ?_⟩
      by_cases hα : BC.LftMem α Alpha
      · simp [BC.Value.EndLifetimes, BC.endLifetime, hα, hτ]
      · simp [BC.Value.EndLifetimes, BC.endLifetime, hα, hτ]
  | .box τ => by
      obtain ⟨τ', hτ⟩ := BC.Value.existsEndLifetimes Alpha τ
      exact ⟨.box τ', τ', rfl, hτ⟩
  | .bot τ => ⟨.bot τ, rfl⟩

/-- LLBCα typing is preserved when an endable lifetime group is ended in the
    observed BC type. -/
theorem HasType.endLifetimes {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : HasType Γ v τ)
    (hendv : v.EndLifetimes Alpha v')
    (hend : τ.EndLifetimes Alpha τ') :
    HasType (Γ.killSet Alpha) v' τ' := by
  obtain ⟨τ_v, hto, hsub⟩ := hty
  obtain ⟨τ'_v, hendτ_v⟩ :=
    BC.Value.existsEndLifetimes Alpha τ_v
  have hendSource : v.toBC.EndLifetimes Alpha τ'_v := by
    rw [hto.toBC_eq]
    exact hendτ_v
  exact ⟨v'.toBC, ToBC.total v',
    BC.Subtype.trans
      (hendv.toBCSubtype hendSource)
      (hsub.endLifetimes hgroup hendτ_v hend)⟩

end BorrowCheck.LLBCA
