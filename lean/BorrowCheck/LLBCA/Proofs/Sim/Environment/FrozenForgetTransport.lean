/- Well-formed relational transport through semantic lifetime morphisms. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillRelEnding

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget

theorem LftMorphism.adtLftForgettable
    {D : BC.DeclCtx} {Ξ Γ Γ_f : BC.LftCtx} {T : String}
    {αs : List (Option Lifetime)}
    (hm : LftMorphism Ξ.killOpt Γ Γ_f)
    (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D Γ_f T (αs.map Ξ.killOpt) := by
  obtain ⟨T_d, hd, βs, hlen, hcomp, hconstraints⟩ := h
  refine ⟨T_d, hd, βs.map Ξ.killOpt, by simpa using hlen, ?_, ?_⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact hm.comp (hcomp i hi)
  · intro c hc
    rw [← BC.TypeDecl.lftArg_map hm.empty, ← BC.TypeDecl.lftArg_map hm.empty]
    exact hm.le (hconstraints c hc)

/-- Well-formed relational normalization is ordinary ending, so shared
    transport follows from BC's checked semantic-context ending theorem. -/
theorem sharedSubtype_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {a b : BC.Value}
    (h : BC.SharedSubtype D Δ Γ a b) :
    ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
      BC.SharedSubtype D Δ Γ_f a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
  exact h.endLifetimes hD hm.endCtx hwa
    (killRel_endLifetimes hwa hwa' hra) (killRel_endLifetimes hwb hwb' hrb)

/-- The ambient index is transported by the same optional-lifetime map used
    by the relational endpoints. -/
theorem subtype_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ Α a b) :
    ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
      BC.Subtype D Δ Γ_f (Α.image Ξ.killOpt) a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
  have he : Ξ.killOpt = BC.endLifetime Ξ := funext (killOpt_eq_endLifetime Ξ)
  simpa only [he] using h.endLifetimesCtx_image hD hm.endCtx hwa
    (killRel_endLifetimes hwa hwa' hra) (killRel_endLifetimes hwb hwb' hrb)

/-- The forgettability projection uses the same checked ending bridge. -/
theorem forgettable_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (h : BC.Forgettable D Δ Γ Α inside τ) :
    ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
    ∀ {σ : BC.Value}, τ.WellFormed D Δ → σ.WellFormed D Δ →
      BC.KillRel Ξ τ σ →
      BC.Forgettable D Δ Γ_f (Α.image Ξ.killOpt) inside σ := by
  intro Γ_f hm σ hwτ hwσ hr
  have he : Ξ.killOpt = BC.endLifetime Ξ := funext (killOpt_eq_endLifetime Ξ)
  simpa only [he] using h.endLifetimesCtx_image hD hm.endCtx hwτ
    (killRel_endLifetimes hwτ hwσ hr)

private theorem killRels_self {Ξ : BC.LftCtx} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, BC.KillRel Ξ τ τ) : BC.KillRels Ξ τs τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun υ hυ => h υ (by simp [hυ]))⟩

theorem frozenOnly_killOpt (Γ : BC.LftCtx) :
    Γ.frozenOnly.killOpt = keepFrozen Γ := by
  funext α
  cases α with
  | none => rfl
  | some α =>
      by_cases h : α ∈ Γ.frozen
      · have h' : BC.LftLive Γ.frozenOnly α := h
        rw [BC.LftCtx.killOpt, if_pos h', keepFrozen, if_pos h]
      · have h' : ¬ BC.LftLive Γ.frozenOnly α := h
        rw [BC.LftCtx.killOpt, if_neg h', keepFrozen, if_neg h]

/-- Frozen support fixes observable lifetime positions. The bottom case is
    reflexive shape equality, so no claim is made about its hidden lifetimes. -/
theorem allFrozen_killRel {Γ : BC.LftCtx} {τ : BC.Value}
    (h : τ.AllFrozen Γ) : BC.KillRel Γ.frozenOnly τ τ := by
  have hopt : ∀ {α}, BC.LftFrozenOpt Γ α → α = Γ.frozenOnly.killOpt α := by
    rw [frozenOnly_killOpt]
    exact fun hα => (keepFrozen_fixed hα).symm
  have hmap : ∀ {αs : List (Option Lifetime)},
      (∀ α ∈ αs, BC.LftFrozenOpt Γ α) → αs = αs.map Γ.frozenOnly.killOpt := by
    intro αs hf
    calc
      αs = αs.map id := by simp
      _ = αs.map Γ.frozenOnly.killOpt :=
        List.map_congr_left (fun α hα => hopt (hf α hα))
  induction τ using BC.Value.induct with
  | lit | var | bot => rfl
  | symbolic s l => exact ⟨rfl, rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨rfl, ih₀ h.1, ih₁ h.2⟩
  | tuple τs ih =>
      rw [BC.Value.AllFrozen] at h
      exact killRels_self (fun τ hτ => ih τ hτ (h τ hτ))
  | fnPtr τs τ ihs ih =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨killRels_self (fun τ hτ => ihs τ hτ (h.1 τ hτ)), ih h.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨hopt h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨hopt h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at h
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.AllFrozen] at h
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      rw [BC.Value.AllFrozen] at h
      exact ih h
  | adt T αs τs ih =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨rfl, hmap h.1,
        killRels_self (fun τ hτ => ih τ hτ (h.2 τ hτ))⟩
  | cons T n τs υs ihτ ihυ =>
      rw [BC.Value.AllFrozen.eq_def] at h
      exact ⟨rfl, rfl, rfl,
        killRels_self (fun υ hυ => ihυ υ hυ (h υ hυ))⟩

/-- Frozen-only forget constraints survive lifetime-context growth for
    well-formed concretizations, without restricting growth of the frozen set. -/
theorem forget_frozenOnly_mono {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx}
    {τ : BC.Value} {inside : Bool}
    (hD : D.WellFormed) (hle : Γ.Le Γ_f)
    (hw : τ.WellFormed D BC.TyVarCtx.empty) (hfrozen : τ.AllFrozen Γ)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ) :
    BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ inside τ := by
  have hm : LftMorphism Γ.frozenOnly.killOpt Γ.frozenOnly Γ_f.frozenOnly := by
    rw [frozenOnly_killOpt]
    exact keepFrozen_morphism hle
  simpa only [Finset.image_empty] using
    forgettable_morphism hD h _ hm hw hw (allFrozen_killRel hfrozen)

end BorrowCheck.LLBCA.FrozenForget

end
