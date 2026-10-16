/- Well-formed relational transport through semantic lifetime morphisms. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillRelEnding
public import BorrowCheck.BC.Proofs.HR.TrivEq

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget


/-- Well-formed relational normalization is ordinary ending, so shared
    transport follows from BC's checked semantic-context ending theorem. -/
theorem sharedSubtype_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {a b : BC.Value}
    (h : BC.SharedSubtype D Δ Γ a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
      BC.SharedSubtype D Δ Γ_f a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
  exact h.endLifetimesRec hD hm.endCtx hwa.toL
    (killRel_endLifetimes hD hwa hwa' hra) (killRel_endLifetimes hD hwb hwb' hrb)
    (BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ hwa))
    (BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ hwb))

/-- The ambient index is transported by the same optional-lifetime map used
    by the relational endpoints. -/
theorem subtype_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ Α a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
      BC.Subtype D Δ Γ_f (Α.image Ξ.endLft) a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
  exact h.endLifetimesCtx_imageRec hD hm.endCtx hwa.toL
    (killRel_endLifetimes hD hwa hwa' hra) (killRel_endLifetimes hD hwb hwb' hrb)
    (BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ hwa))
    (BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ hwb))

/-- The forgettability projection uses the same checked ending bridge. -/
theorem forgettable_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (h : BC.Forgettable D Δ Γ Α inside τ) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {σ : BC.Value}, τ.WellFormed D Δ → σ.WellFormed D Δ →
      BC.KillRel Ξ τ σ →
      BC.Forgettable D Δ Γ_f (Α.image Ξ.endLft) inside σ := by
  intro Γ_f hm σ hwτ hwσ hr
  exact h.endLifetimesCtx_image hD hm.endCtx hwτ
    (killRel_endLifetimes hD hwτ hwσ hr)

/-- `sharedSubtype_morphism` under structural well-formedness only. -/
theorem sharedSubtypeRec_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {a b : BC.Value}
    (h : BC.SharedSubtype D Δ Γ a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormedL D Δ → b.WellFormedL D Δ →
      a'.WellFormedL D Δ → b'.WellFormedL D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' → a.Closed → b.Closed → a'.Closed → b'.Closed →
      BC.SharedSubtype D Δ Γ_f a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb hca hcb hca' hcb'
  exact h.endLifetimesRec hD hm.endCtx hwa
    (killRel_endLifetimesRec hD hwa hwa' hra hca hca')
    (killRel_endLifetimesRec hD hwb hwb' hrb hcb hcb') (BC.Value.ClosedIn.toLCv hca) (BC.Value.ClosedIn.toLCv hcb)

/-- `subtype_morphism` under structural well-formedness only. -/
theorem subtypeRec_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ Α a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormedL D Δ → b.WellFormedL D Δ →
      a'.WellFormedL D Δ → b'.WellFormedL D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' → a.Closed → b.Closed → a'.Closed → b'.Closed →
      BC.Subtype D Δ Γ_f (Α.image Ξ.endLft) a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb hca hcb hca' hcb'
  exact h.endLifetimesCtx_imageRec hD hm.endCtx hwa
    (killRel_endLifetimesRec hD hwa hwa' hra hca hca')
    (killRel_endLifetimesRec hD hwb hwb' hrb hcb hcb') (BC.Value.ClosedIn.toLCv hca) (BC.Value.ClosedIn.toLCv hcb)

/-- `forgettable_morphism` under structural well-formedness only. -/
theorem forgettableRec_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (h : BC.Forgettable D Δ Γ Α inside τ) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {σ : BC.Value}, τ.WellFormedL D Δ → σ.WellFormedL D Δ →
      BC.KillRel Ξ τ σ → τ.Closed → σ.Closed →
      BC.Forgettable D Δ Γ_f (Α.image Ξ.endLft) inside σ := by
  intro Γ_f hm σ hwτ hwσ hr hcτ hcσ
  exact h.endLifetimesCtx_imageRec hD hm.endCtx hwτ
    (killRel_endLifetimesRec hD hwτ hwσ hr hcτ hcσ) (BC.Value.ClosedIn.toLCv hcτ)

/-- Frozen-only forget constraints survive lifetime-context growth for
    well-formed concretizations, without restricting growth of the frozen set. -/
theorem forget_frozenOnly_mono {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx}
    {τ : BC.Value} {inside : Bool}
    (hD : D.WellFormed) (hle : Γ.Le Γ_f)
    (hw : τ.WellFormed D BC.TyVarCtx.empty) (hfrozen : τ.AllFrozen Γ)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ) :
    BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ inside τ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.LLBCA.FrozenForget

end
